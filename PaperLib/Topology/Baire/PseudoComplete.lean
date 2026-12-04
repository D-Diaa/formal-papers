/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Topology.Cardinal.IrreducibleMap

/-!
# Oxtoby Pseudo-Completeness, Feebly Open Maps, and Aarts–Lutzer Invariance

This module develops quasi-regular spaces, nested-closure $\pi$-base sequences, Oxtoby
pseudo-complete spaces, and feebly open maps on general topological spaces, following Oxtoby (1961)
and Aarts–Lutzer (1973, 1974). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

A topological space $X$ is *quasi-regular* (`TopologicalSpace.IsQuasiRegularSpace`) if every
nonempty open subset $U \subseteq X$ contains a nonempty open subset $V \subseteq X$ with
$\overline{V} \subseteq U$, and *pseudo-complete* (`TopologicalSpace.IsPseudoCompleteSpace`) if it
is quasi-regular and admits a sequence $(\mathcal{P}_n)_{n \in \mathbb{N}}$ of $\pi$-bases
(`TopologicalSpace.HasPseudoCompletePiBases`) such that $\bigcap_{n \in \mathbb{N}} U_n \neq
\emptyset$ whenever $U_n \in \mathcal{P}_n$ and $\overline{U_{n+1}} \subseteq U_n$ for every
$n \in \mathbb{N}$.

## Main definitions

- `TopologicalSpace.IsQuasiRegularSpace`: quasi-regular topological spaces.
- `TopologicalSpace.HasPseudoCompletePiBases`: spaces admitting a nested-closure sequence of
  $\pi$-bases.
- `TopologicalSpace.IsPseudoCompleteSpace`: Oxtoby pseudo-complete spaces (quasi-regular spaces
  admitting a nested-closure sequence of $\pi$-bases).
- `TopologicalSpace.IsFeeblyOpenMap`: feebly (somewhat) open maps between topological spaces.
- `TopologicalSpace.CofiniteNat`: $\mathbb{N}$ equipped with the cofinite topology, used to
  separate nested-closure $\pi$-base sequences from quasi-regularity and the Baire property.

## Main results

- `TopologicalSpace.HasPseudoCompletePiBases.baireSpace_of_isQuasiRegularSpace`,
  `TopologicalSpace.IsPseudoCompleteSpace.baireSpace`: Oxtoby's theorem that every pseudo-complete
  space is a Baire space.
- `TopologicalSpace.IsPseudoCompleteSpace.of_completeSpace_pseudoMetricSpace`,
  `TopologicalSpace.IsPseudoCompleteSpace.of_isCompletelyPseudoMetrizableSpace`,
  `TopologicalSpace.IsPseudoCompleteSpace.of_isCompletelyMetrizableSpace`,
  `TopologicalSpace.IsPseudoCompleteSpace.of_polishSpace`,
  `TopologicalSpace.IsPseudoCompleteSpace.of_weaklyLocallyCompactSpace_regularSpace`,
  `TopologicalSpace.IsPseudoCompleteSpace.of_locallyCompactSpace_r1Space`,
  `TopologicalSpace.IsPseudoCompleteSpace.of_locallyCompactSpace_t2Space`: fundamental metric and
  locally compact sources of pseudo-complete spaces.
- `IsOpen.isQuasiRegularSpace`, `IsOpen.hasPseudoCompletePiBases`, `IsOpen.isPseudoCompleteSpace`,
  `TopologicalSpace.IsQuasiRegularSpace.prod`, `TopologicalSpace.HasPseudoCompletePiBases.prod`,
  `TopologicalSpace.IsPseudoCompleteSpace.prod`, `Homeomorph.isQuasiRegularSpace_iff`,
  `Homeomorph.hasPseudoCompletePiBases_iff`, `Homeomorph.isPseudoCompleteSpace_iff`: permanence
  under empty spaces, open subspaces, binary Cartesian products, and homeomorphisms.
- `TopologicalSpace.IsIrreducibleMap.closure_smallImage_eq_image_closure`,
  `TopologicalSpace.IsIrreducibleMap.isQuasiRegularSpace_iff`,
  `TopologicalSpace.IsIrreducibleMap.hasPseudoCompletePiBases_iff`,
  `TopologicalSpace.IsIrreducibleMap.isPseudoCompleteSpace_iff`,
  `TopologicalSpace.IsIrreducibleMap.isPseudoCompleteSpace_iff_of_compactSpace_t2Space`:
  Aarts–Lutzer invariance along continuous closed irreducible surjections without compactness or
  Hausdorff assumptions.
- `TopologicalSpace.IsFeeblyOpenMap.comp`, `TopologicalSpace.IsFeeblyOpenMap.dense_preimage`,
  `TopologicalSpace.IsFeeblyOpenMap.baireSpace`,
  `TopologicalSpace.IsFeeblyOpenMap.hasPseudoCompletePiBases_of_completelyPseudoMetrizable`,
  `TopologicalSpace.IsFeeblyOpenMap.isQuasiRegularSpace_of_weaklyLocallyCompact_surjective`,
  `TopologicalSpace.IsFeeblyOpenMap.isPseudoCompleteSpace_of_locallyCompact_polish_bijective`:
  transfer of Baireness, quasi-regularity, and pseudo-completeness along feebly open maps.
- `TopologicalSpace.isPseudoCompleteSpace_real`,
  `TopologicalSpace.isPseudoCompleteSpace_real_prod_real`,
  `TopologicalSpace.not_hasPseudoCompletePiBases_rat`,
  `TopologicalSpace.hasPseudoCompletePiBases_cofiniteNat`,
  `TopologicalSpace.not_isQuasiRegularSpace_cofiniteNat`,
  `TopologicalSpace.not_baireSpace_cofiniteNat`: concrete witnesses on $\mathbb{R}$,
  $\mathbb{R} \times \mathbb{R}$, $\mathbb{Q}$, and `TopologicalSpace.CofiniteNat`.

## References

- J. C. Oxtoby, *Cartesian products of Baire spaces*, Fund. Math. **49** (1961), no. 2, 157–166,
  doi:10.4064/fm-49-2-157-166.
- J. M. Aarts and D. J. Lutzer, *Pseudo-completeness and the product of Baire spaces*, Pacific J.
  Math. **48** (1973), no. 1, 1–10, doi:10.2140/pjm.1973.48.1.
- J. M. Aarts and D. J. Lutzer, *Completeness properties designed for recognizing Baire spaces*,
  Dissertationes Math. **116** (1974), 1–71.
- J. C. Oxtoby, *Measure and Category*, 2nd ed., Graduate Texts in Mathematics **2**,
  Springer-Verlag, New York, 1980, doi:10.1007/978-1-4684-9339-9.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4, MR1039321, Zbl 0684.54001.

## Tags

quasi-regular space, pseudo-complete space, Oxtoby theorem, Baire space, feebly open map,
irreducible map, Aarts-Lutzer invariance
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace TopologicalSpace

section Definitions

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A topological space $X$ is *quasi-regular* if every nonempty open subset $U \subseteq X$
contains a nonempty open subset $V \subseteq X$ such that $\overline{V} \subseteq U$. -/
class IsQuasiRegularSpace : Prop where
  /-- Every nonempty open set in $X$ contains a nonempty open set whose closure lies inside it. -/
  exists_isOpen_closure_subset :
    ∀ {U : Set X}, IsOpen U → U.Nonempty → ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U

/-- Logical characterization of `TopologicalSpace.IsQuasiRegularSpace`. -/
theorem isQuasiRegularSpace_iff :
    IsQuasiRegularSpace X ↔
      ∀ {U : Set X}, IsOpen U → U.Nonempty →
        ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U :=
  ⟨fun h _ hU hne ↦ h.exists_isOpen_closure_subset hU hne, fun h ↦ ⟨fun hU hne ↦ h hU hne⟩⟩

/-- Any empty topological space is vacuously quasi-regular. -/
instance instIsQuasiRegularSpaceOfIsEmpty [IsEmpty X] : IsQuasiRegularSpace X :=
  ⟨fun _ ⟨x, _⟩ ↦ IsEmpty.elim ‹_› x⟩

/-- Every regular topological space is quasi-regular. -/
instance (priority := 100) IsQuasiRegularSpace.of_regularSpace [RegularSpace X] :
    IsQuasiRegularSpace X where
  exists_isOpen_closure_subset hU := fun ⟨x, hxU⟩ ↦ by
    obtain ⟨V, ⟨hxV, hVo⟩, hVcl⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hxU)
    exact ⟨V, hVo, ⟨x, hxV⟩, hVcl⟩

variable (X) in
/-- A topological space $X$ *admits a nested-closure $\pi$-base sequence* (or a *pseudo-complete
sequence of $\pi$-bases*) if there exists a sequence $(\mathcal{P}_n)_{n \in \mathbb{N}}$ of
$\pi$-bases of $X$ such that $\bigcap_{n \in \mathbb{N}} U_n \neq \emptyset$ whenever
$U_n \in \mathcal{P}_n$ and $\overline{U_{n+1}} \subseteq U_n$ for all $n \in \mathbb{N}$. -/
class HasPseudoCompletePiBases : Prop where
  /-- Existence of a sequence of $\pi$-bases with the nested-closure intersection property. -/
  exists_seq_isPiBase :
    ∃ P : ℕ → Set (Set X), (∀ n, IsPiBase (P n)) ∧
      ∀ U : ℕ → Set X, (∀ n, U n ∈ P n) →
        (∀ n, closure (U (n + 1)) ⊆ U n) → (⋂ n, U n).Nonempty

/-- Logical characterization of `TopologicalSpace.HasPseudoCompletePiBases`. -/
theorem hasPseudoCompletePiBases_iff :
    HasPseudoCompletePiBases X ↔
      ∃ P : ℕ → Set (Set X), (∀ n, IsPiBase (P n)) ∧
        ∀ U : ℕ → Set X, (∀ n, U n ∈ P n) →
          (∀ n, closure (U (n + 1)) ⊆ U n) → (⋂ n, U n).Nonempty :=
  ⟨fun h ↦ h.exists_seq_isPiBase, fun h ↦ ⟨h⟩⟩

/-- Any empty topological space vacuously admits a nested-closure $\pi$-base sequence, witnessed by
the constant empty family. -/
instance instHasPseudoCompletePiBasesOfIsEmpty [IsEmpty X] : HasPseudoCompletePiBases X :=
  ⟨⟨fun _ ↦ ∅, fun _ ↦ ⟨fun _ hU ↦ False.elim hU, fun _ _ ⟨x, _⟩ ↦ IsEmpty.elim ‹_› x⟩,
    fun _ hU _ ↦ False.elim (hU 0)⟩⟩

variable (X) in
/-- Following Oxtoby (1961) and Aarts–Lutzer (1973), a topological space $X$ is *pseudo-complete*
if it is quasi-regular and admits a nested-closure sequence of $\pi$-bases. -/
class IsPseudoCompleteSpace : Prop extends IsQuasiRegularSpace X, HasPseudoCompletePiBases X

/-- Logical characterization of `TopologicalSpace.IsPseudoCompleteSpace`. -/
@[simp, grind =]
theorem isPseudoCompleteSpace_iff :
    IsPseudoCompleteSpace X ↔ IsQuasiRegularSpace X ∧ HasPseudoCompletePiBases X :=
  ⟨fun h ↦ ⟨h.toIsQuasiRegularSpace, h.toHasPseudoCompletePiBases⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsPseudoCompleteSpace.mk X _ h₁ h₂⟩

/-- Any empty topological space is vacuously pseudo-complete. -/
instance instIsPseudoCompleteSpaceOfIsEmpty [IsEmpty X] : IsPseudoCompleteSpace X where

end Definitions

section PermanenceAndOxtoby

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every open subset of a quasi-regular topological space is quasi-regular in the subspace
topology. -/
theorem _root_.IsOpen.isQuasiRegularSpace [IsQuasiRegularSpace X] {s : Set X} (hs : IsOpen s) :
    IsQuasiRegularSpace s where
  exists_isOpen_closure_subset {u} hu hu_ne := by
    obtain ⟨V, hVo, ⟨y, hyV⟩, hVcl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset
        (hs.isOpenMap_subtype_val u hu) (hu_ne.image Subtype.val)
    have hVs : V ⊆ s := subset_closure.trans (hVcl.trans (Subtype.coe_image_subset s u))
    refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, ⟨⟨y, hVs hyV⟩, hyV⟩, ?_⟩
    have hcl_sub : closure (Subtype.val ⁻¹' V : Set s) ⊆ Subtype.val ⁻¹' closure V :=
      closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_subtype_val)
    exact hcl_sub.trans ((preimage_mono hVcl).trans
      (Subtype.val_injective.preimage_image u).subset)

/-- Every open subset of a quasi-regular space admitting a nested-closure $\pi$-base sequence
inherits a nested-closure $\pi$-base sequence in the subspace topology. -/
theorem _root_.IsOpen.hasPseudoCompletePiBases [IsQuasiRegularSpace X]
    [HasPseudoCompletePiBases X] {s : Set X} (hs : IsOpen s) :
    HasPseudoCompletePiBases s := by
  obtain ⟨P, hP, hP_inter⟩ := HasPseudoCompletePiBases.exists_seq_isPiBase (X := X)
  refine ⟨⟨fun n ↦ {u : Set s | Subtype.val '' u ∈ P n ∧ closure (Subtype.val '' u) ⊆ s},
    fun n ↦ ⟨fun u hu ↦ ?_, fun v hv hv_ne ↦ ?_⟩, fun u hu hnest ↦ ?_⟩⟩
  · have hWu : IsOpen (Subtype.val '' u) := (hP n).isOpen hu.1
    have hpre : Subtype.val ⁻¹' (Subtype.val '' u) = u := Subtype.val_injective.preimage_image u
    exact ⟨hpre ▸ hWu.preimage continuous_subtype_val,
      Set.image_nonempty.mp ((hP n).nonempty hu.1)⟩
  · obtain ⟨V, hVo, hVne, hVcl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset
        (hs.isOpenMap_subtype_val v hv) (hv_ne.image Subtype.val)
    obtain ⟨W, hWP, hWV⟩ := (hP n).exists_subset hVo hVne
    have hWcl_v : closure W ⊆ Subtype.val '' v := (closure_mono hWV).trans hVcl
    have hWs : W ⊆ s := subset_closure.trans (hWcl_v.trans (Subtype.coe_image_subset s v))
    have himg : Subtype.val '' (Subtype.val ⁻¹' W : Set s) = W :=
      Subtype.image_preimage_coe s W ▸ inter_eq_self_of_subset_right hWs
    refine ⟨Subtype.val ⁻¹' W, ⟨himg.symm ▸ hWP, himg.symm ▸ hWcl_v.trans
      (Subtype.coe_image_subset s v)⟩, ?_⟩
    exact (preimage_mono (hWV.trans (subset_closure.trans hVcl))).trans
      (Subtype.val_injective.preimage_image v).subset
  · let W : ℕ → Set X := fun n ↦ Subtype.val '' u n
    have hW_nest : ∀ n, closure (W (n + 1)) ⊆ W n := fun n x hx ↦ by
      have hxs : x ∈ s := (hu (n + 1)).2 hx
      have hx_cl_s : (⟨x, hxs⟩ : s) ∈ closure (u (n + 1)) := closure_subtype.mpr hx
      exact mem_image_of_mem Subtype.val (hnest n hx_cl_s)
    obtain ⟨z, hz⟩ := hP_inter W (fun n ↦ (hu n).1) hW_nest
    have hzs : z ∈ s := (hu 0).2 (subset_closure (mem_iInter.mp hz 0))
    refine ⟨⟨z, hzs⟩, mem_iInter.mpr fun n ↦ ?_⟩
    rcases mem_iInter.mp hz n with ⟨y, hy, rfl⟩
    exact hy

/-- Every open subset of a pseudo-complete topological space is pseudo-complete in the subspace
topology. -/
theorem _root_.IsOpen.isPseudoCompleteSpace [IsPseudoCompleteSpace X] {s : Set X}
    (hs : IsOpen s) : IsPseudoCompleteSpace s :=
  isPseudoCompleteSpace_iff.mpr ⟨hs.isQuasiRegularSpace, hs.hasPseudoCompletePiBases⟩

/-- The binary Cartesian product of two quasi-regular spaces is quasi-regular. -/
instance IsQuasiRegularSpace.prod [IsQuasiRegularSpace X] [IsQuasiRegularSpace Y] :
    IsQuasiRegularSpace (X × Y) where
  exists_isOpen_closure_subset {W} hW := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hxU₁, hyU₂, hsub⟩ := isOpen_prod_iff.mp hW x y hxy
    obtain ⟨V₁, hV₁o, hV₁ne, hV₁cl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset hU₁o ⟨x, hxU₁⟩
    obtain ⟨V₂, hV₂o, hV₂ne, hV₂cl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset hU₂o ⟨y, hyU₂⟩
    refine ⟨V₁ ×ˢ V₂, hV₁o.prod hV₂o, hV₁ne.prod hV₂ne, ?_⟩
    rw [closure_prod_eq]
    exact (Set.prod_mono hV₁cl hV₂cl).trans hsub

/-- The binary Cartesian product of two spaces admitting nested-closure $\pi$-base sequences
admits a nested-closure $\pi$-base sequence. -/
instance HasPseudoCompletePiBases.prod [HasPseudoCompletePiBases X]
    [HasPseudoCompletePiBases Y] : HasPseudoCompletePiBases (X × Y) := by
  obtain ⟨PX, hPX, hPX_inter⟩ := HasPseudoCompletePiBases.exists_seq_isPiBase (X := X)
  obtain ⟨PY, hPY, hPY_inter⟩ := HasPseudoCompletePiBases.exists_seq_isPiBase (X := Y)
  refine ⟨⟨fun n ↦ {W | ∃ U ∈ PX n, ∃ V ∈ PY n, W = U ×ˢ V},
    fun n ↦ ⟨fun W hW ↦ ?_, fun O hOo ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩, fun W hW hnest ↦ ?_⟩⟩
  · rcases hW with ⟨U, hU, V, hV, rfl⟩
    exact ⟨((hPX n).isOpen hU).prod ((hPY n).isOpen hV),
      ((hPX n).nonempty hU).prod ((hPY n).nonempty hV)⟩
  · obtain ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩ := isOpen_prod_iff.mp hOo x y hxy
    obtain ⟨U, hUP, hUA⟩ := (hPX n).exists_subset hAo ⟨x, hxA⟩
    obtain ⟨V, hVP, hVB⟩ := (hPY n).exists_subset hBo ⟨y, hyB⟩
    exact ⟨U ×ˢ V, ⟨U, hUP, V, hVP, rfl⟩, (Set.prod_mono hUA hVB).trans hAB⟩
  · choose U hUP V hVP hW_eq using hW
    have hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n := fun n x hx ↦ by
      obtain ⟨y, hy⟩ := (hPY (n + 1)).nonempty (hVP (n + 1))
      have hmem : (x, y) ∈ closure (W (n + 1)) := by
        rw [hW_eq (n + 1), closure_prod_eq]
        exact ⟨hx, subset_closure hy⟩
      exact (hW_eq n ▸ hnest n hmem).1
    have hV_nest : ∀ n, closure (V (n + 1)) ⊆ V n := fun n y hy ↦ by
      obtain ⟨x, hx⟩ := (hPX (n + 1)).nonempty (hUP (n + 1))
      have hmem : (x, y) ∈ closure (W (n + 1)) := by
        rw [hW_eq (n + 1), closure_prod_eq]
        exact ⟨subset_closure hx, hy⟩
      exact (hW_eq n ▸ hnest n hmem).2
    obtain ⟨x₀, hx₀⟩ := hPX_inter U hUP hU_nest
    obtain ⟨y₀, hy₀⟩ := hPY_inter V hVP hV_nest
    exact ⟨(x₀, y₀), mem_iInter.mpr fun n ↦ hW_eq n ▸ ⟨mem_iInter.mp hx₀ n, mem_iInter.mp hy₀ n⟩⟩

/-- The binary Cartesian product of two pseudo-complete spaces is pseudo-complete. -/
instance IsPseudoCompleteSpace.prod [IsPseudoCompleteSpace X] [IsPseudoCompleteSpace Y] :
    IsPseudoCompleteSpace (X × Y) where

/-- **Oxtoby's theorem** (1961): every quasi-regular topological space admitting a nested-closure
sequence of $\pi$-bases is a Baire space. -/
theorem HasPseudoCompletePiBases.baireSpace_of_isQuasiRegularSpace [IsQuasiRegularSpace X]
    [HasPseudoCompletePiBases X] : BaireSpace X := by
  obtain ⟨P, hP, hP_inter⟩ := HasPseudoCompletePiBases.exists_seq_isPiBase (X := X)
  refine ⟨fun G hGo hGd ↦ dense_iff_inter_open.mpr fun W hWo hWne ↦ ?_⟩
  obtain ⟨U₀, hU₀P, hU₀sub⟩ :=
    (hP 0).exists_subset (hWo.inter (hGo 0)) ((hGd 0).inter_open_nonempty W hWo hWne)
  have hstep : ∀ (n : ℕ) (A : {S : Set X // S ∈ P n}),
      ∃ B : {S : Set X // S ∈ P (n + 1)}, closure B.1 ⊆ A.1 ∩ G (n + 1) := fun n A ↦ by
    have hA_open : IsOpen A.1 := (hP n).isOpen A.2
    have hAG_ne : (A.1 ∩ G (n + 1)).Nonempty :=
      (hGd (n + 1)).inter_open_nonempty A.1 hA_open ((hP n).nonempty A.2)
    obtain ⟨V, hVo, hVne, hVcl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset (hA_open.inter (hGo (n + 1))) hAG_ne
    obtain ⟨B, hBP, hBV⟩ := (hP (n + 1)).exists_subset hVo hVne
    exact ⟨⟨B, hBP⟩, (closure_mono hBV).trans hVcl⟩
  choose nextB hnextB using hstep
  let seq : ∀ n, {S : Set X // S ∈ P n} := Nat.rec ⟨U₀, hU₀P⟩ nextB
  obtain ⟨z, hz⟩ := hP_inter (fun n ↦ (seq n).1) (fun n ↦ (seq n).2)
    (fun n ↦ (hnextB n (seq n)).trans inter_subset_left)
  refine ⟨z, (hU₀sub (mem_iInter.mp hz 0)).1, mem_iInter.mpr fun n ↦ ?_⟩
  cases n with
  | zero => exact (hU₀sub (mem_iInter.mp hz 0)).2
  | succ k => exact ((hnextB k (seq k)) (subset_closure (mem_iInter.mp hz (k + 1)))).2

/-- Every Oxtoby pseudo-complete topological space is a Baire space. -/
instance (priority := 100) IsPseudoCompleteSpace.baireSpace [IsPseudoCompleteSpace X] :
    BaireSpace X :=
  HasPseudoCompletePiBases.baireSpace_of_isQuasiRegularSpace

end PermanenceAndOxtoby

end TopologicalSpace

namespace Homeomorph

section Transfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transfer of `TopologicalSpace.IsQuasiRegularSpace` along a homeomorphism $e : X \simeq_t Y$. -/
theorem isQuasiRegularSpace (e : X ≃ₜ Y) [IsQuasiRegularSpace X] : IsQuasiRegularSpace Y where
  exists_isOpen_closure_subset {U} hU hUne := by
    obtain ⟨V, hVo, hVne, hVcl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset
        (hU.preimage e.continuous) (hUne.preimage e.surjective)
    refine ⟨e '' V, e.isOpenMap V hVo, hVne.image e, ?_⟩
    rw [← e.image_closure V]
    exact image_subset_iff.mpr hVcl

/-- Homeomorphism invariance of `TopologicalSpace.IsQuasiRegularSpace`. -/
theorem isQuasiRegularSpace_iff (e : X ≃ₜ Y) :
    IsQuasiRegularSpace X ↔ IsQuasiRegularSpace Y :=
  ⟨fun _ ↦ e.isQuasiRegularSpace, fun _ ↦ e.symm.isQuasiRegularSpace⟩

/-- Transfer of `TopologicalSpace.HasPseudoCompletePiBases` along a homeomorphism
$e : X \simeq_t Y$. -/
theorem hasPseudoCompletePiBases (e : X ≃ₜ Y) [HasPseudoCompletePiBases X] :
    HasPseudoCompletePiBases Y := by
  obtain ⟨P, hP, hP_inter⟩ := HasPseudoCompletePiBases.exists_seq_isPiBase (X := X)
  refine ⟨⟨fun n ↦ (Set.image e) '' P n, fun n ↦ e.isPiBase_image (hP n), fun V hV hnest ↦ ?_⟩⟩
  have hpre_mem : ∀ n, e.symm '' V n ∈ P n := fun n ↦ by
    rcases hV n with ⟨U, hUP, hUeq⟩
    rw [← hUeq]
    simpa [Set.image_image] using hUP
  have hpre_nest : ∀ n, closure (e.symm '' V (n + 1)) ⊆ e.symm '' V n := fun n ↦ by
    rw [← e.symm.image_closure (V (n + 1))]
    exact image_mono (hnest n)
  obtain ⟨z, hz⟩ := hP_inter (fun n ↦ e.symm '' V n) hpre_mem hpre_nest
  refine ⟨e z, mem_iInter.mpr fun n ↦ ?_⟩
  rcases mem_iInter.mp hz n with ⟨y, hy, heq⟩
  have hzy : e z = y := by simpa using congrArg e heq.symm
  exact hzy ▸ hy

/-- Homeomorphism invariance of `TopologicalSpace.HasPseudoCompletePiBases`. -/
theorem hasPseudoCompletePiBases_iff (e : X ≃ₜ Y) :
    HasPseudoCompletePiBases X ↔ HasPseudoCompletePiBases Y :=
  ⟨fun _ ↦ e.hasPseudoCompletePiBases, fun _ ↦ e.symm.hasPseudoCompletePiBases⟩

/-- Transfer of `TopologicalSpace.IsPseudoCompleteSpace` along a homeomorphism
$e : X \simeq_t Y$. -/
theorem isPseudoCompleteSpace (e : X ≃ₜ Y) [IsPseudoCompleteSpace X] :
    IsPseudoCompleteSpace Y :=
  isPseudoCompleteSpace_iff.mpr ⟨e.isQuasiRegularSpace, e.hasPseudoCompletePiBases⟩

/-- Homeomorphism invariance of `TopologicalSpace.IsPseudoCompleteSpace`. -/
theorem isPseudoCompleteSpace_iff (e : X ≃ₜ Y) :
    IsPseudoCompleteSpace X ↔ IsPseudoCompleteSpace Y :=
  ⟨fun _ ↦ e.isPseudoCompleteSpace, fun _ ↦ e.symm.isPseudoCompleteSpace⟩

end Transfer

end Homeomorph

namespace TopologicalSpace

section MetricSources

private lemma exists_pos_lt_half_pow_and_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < (1 / 2 : ℝ) ^ n ∧ r ≤ ε := by
  refine ⟨min ε ((1 / 2 : ℝ) ^ (n + 1)), lt_min hε (by positivity), ?_, min_le_left _ _⟩
  refine (min_le_right _ _).trans_lt ?_
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

private lemma cauchySeq_of_mem_ball_antitone {X : Type*} [PseudoMetricSpace X]
    {a x : ℕ → X} {r : ℕ → ℝ} (hr : ∀ n, r n < (1 / 2 : ℝ) ^ n)
    (hmem : ∀ ⦃N m⦄, N ≤ m → a m ∈ Metric.ball (x N) (r N)) :
    CauchySeq a :=
  Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hap : dist (a p) (x N) < r N := Metric.mem_ball.mp (hmem hp)
    have haq : dist (a q) (x N) < r N := Metric.mem_ball.mp (hmem hq)
    have htri : dist (a p) (a q) ≤ dist (a p) (x N) + dist (a q) (x N) :=
      dist_triangle_right (a p) (a q) (x N)
    have hrN : r N < ε / 2 := (hr N).trans hN
    linarith

/-- Every complete pseudometric space is pseudo-complete, witnessed by open balls of positive
radius strictly less than $2^{-n}$ at stage $n$. -/
instance (priority := 100) IsPseudoCompleteSpace.of_completeSpace_pseudoMetricSpace
    {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] : IsPseudoCompleteSpace X := by
  refine @IsPseudoCompleteSpace.mk X _ inferInstance ⟨⟨fun n ↦
    {B : Set X | ∃ (x : X) (r : ℝ), 0 < r ∧ r < (1 / 2 : ℝ) ^ n ∧ B = Metric.ball x r},
    fun n ↦ ⟨fun B hB ↦ ?_, fun V hVo ⟨x, hxV⟩ ↦ ?_⟩, fun B hB hnest ↦ ?_⟩⟩
  · rcases hB with ⟨x, r, hr, -, rfl⟩
    exact ⟨Metric.isOpen_ball, ⟨x, Metric.mem_ball_self hr⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
    obtain ⟨r, hr_pos, hr_lt, hr_le⟩ := exists_pos_lt_half_pow_and_le hε n
    exact ⟨Metric.ball x r, ⟨x, r, hr_pos, hr_lt, rfl⟩,
      (Metric.ball_subset_ball hr_le).trans hball⟩
  · choose x r hr_pos hr_lt hB_eq using hB
    have hB_anti : Antitone B := antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hnest n)
    have hcauchy : CauchySeq x := cauchySeq_of_mem_ball_antitone hr_lt fun N m hm ↦
      hB_eq N ▸ hB_anti hm (hB_eq m ▸ Metric.mem_ball_self (hr_pos m))
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨z, mem_iInter.mpr fun n ↦ hnest n ?_⟩
    exact isClosed_closure.mem_of_tendsto hz <|
      (eventually_ge_atTop (n + 1)).mono fun m hm ↦
        subset_closure (hB_anti hm (hB_eq m ▸ Metric.mem_ball_self (hr_pos m)))

/-- Every completely pseudometrizable topological space is pseudo-complete. -/
instance (priority := 100) IsPseudoCompleteSpace.of_isCompletelyPseudoMetrizableSpace
    {X : Type*} [TopologicalSpace X] [IsCompletelyPseudoMetrizableSpace X] :
    IsPseudoCompleteSpace X := by
  let _ := upgradeIsCompletelyPseudoMetrizable X
  infer_instance

/-- Every completely metrizable topological space is pseudo-complete. -/
theorem IsPseudoCompleteSpace.of_isCompletelyMetrizableSpace
    {X : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X] :
    IsPseudoCompleteSpace X :=
  inferInstance

/-- Every Polish space is pseudo-complete. -/
theorem IsPseudoCompleteSpace.of_polishSpace
    {X : Type*} [TopologicalSpace X] [PolishSpace X] :
    IsPseudoCompleteSpace X :=
  inferInstance

end MetricSources

section LocallyCompactSources

variable {X : Type*} [TopologicalSpace X]

/-- Every weakly locally compact regular topological space is pseudo-complete, witnessed by the
constant sequence of $\pi$-bases consisting of nonempty open sets with compact closure. -/
instance (priority := 100) IsPseudoCompleteSpace.of_weaklyLocallyCompactSpace_regularSpace
    [WeaklyLocallyCompactSpace X] [RegularSpace X] : IsPseudoCompleteSpace X := by
  refine @IsPseudoCompleteSpace.mk X _ inferInstance ⟨⟨fun _ ↦
    {U : Set X | IsOpen U ∧ U.Nonempty ∧ IsCompact (closure U)},
    fun _ ↦ ⟨fun _ hU ↦ ⟨hU.1, hU.2.1⟩, fun V hVo ⟨x, hxV⟩ ↦ ?_⟩, fun U hU hnest ↦ ?_⟩⟩
  · obtain ⟨W, hWo, hxW, hWcomp⟩ := exists_isOpen_mem_isCompact_closure x
    refine ⟨V ∩ W, ⟨hVo.inter hWo, ⟨x, hxV, hxW⟩, ?_⟩, inter_subset_left⟩
    exact hWcomp.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  · let K : ℕ → Set X := fun n ↦ closure (U (n + 1))
    obtain ⟨z, hz⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
        (fun n ↦ (hnest (n + 1)).trans subset_closure)
        (fun n ↦ (hU (n + 1)).2.1.closure)
        (hU 1).2.2
        (fun _ ↦ isClosed_closure)
    exact ⟨z, mem_iInter.mpr fun n ↦ hnest n (mem_iInter.mp hz n)⟩

/-- Every locally compact $\mathrm{R}_1$ topological space is pseudo-complete. -/
theorem IsPseudoCompleteSpace.of_locallyCompactSpace_r1Space
    [LocallyCompactSpace X] [R1Space X] : IsPseudoCompleteSpace X :=
  inferInstance

/-- Every locally compact Hausdorff topological space is pseudo-complete. -/
theorem IsPseudoCompleteSpace.of_locallyCompactSpace_t2Space
    [LocallyCompactSpace X] [T2Space X] : IsPseudoCompleteSpace X :=
  inferInstance

end LocallyCompactSources

section AartsLutzerInvariance

/-- For any surjective map $g : Z \to Y$ and subset $V \subseteq Y$, the small image of the
preimage $g^{-1}(V)$ equals $V$. -/
lemma smallImage_preimage_of_surjective {Z Y : Type*} {g : Z → Y} (hg : Surjective g)
    (V : Set Y) : smallImage g (g ⁻¹' V) = V := by
  ext y
  rw [mem_smallImage_iff]
  refine ⟨fun hy ↦ ?_, fun hy z hgz ↦ by simpa [hgz] using hy⟩
  obtain ⟨z, rfl⟩ := hg y
  exact hy z rfl

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

/-- Along an irreducible continuous surjection $g : Z \to Y$, the image $g(U)$ of every open subset
$U \subseteq Z$ lies in the closure of the small image $g^\#(U)$. -/
theorem IsIrreducibleMap.image_subset_closure_smallImage {g : Z → Y} (hg : IsIrreducibleMap g)
    {U : Set Z} (hU : IsOpen U) :
    g '' U ⊆ closure (smallImage g U) := by
  rintro _ ⟨z, hzU, rfl⟩
  refine mem_closure_iff.mpr fun W hWo hgzW ↦ ?_
  obtain ⟨y, hy⟩ :=
    hg.nonempty_smallImage (hU.inter (hWo.preimage hg.continuous)) ⟨z, hzU, hgzW⟩
  rw [smallImage_inter, smallImage_preimage_of_surjective hg.surjective] at hy
  exact ⟨y, hy.2, hy.1⟩

/-- Along a closed irreducible continuous surjection $g : Z \to Y$, every open subset
$U \subseteq Z$ satisfies $\overline{g^\#(U)} = g(\overline{U})$. -/
theorem IsIrreducibleMap.closure_smallImage_eq_image_closure {g : Z → Y}
    (hg : IsIrreducibleMap g) (hclosed : IsClosedMap g) {U : Set Z} (hU : IsOpen U) :
    closure (smallImage g U) = g '' closure U := by
  refine Subset.antisymm (closure_minimal ?_ (hclosed (closure U) isClosed_closure)) ?_
  · intro y hy
    obtain ⟨z, rfl⟩ := hg.surjective y
    exact mem_image_of_mem g (subset_closure (mem_smallImage_iff.mp hy z rfl))
  · have hsub : U ⊆ g ⁻¹' closure (smallImage g U) :=
      image_subset_iff.mp (hg.image_subset_closure_smallImage hU)
    exact image_subset_iff.mpr
      (closure_minimal hsub (isClosed_closure.preimage hg.continuous))

/-- If $g : Z \to Y$ is a closed irreducible continuous surjection between arbitrary topological
spaces, then `TopologicalSpace.smallImage` maps any $\pi$-base of $Z$ to a $\pi$-base of $Y$. -/
theorem IsIrreducibleMap.isPiBase_smallImage_of_isClosedMap {g : Z → Y}
    (hg : IsIrreducibleMap g) (hclosed : IsClosedMap g) {P : Set (Set Z)} (hP : IsPiBase P) :
    IsPiBase ((smallImage g) '' P) := by
  refine isPiBase_iff.mpr ⟨fun V hV ↦ ?_, fun W hWo hWne ↦ ?_⟩
  · rcases hV with ⟨U, hU, rfl⟩
    exact ⟨hclosed.isOpen_smallImage (hP.isOpen hU),
      hg.nonempty_smallImage (hP.isOpen hU) (hP.nonempty hU)⟩
  · obtain ⟨U, hUP, hUW⟩ :=
      hP.exists_subset (hWo.preimage hg.continuous) (hWne.preimage hg.surjective)
    exact ⟨smallImage g U, mem_image_of_mem _ hUP,
      (smallImage_mono hUW).trans (smallImage_preimage_of_surjective hg.surjective W).subset⟩

/-- If $g : Z \to Y$ is a closed irreducible continuous surjection between arbitrary topological
spaces, then preimage under $g$ maps any $\pi$-base of $Y$ to a $\pi$-base of $Z$. -/
theorem IsIrreducibleMap.isPiBase_preimage_of_isClosedMap {g : Z → Y}
    (hg : IsIrreducibleMap g) (hclosed : IsClosedMap g) {Q : Set (Set Y)} (hQ : IsPiBase Q) :
    IsPiBase ((Set.preimage g) '' Q) := by
  refine isPiBase_iff.mpr ⟨fun U hU ↦ ?_, fun W hWo hWne ↦ ?_⟩
  · rcases hU with ⟨V, hV, rfl⟩
    exact ⟨(hQ.isOpen hV).preimage hg.continuous, (hQ.nonempty hV).preimage hg.surjective⟩
  · obtain ⟨V, hVQ, hVW⟩ :=
      hQ.exists_subset (hclosed.isOpen_smallImage hWo) (hg.nonempty_smallImage hWo hWne)
    exact ⟨g ⁻¹' V, mem_image_of_mem _ hVQ,
      (preimage_mono hVW).trans (preimage_smallImage_subset g W)⟩

/-- **Aarts–Lutzer quasi-regularity invariance** (1973): along a closed irreducible continuous
surjection $g : Z \to Y$ between arbitrary topological spaces, $Z$ is quasi-regular if and only if
$Y$ is quasi-regular. -/
theorem IsIrreducibleMap.isQuasiRegularSpace_iff {g : Z → Y} (hg : IsIrreducibleMap g)
    (hclosed : IsClosedMap g) :
    IsQuasiRegularSpace Z ↔ IsQuasiRegularSpace Y := by
  refine ⟨fun _ ↦ ⟨fun {U} hUo hUne ↦ ?_⟩, fun _ ↦ ⟨fun {O} hOo hOne ↦ ?_⟩⟩
  · obtain ⟨W, hWo, hWne, hWcl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset
        (hUo.preimage hg.continuous) (hUne.preimage hg.surjective)
    refine ⟨smallImage g W, hclosed.isOpen_smallImage hWo, hg.nonempty_smallImage hWo hWne, ?_⟩
    rw [hg.closure_smallImage_eq_image_closure hclosed hWo]
    exact image_subset_iff.mpr hWcl
  · obtain ⟨V, hVo, hVne, hVcl⟩ :=
      IsQuasiRegularSpace.exists_isOpen_closure_subset
        (hclosed.isOpen_smallImage hOo) (hg.nonempty_smallImage hOo hOne)
    refine ⟨g ⁻¹' V, hVo.preimage hg.continuous, hVne.preimage hg.surjective, ?_⟩
    exact (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage hg.continuous)).trans
        ((preimage_mono hVcl).trans (preimage_smallImage_subset g O))

/-- **Aarts–Lutzer $\pi$-base sequence invariance** (1973): along a closed irreducible continuous
surjection $g : Z \to Y$ between arbitrary topological spaces, $Z$ admits a nested-closure
$\pi$-base sequence if and only if $Y$ does. -/
theorem IsIrreducibleMap.hasPseudoCompletePiBases_iff {g : Z → Y} (hg : IsIrreducibleMap g)
    (hclosed : IsClosedMap g) :
    HasPseudoCompletePiBases Z ↔ HasPseudoCompletePiBases Y := by
  constructor
  · rintro ⟨P, hP, hP_inter⟩
    refine ⟨⟨fun n ↦ (smallImage g) '' P n,
      fun n ↦ hg.isPiBase_smallImage_of_isClosedMap hclosed (hP n), fun V hV hV_nest ↦ ?_⟩⟩
    choose U hUP hV_eq using hV
    have hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n := fun n ↦ by
      have himg : g '' closure (U (n + 1)) ⊆ smallImage g (U n) := by
        rw [← hg.closure_smallImage_eq_image_closure hclosed ((hP (n + 1)).isOpen (hUP (n + 1))),
          hV_eq (n + 1), hV_eq n]
        exact hV_nest n
      exact (image_subset_iff.mp himg).trans (preimage_smallImage_subset g (U n))
    obtain ⟨z, hz⟩ := hP_inter U hUP hU_nest
    refine ⟨g z, mem_iInter.mpr fun n ↦ hV_nest n ?_⟩
    rw [← hV_eq (n + 1)]
    exact hg.image_subset_closure_smallImage ((hP (n + 1)).isOpen (hUP (n + 1)))
      (mem_image_of_mem g (mem_iInter.mp hz (n + 1)))
  · rintro ⟨Q, hQ, hQ_inter⟩
    refine ⟨⟨fun n ↦ (Set.preimage g) '' Q n,
      fun n ↦ hg.isPiBase_preimage_of_isClosedMap hclosed (hQ n), fun U hU hU_nest ↦ ?_⟩⟩
    choose V hVQ hU_eq using hU
    have hV_nest : ∀ n, closure (V (n + 1)) ⊆ V n := fun n ↦ by
      have hV_sub : V (n + 1) ⊆ g '' closure (U (n + 1)) := by
        have heq : g '' U (n + 1) = V (n + 1) := by
          rw [← hU_eq (n + 1)]
          exact hg.surjective.image_preimage (V (n + 1))
        exact heq ▸ image_mono subset_closure
      exact (closure_minimal hV_sub (hclosed (closure (U (n + 1))) isClosed_closure)).trans
        (image_subset_iff.mpr ((hU_nest n).trans (hU_eq n).symm.subset))
    obtain ⟨y, hy⟩ := hQ_inter V hVQ hV_nest
    obtain ⟨z, rfl⟩ := hg.surjective y
    exact ⟨z, mem_iInter.mpr fun n ↦ hU_eq n ▸ mem_iInter.mp hy n⟩

/-- **Aarts–Lutzer invariance theorem** (1973): if $g : Z \to Y$ is a closed irreducible continuous
surjection between arbitrary topological spaces, then $Z$ is Oxtoby pseudo-complete if and only if
$Y$ is Oxtoby pseudo-complete. -/
theorem IsIrreducibleMap.isPseudoCompleteSpace_iff {g : Z → Y} (hg : IsIrreducibleMap g)
    (hclosed : IsClosedMap g) :
    IsPseudoCompleteSpace Z ↔ IsPseudoCompleteSpace Y := by
  simp only [TopologicalSpace.isPseudoCompleteSpace_iff, hg.isQuasiRegularSpace_iff hclosed,
    hg.hasPseudoCompletePiBases_iff hclosed]

/-- Specialization of Aarts–Lutzer invariance to irreducible continuous surjections from a compact
space $Z$ onto a Hausdorff space $Y$, where closedness of $g$ is automatic. -/
theorem IsIrreducibleMap.isPseudoCompleteSpace_iff_of_compactSpace_t2Space
    [CompactSpace Z] [T2Space Y] {g : Z → Y} (hg : IsIrreducibleMap g) :
    IsPseudoCompleteSpace Z ↔ IsPseudoCompleteSpace Y :=
  hg.isPseudoCompleteSpace_iff hg.continuous.isClosedMap

end AartsLutzerInvariance

section FeeblyOpenMaps

/-- A map $f : X \to Y$ between topological spaces is *feebly open* (or *somewhat open*) if the
image $f(U)$ of every nonempty open subset $U \subseteq X$ has nonempty interior in $Y$. -/
@[expose]
def IsFeeblyOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → (interior (f '' U)).Nonempty

/-- Definitional expansion of `TopologicalSpace.IsFeeblyOpenMap`. -/
lemma isFeeblyOpenMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsFeeblyOpenMap f = ∀ U : Set X, IsOpen U → U.Nonempty → (interior (f '' U)).Nonempty :=
  rfl

/-- Logical characterization of `TopologicalSpace.IsFeeblyOpenMap`. -/
theorem isFeeblyOpenMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsFeeblyOpenMap f ↔ ∀ U : Set X, IsOpen U → U.Nonempty → (interior (f '' U)).Nonempty :=
  Iff.rfl

/-- Every open map between topological spaces is feebly open. -/
theorem _root_.IsOpenMap.isFeeblyOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) : IsFeeblyOpenMap f :=
  fun U hUo hUne ↦ (hf U hUo).interior_eq.symm ▸ hUne.image f

/-- Every homeomorphism between topological spaces is feebly open. -/
theorem _root_.Homeomorph.isFeeblyOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsFeeblyOpenMap e :=
  e.isOpenMap.isFeeblyOpenMap

/-- Composition of feebly open maps is feebly open, with no continuity assumption on either map. -/
theorem IsFeeblyOpenMap.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} {f : X → Y} (hg : IsFeeblyOpenMap g)
    (hf : IsFeeblyOpenMap f) : IsFeeblyOpenMap (g ∘ f) := fun U hUo hUne ↦ by
  have hint : (interior (g '' interior (f '' U))).Nonempty :=
    hg (interior (f '' U)) isOpen_interior (hf U hUo hUne)
  refine hint.mono (interior_mono ?_)
  rw [image_comp]
  exact image_mono interior_subset

/-- Along any feebly open map $f : X \to Y$, the preimage of a dense subset of $Y$ is dense in
$X$. -/
theorem IsFeeblyOpenMap.dense_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsFeeblyOpenMap f) {G : Set Y} (hGd : Dense G) :
    Dense (f ⁻¹' G) := by
  refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
  obtain ⟨y, hy_int, hyG⟩ := hGd.inter_open_nonempty (interior (f '' U)) isOpen_interior
    (hf U hUo hUne)
  rcases interior_subset hy_int with ⟨x, hxU, rfl⟩
  exact ⟨x, hxU, hyG⟩

/-- Every continuous feebly open surjection from a Baire space $X$ onto a topological space $Y$
preserves `BaireSpace`. -/
theorem IsFeeblyOpenMap.baireSpace {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsFeeblyOpenMap f) (hf_cont : Continuous f)
    (hf_surj : Surjective f) : BaireSpace Y := by
  refine ⟨fun G hGo hGd ↦ dense_iff_inter_open.mpr fun W hWo hWne ↦ ?_⟩
  have h_inter_dense : Dense (⋂ n, f ⁻¹' G n) :=
    dense_iInter_of_isOpen_nat (fun n ↦ (hGo n).preimage hf_cont)
      (fun n ↦ hf.dense_preimage (hGd n))
  obtain ⟨x, hxW, hxG⟩ := h_inter_dense.inter_open_nonempty (f ⁻¹' W)
    (hWo.preimage hf_cont) (hWne.preimage hf_surj)
  exact ⟨f x, hxW, mem_iInter.mpr fun n ↦ mem_iInter.mp hxG n⟩

/-- Every continuous feebly open bijection from a completely pseudometrizable space $X$ onto a
topological space $Y$ transfers `TopologicalSpace.HasPseudoCompletePiBases` to $Y$. -/
theorem IsFeeblyOpenMap.hasPseudoCompletePiBases_of_completelyPseudoMetrizable
    {X Y : Type*} [TopologicalSpace X] [IsCompletelyPseudoMetrizableSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsFeeblyOpenMap f) (hf_cont : Continuous f) (hf_bij : Bijective f) :
    HasPseudoCompletePiBases Y := by
  let _ := upgradeIsCompletelyPseudoMetrizable X
  refine ⟨⟨fun n ↦ {V : Set Y | IsOpen V ∧ V.Nonempty ∧
    ∃ (x : X) (r : ℝ), 0 < r ∧ r < (1 / 2 : ℝ) ^ n ∧ f ⁻¹' V ⊆ Metric.ball x r},
    fun n ↦ ⟨fun _ hV ↦ ⟨hV.1, hV.2.1⟩, fun W hWo hWne ↦ ?_⟩, fun V hV hnest ↦ ?_⟩⟩
  · obtain ⟨x, hxW⟩ := hWne.preimage hf_bij.surjective
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hWo.preimage hf_cont) x hxW
    obtain ⟨r, hr_pos, hr_lt, hr_le⟩ := exists_pos_lt_half_pow_and_le hε n
    let B : Set X := Metric.ball x r
    refine ⟨interior (f '' B), ⟨isOpen_interior,
      hf B Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr_pos⟩, x, r, hr_pos, hr_lt,
      (preimage_mono interior_subset).trans (hf_bij.injective.preimage_image B).subset⟩,
      interior_subset.trans (image_subset_iff.mpr ((Metric.ball_subset_ball hr_le).trans hball))⟩
  · choose _ hVne x r _ hr_lt hpre using hV
    choose a ha using fun n ↦ (hVne n).preimage hf_bij.surjective
    have hV_anti : Antitone V := antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hnest n)
    have hcauchy : CauchySeq a := cauchySeq_of_mem_ball_antitone hr_lt fun N m hm ↦
      hpre N (preimage_mono (hV_anti hm) (ha m))
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨f z, mem_iInter.mpr fun n ↦ hnest n <|
      isClosed_closure.mem_of_tendsto (hf_cont.continuousAt.tendsto.comp hz) <|
        (eventually_ge_atTop (n + 1)).mono fun m hm ↦ subset_closure (hV_anti hm (ha m))⟩

/-- Every continuous feebly open bijection from a completely metrizable space $X$ onto a
topological space $Y$ transfers `TopologicalSpace.HasPseudoCompletePiBases` to $Y$. -/
theorem IsFeeblyOpenMap.hasPseudoCompletePiBases_of_bijective
    {X Y : Type*} [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsFeeblyOpenMap f) (hf_cont : Continuous f) (hf_bij : Bijective f) :
    HasPseudoCompletePiBases Y :=
  hf.hasPseudoCompletePiBases_of_completelyPseudoMetrizable hf_cont hf_bij

/-- Every continuous feebly open surjection from a weakly locally compact regular space $X$ onto a
Hausdorff space $Y$ renders $Y$ quasi-regular. -/
theorem IsFeeblyOpenMap.isQuasiRegularSpace_of_weaklyLocallyCompact_surjective
    {X Y : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [RegularSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsFeeblyOpenMap f)
    (hf_cont : Continuous f) (hf_surj : Surjective f) :
    IsQuasiRegularSpace Y where
  exists_isOpen_closure_subset {U} hUo hUne := by
    obtain ⟨x, hxU⟩ := hUne.preimage hf_surj
    obtain ⟨K, hKcomp, hx_int, hKsub⟩ := exists_compact_subset (hUo.preimage hf_cont) hxU
    refine ⟨interior (f '' interior K), isOpen_interior,
      hf (interior K) isOpen_interior ⟨x, hx_int⟩, ?_⟩
    exact (closure_minimal (interior_subset.trans (image_mono interior_subset))
      (hKcomp.image hf_cont).isClosed).trans (image_subset_iff.mpr hKsub)

/-- Every continuous feebly open bijection from a weakly locally compact regular space $X$ onto a
Hausdorff space $Y$ renders $Y$ quasi-regular. -/
theorem IsFeeblyOpenMap.isQuasiRegularSpace_of_locallyCompactSpace_bijective
    {X Y : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [RegularSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsFeeblyOpenMap f)
    (hf_cont : Continuous f) (hf_bij : Bijective f) :
    IsQuasiRegularSpace Y :=
  hf.isQuasiRegularSpace_of_weaklyLocallyCompact_surjective hf_cont hf_bij.surjective

/-- Every continuous feebly open bijection from a locally compact Polish space $X$ onto a Hausdorff
space $Y$ renders $Y$ Oxtoby pseudo-complete. -/
theorem IsFeeblyOpenMap.isPseudoCompleteSpace_of_locallyCompact_polish_bijective
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsFeeblyOpenMap f)
    (hf_cont : Continuous f) (hf_bij : Bijective f) :
    IsPseudoCompleteSpace Y := by
  let _ := upgradeIsCompletelyMetrizable X
  exact isPseudoCompleteSpace_iff.mpr
    ⟨hf.isQuasiRegularSpace_of_locallyCompactSpace_bijective hf_cont hf_bij,
      hf.hasPseudoCompletePiBases_of_bijective hf_cont hf_bij⟩

end FeeblyOpenMaps

section Witnesses

/-- The Euclidean real line $\mathbb{R}$ is Oxtoby pseudo-complete. -/
theorem isPseudoCompleteSpace_real : IsPseudoCompleteSpace ℝ := inferInstance

/-- The Euclidean plane $\mathbb{R} \times \mathbb{R}$ is Oxtoby pseudo-complete. -/
theorem isPseudoCompleteSpace_real_prod_real : IsPseudoCompleteSpace (ℝ × ℝ) := inferInstance

/-- The rational space $\mathbb{Q}$ is quasi-regular (since it is metrizable and hence regular). -/
theorem isQuasiRegularSpace_rat : IsQuasiRegularSpace ℚ := inferInstance

private lemma not_baireSpace_rat_aux : ¬ BaireSpace ℚ := by
  intro hBaire
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have hd : Dense (⋂ n : ℕ, ({e n}ᶜ : Set ℚ)) :=
    dense_iInter_of_isOpen_nat (fun _ ↦ isOpen_compl_singleton)
      (fun n ↦ dense_compl_singleton (e n))
  have hempty : (⋂ n : ℕ, ({e n}ᶜ : Set ℚ)) = ∅ := by
    ext q
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_forall, Classical.not_not]
    obtain ⟨n, hn⟩ := he q
    exact ⟨n, hn.symm⟩
  rw [hempty] at hd
  simpa using hd (0 : ℚ)

/-- The rational space $\mathbb{Q}$ admits no nested-closure sequence of $\pi$-bases. -/
theorem not_hasPseudoCompletePiBases_rat : ¬ HasPseudoCompletePiBases ℚ :=
  fun _ ↦ not_baireSpace_rat_aux HasPseudoCompletePiBases.baireSpace_of_isQuasiRegularSpace

/-- The rational space $\mathbb{Q}$ is not Oxtoby pseudo-complete. -/
theorem not_isPseudoCompleteSpace_rat : ¬ IsPseudoCompleteSpace ℚ :=
  fun h ↦ not_hasPseudoCompletePiBases_rat h.toHasPseudoCompletePiBases

/-- Carrier for the natural numbers $\mathbb{N}$ equipped with the cofinite topology, in which a
subset $U$ is open if and only if $U = \emptyset$ or $U^{\mathrm{c}}$ is finite. -/
@[ext]
structure CofiniteNat where
  /-- The underlying natural number. -/
  val : ℕ

/-- Projection of `TopologicalSpace.CofiniteNat.mk` onto its underlying natural number. -/
@[simp]
lemma CofiniteNat.val_mk (n : ℕ) : (CofiniteNat.mk n).val = n := rfl

/-- Eta reduction for `TopologicalSpace.CofiniteNat`. -/
@[simp]
lemma CofiniteNat.mk_val (x : CofiniteNat) : CofiniteNat.mk x.val = x := rfl

/-- `TopologicalSpace.CofiniteNat` is a nontrivial type since $0 \neq 1$. -/
instance instNontrivialCofiniteNat : Nontrivial CofiniteNat :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ Nat.zero_ne_one (congrArg CofiniteNat.val h)⟩

/-- Explicit theorem witness that `TopologicalSpace.CofiniteNat` is nontrivial. -/
theorem nontrivial_cofiniteNat : Nontrivial CofiniteNat := inferInstance

/-- `TopologicalSpace.CofiniteNat` is infinite. -/
instance instInfiniteCofiniteNat : Infinite CofiniteNat :=
  Infinite.of_injective CofiniteNat.mk fun _ _ h ↦ congrArg CofiniteNat.val h

/-- The cofinite topology on `TopologicalSpace.CofiniteNat`, in which $U$ is open if and only if
$U = \emptyset$ or $U^{\mathrm{c}}$ is finite. -/
instance instTopologicalSpaceCofiniteNat : TopologicalSpace CofiniteNat where
  IsOpen U := U = ∅ ∨ Uᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hUc
    · exact Or.inl (empty_inter V)
    rcases hV with rfl | hVc
    · exact Or.inl (inter_empty U)
    exact Or.inr (compl_inter U V ▸ hUc.union hVc)
  isOpen_sUnion S hS := by
    by_cases hne : ∃ U ∈ S, U.Nonempty
    · rcases hne with ⟨U, hUS, hUne⟩
      rcases hS U hUS with rfl | hUc
      · exact False.elim (not_nonempty_empty hUne)
      · exact Or.inr (hUc.subset (compl_subset_compl.mpr (subset_sUnion_of_mem hUS)))
    · push Not at hne
      exact Or.inl (sUnion_eq_empty.mpr hne)

/-- Characterization of open sets in `TopologicalSpace.CofiniteNat`. -/
@[grind =]
lemma isOpen_cofiniteNat_iff {U : Set CofiniteNat} : IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite := Iff.rfl

/-- Characterization of closed sets in `TopologicalSpace.CofiniteNat`: a subset $F$ is closed if
and only if $F = \mathrm{univ}$ or $F$ is finite. -/
lemma isClosed_cofiniteNat_iff {F : Set CofiniteNat} :
    IsClosed F ↔ F = Set.univ ∨ F.Finite := by
  rw [← isOpen_compl_iff, isOpen_cofiniteNat_iff, compl_empty_iff, compl_compl]

/-- Every infinite subset of `TopologicalSpace.CofiniteNat` is dense (has closure equal to
`Set.univ`). -/
theorem closure_eq_univ_of_infinite_cofiniteNat {A : Set CofiniteNat} (hA : A.Infinite) :
    closure A = Set.univ := by
  rcases isClosed_cofiniteNat_iff.mp isClosed_closure with heq | hfin
  · exact heq
  · exact False.elim (hA (hfin.subset subset_closure))

/-- Every nonempty open subset of `TopologicalSpace.CofiniteNat` has closure equal to
`Set.univ`. -/
theorem IsOpen.closure_eq_univ_of_nonempty_cofiniteNat {U : Set CofiniteNat} (hU : IsOpen U)
    (hne : U.Nonempty) : closure U = Set.univ := by
  rcases isOpen_cofiniteNat_iff.mp hU with rfl | hUc
  · exact False.elim (not_nonempty_empty hne)
  · refine closure_eq_univ_of_infinite_cofiniteNat fun hUfin ↦ ?_
    exact infinite_univ (by simpa using hUfin.union hUc)

/-- `TopologicalSpace.CofiniteNat` admits a nested-closure $\pi$-base sequence, because every
nonempty open $U_{n+1}$ satisfies $\overline{U_{n+1}} = \mathrm{univ}$ and therefore forces
$U_n = \mathrm{univ}$ for all $n \in \mathbb{N}$. -/
instance instHasPseudoCompletePiBasesCofiniteNat : HasPseudoCompletePiBases CofiniteNat := by
  refine ⟨⟨fun _ ↦ {U : Set CofiniteNat | IsOpen U ∧ U.Nonempty},
    fun _ ↦ isPiBase_setOf_isOpen_and_nonempty, fun U hU hnest ↦ ?_⟩⟩
  refine ⟨⟨0⟩, mem_iInter.mpr fun n ↦ ?_⟩
  have hcl : closure (U (n + 1)) = Set.univ :=
    IsOpen.closure_eq_univ_of_nonempty_cofiniteNat (hU (n + 1)).1 (hU (n + 1)).2
  exact hnest n (hcl.symm ▸ mem_univ (⟨0⟩ : CofiniteNat))

/-- Explicit theorem witness that `TopologicalSpace.CofiniteNat` admits a nested-closure $\pi$-base
sequence. -/
theorem hasPseudoCompletePiBases_cofiniteNat : HasPseudoCompletePiBases CofiniteNat :=
  inferInstance

/-- `TopologicalSpace.CofiniteNat` is not quasi-regular, since the nonempty open set
$\{\langle 0 \rangle\}^{\mathrm{c}}$ contains no nonempty open subset with closure distinct from
`Set.univ`. -/
theorem not_isQuasiRegularSpace_cofiniteNat : ¬ IsQuasiRegularSpace CofiniteNat := by
  intro hqr
  have hUo : IsOpen ({⟨0⟩}ᶜ : Set CofiniteNat) :=
    isOpen_cofiniteNat_iff.mpr (Or.inr (by simp))
  have hUne : ({⟨0⟩}ᶜ : Set CofiniteNat).Nonempty :=
    ⟨⟨1⟩, fun h ↦ Nat.one_ne_zero (congrArg CofiniteNat.val h)⟩
  obtain ⟨V, hVo, hVne, hVcl⟩ := hqr.exists_isOpen_closure_subset hUo hUne
  rw [IsOpen.closure_eq_univ_of_nonempty_cofiniteNat hVo hVne] at hVcl
  exact hVcl (mem_univ ⟨0⟩) rfl

/-- `TopologicalSpace.CofiniteNat` is not a Baire space, demonstrating that quasi-regularity cannot
be omitted from Oxtoby's Baire theorem
`TopologicalSpace.HasPseudoCompletePiBases.baireSpace_of_isQuasiRegularSpace`. -/
theorem not_baireSpace_cofiniteNat : ¬ BaireSpace CofiniteNat := by
  intro hBaire
  let G : ℕ → Set CofiniteNat := fun n ↦ {⟨n⟩}ᶜ
  have hGo : ∀ n, IsOpen (G n) := fun n ↦
    isOpen_cofiniteNat_iff.mpr (Or.inr (by simp [G]))
  have hGd : ∀ n, Dense (G n) := fun n ↦ by
    rw [dense_iff_closure_eq]
    refine IsOpen.closure_eq_univ_of_nonempty_cofiniteNat (hGo n) ⟨⟨n + 1⟩, ?_⟩
    exact fun h ↦ Nat.succ_ne_self n (congrArg CofiniteNat.val h)
  have hd : Dense (⋂ n, G n) := dense_iInter_of_isOpen_nat hGo hGd
  have hempty : (⋂ n, G n) = ∅ := by
    ext x
    simp only [G, mem_iInter, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_forall, Classical.not_not]
    exact ⟨x.val, rfl⟩
  rw [hempty] at hd
  simpa using hd ⟨0⟩

/-- `TopologicalSpace.CofiniteNat` is not Oxtoby pseudo-complete. -/
theorem not_isPseudoCompleteSpace_cofiniteNat : ¬ IsPseudoCompleteSpace CofiniteNat :=
  fun h ↦ not_isQuasiRegularSpace_cofiniteNat h.toIsQuasiRegularSpace

end Witnesses

end TopologicalSpace
