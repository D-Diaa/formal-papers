module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Finset

/-!
# Blocked Top-Dimensional Hypergraphs and Seven-Vertex Tetrahedral Refutations

Blocked `(d + 1)`-uniform hypergraphs
`PaperLib.PreAbstractSimplicialComplex.IsBlockedTopFamily d F` on an arbitrary vertex type `V`
(nonempty `(d + 1)`-uniform families in which every `d`-ridge lies in at least two edges and every
nonempty subfamily admits a `d`-ridge of odd degree, i.e., trivial `\mathbb{Z}_2` top-boundary
kernel), together with equivalence invariance, exclusion of complete `\Delta_{d+1}^{(d)}`
boundaries, general codimension-`0` (`Fintype.card V ≤ d + 1`) and codimension-`1`
(`Fintype.card V = d + 2`) refutations, and the `7`-vertex tetrahedral (`d = 3`) refutation
underlying Lemma 3.6 of Bagchi and Datta (*Discrete Math.* **305** (2005), 1–17).

All declarations live in `namespace PaperLib.PreAbstractSimplicialComplex` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.PreAbstractSimplicialComplex.IsBlockedTopFamily`
  (with `.nonempty`, `.card_eq`, `.ridge_two`, `.no_cycle`),
  `PaperLib.PreAbstractSimplicialComplex.not_isBlockedTopFamily_empty`,
  `PaperLib.PreAbstractSimplicialComplex.IsBlockedTopFamily.map_equiv`,
  `PaperLib.PreAbstractSimplicialComplex.not_powersetCard_subset_of_isBlockedTopFamily`.
- `PaperLib.PreAbstractSimplicialComplex.not_isBlockedTopFamily_of_card_le_succ`,
  `PaperLib.PreAbstractSimplicialComplex.not_isBlockedTopFamily_of_card_eq_add_two`,
  `PaperLib.PreAbstractSimplicialComplex.not_isBlockedTopFamily_three`.
-/

public section

namespace PaperLib.PreAbstractSimplicialComplex

/-! ### 1. Blocked top-dimensional uniform hypergraphs -/

/-- A nonempty `(d + 1)`-uniform family `F` on vertex type `V` in which every `d`-ridge of every
edge lies in a second distinct edge of `F`, and every nonempty subfamily `C ⊆ F` has at least one
`d`-set of odd degree in `C` (so `∂_d` over `\mathbb{Z}_2` has trivial kernel on `F`). -/
structure IsBlockedTopFamily {V : Type*} [DecidableEq V] (d : ℕ)
    (F : Finset (Finset V)) : Prop where
  /-- The hyperedge family `F` is nonempty. -/
  nonempty : F.Nonempty
  /-- Every hyperedge in `F` has cardinality `d + 1`. -/
  card_eq : ∀ ⦃σ : Finset V⦄, σ ∈ F → σ.card = d + 1
  /-- Every `d`-ridge of every hyperedge lies in a second distinct hyperedge of `F`. -/
  ridge_two : ∀ ⦃σ : Finset V⦄, σ ∈ F → ∀ ⦃x : V⦄, x ∈ σ →
    ∃ τ ∈ F, τ ≠ σ ∧ σ.erase x ⊆ τ
  /-- Every nonempty subfamily admits a `d`-ridge of odd degree. -/
  no_cycle : ∀ ⦃C : Finset (Finset V)⦄, C ⊆ F → C.Nonempty →
    ∃ ρ : Finset V, ρ.card = d ∧ Odd (C.filter (fun σ ↦ ρ ⊆ σ)).card

/-- The empty hypergraph is never a blocked top-dimensional family. -/
@[simp]
theorem not_isBlockedTopFamily_empty {V : Type*} [DecidableEq V] (d : ℕ) :
    ¬ IsBlockedTopFamily d (∅ : Finset (Finset V)) :=
  fun h ↦ Finset.not_nonempty_empty h.nonempty

private theorem image_symm_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (s : Finset V) :
    (s.image e).image e.symm = s := by
  ext x
  simp

private theorem subset_image_symm_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) {s : Finset V} {t : Finset W} :
    s ⊆ t.image e.symm ↔ s.image e ⊆ t :=
  ⟨fun h _ hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp (h hx)
    rw [← e.symm_apply_eq.mp hxy]
    exact hy',
   fun h x hx ↦ Finset.mem_image.mpr ⟨e x, h (Finset.mem_image_of_mem e hx),
    e.symm_apply_apply x⟩⟩

/-- `IsBlockedTopFamily` is invariant under relabeling vertices by an equivalence `e : V ≃ W`. -/
theorem IsBlockedTopFamily.map_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    {d : ℕ} {F : Finset (Finset V)} (h : IsBlockedTopFamily d F) (e : V ≃ W) :
    IsBlockedTopFamily d (F.image (fun σ ↦ σ.image e)) :=
  ⟨h.nonempty.image _,
    fun _ hσ' ↦ by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      exact (Finset.card_image_of_injective σ e.injective).trans (h.card_eq hσ),
    fun _ hσ' _ hy ↦ by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨τ, hτ, hτne, hsub⟩ := h.ridge_two hσ hx
      refine ⟨τ.image e, Finset.mem_image_of_mem _ hτ,
        fun h_eq ↦ hτne ((Finset.image_inj e.injective).mp h_eq), ?_⟩
      rw [← Finset.image_erase e.injective]
      exact Finset.image_subset_image hsub,
    fun C' hC' hC'ne ↦ by
      let C := C'.image (fun σ' ↦ σ'.image e.symm)
      have hCF : C ⊆ F := fun σ hσ ↦ by
        obtain ⟨σ', hσ'C, rfl⟩ := Finset.mem_image.mp hσ
        obtain ⟨τ, hτF, rfl⟩ := Finset.mem_image.mp (hC' hσ'C)
        rwa [image_symm_image]
      obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle hCF (hC'ne.image _)
      refine ⟨ρ.image e, (Finset.card_image_of_injective ρ e.injective).trans hρc, ?_⟩
      have hcard : (C'.filter (fun σ' ↦ ρ.image e ⊆ σ')).card =
          (C.filter (fun σ ↦ ρ ⊆ σ)).card :=
        Finset.card_bij (fun σ' _ ↦ σ'.image e.symm)
          (fun σ' hσ' ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hσ').1,
              (subset_image_symm_iff e).mpr (Finset.mem_filter.mp hσ').2⟩)
          (fun _ _ _ _ h1 ↦ (Finset.image_inj e.symm.injective).mp h1)
          (fun σ hσ ↦ by
            obtain ⟨hσC, hρσ⟩ := Finset.mem_filter.mp hσ
            obtain ⟨σ', hσ'C, rfl⟩ := Finset.mem_image.mp hσC
            exact ⟨σ', Finset.mem_filter.mpr ⟨hσ'C, (subset_image_symm_iff e).mp hρσ⟩, rfl⟩)
      rwa [hcard]⟩

/-- No blocked `(d + 1)`-uniform family can contain all `d + 2` facets of a `(d + 2)`-set `S`,
because those facets form a nontrivial `\mathbb{Z}_2` `d`-cycle. -/
theorem not_powersetCard_subset_of_isBlockedTopFamily {V : Type*} [DecidableEq V]
    {d : ℕ} {F : Finset (Finset V)} (h : IsBlockedTopFamily d F)
    {S : Finset V} (hS : S.card = d + 2) :
    ¬ (S.powersetCard (d + 1) ⊆ F) := by
  intro hsub
  have hne : (S.powersetCard (d + 1)).Nonempty := by
    rw [Finset.powersetCard_nonempty, hS]
    omega
  obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle hsub hne
  by_cases hρS : ρ ⊆ S
  · have hsd : (S \ ρ).card = 2 := by
      rw [Finset.card_sdiff_of_subset hρS, hS, hρc]
      omega
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hsd
    have haS : a ∈ S \ ρ := heq ▸ Finset.mem_insert_self a {b}
    have hbS : b ∈ S \ ρ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hfilt : (S.powersetCard (d + 1)).filter (fun σ ↦ ρ ⊆ σ) = {insert a ρ, insert b ρ} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨hσS, hσc⟩, hρσ⟩ ↦ ?_, fun hmem ↦ ?_⟩
      · have h1 : (σ \ ρ).card = 1 := by
          rw [Finset.card_sdiff_of_subset hρσ, hσc, hρc]
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hxσ : x ∈ σ \ ρ := hx ▸ Finset.mem_singleton_self x
        have hxS : x ∈ S \ ρ := Finset.mem_sdiff.mpr
          ⟨hσS (Finset.mem_sdiff.mp hxσ).1, (Finset.mem_sdiff.mp hxσ).2⟩
        have hσ_eq : σ = insert x ρ := Finset.eq_of_subset_of_card_le (fun z hz ↦ by
            by_cases hzρ : z ∈ ρ
            · exact Finset.mem_insert_of_mem hzρ
            · have hzx : z = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hz, hzρ⟩)
              exact hzx ▸ Finset.mem_insert_self x ρ)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hxσ).2, hρc, hσc])
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · exact Or.inl hσ_eq
        · exact Or.inr hσ_eq
      · rcases hmem with rfl | rfl
        · exact ⟨⟨Finset.insert_subset (Finset.mem_sdiff.mp haS).1 hρS,
            by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp haS).2, hρc]⟩,
            Finset.subset_insert _ _⟩
        · exact ⟨⟨Finset.insert_subset (Finset.mem_sdiff.mp hbS).1 hρS,
            by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hbS).2, hρc]⟩,
            Finset.subset_insert _ _⟩
    have hne_ins : insert a ρ ≠ insert b ρ := fun h1 ↦ by
      have hm : a ∈ insert b ρ := h1 ▸ Finset.mem_insert_self a ρ
      exact (Finset.mem_insert.mp hm).elim hab (Finset.mem_sdiff.mp haS).2
    rw [hfilt, Finset.card_pair hne_ins] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
  · have hemp : (S.powersetCard (d + 1)).filter (fun σ ↦ ρ ⊆ σ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun σ hσ hρσ ↦
        hρS (hρσ.trans (Finset.mem_powersetCard.mp hσ).1)
    rw [hemp, Finset.card_empty] at hodd
    exact Nat.not_odd_zero hodd

/-! ### 2. Codimension-0 and codimension-1 refutations on finite vertex types -/

/-- No blocked `d`-dimensional (`(d + 1)`-uniform) family exists on a finite vertex type `V`
with `Fintype.card V ≤ d + 1`. -/
theorem not_isBlockedTopFamily_of_card_le_succ {V : Type*} [DecidableEq V] [Fintype V]
    {d : ℕ} (hcard : Fintype.card V ≤ d + 1) {F : Finset (Finset V)} :
    ¬ IsBlockedTopFamily d F := by
  intro h
  obtain ⟨σ, hσ⟩ := h.nonempty
  have hσ_card : σ.card = d + 1 := h.card_eq hσ
  have hle : σ.card ≤ Fintype.card V := σ.card_le_univ
  have hσ_univ : σ = Finset.univ := Finset.eq_univ_of_card σ (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
  obtain ⟨τ, hτ, hne, -⟩ := h.ridge_two hσ hx
  have hτ_univ : τ = Finset.univ :=
    Finset.eq_univ_of_card τ (by have := h.card_eq hτ; omega)
  exact hne (hτ_univ.trans hσ_univ.symm)

private theorem eq_univ_erase_of_card_add_one {V : Type*} [DecidableEq V] [Fintype V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) {σ : Finset V} (hc : σ.card = d + 1) :
    ∃ u : V, σ = Finset.univ.erase u := by
  have hs : (Finset.univ \ σ).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ, hcard, hc]
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hs
  refine ⟨u, Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun hx hxu ↦ (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton.mpr hxu)).2 hx, fun hne ↦ ?_⟩
  by_contra hx
  exact hne (Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))

/-- No blocked `d`-dimensional (`(d + 1)`-uniform) family exists on a finite vertex type `V`
with `Fintype.card V = d + 2`. -/
theorem not_isBlockedTopFamily_of_card_eq_add_two {V : Type*} [DecidableEq V] [Fintype V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) {F : Finset (Finset V)} :
    ¬ IsBlockedTopFamily d F := by
  intro h
  obtain ⟨σ₀, hσ₀⟩ := h.nonempty
  obtain ⟨u₀, hσ₀_eq⟩ := eq_univ_erase_of_card_add_one hcard (h.card_eq hσ₀)
  have hall : ∀ v : V, Finset.univ.erase v ∈ F := fun v ↦ by
    by_cases hvu : v = u₀
    · exact hvu ▸ hσ₀_eq ▸ hσ₀
    · have hvσ₀ : v ∈ σ₀ := hσ₀_eq ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      obtain ⟨τ, hτ, hτne, hsub⟩ := h.ridge_two hσ₀ hvσ₀
      obtain ⟨w, hτ_eq⟩ := eq_univ_erase_of_card_add_one hcard (h.card_eq hτ)
      have hwu : w ≠ u₀ := fun h_eq ↦ hτne (hτ_eq.trans (h_eq ▸ hσ₀_eq.symm))
      have hw_eq_v : w = v := by
        by_contra hwv
        have hw_in : w ∈ σ₀ := hσ₀_eq ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
        exact (hτ_eq ▸ Finset.notMem_erase w _) (hsub (Finset.mem_erase.mpr ⟨hwv, hw_in⟩))
      exact hw_eq_v ▸ hτ_eq ▸ hτ
  have hum : (Finset.univ : Finset V).powersetCard (d + 1) ⊆ F := fun σ hσ ↦ by
    obtain ⟨v, rfl⟩ := eq_univ_erase_of_card_add_one hcard (Finset.mem_powersetCard.mp hσ).2
    exact hall v
  exact not_powersetCard_subset_of_isBlockedTopFamily h
    (by simpa [Finset.card_univ] using hcard) hum

/-! ### 3. Refutation of blocked `3`-dimensional (`4`-uniform) families on `Fin 7` -/

private def tetSet (i : Nat) : Finset (Fin 7) :=
  (if Nat.blt i 17 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if
    Nat.blt i 1 then {0,1,2,3} else {0,1,2,4}) else (if Nat.blt i 3 then {0,1,3,4} else
    {0,2,3,4})) else (if Nat.blt i 6 then (if Nat.blt i 5 then {1,2,3,4} else {0,1,2,5}) else
    (if Nat.blt i 7 then {0,1,3,5} else {0,2,3,5}))) else (if Nat.blt i 12 then (if Nat.blt i 10
    then (if Nat.blt i 9 then {1,2,3,5} else {0,1,4,5}) else (if Nat.blt i 11 then {0,2,4,5}
    else {1,2,4,5})) else (if Nat.blt i 14 then (if Nat.blt i 13 then {0,3,4,5} else {1,3,4,5})
    else (if Nat.blt i 15 then {2,3,4,5} else (if Nat.blt i 16 then {0,1,2,6} else
    {0,1,3,6}))))) else (if Nat.blt i 26 then (if Nat.blt i 21 then (if Nat.blt i 19 then (if
    Nat.blt i 18 then {0,2,3,6} else {1,2,3,6}) else (if Nat.blt i 20 then {0,1,4,6} else
    {0,2,4,6})) else (if Nat.blt i 23 then (if Nat.blt i 22 then {1,2,4,6} else {0,3,4,6}) else
    (if Nat.blt i 24 then {1,3,4,6} else (if Nat.blt i 25 then {2,3,4,6} else {0,1,5,6})))) else
    (if Nat.blt i 30 then (if Nat.blt i 28 then (if Nat.blt i 27 then {0,2,5,6} else {1,2,5,6})
    else (if Nat.blt i 29 then {0,3,5,6} else {1,3,5,6})) else (if Nat.blt i 32 then (if Nat.blt
    i 31 then {2,3,5,6} else {0,4,5,6}) else (if Nat.blt i 33 then {1,4,5,6} else (if Nat.blt i
    34 then {2,4,5,6} else {3,4,5,6}))))))

private def triSet (i : Nat) : Finset (Fin 7) :=
  (if Nat.blt i 17 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if
    Nat.blt i 1 then {0,1,2} else {0,1,3}) else (if Nat.blt i 3 then {0,2,3} else {1,2,3})) else
    (if Nat.blt i 6 then (if Nat.blt i 5 then {0,1,4} else {0,2,4}) else (if Nat.blt i 7 then
    {1,2,4} else {0,3,4}))) else (if Nat.blt i 12 then (if Nat.blt i 10 then (if Nat.blt i 9
    then {1,3,4} else {2,3,4}) else (if Nat.blt i 11 then {0,1,5} else {0,2,5})) else (if
    Nat.blt i 14 then (if Nat.blt i 13 then {1,2,5} else {0,3,5}) else (if Nat.blt i 15 then
    {1,3,5} else (if Nat.blt i 16 then {2,3,5} else {0,4,5}))))) else (if Nat.blt i 26 then (if
    Nat.blt i 21 then (if Nat.blt i 19 then (if Nat.blt i 18 then {1,4,5} else {2,4,5}) else (if
    Nat.blt i 20 then {3,4,5} else {0,1,6})) else (if Nat.blt i 23 then (if Nat.blt i 22 then
    {0,2,6} else {1,2,6}) else (if Nat.blt i 24 then {0,3,6} else (if Nat.blt i 25 then {1,3,6}
    else {2,3,6})))) else (if Nat.blt i 30 then (if Nat.blt i 28 then (if Nat.blt i 27 then
    {0,4,6} else {1,4,6}) else (if Nat.blt i 29 then {2,4,6} else {3,4,6})) else (if Nat.blt i
    32 then (if Nat.blt i 31 then {0,5,6} else {1,5,6}) else (if Nat.blt i 33 then {2,5,6} else
    (if Nat.blt i 34 then {3,5,6} else {4,5,6}))))))

private def col35 (i : Nat) : Nat :=
  (if Nat.blt i 17 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if
    Nat.blt i 1 then 0xf else 0x71) else (if Nat.blt i 3 then 0x192 else 0x2a4)) else (if
    Nat.blt i 6 then (if Nat.blt i 5 then 0x348 else 0x1c01) else (if Nat.blt i 7 then 0x6402
    else 0xa804))) else (if Nat.blt i 12 then (if Nat.blt i 10 then (if Nat.blt i 9 then 0xd008
    else 0x30410) else (if Nat.blt i 11 then 0x50820 else 0x61040)) else (if Nat.blt i 14 then
    (if Nat.blt i 13 then 0x92080 else 0xa4100) else (if Nat.blt i 15 then 0xc8200 else (if
    Nat.blt i 16 then 0x700001 else 0x1900002))))) else (if Nat.blt i 26 then (if Nat.blt i 21
    then (if Nat.blt i 19 then (if Nat.blt i 18 then 0x2a00004 else 0x3400008) else (if Nat.blt
    i 20 then 0xc100010 else 0x14200020)) else (if Nat.blt i 23 then (if Nat.blt i 22 then
    0x18400040 else 0x24800080) else (if Nat.blt i 24 then 0x29000100 else (if Nat.blt i 25 then
    0x32000200 else 0xc0100400)))) else (if Nat.blt i 30 then (if Nat.blt i 28 then (if Nat.blt
    i 27 then 0x140200800 else 0x180401000) else (if Nat.blt i 29 then 0x240802000 else
    0x281004000)) else (if Nat.blt i 32 then (if Nat.blt i 31 then 0x302008000 else 0x444010000)
    else (if Nat.blt i 33 then 0x488020000 else (if Nat.blt i 34 then 0x510040000 else
    0x620080000))))))

private def rquad35 (i : Nat) : Nat × Nat × Nat × Nat :=
  (if Nat.blt i 17 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if
    Nat.blt i 1 then (0,1,5,15) else (0,2,6,16)) else (if Nat.blt i 3 then (0,3,7,17) else
    (0,4,8,18))) else (if Nat.blt i 6 then (if Nat.blt i 5 then (1,2,9,19) else (1,3,10,20))
    else (if Nat.blt i 7 then (1,4,11,21) else (2,3,12,22)))) else (if Nat.blt i 12 then (if
    Nat.blt i 10 then (if Nat.blt i 9 then (2,4,13,23) else (3,4,14,24)) else (if Nat.blt i 11
    then (5,6,9,25) else (5,7,10,26))) else (if Nat.blt i 14 then (if Nat.blt i 13 then
    (5,8,11,27) else (6,7,12,28)) else (if Nat.blt i 15 then (6,8,13,29) else (if Nat.blt i 16
    then (7,8,14,30) else (9,10,12,31)))))) else (if Nat.blt i 26 then (if Nat.blt i 21 then (if
    Nat.blt i 19 then (if Nat.blt i 18 then (9,11,13,32) else (10,11,14,33)) else (if Nat.blt i
    20 then (12,13,14,34) else (15,16,19,25))) else (if Nat.blt i 23 then (if Nat.blt i 22 then
    (15,17,20,26) else (15,18,21,27)) else (if Nat.blt i 24 then (16,17,22,28) else (if Nat.blt
    i 25 then (16,18,23,29) else (17,18,24,30))))) else (if Nat.blt i 30 then (if Nat.blt i 28
    then (if Nat.blt i 27 then (19,20,22,31) else (19,21,23,32)) else (if Nat.blt i 29 then
    (20,21,24,33) else (22,23,24,34))) else (if Nat.blt i 32 then (if Nat.blt i 31 then
    (25,26,28,31) else (25,27,29,32)) else (if Nat.blt i 33 then (26,27,30,33) else (if Nat.blt
    i 34 then (28,29,30,34) else (31,32,33,34)))))))

private def orderedQuad (ti slot : Nat) : Nat × Nat × Nat × Nat :=
  let (s0, s1, s2, s3) := rquad35 ti
  if Nat.beq slot 0 then (s0, s1, s2, s3)
  else if Nat.beq slot 1 then (s1, s0, s2, s3)
  else if Nat.beq slot 2 then (s2, s0, s1, s3)
  else (s3, s0, s1, s2)

private def hasBit (m i : Nat) : Bool := !Nat.beq (Nat.land (Nat.shiftRight m i) 1) 0

private def reduceVec : Nat → List Nat → Nat
  | x, [] => x
  | x, b :: bs =>
    let xb := Nat.xor x b
    let x' := if Nat.blt xb x then xb else x
    if Nat.blt x' 0 then 0 else reduceVec x' bs

private def insBasis (x : Nat) : List Nat → List Nat
  | [] => [x]
  | b :: bs => if Nat.blt b x then x :: b :: bs else b :: insBasis x bs

private def forceBasis : List Nat → Bool
  | [] => false
  | b :: bs => if Nat.blt b 0 then true else forceBasis bs

private def initBasisAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, inM, acc =>
    let i := Nat.sub 34 k
    let acc' := if hasBit inM i then insBasis (reduceVec (col35 i) acc) acc else acc
    initBasisAux k inM acc'

private def oneInTwoOut (inM outM b1 b2 b3 : Nat) : Bool :=
  (hasBit inM b1 && hasBit outM b2 && hasBit outM b3) ||
  (hasBit outM b1 && hasBit inM b2 && hasBit outM b3) ||
  (hasBit outM b1 && hasBit outM b2 && hasBit inM b3)

private def stepByte (w : Nat) (ws : List Nat) : Nat × Nat × List Nat :=
  let code := Nat.land w 255
  let w' := Nat.shiftRight w 8
  if !Nat.beq w' 0 then (code, w', ws)
  else match ws with
    | [] => (code, 0, [])
    | w2 :: ws2 => (code, w2, ws2)

private def slotR (inM a1 : Nat) : Nat :=
  let (s0, s1, s2, _s3) := rquad35 a1
  if hasBit inM s0 then 0 else if hasBit inM s1 then 1 else if hasBit inM s2 then 2 else 3

private def slotU (inM outM a1 : Nat) : Nat :=
  let (s0, s1, s2, _s3) := rquad35 a1
  if !(hasBit inM s0 || hasBit outM s0) then 0
  else if !(hasBit inM s1 || hasBit outM s1) then 1
  else if !(hasBit inM s2 || hasBit outM s2) then 2 else 3

private def slotO (outM a1 : Nat) : Nat :=
  let (s0, s1, s2, _s3) := rquad35 a1
  if !hasBit outM s0 then 0 else if !hasBit outM s1 then 1 else if !hasBit outM s2 then 2 else 3

private def evalCert : Nat → Nat → List Nat → Nat → Nat → List Nat → Bool × Nat × List Nat
  | 0, w, ws, _, _, _ => (false, w, ws)
  | fuel + 1, w, ws, inM, outM, basis =>
    if Nat.blt inM 0 || Nat.blt outM 0 || forceBasis basis then (false, w, ws)
    else
      let (code, w1, ws1) := stepByte w ws
      if Nat.beq code 0 || Nat.blt 210 code then (false, w1, ws1)
      else
        let c1 := Nat.sub code 1
        let op := Nat.div c1 35
        let a1 := Nat.mod c1 35
        if Nat.beq op 0 then
          let (u, b1, b2, b3) := orderedQuad a1 (slotR inM a1)
          (hasBit inM u && hasBit outM b1 && hasBit outM b2 && hasBit outM b3, w1, ws1)
        else if Nat.beq op 1 then
          let (u, b1, b2, b3) := orderedQuad a1 (slotU inM outM a1)
          (!hasBit inM u && oneInTwoOut inM outM b1 b2 b3 &&
            Nat.beq (reduceVec (col35 u) basis) 0, w1, ws1)
        else if Nat.beq op 2 then
          if !hasBit inM a1 && Nat.beq (reduceVec (col35 a1) basis) 0 then
            evalCert fuel w1 ws1 inM (Nat.lor outM (Nat.shiftLeft 1 a1)) basis
          else (false, w1, ws1)
        else if Nat.beq op 3 then
          let (u, b1, b2, b3) := orderedQuad a1 (slotU inM outM a1)
          if !hasBit inM u && oneInTwoOut inM outM b1 b2 b3 then
            let x := reduceVec (col35 u) basis
            evalCert fuel w1 ws1 (Nat.lor inM (Nat.shiftLeft 1 u)) outM (insBasis x basis)
          else (false, w1, ws1)
        else if Nat.beq op 4 then
          let (u, b1, b2, b3) := orderedQuad a1 (slotO outM a1)
          if hasBit outM b1 && hasBit outM b2 && hasBit outM b3 then
            evalCert fuel w1 ws1 inM (Nat.lor outM (Nat.shiftLeft 1 u)) basis
          else (false, w1, ws1)
        else
          if !hasBit inM a1 then
            let x := reduceVec (col35 a1) basis
            let (ok1, w2, ws2) :=
              evalCert fuel w1 ws1 (Nat.lor inM (Nat.shiftLeft 1 a1)) outM (insBasis x basis)
            if ok1 then evalCert fuel w2 ws2 inM (Nat.lor outM (Nat.shiftLeft 1 a1)) basis
            else (false, w2, ws2)
          else (false, w1, ws1)

private def runWords (inM outM : Nat) (words : List Nat) : Bool :=
  match words with
  | [] => false
  | w :: ws => (evalCert 40 w ws inM outM (initBasisAux 35 inM [])).1

private theorem col35_spec : ∀ (i j : Fin 35),
    hasBit (col35 i.1) j.1 = decide (triSet j.1 ⊆ tetSet i.1) := by decide

private theorem triSet_surj_three : ∀ a b c : Fin 7,
    ({a, b, c} : Finset (Fin 7)).card = 3 → ∃ j : Fin 35, triSet j.1 = {a, b, c} := by decide

private theorem tetSet_inj : ∀ i₁ i₂ : Fin 35, tetSet i₁.1 = tetSet i₂.1 → i₁ = i₂ := by decide

private theorem orderedQuad_spec : ∀ (ti : Fin 35) (slot : Fin 4),
    let q := orderedQuad ti.1 slot.1
    q.1 < 35 ∧ q.2.1 < 35 ∧ q.2.2.1 < 35 ∧ q.2.2.2 < 35 ∧ (triSet ti.1).card = 3 ∧
    (∃ x : Fin 7, x ∈ tetSet q.1 ∧ (tetSet q.1).erase x = triSet ti.1) ∧
    (∃ x : Fin 7, x ∈ tetSet q.2.1 ∧ (tetSet q.2.1).erase x = triSet ti.1) ∧
    (∃ x : Fin 7, x ∈ tetSet q.2.2.1 ∧ (tetSet q.2.2.1).erase x = triSet ti.1) ∧
    (∃ x : Fin 7, x ∈ tetSet q.2.2.2 ∧ (tetSet q.2.2.2).erase x = triSet ti.1) ∧
    ∀ y : Fin 7, (insert y (triSet ti.1)).card = 4 →
      insert y (triSet ti.1) = tetSet q.1 ∨ insert y (triSet ti.1) = tetSet q.2.1 ∨
      insert y (triSet ti.1) = tetSet q.2.2.1 ∨ insert y (triSet ti.1) = tetSet q.2.2.2 := by
  decide

private theorem slotR_lt (inM a1 : Nat) : slotR inM a1 < 4 := by
  unfold slotR
  rcases rquad35 a1 with ⟨s0, s1, s2, _s3⟩
  dsimp only
  split_ifs
  all_goals omega

private theorem slotU_lt (inM outM a1 : Nat) : slotU inM outM a1 < 4 := by
  unfold slotU
  rcases rquad35 a1 with ⟨s0, s1, s2, _s3⟩
  dsimp only
  split_ifs
  all_goals omega

private theorem slotO_lt (outM a1 : Nat) : slotO outM a1 < 4 := by
  unfold slotO
  rcases rquad35 a1 with ⟨s0, s1, s2, _s3⟩
  dsimp only
  split_ifs
  all_goals omega

private theorem hasBit_eq_testBit (m i : Nat) : hasBit m i = m.testBit i := by
  unfold hasBit Nat.testBit
  have h1 : Nat.land (Nat.shiftRight m i) 1 = (m >>> i) % 2 := Nat.and_one_is_mod (m >>> i)
  rw [h1, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h0 | h1'
  · rw [h0]
    rfl
  · rw [h1']
    rfl

private def bitVec (x : Nat) (j : Fin 35) : ZMod 2 := if hasBit x j.1 then 1 else 0

private theorem zmod2_ite_bne : ∀ b₁ b₂ : Bool,
    (if (b₁ != b₂) then (1 : ZMod 2) else 0) =
      (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by decide

private theorem bitVec_xor (x y : Nat) (j : Fin 35) :
    bitVec (Nat.xor x y) j = bitVec x j + bitVec y j := by
  simp only [bitVec, hasBit_eq_testBit]
  change (if (x ^^^ y).testBit j.1 then (1 : ZMod 2) else 0) = _
  rw [Nat.testBit_xor]
  exact zmod2_ite_bne _ _

private theorem hasBit_lor_shiftLeft (m u i : Nat) :
    hasBit (Nat.lor m (Nat.shiftLeft 1 u)) i = (hasBit m i || decide (u = i)) := by
  simp only [hasBit_eq_testBit]
  change (m ||| (1 <<< u)).testBit i = _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

private def InColSpan (inM x : Nat) : Prop :=
  ∃ g : Fin 35 → ZMod 2, (∀ i : Fin 35, g i ≠ 0 → hasBit inM i.1 = true) ∧
    ∀ j : Fin 35, bitVec x j = ∑ i : Fin 35, g i * bitVec (col35 i.1) j

private theorem InColSpan.zero (inM : Nat) : InColSpan inM 0 :=
  ⟨0, fun _ h0 ↦ False.elim (h0 rfl), fun j ↦ by simp [bitVec, hasBit_eq_testBit]⟩

private theorem InColSpan.xor {inM x y : Nat} (hx : InColSpan inM x) (hy : InColSpan inM y) :
    InColSpan inM (Nat.xor x y) := by
  obtain ⟨gx, hgx, hvx⟩ := hx
  obtain ⟨gy, hgy, hvy⟩ := hy
  refine ⟨gx + gy, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · by_cases h1 : gx i = 0
    · exact hgy i fun h2 ↦ hi (by simp [h1, h2])
    · exact hgx i h1
  · rw [bitVec_xor, hvx, hvy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm

private theorem InColSpan.mono {inM inM' x : Nat}
    (hsub : ∀ i < 35, hasBit inM i = true → hasBit inM' i = true) (hx : InColSpan inM x) :
    InColSpan inM' x := by
  obtain ⟨g, hg, hv⟩ := hx
  exact ⟨g, fun i hi ↦ hsub i.1 i.2 (hg i hi), hv⟩

private theorem InColSpan.col {inM u : Nat} (hu : u < 35) (hbit : hasBit inM u = true) :
    InColSpan inM (col35 u) :=
  ⟨fun i ↦ if i = ⟨u, hu⟩ then 1 else 0,
    fun i hi ↦ by
      by_cases hiu : i = ⟨u, hu⟩
      · exact hiu ▸ hbit
      · simp [hiu] at hi,
    fun j ↦ by simp⟩

private theorem reduceVec_inColSpan {inM : Nat} :
    ∀ (bs : List Nat) (y : Nat), (∀ b ∈ bs, InColSpan inM b) →
      (InColSpan inM (reduceVec y bs) ↔ InColSpan inM y)
  | [], y, _ => Iff.rfl
  | b :: bs, y, hbs => by
    have hb : InColSpan inM b := hbs b List.mem_cons_self
    have hbs' : ∀ z ∈ bs, InColSpan inM z := fun z hz ↦ hbs z (List.mem_cons_of_mem b hz)
    let xb := Nat.xor y b
    let y' := if Nat.blt xb y then xb else y
    have hnot_lt : Nat.blt y' 0 = false :=
      Bool.eq_false_iff.mpr fun h1 ↦ Nat.not_lt_zero y' (Nat.blt_eq.mp h1)
    change InColSpan inM (if Nat.blt y' 0 then 0 else reduceVec y' bs) ↔ _
    simp only [hnot_lt, Bool.false_eq_true, ite_false]
    rw [reduceVec_inColSpan bs y' hbs']
    dsimp only [y']
    by_cases hlt : Nat.blt xb y = true
    · rw [ite_eq_left hlt]
      have hy_eq : y = Nat.xor xb b := by
        change y = (y ^^^ b) ^^^ b
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      exact ⟨fun h1 ↦ hy_eq ▸ h1.xor hb, fun h1 ↦ h1.xor hb⟩
    · rw [Bool.not_eq_true] at hlt
      rw [ite_eq_right (fun h1 ↦ Bool.false_ne_true (hlt.symm.trans h1))]

private theorem mem_insBasis {x z : Nat} : ∀ {bs : List Nat}, z ∈ insBasis x bs → z = x ∨ z ∈ bs
  | [], hz => Or.inl (List.mem_singleton.mp hz)
  | b :: bs, hz => by
    dsimp only [insBasis] at hz
    split_ifs at hz with hlt
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl rfl
      · exact Or.inr hz'
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inr List.mem_cons_self
      · exact (mem_insBasis hz').imp id (List.mem_cons_of_mem b)

private theorem initBasisAux_inColSpan (inM : Nat) :
    ∀ (k : Nat), k ≤ 35 → ∀ (acc : List Nat),
      (∀ b ∈ acc, InColSpan inM b) → ∀ b ∈ initBasisAux k inM acc, InColSpan inM b
  | 0, _, acc, hacc => hacc
  | k + 1, hk, acc, hacc => by
    dsimp only [initBasisAux]
    refine initBasisAux_inColSpan inM k (by omega) _ (fun b hb ↦ ?_)
    by_cases hbit : hasBit inM (Nat.sub 34 k) = true
    · rw [ite_eq_left hbit] at hb
      rcases mem_insBasis hb with rfl | hb'
      · exact (reduceVec_inColSpan acc (col35 (Nat.sub 34 k)) hacc).mpr
          (InColSpan.col (show 34 - k < 35 by omega) hbit)
      · exact hacc b hb'
    · rw [Bool.not_eq_true] at hbit
      rw [ite_eq_right (fun h1 ↦ Bool.false_ne_true (hbit.symm.trans h1))] at hb
      exact hacc b hb

private theorem not_mem_of_inColSpan_col35 {F : Finset (Finset (Fin 7))}
    (h : IsBlockedTopFamily 3 F) {inM u : Nat}
    (hin : ∀ i < 35, hasBit inM i = true → tetSet i ∈ F)
    (hu : u < 35) (hnu : hasBit inM u = false) (hspan : InColSpan inM (col35 u)) :
    tetSet u ∉ F := by
  intro huF
  obtain ⟨g, hgsupp, hgeq⟩ := hspan
  let u₀ : Fin 35 := ⟨u, hu⟩
  have hgu0 : g u₀ = 0 := by
    by_contra hne
    exact Bool.false_ne_true (hnu.symm.trans (hgsupp u₀ hne))
  let g' : Fin 35 → ZMod 2 := fun i ↦ g i + if i = u₀ then 1 else 0
  have hg'_u0 : g' u₀ = 1 := by simp [g', hgu0]
  have hsum0 : ∀ j : Fin 35, ∑ i : Fin 35, g' i * bitVec (col35 i.1) j = 0 := fun j ↦ by
    have hsplit : (∑ i : Fin 35, g' i * bitVec (col35 i.1) j) =
        (∑ i : Fin 35, g i * bitVec (col35 i.1) j) + bitVec (col35 u) j := by
      simp only [g', add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, u₀]
    rw [hsplit, ← hgeq j]
    exact CharTwo.add_self_eq_zero _
  let S_idx : Finset (Fin 35) := Finset.univ.filter (fun i ↦ g' i ≠ 0)
  let C : Finset (Finset (Fin 7)) := S_idx.image (fun i ↦ tetSet i.1)
  have hCF : C ⊆ F := fun σ hσ ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hσ
    by_cases hiu : i = u₀
    · exact hiu ▸ huF
    · have hgi : g i ≠ 0 := by
        have hgi' := (Finset.mem_filter.mp hi).2
        simpa [g', hiu] using hgi'
      exact hin i.1 i.2 (hgsupp i hgi)
  have hu0S : u₀ ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hg'_u0 ▸ one_ne_zero⟩
  obtain ⟨ρ, hρc, hodd⟩ := h.no_cycle hCF ⟨tetSet u, Finset.mem_image_of_mem _ hu0S⟩
  obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.mp hρc
  obtain ⟨j, hj⟩ := triSet_surj_three a b c hρc
  have hcard : (C.filter (fun σ ↦ {a, b, c} ⊆ σ)).card =
      (S_idx.filter (fun i ↦ triSet j.1 ⊆ tetSet i.1)).card := by
    rw [← hj]
    exact Finset.card_bij (fun σ hσ ↦ (Finset.mem_image.mp (Finset.mem_filter.mp hσ).1).choose)
      (fun σ hσ ↦ by
        have hch := (Finset.mem_image.mp (Finset.mem_filter.mp hσ).1).choose_spec
        exact Finset.mem_filter.mpr ⟨hch.1, hch.2.symm ▸ (Finset.mem_filter.mp hσ).2⟩)
      (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
        have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hσ₁).1).choose_spec.2
        have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hσ₂).1).choose_spec.2
        exact h1.symm.trans ((congrArg (fun i : Fin 35 ↦ tetSet i.1) heq).trans h2))
      (fun i hi ↦ by
        obtain ⟨hiS, hsub⟩ := Finset.mem_filter.mp hi
        refine ⟨tetSet i.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hiS, hsub⟩, ?_⟩
        exact tetSet_inj _ i (Finset.mem_image.mp (Finset.mem_image_of_mem
          (fun k : Fin 35 ↦ tetSet k.1) hiS)).choose_spec.2)
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hval := hsum0 j
  have hterm : ∀ i : Fin 35, g' i * bitVec (col35 i.1) j =
      if i ∈ S_idx ∧ triSet j.1 ⊆ tetSet i.1 then 1 else 0 := fun i ↦ by
    by_cases hgi : g' i = 0
    · have hiS : i ∉ S_idx := fun hm ↦ (Finset.mem_filter.mp hm).2 hgi
      simp [hgi, hiS]
    · have hiS : i ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      rw [(h01 (g' i)).resolve_left hgi, one_mul]
      simp only [bitVec, col35_spec i j, decide_eq_true_eq, hiS, true_and]
  simp_rw [hterm] at hval
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one] at hval
  have hf_eq : (Finset.univ.filter (fun i : Fin 35 ↦ i ∈ S_idx ∧ triSet j.1 ⊆ tetSet i.1)) =
      S_idx.filter (fun i ↦ triSet j.1 ⊆ tetSet i.1) := by
    ext i
    simp [Finset.mem_filter]
  rw [hf_eq, ← hcard] at hval
  obtain ⟨q, hq⟩ := hodd
  rw [hq, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
    zero_mul, zero_add, Nat.cast_one] at hval
  exact one_ne_zero hval

private theorem quad_coface {F : Finset (Finset (Fin 7))} (h : IsBlockedTopFamily 3 F)
    (ti : Fin 35) (slot : Fin 4) :
    let q := orderedQuad ti.1 slot.1
    q.1 < 35 ∧ q.2.1 < 35 ∧ q.2.2.1 < 35 ∧ q.2.2.2 < 35 ∧
    (tetSet q.2.1 ∉ F → tetSet q.2.2.1 ∉ F → tetSet q.2.2.2 ∉ F → tetSet q.1 ∉ F) ∧
    (∀ inM outM : Nat,
      (∀ i < 35, hasBit inM i = true → tetSet i ∈ F) →
      (∀ i < 35, hasBit outM i = true → tetSet i ∉ F) →
      oneInTwoOut inM outM q.2.1 q.2.2.1 q.2.2.2 = true → tetSet q.1 ∈ F) := by
  obtain ⟨hu, hb1, hb2, hb3, htc3, hxu, hxb1, hxb2, hxb3, hexh⟩ := orderedQuad_spec ti slot
  let q := orderedQuad ti.1 slot.1
  have step : ∀ s : Nat, tetSet s ∈ F →
      (∃ x : Fin 7, x ∈ tetSet s ∧ (tetSet s).erase x = triSet ti.1) →
      ∃ τ ∈ ({tetSet q.1, tetSet q.2.1, tetSet q.2.2.1, tetSet q.2.2.2} : Finset (Finset (Fin 7))),
        τ ≠ tetSet s ∧ τ ∈ F := fun s hsF ⟨x, hxs, her⟩ ↦ by
    obtain ⟨τ, hτF, hτne, hsub⟩ := h.ridge_two hsF hxs
    rw [her] at hsub
    have hsd : (τ \ triSet ti.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, h.card_eq hτF, htc3]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsd
    have hyτ : y ∈ τ \ triSet ti.1 := hy ▸ Finset.mem_singleton_self y
    have hτ_eq : insert y (triSet ti.1) = τ := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (Finset.mem_sdiff.mp hyτ).1 hsub)
      (by rw [h.card_eq hτF, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hyτ).2, htc3])
    have h4 := hexh y (hτ_eq.symm ▸ h.card_eq hτF)
    rw [hτ_eq] at h4
    refine ⟨τ, ?_, hτne, hτF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h4
  refine ⟨hu, hb1, hb2, hb3, fun h1 h2 h3 huF ↦ ?_, fun inM outM hin hout ho ↦ ?_⟩
  · obtain ⟨τ, hτ4, hτne, hτF⟩ := step _ huF hxu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ4
    rcases hτ4 with rfl | rfl | rfl | rfl
    · exact hτne rfl
    · exact h1 hτF
    · exact h2 hτF
    · exact h3 hτF
  · simp only [oneInTwoOut, Bool.or_eq_true, Bool.and_eq_true] at ho
    rcases ho with (⟨⟨hi1, ho2⟩, ho3⟩ | ⟨⟨ho1, hi2⟩, ho3⟩) | ⟨⟨ho1, ho2⟩, hi3⟩
    · obtain ⟨τ, hτ4, hτne, hτF⟩ := step _ (hin _ hb1 hi1) hxb1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ4
      rcases hτ4 with rfl | rfl | rfl | rfl
      · exact hτF
      · exact False.elim (hτne rfl)
      · exact False.elim (hout _ hb2 ho2 hτF)
      · exact False.elim (hout _ hb3 ho3 hτF)
    · obtain ⟨τ, hτ4, hτne, hτF⟩ := step _ (hin _ hb2 hi2) hxb2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ4
      rcases hτ4 with rfl | rfl | rfl | rfl
      · exact hτF
      · exact False.elim (hout _ hb1 ho1 hτF)
      · exact False.elim (hτne rfl)
      · exact False.elim (hout _ hb3 ho3 hτF)
    · obtain ⟨τ, hτ4, hτne, hτF⟩ := step _ (hin _ hb3 hi3) hxb3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ4
      rcases hτ4 with rfl | rfl | rfl | rfl
      · exact hτF
      · exact False.elim (hout _ hb1 ho1 hτF)
      · exact False.elim (hout _ hb2 ho2 hτF)
      · exact False.elim (hτne rfl)

private theorem evalCert_sound {F : Finset (Finset (Fin 7))} (h : IsBlockedTopFamily 3 F)
    (fuel : Nat) :
    ∀ (w : Nat) (ws : List Nat) (inM outM : Nat) (basis : List Nat),
      (evalCert fuel w ws inM outM basis).1 = true →
      (∀ i < 35, hasBit inM i = true → tetSet i ∈ F) →
      (∀ i < 35, hasBit outM i = true → tetSet i ∉ F) →
      (∀ b ∈ basis, InColSpan inM b) → False := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ hok _ _ _
    exact Bool.false_ne_true hok
  | succ fuel ih =>
    intro w ws inM outM basis hok hin hout hbas
    rw [evalCert] at hok
    split_ifs at hok with hguard
    rcases hstep : stepByte w ws with ⟨code, w1, ws1⟩
    rw [hstep] at hok
    dsimp only [Prod.fst] at hok
    have ha1 : (code.sub 1).mod 35 < 35 := Nat.mod_lt _ (by decide)
    have hin_ext : ∀ u < 35, tetSet u ∈ F → ∀ i < 35,
        hasBit (Nat.lor inM (Nat.shiftLeft 1 u)) i = true → tetSet i ∈ F :=
      fun u _ huF i hi hb ↦ by
        rw [hasBit_lor_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hb
        exact hb.elim (hin i hi) (fun heq ↦ heq ▸ huF)
    have hout_ext : ∀ u < 35, tetSet u ∉ F → ∀ i < 35,
        hasBit (Nat.lor outM (Nat.shiftLeft 1 u)) i = true → tetSet i ∉ F :=
      fun u _ huF i hi hb ↦ by
        rw [hasBit_lor_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hb
        exact hb.elim (hout i hi) (fun heq ↦ heq ▸ huF)
    have hbas_ext : ∀ u < 35, ∀ b ∈ insBasis (reduceVec (col35 u) basis) basis,
        InColSpan (Nat.lor inM (Nat.shiftLeft 1 u)) b := fun u hu b hb ↦ by
      have hmono : ∀ z ∈ basis, InColSpan (Nat.lor inM (Nat.shiftLeft 1 u)) z := fun z hz ↦
        (hbas z hz).mono fun i _ hbi ↦ by
          rw [hasBit_lor_shiftLeft, hbi]
          rfl
      have hu_bit : hasBit (Nat.lor inM (Nat.shiftLeft 1 u)) u = true := by
        rw [hasBit_lor_shiftLeft]
        simp
      rcases mem_insBasis hb with rfl | hb'
      · exact (reduceVec_inColSpan basis (col35 u) hmono).mpr (InColSpan.col hu hu_bit)
      · exact hmono b hb'
    split_ifs at hok with hcode hop0 hop1 hop2 hc2 hop3 hc3 hop4 hc4 hc5 hok1
    · have hq := quad_coface h ⟨(code.sub 1).mod 35, ha1⟩
        ⟨slotR inM ((code.sub 1).mod 35), slotR_lt inM ((code.sub 1).mod 35)⟩
      rcases hoq : orderedQuad ((code.sub 1).mod 35) (slotR inM ((code.sub 1).mod 35)) with
        ⟨u, b1, b2, b3⟩
      rw [hoq] at hok hq
      simp only [Bool.and_eq_true] at hok
      exact hq.2.2.2.2.1 (hout _ hq.2.1 hok.1.1.2) (hout _ hq.2.2.1 hok.1.2)
        (hout _ hq.2.2.2.1 hok.2) (hin _ hq.1 hok.1.1.1)
    · have hq := quad_coface h ⟨(code.sub 1).mod 35, ha1⟩
        ⟨slotU inM outM ((code.sub 1).mod 35), slotU_lt inM outM ((code.sub 1).mod 35)⟩
      rcases hoq : orderedQuad ((code.sub 1).mod 35) (slotU inM outM ((code.sub 1).mod 35)) with
        ⟨u, b1, b2, b3⟩
      rw [hoq] at hok hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hok
      have hspan := (reduceVec_inColSpan basis (col35 u) hbas).mp (hok.2 ▸ InColSpan.zero inM)
      exact not_mem_of_inColSpan_col35 h hin hq.1 hok.1.1 hspan
        (hq.2.2.2.2.2 inM outM hin hout hok.1.2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hc2
      have hspan := (reduceVec_inColSpan basis (col35 ((code.sub 1).mod 35)) hbas).mp
        (hc2.2 ▸ InColSpan.zero inM)
      have hnotF := not_mem_of_inColSpan_col35 h hin ha1 hc2.1 hspan
      exact ih w1 ws1 inM _ basis hok hin (hout_ext _ ha1 hnotF) hbas
    · have hq := quad_coface h ⟨(code.sub 1).mod 35, ha1⟩
        ⟨slotU inM outM ((code.sub 1).mod 35), slotU_lt inM outM ((code.sub 1).mod 35)⟩
      rcases hoq : orderedQuad ((code.sub 1).mod 35) (slotU inM outM ((code.sub 1).mod 35)) with
        ⟨u, b1, b2, b3⟩
      rw [hoq] at hok hq hc3
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc3
      have huF := hq.2.2.2.2.2 inM outM hin hout hc3.2
      exact ih w1 ws1 _ outM _ hok (hin_ext u hq.1 huF) hout (hbas_ext u hq.1)
    · have hq := quad_coface h ⟨(code.sub 1).mod 35, ha1⟩
        ⟨slotO outM ((code.sub 1).mod 35), slotO_lt outM ((code.sub 1).mod 35)⟩
      rcases hoq : orderedQuad ((code.sub 1).mod 35) (slotO outM ((code.sub 1).mod 35)) with
        ⟨u, b1, b2, b3⟩
      rw [hoq] at hok hq hc4
      simp only [Bool.and_eq_true] at hc4
      have hu_out := hq.2.2.2.2.1 (hout _ hq.2.1 hc4.1.1)
        (hout _ hq.2.2.1 hc4.1.2) (hout _ hq.2.2.2.1 hc4.2)
      exact ih w1 ws1 inM _ basis hok hin (hout_ext u hq.1 hu_out) hbas
    · by_cases ha1F : tetSet ((code.sub 1).mod 35) ∈ F
      · exact ih w1 ws1 _ outM _ hok1 (hin_ext _ ha1 ha1F) hout (hbas_ext _ ha1)
      · exact ih _ _ inM _ basis hok hin (hout_ext _ ha1 ha1F) hbas

private theorem runWords_sound {F : Finset (Finset (Fin 7))} (h : IsBlockedTopFamily 3 F)
    {inM outM : Nat} {words : List Nat} (hr : runWords inM outM words = true)
    (hin : ∀ i : Fin 35, hasBit inM i.1 = true → tetSet i.1 ∈ F)
    (hout : ∀ i : Fin 35, hasBit outM i.1 = true → tetSet i.1 ∉ F) : False := by
  cases words with
  | nil => exact Bool.false_ne_true hr
  | cons w ws =>
    exact evalCert_sound h 40 w ws inM outM (initBasisAux 35 inM []) hr
      (fun i hi hb ↦ hin ⟨i, hi⟩ hb) (fun i hi hb ↦ hout ⟨i, hi⟩ hb)
      (initBasisAux_inColSpan inM 35 le_rfl [] (fun _ h0 ↦ False.elim (List.not_mem_nil h0)))

private theorem cert_sub1_0 : runWords 0x10f 0xf0 [
    0x8c6768845dc3c87f1a595f65810e53cc8c856768841a585f6582648c6668855ec67e5ac45674b975ba767052bdbe,
    0x58c6865bcf687b971b668769826483597e19575e6483658c8466c367861b6687698582595e7e19595e64810e53cc,
    0x855acf747b677c981e5e7e56845d86165b7e56825e64835865c88c777a1e6982595e7f7e56841a6582595e7e5a7f,
    0xb9bb77bc78721e5f7f56845d85165b7e56835f65825764c78c777a1e6983595f7f7e56841a6582595f7f5b7e57c6,
    0x17595c627f0c51ca8c6769845bc3c8811a595f657f0c51ca8c856769841a585f6580628c6669855cc47e5ac65774,
    0x1a6580595c7e5a8158c4875dcf697b971b668668806283597e17565c6283658c8466c367871b6686688580595c7e,
    0xd11b5b5d667e5657d27b74b975ba76701d5c7e57845b87185d7e57805c62835865c88c757a1d6880595c817e5784,
    0x5a7f5b835965875dcf697c982366866887236669865bc61a585965c89e15565784155657c65a8c1b5b5d667e5657,
    0x757a1d6883595f817e57841a6580595f815d7e56c4855acf747b67bb7d9a165b7e5687811b5b7e5ac6577b747a1b,
    0x57867f1b5d7e5ac4567b747a1b5a815d835965865bcf757c6876701d5f8157845b85185d7e57835f65805662c58c,
    0x69845ac4c78119595e647e0b50c98c8668698419575e6480628c6669865cc37f5bc65875babb77bcbd7973185d7e,
    0x875dcf697c981b668567806282597f17565c6282648c8466c468871b6685678680595c7f17595c627e0b50c98c68,
    0x75ba74b976701c5c7f58845a87185d7f58805c62825764c78c747a1c6780595c817f5884196480595c7f5b8157c3,
    0x7b972366856787236669855ac619575964c79f16565884165658c65b8c1b5a5d667f5658d01b5a5d667f5658d27c,
    0x84196480595e815d7f56c3865bcf757c68bb7d9a165b7e5687811b5a7f5bc6587c757a1b5b7e5a825964875dcf69,
    0x757a1b5b815d825964855acf747b6776701c5e8158845a86185d7f58825e64805662c58c747a1c6782595e817f58,
    0x67d1760b507e578466855a86757c0c517f58845b6685747b67d18070595ccb7872185d7f58857e1b5d7f5bc3567c,
    0x867f1b5a815d66c458777dd2d0757c185758845b8059855a8c9aa01b5b668158857e1b5b815d66c357777dd2747b,
    0x1d5b85175659c5747b185758845a8059865b8c9aa01b5a668157
  ] = true := rfl

private theorem cert_sub1_1 : runWords 0x18f 0x70 [
    0x5a805d667f5662c083588b1b5a825b668157638318575d637f5b855e67805662c2cd65d274b97c7551bc7355bbbd,
    0x16585b807e56628519648157805c627f585bc38722638264832263658257c117565c62c2c7d01b5a827f5b66811b,
    0x5a5e6780628b63698359c07f58c65b7a971756595c891857588b65cd87841857638380185763c289627f58c65b8c,
    0x74b9ba7d7717596285678b6365875e7f7e206487806285185763836589678059c75cbf841c67825e8365815c7e1c,
    0xc5d01b5a81805d667f1b5a825b66815764bf83588a1b5a805d667f56618316565b61815d855c67825764c2cb65d1,
    0x5661c289648158c45d8c18585d827e57648517627f56825e6481585dc38621618062832161658056c119575e64c2,
    0x1c67805c83657f5e7e1c5a5c6782648a61688359bf8158c45d7a971957595e891656588a65cb8684165661838216,
    0x7e1c67805c5ec37f56c08358657c7519596485678a6165865c817e206286826485165661836589678259c55ec084,
    0x565861845a825964875d69c8cecf77537c68bed076701c5c6782647a747e1c67825c5ec37f5b811c5e6780627a74,
    0x61c6861b5a5d7f56588a65c88c747a195764845e835a7f1957596487845d69c1865b8a0b507e57835a7f58618616,
    0x7e1a6582595ec07f58840b507e1e6982595ec05d7f56c35bcf9f751368babc7321657f56618419597f5e647e565a,
    0x5a7f5bc15dcf7c751b66747e5a5d7f56825e648358ca657d77185d63837e5a7f1957595e8b63c1658c56747a0b50,
    0x517319648157598719595e648163d2845dc87f5bc356cabc747b19575e64831b5a5d7f56c1747a1656845a83811b,
    0x5658845dc0855acf7c7355751b5b66871a58598b6364d27c51731a65815d7f5859c8857e19575e6483658c84667c,
    0x64872366d25dc8ce19575e64835f657f5661845d8c66d1c3babe771957596485165658845dc38c881b5d7f5b7e16,
    0x8a65c1617e1e5d7f566183595f8b1a595f657f5661845d8c68d264c0852369845d867f565b8a1656586186195759,
    0x5bc15dc37cba7d731a58596587697e56841a585f6582647e57c6855a7c7a751a5f658264817f1a595f8b195964d2,
    0x721964815d7e165658845bc0598516565b825e64835865c37a7519647f5b81587e5759851a6582595e811b667f56,
    0x5657d17b185d7e5657d074c9ca8b7715575a7f5b88165b7e56577b165b7e5657d074c98a7561cc8365cb59c5c878,
    0x14697c185758845a5bbecf771b66747e5a5b815758cc8a68ced0807621687515565a815d88135155815d8c185d7e,
    0x845a5bcf7d55771a657f5b815758ccba747b1b66747e5a5b81771b5b5d667e0b50c9752168cacc57831351557488,
    0x8358cacc65d1d0702269771455697a1b5a5b5dcfcc8a8314697c68817a57587714697c55bcce7521656888185758,
    0x8157c1747a1857845a837f1b5a815dc15bcf75518b771b5b5d667e0b50c9578380598a751b66747e5a5b81578062,
    0x7b18575d638380598a658c7d697c751453558c145569770b507e1a658059bf5a81585dcccfba86175662831b5a5b,
    0x7f18575dc15b8b7718575d80628358cc65cfd175185758845b8c88667d55771759627f6186845b81575dccba8574,
    0x5c6283658c84815d66c3577753ba747b67bbd27314697a771756598a65bc867c186380597f5758845b8c7a175962,
    0x5662c58c7a0e5363867e578418588062771a58658062cc5d7e56c4855acf751b5d66861a58598a6162d1857e1756,
    0x5acc74b9bb8775517d1a5965848115565ac6577b747a1a58598a61cf8677537c6876701d5b85185d7e5763836580,
    0xcf7c76701a597e5a81588b637b7a97175c7f566283811d68845b8059627e575ac18b1a5865801d68845bc5627e57,
    0x1a5965847f15575ac4567b747a1a58598b63
  ] = true := rfl

private theorem cert_sub1_2 : runWords 0x1cf 0x30 [
    0x5c688359817f5863841d5c6883597f18575d63c1c317627e565a815d638359865f68c4ce7d7a755153b97254bebb,
    0x155660c58a68845ac05d8b1b5d7e565b8a855a891858805d637e56608515565a60815d638359865b68c5cb67cd1d,
    0x688062ca7e5681115366751d5b5c688365ca587e5ac68257cc64d27b741d5b5c5f8a15565a8967cb828115566085,
    0x7e17565962865f6884815dc05a7a5375175c627f5b8381588218585d7e5a865f68805662c2ca8b115366751d5b5f,
    0x50ba731756595c8a1857588b64ce8768841a5f65816382802264658158c2627e57c65a7a75517d1d5b5c5f8a6282,
    0x637f19595e64815863845abf865b8a1857805d637f56618616565b61815d63825964855a67c5cb68ce7d7a53bd74,
    0xc15d8b185d63857e5a678217627f56855e67845b5dc08321618062862161688056c41c5a5e67c5c2cd1b5a81805d,
    0x59628618575863845a66c4ca68ce647dbc7b721c5a5c5e8916565b8a68cb8381165661825785165661c58967845b,
    0x17595c627f618b6481585dc0c4a05a7a165b6181805d7e1b5a5b668158bf5c82578b185d7f58638280595c8a1756,
    0x66741c5a5c678264c9577f5bc68358cc65d2bd7c751d5c688264817f1d6880595cc17e5784216582616880595c7e,
    0x815dc15b7a5374175c627e5a8281578318575d7f5b855e67805662c2c98b115366741c5a5e678062c97f56811153,
    0x57588b65cd876784195e64816383802264658157c2627f58c65b7a74507d1c5a5c5e8962837f17565962855e6784,
    0x5b668157bf5c83588b185d7e57638380595c89175659628518575863845b66c3c967cd657dbcb9721756595c8918,
    0x65817e1c6780595cc07f5884206483606780595c7f17595c627e608b6581575dc1c3a05b7a155a6081805d7f1b5a,
    0x63658257c117565c62c2a01b5a5b811b5a5bc15d8b18575863845a5bcd18575863845a5bce7d7abc7b741c5c6783,
    0xcf8b1351687d5354d289741355687f5681135568c68875185d7f5658ca8b63c98264ce59c8c77670226382648322,
    0x815d8b8863897b1b5b5d7e56826488155657845b5dcfd0741964815d7e5657c9ca83165b7e56588816585b617e5a,
    0x6183658257ccc964d2d1731b667e5a5d7f5682165b7e56578815575a607f5bcf8b1250677d5355d2cd8a7515565a,
    0xc98c14537b54d0871b5d7e1a657f56c38222638365c25b7a75515389741b5a5d667f7556618382598b165b7e7556,
    0x8b668a1b667e565a5d838259ce647d7b54b986537c1a58598b638975517b7415567551575a7d15567551575a7bbd,
    0x537c68bed0721e5d7e565a7b7d1a597f15565a8215565acd57c18a1a5965815d637e565acad27a7415565760845d,
    0x608382598b165b7e74566082648358ccca65d2731656588a1957598b6369ce8684216582597f7e5661c45a7a7450,
    0x51be85537b16585b7a56751368ba8774507d1b5d7f19647e56c48322638264c25a7a7450537c751b5b5d667e7456,
    0x637f565bc97a7516565861845d8b66891b667f565b835d8259cd657cba7d731e5d69836582597f7e565b607c7a75,
    0x19597e16565b8316565bce58c089195964815d
  ] = true := rfl

private theorem cert_sub2a_0 : runWords 0x187 0x78 [
    0x5d8b18575863871756596285236668d05ac7cd17565c62825e64815863845a8c6668d2ce74b973be756f51bbbcbd,
    0x5ad0668a1c6784825d5e837e5a802269846481585d7e18585d6382648c6668855c5ec3c256cb236768845a878158,
    0x8381585d8b89175c7e56815d638359cd8a65d2687a971857586384175659855ec38c891c5c5e7e17565cc0835884,
    0x627e57c7845ad0747a667c9617595c7e5a815863875e8a891e5d807e56851a6581585d7e5a8059c75ccb8c15565a,
    0x185763836580565c896487841a5981588b89175c7e566283658157cd63c68c1e698358807e5662851a658158805c,
    0x236668855a8782595e8b236668855a8719575964c7cc16565b61815d63825964855a8c6768d2ce74b973beba7670,
    0x7e16565bc08359855acf678a1c6784815d5e837e5a7f2269856382595e7e19595e6481638c6768845b5dc3c156ca,
    0x58c65bca8c15565a8382595e8b88165b7e56825e648358cc8a65d2687b971957596485165658845dc38c881b5b5d,
    0x61841a6582597f5b617e57c6855acf747b677c9616585b7e5a825964875d8a881e5e7f7e56841a6582595e7e5a7f,
    0xc77e565a74b9756f19576483657f565b886387851a5882598b88165b7e566183658257cc64c78c1e6983597f7e56,
    0xd1ce74b973bebabb777112677a1a658258597c73872265826364d28466851a658158597c73872265816364d2845d,
    0xc3c257cd236769845a867f585b8a16565861861957596485236669d05ac5cb19575e64805c627f5861845a8c6669,
    0x891c5c5e7e19575ebf8358845ad0668b1c6784805b5c837e5a82216884627f585b7e16585b6180628c6669855c5e,
    0x5b7e5a8259c55ecd8c15575a837f585b8a89195e7e577f5b618359cb8b65d1697a971656586184195759855cc38c,
    0x58827e5764851a657f58825e647e56c5845ad0747a667d9619595e7e5a7f5861865c8b891d5b827e57851a657f58,
    0x5ed08a62cd83586573be756f165661836582575e896286841a597f588a89195e7e576483657f56cb61c48c1d6883,
    0x7e568466d05ace74b973beba767014697c195e7e56577a74891c5a825c5ed08a688b175c7e56577a74891c5a805c,
    0x1b5a66c15bd08a165861845b7e5785165658618466d05ad1d21658618c165861d2845b7e57851658618c165861d2,
    0xd08a1c67845b82155657c75aca831658618567845b7e236668855ec05ac28b16585b857e16585bc3568c1b5a667f,
    0x618466d05a74b97d7c15575a7f5b8a6183598b19595e647e5a7f585b8a68d2657b7a9715575a7f568c195e7f575b,
    0x5e8b19595e647e565ace19595e647e565ad27a74b97c73be756f12677a19597f6164845b7e578519597f5e647e56,
    0x5b61805962855a8c6769d1ce74b973bebbbabc78721c5e7e565a7a747b677d2264835865697b1a58821556575ac2,
    0x595c7e17595c627f618c6769845b5dc3c157cc236669855a8680595c8a236669855a8617565962c5ca18575d637f,
    0x697b971756596285185758845bc38c881b5b5d7e18575dbf8359855acf678b1c67847f5b5c837e5a812168856180,
    0x62865b8b881d5c817e57841a6580595c7e5a8158c45dcc8c15575a8380595c8a88185d7e57805c628358ca8b65d1,
    0x5d7e576383658056ca62c58c1d688359817e5763841a658059815d637e56c4855acf747b677d9618585d7e5a8059,
    0x8a688b165b7e56577b74881b5a7f5b5dcf8a61cc83596573be7670175662836581575d886186851a5880598a8818,
    0xd2845d7e56851759628c175962d25c7e578466d05ace74b973bebb756f14697c185d7e56577b74881b5a815b5dcf,
    0x595c847e17595cc3568c1c5a67801c5a67c25ccf8a175962845d7e5685185758638466d05ad1d21759628c175962,
    0x7b7a97185d80575c8c15575a8056d08a1c67845c81155657c65acb831759628466855c7e236768845dc05ac18b17,
    0x6263845d7e56851858805c627e57638466d05a74b97d7c15575a805c8a6283588b18585d637e5a80595c8a68d265,
    0x63835965697a1a59811556575ac15d8b18585d637e565ace18585d637e565ad27b74b97c73be767012677a185880,
    0x2165806162d18466851a657f58597d738621657f6162d1845bc57e575a74b9babb77711b5d7e565a7b747a667d22,
    0x7b1a58801556575ac25c8a17595c627e575ace17595c627e575ad17a74b97d73be756f12677a1a658058597d7386,
    0x575ac15b8a16585b617e575ace16585b617e575ad17b74b97d73beba76701c5c7e575a7a747b677c216283586568,
    0xc616f1b5b7e575a7b747a667c2161835965687a1a597f1556
  ] = true := rfl

private theorem cert_sub2b_0 : runWords 0x40087 0x178 [
    0x855c67875dcfd18b18585d637e0b50c95686855c5e8c18575d637f56855e67865bcf8a68d273796576bbbabc78bd,
    0x69d05e73be99700b507e5a877f56810b507e5a86577f5bc6588a16585b617e0b50c95787855c5e8c16565b618157,
    0x799622657f565b8157638718575d637f565b8a658c66d285747b1b5a7f585b8b8a658c18577f585b8a688b63cf87,
    0x236873876669855e8158637e5ac556ce74b9756f16565b6181576387855e8c16585b617e578769855acf747b677c,
    0x7e5763842368855e67c366d276bb737918585d637e236669855ec3737c1c5e8c698158637e23698567c366d17670,
    0x585d8b65d16973be76bb7a9715565a8115565a8c67c6578b1c5e678158637e565ad27c701e5e7e5681575d8b1858,
    0x855c5ec357ce74b976bbba73be77712263875e697c7379657b7013687915565a81588b63875e8c1c5c5e677e5681,
    0x1c5c5e677e577f585b8a65d2687a971d5c7e577f565b8a16587e5661842369855c67c366d116585b617e23666869,
    0x677c700d62bb756f12677a2165687f587e56846685216884657f585b7e57c75a74b9997015575a7f588a61865c8c,
    0x617e56841c5e67cf5a74b97c701c5e6786687f58617e2368855e67c357747a6676bbba7d79961c5e7e565a7a747b,
    0x8a658c18577f585d8b698a61cf8668d076705cbabc73be9b72136876701166747e5657855e67c5756f12677a1658,
    0x69846581585d7e56c55a74b976bb756f216581575d7f56618616565b6181575d8b658c66d185747b1b5a81585d8b,
    0x5861866885747b2161866568d076705ccfba7d77711b5d7e565a7b747a667c7012677a22656981587e5784668522,
    0x5c7e575a7a747b6776bb756f1c5c7f58617e575a8c767b1d688415575a7f5661c476701b5b7e575ac5d0747a1656,
    0x5ad0747a66c5756f13687018575d637f566186855c8c16587e56618668855acf747b6776bbba7dbc79961368701c,
    0x58617e575a74b976bbba77711c5a747b18585d637e565a747a66d07c767018585d637e565a7c767b18585d637e56,
    0x1556575a7a747b677c76705c756f16585b617e575a7b747a667c7012677a1d68855c7f
  ] = true := rfl

private theorem cert_sub2b_1 : runWords 0x400a7 0x158 [
    0x6165805686855c5e8c2161658056861c5a5e67c5cf18575d637f5b855e6780568a6265d1d27450ba78bdbcbb73be,
    0x7e16585bc3875e8056ca628b17627f5b5c877e568121688462657f585b7e16585b6180628c66855c5ec3c657cc21,
    0x1c5a5e80568921616568cbcf18585d637e608a65688056855c5ed0d2b96f1c5a5c678716565b8157c68a8816585b,
    0xc35c87175c7e60628b7f56811f66855c5e7e57607f15575a60805c8c668a6265cacc58c61c5a5e80568a8962658c,
    0x587e5a80185d638a185d63d17e577f61cb56d27a74216162688b1556608158cc85841557607f155760ca8b658056,
    0x81175c7e56c6578a16566181165661c658cb8b185d637f587e5a8018575d637f61cb56ced1185d638a185d63d17f,
    0x5880575c8a1656618158cb8b15575a7f618015575ac556cc87185d6380627f587e216165805cc356c78c175c7e56,
    0x8a658c841557607f588b698a61cf68cb8522698965817f585d7e22698a6581575d7f61c98056c36f515cb99b7218,
    0x18585dbf57cc8c17627f587e565acf86185d7f57588b698a618062d15cba7b742161688b69815758846689802263,
    0x657e5a8062ca56c4c978bd77712165815d687e577f618021658162687f585d7e5ac5567a6f1756628b8818585d7e,
    0xd07a6f51742369855a6786175c7e577f568a175c7e165861bf57ce62d17a506f21688565805c5e7e577f2168855e,
    0x7b741557608567807f1c677e575abf585c7a6f51b97d7223698a61688917627f587e568517627f15575abf58c75c,
    0x8b8716587e565b608c8a856768d265b978725ebcba767015575a7f618015575ac5566f1d687f585b7e575a5c7aba,
    0x5760c35eceb978bd777116585b617e575a8b658c16585b617e575a8b63cf87697b742366678a15575a607f585bca,
    0x5b8a65687b7a667d7212677a7416587e56845a88668a23698567688416587e5660c35bca236668698516585b617e,
    0x5a61ce7b78bd7a7412677215575a607f5861875e8c15575a607f5861875dcf8b656978bdb9bc7c6f15575a607f58,
    0x587216587e565a617b741166b978bd777116587e565a6172165661811556575ac6588b16587e565a61d216587e56,
    0x69855acf67c58a1e69865e817e57637f1e69855e8158637e5ac48056ca745062babbbc78bd799615575a607f617d,
    0x577f5661cf8918637e57588769855a805cd062b97c6f1c5a678769815758886686801e5d855e8c8816585b7e5787,
    0x5076701c5e8163677f587e5a801c5e815c677e57637f61cb567a7417565c87841857637f185763bf58c68c175c7e,
    0x7e57607f58617ab97c6f1658618668807e21687f5861bf57627a7450babb7d777116587e565a617a6f1368ba7b74,
    0x58617e57608466b97c6f15565a7b577415575a607f58617c7a66b9c476701658617e5a80165861cb56741c5c5e67,
    0x89678056c35cb97c6f18575863845a6686805c8a18585d637e5a86688056ca627b7450babb7dbc9b7212677a7416,
    0x7a9f1351d116587e565a61cfc4c97670175c627e577f175c62ca567b7a741857586384668980628518575d637f61,
    0x8015575acb567b741c677e575a7f585c617ab97c6f1d5c687f58617e575a7b7a7450babb777112677413686f1267,
    0x13687a667b7416585b617e575ac9767015575a
  ] = true := rfl

private def swap0At (a i : Nat) : Nat :=
  if Nat.beq a 0 then i
  else if Nat.beq a 1 then (if Nat.beq i 0 then 1 else if Nat.beq i 1 then 0 else i)
  else if Nat.beq a 2 then (if Nat.beq i 0 then 2 else if Nat.beq i 2 then 0 else i)
  else (if Nat.beq i 0 then 3 else if Nat.beq i 3 then 0 else i)

private def invPerm4 (a b i : Nat) : Nat :=
  let j := if Nat.beq b 0 then i
    else if Nat.beq b 1 then (if Nat.beq i 1 then 2 else if Nat.beq i 2 then 1 else i)
    else if Nat.beq b 2 then (if Nat.beq i 1 then 3 else if Nat.beq i 3 then 1 else i)
    else if Nat.beq b 3 then (if Nat.beq i 2 then 3 else if Nat.beq i 3 then 2 else i)
    else if Nat.beq b 4 then
      (if Nat.beq i 1 then 2 else if Nat.beq i 2 then 3 else if Nat.beq i 3 then 1 else i)
    else (if Nat.beq i 1 then 3 else if Nat.beq i 2 then 1 else if Nat.beq i 3 then 2 else i)
  swap0At a j

private def invPerm3 (c w : Nat) : Nat :=
  if Nat.beq c 0 then w
  else if Nat.beq c 1 then (if Nat.beq w 0 then 1 else if Nat.beq w 1 then 0 else w)
  else if Nat.beq c 2 then (if Nat.beq w 0 then 2 else if Nat.beq w 2 then 0 else w)
  else if Nat.beq c 3 then (if Nat.beq w 1 then 2 else if Nat.beq w 2 then 1 else w)
  else if Nat.beq c 4 then (if Nat.beq w 0 then 1 else if Nat.beq w 1 then 2 else 0)
  else (if Nat.beq w 0 then 2 else if Nat.beq w 1 then 0 else 1)

private def preIdx12 (a b c k : Nat) : Nat :=
  Nat.add (Nat.mul 4 (invPerm3 c (Nat.div k 4))) (invPerm4 a b (Nat.mod k 4))

private def caseOk (d m a b c : Nat) : Bool :=
  let g (k : Nat) := hasBit m (preIdx12 a b c k)
  match d with
  | 0 => !g 0 && g 1 && g 2 && g 3 && g 4 && !g 5 && !g 6 && !g 7
  | 1 => !g 0 && g 1 && g 2 && g 3 && g 4 && g 5 && !g 6 && !g 7
  | 2 => !g 0 && g 1 && g 2 && g 3 && g 4 && g 5 && g 6 && !g 7
  | 3 => !g 0 && !g 1 && g 2 && g 3 && g 4 && g 5 && !g 6 && !g 7
  | 4 => !g 0 && !g 1 && g 2 && g 3 && !g 4 && g 5 && !g 6 && !g 7 && g 8
  | _ => !g 0 && !g 1 && g 2 && g 3 && !g 4 && g 5 && !g 6 && g 7 && g 8

private def valid12 (m : Nat) : Bool :=
  (hasBit m 0 || hasBit m 4 || hasBit m 8) &&
  (hasBit m 1 || hasBit m 5 || hasBit m 9) &&
  (hasBit m 2 || hasBit m 6 || hasBit m 10) &&
  (hasBit m 3 || hasBit m 7 || hasBit m 11) &&
  !(hasBit m 0 && hasBit m 1 && hasBit m 2 && hasBit m 3) &&
  !(hasBit m 4 && hasBit m 5 && hasBit m 6 && hasBit m 7) &&
  !(hasBit m 8 && hasBit m 9 && hasBit m 10 && hasBit m 11)

private def codePerm3 (w0 w1 : Nat) : Nat :=
  if Nat.beq w0 0 then (if Nat.beq w1 1 then 0 else 3)
  else if Nat.beq w0 1 then (if Nat.beq w1 0 then 1 else 4)
  else (if Nat.beq w1 1 then 2 else 5)

private def codePerm4 (p1 p3 : Nat) : Nat :=
  if Nat.beq p1 1 then (if Nat.beq p3 3 then 0 else 3)
  else if Nat.beq p1 2 then (if Nat.beq p3 3 then 1 else 4)
  else (if Nat.beq p3 1 then 2 else 5)

private def groupCnt (m w : Nat) : Nat :=
  let base := Nat.mul 4 w
  Nat.add (Nat.add (if hasBit m base then 1 else 0) (if hasBit m (Nat.add base 1) then 1 else 0))
    (Nat.add (if hasBit m (Nat.add base 2) then 1 else 0)
      (if hasBit m (Nat.add base 3) then 1 else 0))

private def pickABCD (m : Nat) : Nat × Nat × Nat × Nat :=
  let bit (w i : Nat) := hasBit m (Nat.add (Nat.mul 4 w) i)
  let c0 := groupCnt m 0
  let c1 := groupCnt m 1
  let c2 := groupCnt m 2
  if Nat.beq c0 3 || Nat.beq c1 3 || Nat.beq c2 3 then
    let w0 := if Nat.beq c0 3 then 0 else if Nat.beq c1 3 then 1 else 2
    let a := if !bit w0 0 then 0 else if !bit w0 1 then 1 else if !bit w0 2 then 2 else 3
    let u1 := if Nat.beq w0 0 then 1 else 0
    let u2 := if Nat.beq w0 2 then 1 else 2
    let w1 := if bit u1 a then u1 else u2
    let c := codePerm3 w0 w1
    let r1 := bit w1 (swap0At a 1)
    let r2 := bit w1 (swap0At a 2)
    let r3 := bit w1 (swap0At a 3)
    if !r1 && !r2 && !r3 then (a, 0, c, 0)
    else if (r1 && !r2 && !r3) || (!r1 && r2 && !r3) || (!r1 && !r2 && r3) then
      (a, if r1 then 0 else if r2 then 1 else 2, c, 1)
    else (a, if !r3 then 0 else if !r2 then 3 else 4, c, 2)
  else
    let w0 := if Nat.beq c0 2 then 0 else if Nat.beq c1 2 then 1 else 2
    let z0 := if !bit w0 0 then 0 else if !bit w0 1 then 1 else 2
    let z1 := if !bit w0 3 then 3 else if !bit w0 2 then 2 else 1
    let u1 := if Nat.beq w0 0 then 1 else 0
    let u2 := if Nat.beq w0 2 then 1 else 2
    if (bit u1 z0 && bit u1 z1) || (bit u2 z0 && bit u2 z1) then
      let w1 := if bit u1 z0 && bit u1 z1 then u1 else u2
      (z0, if Nat.beq z1 1 then 0 else if Nat.beq z1 2 then 1 else 2, codePerm3 w0 w1, 3)
    else
      let w1 := if bit u1 z0 || bit u1 z1 then u1 else u2
      let a := if !bit w1 z0 then z0 else z1
      let t1 := if !bit w1 z0 then z1 else z0
      let pos1 := if Nat.beq t1 0 then a else t1
      let rem0 := if Nat.beq pos1 1 then 2 else 1
      let rem1 := if Nat.beq pos1 3 then 2 else 3
      let vr0 := bit w1 (swap0At a rem0)
      let vr1 := bit w1 (swap0At a rem1)
      if !vr0 && !vr1 then (a, codePerm4 pos1 rem1, codePerm3 w0 w1, 4)
      else (a, codePerm4 pos1 (if vr0 then rem0 else rem1), codePerm3 w0 w1, 5)

private def checkM (m : Nat) : Bool :=
  if Nat.blt m 0 then false
  else if !valid12 m then true
  else
    match pickABCD m with
    | (a, b, c, d) =>
      if Nat.blt a 0 || Nat.blt b 0 || Nat.blt c 0 || Nat.blt d 0 then false
      else Nat.blt a 4 && Nat.blt b 6 && Nat.blt c 6 && Nat.blt d 6 && caseOk d m a b c

private def checkRange : Nat → Nat → Bool
  | 0, m => checkM m
  | k + 1, m =>
    if Nat.blt m 0 then false
    else checkRange k m && checkRange k (Nat.add m (Nat.shiftLeft 1 k))

private theorem checkRange_all : checkRange 12 0 = true := rfl

private def perm0346 (a : Fin 4) (b c : Fin 6) : Equiv.Perm (Fin 7) :=
  let p0 : Equiv.Perm (Fin 7) := match a.1 with
    | 0 => 1 | 1 => Equiv.swap 0 1 | 2 => Equiv.swap 0 2 | _ => Equiv.swap 0 3
  let p1 : Equiv.Perm (Fin 7) := match b.1 with
    | 0 => 1 | 1 => Equiv.swap 1 2 | 2 => Equiv.swap 1 3 | 3 => Equiv.swap 2 3
    | 4 => (Equiv.swap 1 2).trans (Equiv.swap 2 3)
    | _ => (Equiv.swap 1 3).trans (Equiv.swap 2 3)
  let p2 : Equiv.Perm (Fin 7) := match c.1 with
    | 0 => 1 | 1 => Equiv.swap 4 5 | 2 => Equiv.swap 4 6 | 3 => Equiv.swap 5 6
    | 4 => (Equiv.swap 4 5).trans (Equiv.swap 5 6)
    | _ => (Equiv.swap 4 6).trans (Equiv.swap 5 6)
  (p0.trans p1).trans p2

private def tet12Idx : Nat → Nat
  | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1
  | 4 => 8 | 5 => 7 | 6 => 6 | 7 => 5
  | 8 => 18 | 9 => 17 | 10 => 16 | _ => 15

private theorem perm0346_zero : ∀ (a : Fin 4) (b c : Fin 6),
    (tetSet 0).image (perm0346 a b c).symm = tetSet 0 := by decide

private theorem perm0346_tet12 : ∀ (a : Fin 4) (b c : Fin 6) (k : Fin 12),
    preIdx12 a.1 b.1 c.1 k.1 < 12 ∧
    (tetSet (tet12Idx k.1)).image (perm0346 a b c).symm =
      tetSet (tet12Idx (preIdx12 a.1 b.1 c.1 k.1)) := by decide

private theorem checkRange_sound : ∀ (k base m : Nat),
    checkRange k base = true → base ≤ m → m < base + (1 <<< k) → checkM m = true
  | 0, base, m, hok, hlo, hhi => by
    have heq : m = base := by
      rw [Nat.shiftLeft_zero] at hhi
      omega
    exact heq ▸ hok
  | k + 1, base, m, hok, hlo, hhi => by
    rw [checkRange] at hok
    split_ifs at hok with hneg
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok
    have hpow : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_succ]
      omega
    have hadd_eq : Nat.add base (Nat.shiftLeft 1 k) = base + (1 <<< k) := rfl
    rw [hadd_eq] at h2
    by_cases hmid : m < base + (1 <<< k)
    · exact checkRange_sound k base m h1 hlo hmid
    · exact checkRange_sound k (base + (1 <<< k)) m h2 (by omega) (by omega)

private theorem symm_exists {m : Nat} (hm : m < 4096) (hv : valid12 m = true) :
    ∃ (a : Fin 4) (b c d : Fin 6), caseOk d.1 m a.1 b.1 c.1 = true := by
  have hcm := checkRange_sound 12 0 m checkRange_all (Nat.zero_le m) hm
  unfold checkM at hcm
  have hnot_neg : Nat.blt m 0 = false :=
    Bool.eq_false_iff.mpr fun h1 ↦ Nat.not_lt_zero m (Nat.blt_eq.mp h1)
  rw [hnot_neg, hv] at hcm
  rcases hp : pickABCD m with ⟨a, b, c, d⟩
  rw [hp] at hcm
  simp only [Bool.false_eq_true, ite_false, Bool.not_true] at hcm
  split_ifs at hcm with hneg4
  simp only [Bool.and_eq_true, Nat.blt_eq] at hcm
  exact ⟨⟨a, hcm.1.1.1.1⟩, ⟨b, hcm.1.1.1.2⟩, ⟨c, hcm.1.1.2⟩, ⟨d, hcm.1.2⟩, hcm.2⟩

private theorem powerset5_eq :
    ({0, 1, 2, 3, 4} : Finset (Fin 7)).card = 5 ∧ ({0, 1, 2, 3, 5} : Finset (Fin 7)).card = 5 ∧
    ({0, 1, 2, 3, 6} : Finset (Fin 7)).card = 5 ∧
    (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 4 =
      {tetSet 0, tetSet 4, tetSet 3, tetSet 2, tetSet 1}) ∧
    (({0, 1, 2, 3, 5} : Finset (Fin 7)).powersetCard 4 =
      {tetSet 0, tetSet 8, tetSet 7, tetSet 6, tetSet 5}) ∧
    (({0, 1, 2, 3, 6} : Finset (Fin 7)).powersetCard 4 =
      {tetSet 0, tetSet 18, tetSet 17, tetSet 16, tetSet 15}) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem mask6_bits :
    (∀ i : Fin 35, hasBit 0x10f i.1 = true →
      i.1 = 0 ∨ i.1 = tet12Idx 3 ∨ i.1 = tet12Idx 2 ∨ i.1 = tet12Idx 1 ∨ i.1 = tet12Idx 4) ∧
    (∀ i : Fin 35, hasBit 0xf0 i.1 = true →
      i.1 = tet12Idx 0 ∨ i.1 = tet12Idx 7 ∨ i.1 = tet12Idx 6 ∨ i.1 = tet12Idx 5) ∧
    (∀ i : Fin 35, hasBit 0x18f i.1 = true →
      i.1 = 0 ∨ i.1 = tet12Idx 3 ∨ i.1 = tet12Idx 2 ∨ i.1 = tet12Idx 1 ∨
      i.1 = tet12Idx 5 ∨ i.1 = tet12Idx 4) ∧
    (∀ i : Fin 35, hasBit 0x70 i.1 = true →
      i.1 = tet12Idx 0 ∨ i.1 = tet12Idx 7 ∨ i.1 = tet12Idx 6) ∧
    (∀ i : Fin 35, hasBit 0x1cf i.1 = true →
      i.1 = 0 ∨ i.1 = tet12Idx 3 ∨ i.1 = tet12Idx 2 ∨ i.1 = tet12Idx 1 ∨
      i.1 = tet12Idx 6 ∨ i.1 = tet12Idx 5 ∨ i.1 = tet12Idx 4) ∧
    (∀ i : Fin 35, hasBit 0x30 i.1 = true → i.1 = tet12Idx 0 ∨ i.1 = tet12Idx 7) ∧
    (∀ i : Fin 35, hasBit 0x187 i.1 = true →
      i.1 = 0 ∨ i.1 = tet12Idx 3 ∨ i.1 = tet12Idx 2 ∨ i.1 = tet12Idx 5 ∨ i.1 = tet12Idx 4) ∧
    (∀ i : Fin 35, hasBit 0x78 i.1 = true →
      i.1 = tet12Idx 1 ∨ i.1 = tet12Idx 0 ∨ i.1 = tet12Idx 7 ∨ i.1 = tet12Idx 6) ∧
    (∀ i : Fin 35, hasBit 0x40087 i.1 = true →
      i.1 = 0 ∨ i.1 = tet12Idx 3 ∨ i.1 = tet12Idx 2 ∨ i.1 = tet12Idx 5 ∨ i.1 = tet12Idx 8) ∧
    (∀ i : Fin 35, hasBit 0x178 i.1 = true →
      i.1 = tet12Idx 1 ∨ i.1 = tet12Idx 0 ∨ i.1 = tet12Idx 7 ∨
      i.1 = tet12Idx 6 ∨ i.1 = tet12Idx 4) ∧
    (∀ i : Fin 35, hasBit 0x400a7 i.1 = true →
      i.1 = 0 ∨ i.1 = tet12Idx 3 ∨ i.1 = tet12Idx 2 ∨ i.1 = tet12Idx 7 ∨
      i.1 = tet12Idx 5 ∨ i.1 = tet12Idx 8) ∧
    (∀ i : Fin 35, hasBit 0x158 i.1 = true →
      i.1 = tet12Idx 1 ∨ i.1 = tet12Idx 0 ∨ i.1 = tet12Idx 6 ∨ i.1 = tet12Idx 4) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem exists_perm_tet0 {s : Finset (Fin 7)} (hs : s.card = 4) :
    ∃ π : Equiv.Perm (Fin 7), s.image π = tetSet 0 := by
  let t0 := tetSet 0
  have ht0 : t0.card = 4 := by decide
  have hc1 : Fintype.card ↥s = Fintype.card ↥t0 := by
    rw [Fintype.card_coe, Fintype.card_coe, hs, ht0]
  have hc2 : Fintype.card {x : Fin 7 // x ∉ s} = Fintype.card {x : Fin 7 // x ∉ t0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hs, ht0]
  let e1 := Fintype.equivOfCardEq hc1
  let e2 := Fintype.equivOfCardEq hc2
  let π : Equiv.Perm (Fin 7) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ t0)))
  refine ⟨π, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hy
    have hsum : (Equiv.sumCompl (· ∈ s)).symm x = Sum.inl ⟨x, hxs⟩ :=
      (Equiv.sumCompl (· ∈ s)).injective (by simp)
    change (Equiv.sumCompl (· ∈ t0))
      ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ s)).symm x)) ∈ t0
    rw [hsum]
    exact (e1 ⟨x, hxs⟩).2
  · let x := (e1.symm ⟨y, hy⟩).1
    have hxs : x ∈ s := (e1.symm ⟨y, hy⟩).2
    refine Finset.mem_image.mpr ⟨x, hxs, ?_⟩
    have hsum : (Equiv.sumCompl (· ∈ s)).symm x = Sum.inl ⟨x, hxs⟩ :=
      (Equiv.sumCompl (· ∈ s)).injective (by simp)
    change (Equiv.sumCompl (· ∈ t0))
      ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ s)).symm x)) = y
    rw [hsum]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)

/-- No blocked `3`-dimensional (`4`-uniform) tetrahedral hypergraph exists on `Fin 7`. -/
theorem not_isBlockedTopFamily_three {F : Finset (Finset (Fin 7))} :
    ¬ IsBlockedTopFamily 3 F := by
  intro h
  obtain ⟨hc4, hc5, hc6, hp4, hp5, hp6⟩ := powerset5_eq
  obtain ⟨hb0i, hb0o, hb1i, hb1o, hb2i, hb2o, hb3i, hb3o, hb4i, hb4o, hb5i, hb5o⟩ := mask6_bits
  classical
  obtain ⟨σ₀, hσ₀⟩ := h.nonempty
  obtain ⟨π₀, hπ₀⟩ := exists_perm_tet0 (h.card_eq hσ₀)
  let F₁ := F.image (fun σ ↦ σ.image π₀)
  have h₁ : IsBlockedTopFamily 3 F₁ := h.map_equiv π₀
  have h0F₁ : tetSet 0 ∈ F₁ := hπ₀ ▸ Finset.mem_image_of_mem _ hσ₀
  let bitF (k : Nat) : Nat := if tetSet (tet12Idx k) ∈ F₁ then 1 <<< k else 0
  let m : Nat := bitF 0 ||| bitF 1 ||| bitF 2 ||| bitF 3 ||| bitF 4 ||| bitF 5 |||
    bitF 6 ||| bitF 7 ||| bitF 8 ||| bitF 9 ||| bitF 10 ||| bitF 11
  have hm_lt : m < 4096 := by
    have hbf : ∀ k < 12, bitF k < 4096 := fun k hk ↦ by
      dsimp only [bitF]
      split_ifs
      · rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by omega) hk
      · omega
    repeat' apply Nat.or_lt_two_pow (n := 12)
    all_goals exact hbf _ (by omega)
  have hm_bit : ∀ k < 12, hasBit m k = decide (tetSet (tet12Idx k) ∈ F₁) := fun k hk ↦ by
    have htest : ∀ j < 12,
        (bitF j).testBit k = (decide (tetSet (tet12Idx j) ∈ F₁) && decide (j = k)) := fun j _ ↦ by
      dsimp only [bitF]
      split_ifs with hj
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true hj, Bool.true_and]
      · rw [Nat.zero_testBit, decide_eq_false hj, Bool.false_and]
    rw [hasBit_eq_testBit]
    dsimp only [m]
    simp only [Nat.testBit_or, htest 0 (by omega), htest 1 (by omega), htest 2 (by omega),
      htest 3 (by omega), htest 4 (by omega), htest 5 (by omega), htest 6 (by omega),
      htest 7 (by omega), htest 8 (by omega), htest 9 (by omega), htest 10 (by omega),
      htest 11 (by omega)]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
        k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  have hrow_aux : ∀ (r : Nat) (hr : r < 4),
      orderedQuad (3 - r) 0 = (0, tet12Idx r, tet12Idx (r + 4), tet12Idx (r + 8)) →
      (hasBit m r || hasBit m (r + 4) || hasBit m (r + 8)) = true := fun r hr hoq ↦ by
    have hq := (quad_coface h₁ ⟨3 - r, by omega⟩ ⟨0, by omega⟩).2.2.2.2.1
    rw [hoq] at hq
    rw [hm_bit r (by omega), hm_bit (r + 4) (by omega), hm_bit (r + 8) (by omega)]
    by_contra hnot
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
    exact hq hnot.1.1 hnot.1.2 hnot.2 h0F₁
  have hcol_aux : ∀ (S : Finset (Fin 7)) (c : Nat), S.card = 5 → c ≤ 8 →
      S.powersetCard 4 = {tetSet 0, tetSet (tet12Idx c), tetSet (tet12Idx (c + 1)),
        tetSet (tet12Idx (c + 2)), tetSet (tet12Idx (c + 3))} →
      (!(hasBit m c && hasBit m (c + 1) && hasBit m (c + 2) && hasBit m (c + 3))) = true :=
    fun S c hSc hc hSp ↦ by
      rw [hm_bit c (by omega), hm_bit (c + 1) (by omega), hm_bit (c + 2) (by omega),
        hm_bit (c + 3) (by omega), Bool.not_eq_true', Bool.eq_false_iff]
      intro hbad
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
      refine not_powersetCard_subset_of_isBlockedTopFamily h₁ hSc (hSp ▸ fun σ hσ ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl
      · exact h0F₁
      · exact hbad.1.1.1
      · exact hbad.1.1.2
      · exact hbad.1.2
      · exact hbad.2
  have hv : valid12 m = true := by
    simp only [valid12, Bool.and_eq_true,
      hrow_aux 0 (by omega) rfl, hrow_aux 1 (by omega) rfl,
      hrow_aux 2 (by omega) rfl, hrow_aux 3 (by omega) rfl,
      hcol_aux _ 0 hc4 (by omega) hp4, hcol_aux _ 4 hc5 (by omega) hp5,
      hcol_aux _ 8 hc6 (by omega) hp6, and_self]
  obtain ⟨a, b, c, d, hok⟩ := symm_exists hm_lt hv
  let π := perm0346 a b c
  let F₂ := F₁.image (fun σ ↦ σ.image π)
  have h₂ : IsBlockedTopFamily 3 F₂ := h₁.map_equiv π
  have hmem_F₂ : ∀ s : Finset (Fin 7), s ∈ F₂ ↔ s.image π.symm ∈ F₁ := fun s ↦
    ⟨fun hs ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rwa [image_symm_image],
     fun hs ↦ by
      have h1 := Finset.mem_image_of_mem (fun t : Finset (Fin 7) ↦ t.image π) hs
      change (s.image π.symm).image π.symm.symm ∈ F₂ at h1
      rwa [image_symm_image] at h1⟩
  have h0F₂ : tetSet 0 ∈ F₂ := (hmem_F₂ (tetSet 0)).mpr ((perm0346_zero a b c).symm ▸ h0F₁)
  have hk_in : ∀ k : Fin 12,
      hasBit m (preIdx12 a.1 b.1 c.1 k.1) = true → tetSet (tet12Idx k.1) ∈ F₂ := fun k hbk ↦ by
    obtain ⟨hlt, himg⟩ := perm0346_tet12 a b c k
    rw [hm_bit _ hlt, decide_eq_true_eq, ← himg] at hbk
    exact (hmem_F₂ _).mpr hbk
  have hk_out : ∀ k : Fin 12,
      hasBit m (preIdx12 a.1 b.1 c.1 k.1) = false → tetSet (tet12Idx k.1) ∉ F₂ :=
    fun k hbk hm2 ↦ by
      obtain ⟨hlt, himg⟩ := perm0346_tet12 a b c k
      have h1 : tetSet (tet12Idx (preIdx12 a.1 b.1 c.1 k.1)) ∈ F₁ := himg ▸ (hmem_F₂ _).mp hm2
      rw [hm_bit _ hlt, decide_eq_false_iff_not] at hbk
      exact hbk h1
  rcases d with ⟨d, hd6⟩
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [caseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact runWords_sound h₂ cert_sub1_0
      (fun i hi ↦ (hb0i i hi).elim (fun h0 ↦ h0 ▸ h0F₂) fun h1 ↦ h1.elim
        (fun h2 ↦ h2 ▸ hk_in ⟨3, by omega⟩ hok.1.1.1.1.2) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_in ⟨2, by omega⟩ hok.1.1.1.1.1.2) fun h3 ↦ h3.elim
        (fun h4 ↦ h4 ▸ hk_in ⟨1, by omega⟩ hok.1.1.1.1.1.1.2)
        (fun h4 ↦ h4 ▸ hk_in ⟨4, by omega⟩ hok.1.1.1.2))
      (fun i hi ↦ (hb0o i hi).elim (fun h0 ↦ h0 ▸ hk_out ⟨0, by omega⟩ hok.1.1.1.1.1.1.1) fun h1 ↦
        h1.elim (fun h2 ↦ h2 ▸ hk_out ⟨7, by omega⟩ hok.2) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_out ⟨6, by omega⟩ hok.1.2)
        (fun h3 ↦ h3 ▸ hk_out ⟨5, by omega⟩ hok.1.1.2))
  · simp only [caseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact runWords_sound h₂ cert_sub1_1
      (fun i hi ↦ (hb1i i hi).elim (fun h0 ↦ h0 ▸ h0F₂) fun h1 ↦ h1.elim
        (fun h2 ↦ h2 ▸ hk_in ⟨3, by omega⟩ hok.1.1.1.1.2) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_in ⟨2, by omega⟩ hok.1.1.1.1.1.2) fun h3 ↦ h3.elim
        (fun h4 ↦ h4 ▸ hk_in ⟨1, by omega⟩ hok.1.1.1.1.1.1.2) fun h4 ↦ h4.elim
        (fun h5 ↦ h5 ▸ hk_in ⟨5, by omega⟩ hok.1.1.2)
        (fun h5 ↦ h5 ▸ hk_in ⟨4, by omega⟩ hok.1.1.1.2))
      (fun i hi ↦ (hb1o i hi).elim (fun h0 ↦ h0 ▸ hk_out ⟨0, by omega⟩ hok.1.1.1.1.1.1.1) fun h1 ↦
        h1.elim (fun h2 ↦ h2 ▸ hk_out ⟨7, by omega⟩ hok.2)
        (fun h2 ↦ h2 ▸ hk_out ⟨6, by omega⟩ hok.1.2))
  · simp only [caseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact runWords_sound h₂ cert_sub1_2
      (fun i hi ↦ (hb2i i hi).elim (fun h0 ↦ h0 ▸ h0F₂) fun h1 ↦ h1.elim
        (fun h2 ↦ h2 ▸ hk_in ⟨3, by omega⟩ hok.1.1.1.1.2) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_in ⟨2, by omega⟩ hok.1.1.1.1.1.2) fun h3 ↦ h3.elim
        (fun h4 ↦ h4 ▸ hk_in ⟨1, by omega⟩ hok.1.1.1.1.1.1.2) fun h4 ↦ h4.elim
        (fun h5 ↦ h5 ▸ hk_in ⟨6, by omega⟩ hok.1.2) fun h5 ↦ h5.elim
        (fun h6 ↦ h6 ▸ hk_in ⟨5, by omega⟩ hok.1.1.2)
        (fun h6 ↦ h6 ▸ hk_in ⟨4, by omega⟩ hok.1.1.1.2))
      (fun i hi ↦ (hb2o i hi).elim (fun h0 ↦ h0 ▸ hk_out ⟨0, by omega⟩ hok.1.1.1.1.1.1.1)
        (fun h0 ↦ h0 ▸ hk_out ⟨7, by omega⟩ hok.2))
  · simp only [caseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact runWords_sound h₂ cert_sub2a_0
      (fun i hi ↦ (hb3i i hi).elim (fun h0 ↦ h0 ▸ h0F₂) fun h1 ↦ h1.elim
        (fun h2 ↦ h2 ▸ hk_in ⟨3, by omega⟩ hok.1.1.1.1.2) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_in ⟨2, by omega⟩ hok.1.1.1.1.1.2) fun h3 ↦ h3.elim
        (fun h4 ↦ h4 ▸ hk_in ⟨5, by omega⟩ hok.1.1.2)
        (fun h4 ↦ h4 ▸ hk_in ⟨4, by omega⟩ hok.1.1.1.2))
      (fun i hi ↦ (hb3o i hi).elim (fun h0 ↦ h0 ▸ hk_out ⟨1, by omega⟩ hok.1.1.1.1.1.1.2) fun h1 ↦
        h1.elim (fun h2 ↦ h2 ▸ hk_out ⟨0, by omega⟩ hok.1.1.1.1.1.1.1) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_out ⟨7, by omega⟩ hok.2)
        (fun h3 ↦ h3 ▸ hk_out ⟨6, by omega⟩ hok.1.2))
  · simp only [caseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact runWords_sound h₂ cert_sub2b_0
      (fun i hi ↦ (hb4i i hi).elim (fun h0 ↦ h0 ▸ h0F₂) fun h1 ↦ h1.elim
        (fun h2 ↦ h2 ▸ hk_in ⟨3, by omega⟩ hok.1.1.1.1.1.2) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_in ⟨2, by omega⟩ hok.1.1.1.1.1.1.2) fun h3 ↦ h3.elim
        (fun h4 ↦ h4 ▸ hk_in ⟨5, by omega⟩ hok.1.1.1.2)
        (fun h4 ↦ h4 ▸ hk_in ⟨8, by omega⟩ hok.2))
      (fun i hi ↦
        (hb4o i hi).elim (fun h0 ↦ h0 ▸ hk_out ⟨1, by omega⟩ hok.1.1.1.1.1.1.1.2) fun h1 ↦
        h1.elim (fun h2 ↦ h2 ▸ hk_out ⟨0, by omega⟩ hok.1.1.1.1.1.1.1.1) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_out ⟨7, by omega⟩ hok.1.2) fun h3 ↦ h3.elim
        (fun h4 ↦ h4 ▸ hk_out ⟨6, by omega⟩ hok.1.1.2)
        (fun h4 ↦ h4 ▸ hk_out ⟨4, by omega⟩ hok.1.1.1.1.2))
  · simp only [caseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact runWords_sound h₂ cert_sub2b_1
      (fun i hi ↦ (hb5i i hi).elim (fun h0 ↦ h0 ▸ h0F₂) fun h1 ↦ h1.elim
        (fun h2 ↦ h2 ▸ hk_in ⟨3, by omega⟩ hok.1.1.1.1.1.2) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_in ⟨2, by omega⟩ hok.1.1.1.1.1.1.2) fun h3 ↦ h3.elim
        (fun h4 ↦ h4 ▸ hk_in ⟨7, by omega⟩ hok.1.2) fun h4 ↦ h4.elim
        (fun h5 ↦ h5 ▸ hk_in ⟨5, by omega⟩ hok.1.1.1.2)
        (fun h5 ↦ h5 ▸ hk_in ⟨8, by omega⟩ hok.2))
      (fun i hi ↦
        (hb5o i hi).elim (fun h0 ↦ h0 ▸ hk_out ⟨1, by omega⟩ hok.1.1.1.1.1.1.1.2) fun h1 ↦
        h1.elim (fun h2 ↦ h2 ▸ hk_out ⟨0, by omega⟩ hok.1.1.1.1.1.1.1.1) fun h2 ↦ h2.elim
        (fun h3 ↦ h3 ▸ hk_out ⟨6, by omega⟩ hok.1.1.2)
        (fun h3 ↦ h3 ▸ hk_out ⟨4, by omega⟩ hok.1.1.1.1.2))

end PaperLib.PreAbstractSimplicialComplex

end
