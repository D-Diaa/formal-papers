module

public import PaperLib.Combinatorics.Hypergraph.TightComponent
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSimplexCounting

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyadic Slice Complexes and Vertex-Embedding Pushforwards

Constructs the `(k - 1)`-skeleton slice complex `ccSliceBaseComplex`, its monochromatic `k`-level
extension `ccExtendSliceComplex`, and vertex-embedding complex pushforwards `ccImageComplex` for a
regular polyadic partition family `(P₁, cell)` indexed over the slice choice space `CCSliceOmega`.

## Main declarations

- `Combinatorics.CCSliceIdx`, `Combinatorics.CCSliceOmega`
- `Combinatorics.ccSlicePolyadCell`, `Combinatorics.ccSlicePolyad`, `Combinatorics.ccSliceCell`
- `Combinatorics.ccSlicePolyad_zero`, `Combinatorics.ccSlicePolyad_succ`,
  `Combinatorics.ccSliceCell_eq_of_mem`, `Combinatorics.ccBiUnion_image_eq_biUnion`,
  `Combinatorics.ccSlicePolyad_props`
- `Combinatorics.ccSliceBaseFaces`, `Combinatorics.ccSliceBaseComplex`,
  `Combinatorics.partiteCliques_ccSliceBase_eq`,
  `Combinatorics.ccSlicePolyad_subset_baseFaces`, `Combinatorics.isPartiteComplex_ccSliceBase`,
  `Combinatorics.isPartitePolyadicRegular_ccSliceBase`
- `Combinatorics.ccExtendSliceComplex`, `Combinatorics.ccImageComplex`,
  `Combinatorics.isPartiteComplex_ccImageComplex`,
  `Combinatorics.isPartitePolyadicRegular_ccImageComplex`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph TauCeti.HypergraphComplex

section SliceComplex

/-- Index pairs `(j, S)` with `2 ≤ j ≤ k - 1` and `S ∈ (univ : Finset (Fin t)).powersetCard j`
parametrizing independent lower-level cell choices in a polyadic slice. -/
abbrev CCSliceIdx (k t : ℕ) : Type :=
  Σ j : Icc 2 (k - 1), (univ : Finset (Fin t)).powersetCard j.1

/-- Sample space of slice cell selectors assigning to each `(j, S) : CCSliceIdx k t` a cell index
in `Fin (a j)`. -/
abbrev CCSliceOmega (k t : ℕ) (a : ℕ → ℕ) : Type :=
  ∀ idx : CCSliceIdx k t, Fin (a idx.1.1)

/-- Simultaneous inductive construction of the `(u + 1)`-level slice polyads and `(u + 2)`-level
selected slice cells determined by `ω : CCSliceOmega k t a`. -/
def ccSlicePolyadCell {k t : ℕ} {W : Type*} [DecidableEq W]
    (P_W : Fin t → Finset W) (cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W))
    {a : ℕ → ℕ} (ω : CCSliceOmega k t a) :
    ℕ → (Finset (Fin t) → Finset (Finset W)) × (Finset (Fin t) → Finset (Finset W))
  | 0 =>
    let p0 : Finset (Fin t) → Finset (Finset W) := fun S ↦ (S.biUnion P_W).powersetCard 1
    let c0 : Finset (Fin t) → Finset (Finset W) := fun S ↦
      if h : 2 ≤ k - 1 ∧ S ∈ (univ : Finset (Fin t)).powersetCard 2 then
        cell 2 (p0 S) (ω ⟨⟨2, mem_Icc.mpr ⟨le_rfl, h.1⟩⟩, ⟨S, h.2⟩⟩).1
      else ∅
    (p0, c0)
  | u + 1 =>
    let prev := ccSlicePolyadCell P_W cell ω u
    let pu : Finset (Fin t) → Finset (Finset W) := fun S ↦
      (S.powersetCard (u + 2)).biUnion prev.2
    let cu : Finset (Fin t) → Finset (Finset W) := fun S ↦
      if h : u + 3 ≤ k - 1 ∧ S ∈ (univ : Finset (Fin t)).powersetCard (u + 3) then
        cell (u + 3) (pu S) (ω ⟨⟨u + 3, mem_Icc.mpr ⟨by omega, h.1⟩⟩, ⟨S, h.2⟩⟩).1
      else ∅
    (pu, cu)

/-- The `(u + 1)`-level polyad over cluster index set `S` determined by slice selector `ω`. -/
def ccSlicePolyad {k t : ℕ} {W : Type*} [DecidableEq W]
    (P_W : Fin t → Finset W) (cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W))
    {a : ℕ → ℕ} (ω : CCSliceOmega k t a) (u : ℕ) (S : Finset (Fin t)) : Finset (Finset W) :=
  (ccSlicePolyadCell P_W cell ω u).1 S

/-- The `(u + 2)`-level cell over cluster index set `S` selected by `ω`. -/
def ccSliceCell {k t : ℕ} {W : Type*} [DecidableEq W]
    (P_W : Fin t → Finset W) (cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W))
    {a : ℕ → ℕ} (ω : CCSliceOmega k t a) (u : ℕ) (S : Finset (Fin t)) : Finset (Finset W) :=
  (ccSlicePolyadCell P_W cell ω u).2 S

/-- Base case `u = 0` of `ccSlicePolyad`: singletons in `S.biUnion P_W`. -/
lemma ccSlicePolyad_zero {k t : ℕ} {W : Type*} [DecidableEq W]
    (P_W : Fin t → Finset W) (cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W))
    {a : ℕ → ℕ} (ω : CCSliceOmega k t a) (S : Finset (Fin t)) :
    ccSlicePolyad P_W cell ω 0 S = (S.biUnion P_W).powersetCard 1 :=
  rfl

/-- Recursive step `u + 1` of `ccSlicePolyad`: union of `(u + 2)`-cells over
`S.powersetCard (u + 2)`. -/
lemma ccSlicePolyad_succ {k t : ℕ} {W : Type*} [DecidableEq W]
    (P_W : Fin t → Finset W) (cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W))
    {a : ℕ → ℕ} (ω : CCSliceOmega k t a) (u : ℕ) (S : Finset (Fin t)) :
    ccSlicePolyad P_W cell ω (u + 1) S =
      (S.powersetCard (u + 2)).biUnion (ccSliceCell P_W cell ω u) :=
  rfl

/-- Evaluation of `ccSliceCell P_W cell ω u S` when `u + 2 ≤ k - 1` and `#S = u + 2`. -/
lemma ccSliceCell_eq_of_mem {k t : ℕ} {W : Type*} [DecidableEq W]
    (P_W : Fin t → Finset W) (cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W))
    {a : ℕ → ℕ} (ω : CCSliceOmega k t a) (u : ℕ) (hu : u + 2 ≤ k - 1)
    {S : Finset (Fin t)} (hS : S ∈ (univ : Finset (Fin t)).powersetCard (u + 2)) :
    ccSliceCell P_W cell ω u S =
      cell (u + 2) (ccSlicePolyad P_W cell ω u S)
        (ω ⟨⟨u + 2, mem_Icc.mpr ⟨by omega, hu⟩⟩, ⟨S, hS⟩⟩).1 := by
  cases u with
  | zero =>
    dsimp [ccSliceCell, ccSlicePolyad, ccSlicePolyadCell]
    simp only [hu, hS, and_self, ↓reduceDIte]
  | succ m =>
    dsimp [ccSliceCell, ccSlicePolyad, ccSlicePolyadCell]
    have hu' : m + 3 ≤ k - 1 := hu
    have hS' : S ∈ (univ : Finset (Fin t)).powersetCard (m + 3) := hS
    simp only [hu', hS', and_self, ↓reduceDIte]

/-- Compatibility between `(S.image P_W).biUnion id` and `S.biUnion P_W`. -/
lemma ccBiUnion_image_eq_biUnion {t : ℕ} {W : Type*} [DecidableEq W]
    (P_W : Fin t → Finset W) (S : Finset (Fin t)) :
    (S.image P_W).biUnion id = S.biUnion P_W := by
  ext w
  simp only [mem_biUnion, mem_image, id_eq]
  exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hw⟩ ↦ ⟨i, hi, hw⟩, fun ⟨i, hi, hw⟩ ↦ ⟨P_W i, ⟨i, hi, rfl⟩, hw⟩⟩

/-- Structural membership and cross-edge support properties of `ccSlicePolyad` and `ccSliceCell`
within a polyadic partition family `(P₁, cell)`. -/
lemma ccSlicePolyad_props {k t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (ω : CCSliceOmega k t a) :
    ∀ u : ℕ, u + 2 ≤ k → ∀ S ∈ (univ : Finset (Fin t)).powersetCard (u + 2),
      ccSlicePolyad P_W cell ω u S ∈ polyads P₁ cell a (u + 1) ∧
      polyadSupportedCliques P₁ (u + 2) (ccSlicePolyad P_W cell ω u S) ⊆
        partCrossEdges (S.image P_W) (u + 2) ∧
      (u + 2 ≤ k - 1 →
        ccSliceCell P_W cell ω u S ∈ levelCells P₁ cell a (u + 2) ∧
        ccSliceCell P_W cell ω u S ⊆
          polyadSupportedCliques P₁ (u + 2) (ccSlicePolyad P_W cell ω u S))
  | 0, _, S, hS => by
    have hI_mem : S.image P_W ∈ P₁.parts.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨fun A hA ↦ ?_, ?_⟩
      · rcases mem_image.mp hA with ⟨i, _, rfl⟩
        exact hPW_mem i
      · rw [card_image_of_injective S hPW_inj, (mem_powersetCard.mp hS).2]
    have hpoly : ccSlicePolyad P_W cell ω 0 S ∈ polyads P₁ cell a 1 := by
      rw [ccSlicePolyad_zero, ← ccBiUnion_image_eq_biUnion, polyads_one]
      exact mem_image.mpr ⟨S.image P_W, hI_mem, rfl⟩
    have hsub : polyadSupportedCliques P₁ 2 (ccSlicePolyad P_W cell ω 0 S) ⊆
        partCrossEdges (S.image P_W) 2 := by
      rw [ccSlicePolyad_zero, ← ccBiUnion_image_eq_biUnion,
        polyadSupportedCliques_two_eq_partCrossEdges hI_mem]
    refine ⟨hpoly, hsub, fun hu1 ↦ ?_⟩
    rw [ccSliceCell_eq_of_mem P_W cell ω 0 hu1 hS]
    set c_idx := (ω ⟨⟨2, mem_Icc.mpr ⟨le_rfl, hu1⟩⟩, ⟨S, hS⟩⟩)
    have hfam2 := (isPolyadicPartitionFamily_iff.mp hFam).2.2.2.2 2
      (mem_Icc.mpr ⟨le_rfl, hu1⟩) _ hpoly
    refine ⟨mem_levelCells.mpr ⟨_, hpoly, c_idx.1, c_idx.2, rfl⟩, ?_⟩
    rw [← hfam2.1]
    exact subset_biUnion_of_mem _ (mem_range.mpr c_idx.2)
  | u + 1, huk, S, hS => by
    have ih := fun T hT ↦ ccSlicePolyad_props hFam hPW_mem hPW_inj ω u (by omega) T hT
    have hI_mem : S.image P_W ∈ P₁.parts.powersetCard (u + 3) := by
      refine mem_powersetCard.mpr ⟨fun A hA ↦ ?_, ?_⟩
      · rcases mem_image.mp hA with ⟨i, _, rfl⟩
        exact hPW_mem i
      · rw [card_image_of_injective S hPW_inj, (mem_powersetCard.mp hS).2]
    let invSub : (S.image P_W).powersetCard (u + 2) → Finset (Fin t) :=
      fun J ↦ S.filter fun i ↦ P_W i ∈ J.1
    have hinv_img : ∀ J : (S.image P_W).powersetCard (u + 2),
        (invSub J).image P_W = J.1 ∧ invSub J ∈ S.powersetCard (u + 2) := by
      intro J
      have hJsub : J.1 ⊆ S.image P_W := (mem_powersetCard.mp J.2).1
      have himg_eq : (invSub J).image P_W = J.1 := by
        ext A
        simp only [invSub, mem_image, mem_filter]
        refine ⟨fun ⟨_, ⟨_, hAJ⟩, hEq⟩ ↦ hEq ▸ hAJ, fun hAJ ↦ ?_⟩
        rcases mem_image.mp (hJsub hAJ) with ⟨i, hiS, rfl⟩
        exact ⟨i, ⟨hiS, hAJ⟩, rfl⟩
      have hcard_inv : #(invSub J) = u + 2 := by
        rw [← card_image_of_injective _ hPW_inj, himg_eq, (mem_powersetCard.mp J.2).2]
      exact ⟨himg_eq, mem_powersetCard.mpr ⟨filter_subset _ _, hcard_inv⟩⟩
    let choice : (S.image P_W).powersetCard (u + 2) → Finset (Finset W) :=
      fun J ↦ ccSliceCell P_W cell ω u (invSub J)
    have hbi_eq : ccSlicePolyad P_W cell ω (u + 1) S = univ.biUnion choice := by
      rw [ccSlicePolyad_succ]
      ext f
      simp only [choice, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨T, hTS, hfT⟩
        have hTJ_mem : T.image P_W ∈ (S.image P_W).powersetCard (u + 2) := by
          refine mem_powersetCard.mpr ⟨image_subset_image (mem_powersetCard.mp hTS).1, ?_⟩
          rw [card_image_of_injective T hPW_inj, (mem_powersetCard.mp hTS).2]
        have hinv_T : invSub ⟨T.image P_W, hTJ_mem⟩ = T := by
          ext i
          simp only [invSub, mem_filter, mem_image]
          refine ⟨fun ⟨_, ⟨i', hi'T, hEq⟩⟩ ↦ hPW_inj hEq ▸ hi'T,
            fun hiT ↦ ⟨(mem_powersetCard.mp hTS).1 hiT, ⟨i, hiT, rfl⟩⟩⟩
        exact ⟨⟨T.image P_W, hTJ_mem⟩, hinv_T.symm ▸ hfT⟩
      · rintro ⟨J, hfJ⟩
        exact ⟨invSub J, (hinv_img J).2, hfJ⟩
    have hchoice_mem : choice ∈ Fintype.piFinset fun J : (S.image P_W).powersetCard (u + 2) ↦
        (levelCells P₁ cell a (u + 2)).filter fun C ↦ C ⊆ partCrossEdges J.1 (u + 2) := by
      refine Fintype.mem_piFinset.mpr fun J ↦ mem_filter.mpr ?_
      obtain ⟨himgJ, hinvS⟩ := hinv_img J
      have hinv_univ : invSub J ∈ (univ : Finset (Fin t)).powersetCard (u + 2) :=
        mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hinvS).2⟩
      obtain ⟨_, hsub_u, hcell_fn⟩ := ih (invSub J) hinv_univ
      obtain ⟨hmem_lc, hsub_poly⟩ := hcell_fn (by omega)
      exact ⟨hmem_lc, himgJ ▸ hsub_poly.trans hsub_u⟩
    have hpoly : ccSlicePolyad P_W cell ω (u + 1) S ∈ polyads P₁ cell a (u + 2) := by
      rw [polyads_add_two]
      dsimp only
      refine mem_biUnion.mpr ⟨S.image P_W, hI_mem, mem_image.mpr ⟨choice, ?_, hbi_eq.symm⟩⟩
      exact hchoice_mem
    have hsub_top : polyadSupportedCliques P₁ (u + 3) (ccSlicePolyad P_W cell ω (u + 1) S) ⊆
        partCrossEdges (S.image P_W) (u + 3) := by
      obtain ⟨I', hI', hsubI'⟩ :=
        polyadSupportedCliques_subset_partCrossEdges (j := u + 3) (by omega) hpoly
      by_cases hne_cl : (polyadSupportedCliques P₁ (u + 3)
          (ccSlicePolyad P_W cell ω (u + 1) S)).Nonempty
      · obtain ⟨e₀, he₀⟩ := hne_cl
        have he₀_S : e₀ ∈ partCrossEdges (S.image P_W) (u + 3) := by
          rcases mem_polyadSupportedCliques.mp he₀ with ⟨heS, heC⟩
          rcases mem_supportedCliques.mp heS with ⟨heP, hesub⟩
          have hecard : #e₀ = u + 3 := (mem_powersetCard.mp heP).2
          have hve : e₀ ⊆ (S.image P_W).biUnion id := by
            intro w hw
            have hne_er : (e₀.erase w).Nonempty := by
              rw [← card_pos, card_erase_of_mem hw, hecard]
              omega
            obtain ⟨z, hz⟩ := hne_er
            have hf : e₀.erase z ∈ e₀.powersetCard (u + 2) := by
              refine mem_powersetCard.mpr ⟨erase_subset z e₀, ?_⟩
              rw [card_erase_of_mem (mem_erase.mp hz).2, hecard]
              omega
            have hf_poly := hesub hf
            rw [hbi_eq] at hf_poly
            rcases mem_biUnion.mp hf_poly with ⟨J, _, hfJ⟩
            have hsubJ := (mem_filter.mp (Fintype.mem_piFinset.mp hchoice_mem J)).2 hfJ
            have hw_f : w ∈ e₀.erase z := mem_erase.mpr ⟨(mem_erase.mp hz).1.symm, hw⟩
            have hw_J := (mem_powersetCard.mp (mem_partCrossEdges.mp hsubJ).1).1 hw_f
            rcases mem_biUnion.mp hw_J with ⟨A, hAJ, hwA⟩
            exact mem_biUnion.mpr ⟨A, (mem_powersetCard.mp J.2).1 hAJ, hwA⟩
          have hparts_sub : partsOfEdge P₁ e₀ ⊆ S.image P_W := by
            intro A hA
            rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨w, hw⟩⟩
            rcases mem_biUnion.mp (hve (mem_inter.mp hw).1) with ⟨B, hBI, hwB⟩
            have hAB := P₁.eq_of_mem_parts hAP ((mem_powersetCard.mp hI_mem).1 hBI)
              (mem_inter.mp hw).2 hwB
            rwa [hAB]
          have hpe := mem_partCrossEdges_partsOfEdge heC
          have hpeq : partsOfEdge P₁ e₀ = S.image P_W :=
            eq_of_subset_of_card_le hparts_sub
              (by rw [(mem_powersetCard.mp hpe.1).2, (mem_powersetCard.mp hI_mem).2])
          exact hpeq ▸ hpe.2
        have hI'_eq : I' = S.image P_W := by
          by_contra hne_I
          exact Finset.disjoint_left.mp
            (partCrossEdges_disjoint (mem_powersetCard.mp hI').1
              (mem_powersetCard.mp hI_mem).1 hne_I (u + 3))
            (hsubI' he₀) he₀_S
        exact hI'_eq ▸ hsubI'
      · rw [not_nonempty_iff_eq_empty.mp hne_cl]
        exact empty_subset _
    refine ⟨hpoly, hsub_top, fun hu1 ↦ ?_⟩
    rw [ccSliceCell_eq_of_mem P_W cell ω (u + 1) hu1 hS]
    set c_idx := (ω ⟨⟨u + 3, mem_Icc.mpr ⟨by omega, hu1⟩⟩, ⟨S, hS⟩⟩)
    have hfam_u := (isPolyadicPartitionFamily_iff.mp hFam).2.2.2.2 (u + 3)
      (mem_Icc.mpr ⟨by omega, hu1⟩) _ hpoly
    refine ⟨mem_levelCells.mpr ⟨_, hpoly, c_idx.1, c_idx.2, rfl⟩, ?_⟩
    rw [← hfam_u.1]
    exact subset_biUnion_of_mem _ (mem_range.mpr c_idx.2)

/-- Level-`j` face finset of the `(k - 1)`-skeleton slice complex determined by `ω`. -/
def ccSliceBaseFaces {k t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (P_W : Fin t → Finset W) (cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W))
    {a : ℕ → ℕ} (ω : CCSliceOmega k t a) : ℕ → Finset (Finset W)
  | 0 => {∅}
  | 1 => (univ : Finset W).powersetCard 1
  | u + 2 => ((univ : Finset (Fin t)).powersetCard (u + 2)).biUnion (ccSliceCell P_W cell ω u)

/-- The `(k - 1)`-skeleton partite hypergraph complex formed by a slice cell selector `ω`. -/
def ccSliceBaseComplex {k t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (ω : CCSliceOmega k t a) :
    HypergraphComplex (k - 1) W where
  faces j _ := ccSliceBaseFaces P_W cell ω j
  face_card j hj f hf := by
    cases j with
    | zero => exact card_eq_zero.mpr (mem_singleton.mp hf)
    | succ n =>
      cases n with
      | zero => exact (mem_powersetCard.mp hf).2
      | succ u =>
        rcases mem_biUnion.mp hf with ⟨S, hS, hfS⟩
        have hprops := (ccSlicePolyad_props hFam hPW_mem hPW_inj ω u (by omega) S hS).2.2 hj
        exact (mem_powersetCard.mp (mem_supportedCliques.mp
          (mem_polyadSupportedCliques.mp (hprops.2 hfS)).1).1).2
  down_closed j hj f hf g hgf _ := by
    have hcard_f : #f = j := by
      cases j with
      | zero => exact card_eq_zero.mpr (mem_singleton.mp hf)
      | succ n =>
        cases n with
        | zero => exact (mem_powersetCard.mp hf).2
        | succ u =>
          rcases mem_biUnion.mp hf with ⟨S, hS, hfS⟩
          have hprops := (ccSlicePolyad_props hFam hPW_mem hPW_inj ω u (by omega) S hS).2.2 hj
          exact (mem_powersetCard.mp (mem_supportedCliques.mp
            (mem_polyadSupportedCliques.mp (hprops.2 hfS)).1).1).2
    have hstep : ∀ {u : ℕ} (hu : u + 3 ≤ k - 1) {e : Finset W},
        e ∈ ccSliceBaseFaces P_W cell ω (u + 3) → ∀ {e' : Finset W}, e' ∈ e.powersetCard (u + 2) →
          e' ∈ ccSliceBaseFaces P_W cell ω (u + 2) := by
      intro u hu e he e' he'
      rcases mem_biUnion.mp he with ⟨S, hS, heS⟩
      have hprops := (ccSlicePolyad_props hFam hPW_mem hPW_inj ω (u + 1) (by omega) S hS).2.2 hu
      have he'_poly := (mem_supportedCliques.mp
        (mem_polyadSupportedCliques.mp (hprops.2 heS)).1).2 he'
      rw [ccSlicePolyad_succ] at he'_poly
      rcases mem_biUnion.mp he'_poly with ⟨T, hTS, he'T⟩
      exact mem_biUnion.mpr
        ⟨T, mem_powersetCard.mpr ⟨subset_univ T, (mem_powersetCard.mp hTS).2⟩, he'T⟩
    have haux : ∀ (d j' : ℕ) (hj' : j' ≤ k - 1) (e : Finset W),
        e ∈ ccSliceBaseFaces P_W cell ω j' → #e = j' → g ⊆ e → j' - #g = d →
          g ∈ ccSliceBaseFaces P_W cell ω #g := by
      intro d
      induction d with
      | zero =>
        intro j' _ e he hec hge hsub0
        have hge_len : #e ≤ #g := by omega
        have hEq : g = e := eq_of_subset_of_card_le hge hge_len
        rw [hEq, hec]
        exact he
      | succ d ih =>
        intro j' hj' e he hec hge hsubd
        rcases Nat.eq_zero_or_pos #g with hg0 | hg_pos
        · rw [hg0, card_eq_zero.mp hg0]
          exact mem_singleton_self ∅
        · by_cases hg1 : #g = 1
          · rw [hg1]
            exact mem_powersetCard.mpr ⟨subset_univ g, hg1⟩
          · obtain ⟨u, rfl⟩ : ∃ u, j' = u + 3 := ⟨j' - 3, by omega⟩
            have hne_sdiff : (e \ g).Nonempty := by
              rw [← card_pos, card_sdiff_of_subset hge, hec]
              omega
            obtain ⟨w, hw⟩ := hne_sdiff
            have hwe : w ∈ e := (mem_sdiff.mp hw).1
            have hwg : w ∉ g := (mem_sdiff.mp hw).2
            let e' := e.erase w
            have he'_card : #e' = u + 2 := by
              rw [card_erase_of_mem hwe, hec]
              omega
            have hge' : g ⊆ e' := fun x hxg ↦
              mem_erase.mpr ⟨fun hEq ↦ hwg (hEq ▸ hxg), hge hxg⟩
            have he'_mem : e' ∈ ccSliceBaseFaces P_W cell ω (u + 2) :=
              hstep hj' he (mem_powersetCard.mpr ⟨erase_subset w e, he'_card⟩)
            exact ih (u + 2) (by omega) e' he'_mem he'_card hge' (by omega)
    exact haux (j - #g) j hj f hf hcard_f hgf rfl
  empty_mem := mem_singleton_self ∅

/-- Identification of `partiteCliques P_W S Q_gen` in `ccSliceBaseComplex` with
`polyadSupportedCliques P₁ j (Q_gen ∩ ccSlicePolyad P_W cell ω (j - 2) S)`. -/
lemma partiteCliques_ccSliceBase_eq {k t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (ω : CCSliceOmega k t a)
    {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k)
    {S : Finset (Fin t)} (hS : S ∈ (univ : Finset (Fin t)).powersetCard j)
    {Q_gen : Finset (Finset W)}
    (hQ : Q_gen ⊆ (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).faces (j - 1) (by omega)) :
    partiteCliques P_W S Q_gen =
      polyadSupportedCliques P₁ j (Q_gen ∩ ccSlicePolyad P_W cell ω (j - 2) S) := by
  have hSc : #S = j := (mem_powersetCard.mp hS).2
  have hIS_sub : S.image P_W ⊆ P₁.parts := by
    intro A hA
    rcases mem_image.mp hA with ⟨i, _, rfl⟩
    exact hPW_mem i
  have hpce_iff : ∀ e : Finset W,
      e ∈ partCrossEdges (S.image P_W) j ↔
        e ∈ (S.biUnion P_W).powersetCard #S ∧ ∀ i ∈ S, #(e ∩ P_W i) = 1 := by
    intro e
    rw [mem_partCrossEdges, ccBiUnion_image_eq_biUnion, hSc]
    refine and_congr_right fun _ ↦ ?_
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  obtain ⟨u, rfl⟩ : ∃ u, j = u + 2 := ⟨j - 2, by omega⟩
  cases u with
  | zero =>
    have hI_mem : S.image P_W ∈ P₁.parts.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨hIS_sub, ?_⟩
      rw [card_image_of_injective S hPW_inj, hSc]
    ext e
    rw [mem_partiteCliques, ← and_assoc, ← hpce_iff e]
    constructor
    · rintro ⟨hep, hsubQ⟩
      refine mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ e, (mem_powersetCard.mp
          (mem_partCrossEdges.mp hep).1).2⟩,
          fun f hf ↦ mem_inter.mpr ⟨hsubQ (by rwa [hSc]), ?_⟩⟩,
        partCrossEdges_subset_crossEdges hIS_sub 2 hep⟩
      rw [ccSlicePolyad_zero]
      have heS : e ⊆ S.biUnion P_W := by
        rw [← ccBiUnion_image_eq_biUnion]
        exact (mem_powersetCard.mp (mem_partCrossEdges.mp hep).1).1
      exact mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hf).1.trans heS, (mem_powersetCard.mp hf).2⟩
    · intro he
      have he_p : e ∈ polyadSupportedCliques P₁ 2 (ccSlicePolyad P_W cell ω 0 S) :=
        polyadSupportedCliques_mono inter_subset_right he
      rw [ccSlicePolyad_zero, ← ccBiUnion_image_eq_biUnion,
        polyadSupportedCliques_two_eq_partCrossEdges hI_mem] at he_p
      refine ⟨he_p, fun f hf ↦ ?_⟩
      rw [hSc] at hf
      exact (mem_inter.mp ((mem_supportedCliques.mp
        (mem_polyadSupportedCliques.mp he).1).2 hf)).1
  | succ m =>
    have hprops_S := ccSlicePolyad_props hFam hPW_mem hPW_inj ω (m + 1) hjk S hS
    ext e
    rw [mem_partiteCliques, ← and_assoc, ← hpce_iff e]
    constructor
    · rintro ⟨hep, hsubQ⟩
      refine mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ e, (mem_powersetCard.mp
          (mem_partCrossEdges.mp hep).1).2⟩, fun f hf ↦ mem_inter.mpr ⟨?_, ?_⟩⟩,
        partCrossEdges_subset_crossEdges hIS_sub (m + 3) hep⟩
      · exact hsubQ (by rwa [hSc])
      · have hf_faces : f ∈ ccSliceBaseFaces P_W cell ω (m + 2) :=
          hQ (hsubQ (by rwa [hSc]))
        rcases mem_biUnion.mp hf_faces with ⟨T', hT', hfT'⟩
        have hprops_T' := (ccSlicePolyad_props hFam hPW_mem hPW_inj ω m (by omega) T' hT')
        have hf_pce' : f ∈ partCrossEdges (T'.image P_W) (m + 2) :=
          hprops_T'.2.1 ((hprops_T'.2.2 (by omega)).2 hfT')
        obtain ⟨J, hJ, hfJ_eq⟩ := exists_subset_parts_of_mem_powersetCard hIS_sub hep hf
        have hJc : #J = m + 2 := by
          have hJcard := (mem_powersetCard.mp hJ).2
          omega
        have hf_pceJ : f ∈ partCrossEdges J (m + 2) := by
          rw [hfJ_eq]
          simpa only [hJc] using
            inter_biUnion_mem_partCrossEdges hIS_sub (mem_powersetCard.mp hJ).1 hep
        have hJ_eq : T'.image P_W = J := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (partCrossEdges_disjoint
              (by
                intro A hA
                rcases mem_image.mp hA with ⟨i, _, rfl⟩
                exact hPW_mem i)
              ((mem_powersetCard.mp hJ).1.trans hIS_sub) hne (m + 2))
            hf_pce' hf_pceJ
        have hT'_sub : T' ⊆ S := by
          intro i hiT'
          have hmemJ : P_W i ∈ S.image P_W :=
            (mem_powersetCard.mp hJ).1 (hJ_eq ▸ mem_image_of_mem P_W hiT')
          rcases mem_image.mp hmemJ with ⟨i', hi'S, hEq⟩
          exact hPW_inj hEq ▸ hi'S
        rw [show m + 1 + 2 - 2 = m + 1 from rfl, ccSlicePolyad_succ]
        exact mem_biUnion.mpr ⟨T', mem_powersetCard.mpr ⟨hT'_sub, (mem_powersetCard.mp hT').2⟩,
          hfT'⟩
    · intro he
      have he_p : e ∈ polyadSupportedCliques P₁ (m + 3) (ccSlicePolyad P_W cell ω (m + 1) S) :=
        polyadSupportedCliques_mono inter_subset_right he
      refine ⟨hprops_S.2.1 he_p, fun f hf ↦ ?_⟩
      rw [hSc] at hf
      exact (mem_inter.mp ((mem_supportedCliques.mp
        (mem_polyadSupportedCliques.mp he).1).2 hf)).1

/-- Every `(j - 1)`-level slice polyad `ccSlicePolyad P_W cell ω (j - 2) S` (`2 ≤ j ≤ k`) is
contained in the `(j - 1)`-faces of `ccSliceBaseComplex`. -/
lemma ccSlicePolyad_subset_baseFaces {k t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (ω : CCSliceOmega k t a)
    {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k) (S : Finset (Fin t)) :
    ccSlicePolyad P_W cell ω (j - 2) S ⊆
      (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).faces (j - 1) (by omega) := by
  obtain ⟨u, rfl⟩ : ∃ u, j = u + 2 := ⟨j - 2, by omega⟩
  cases u with
  | zero =>
    exact powersetCard_mono (subset_univ _)
  | succ m =>
    intro f hf
    rw [show m + 1 + 2 - 2 = m + 1 from rfl, ccSlicePolyad_succ] at hf
    rcases mem_biUnion.mp hf with ⟨T, hTS, hfT⟩
    exact mem_biUnion.mpr
      ⟨T, mem_powersetCard.mpr ⟨subset_univ T, (mem_powersetCard.mp hTS).2⟩, hfT⟩

/-- `ccSliceBaseComplex` is a `t`-partite `(k - 1)`-complex on `P_W`. -/
lemma isPartiteComplex_ccSliceBase {k t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (hPW_bi : univ.biUnion P_W = (univ : Finset W))
    (ω : CCSliceOmega k t a) :
    (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).IsPartiteComplex P_W := by
  have hPW_disj : Pairwise fun i i' : Fin t ↦ Disjoint (P_W i) (P_W i') :=
    fun i i' hne ↦ P₁.disjoint (hPW_mem i) (hPW_mem i') (fun h ↦ hne (hPW_inj h))
  refine isPartiteComplex_iff.mpr ⟨hPW_disj, fun j hj f hf ↦ ?_, fun _ ↦ ?_⟩
  · refine ⟨hPW_bi.symm ▸ subset_univ f, fun i ↦ ?_⟩
    cases j with
    | zero =>
      change f ∈ ({∅} : Finset (Finset W)) at hf
      rw [mem_singleton.mp hf, empty_inter, card_empty]
      omega
    | succ n =>
      cases n with
      | zero =>
        exact (card_le_card inter_subset_left).trans (mem_powersetCard.mp hf).2.le
      | succ u =>
        rcases mem_biUnion.mp hf with ⟨S, hS, hfS⟩
        have hprops := (ccSlicePolyad_props hFam hPW_mem hPW_inj ω u (by omega) S hS).2.2 hj
        have hcr := (mem_polyadSupportedCliques.mp (hprops.2 hfS)).2
        exact (mem_crossEdges.mp hcr).2 (P_W i) (hPW_mem i)
  · rw [hPW_bi]
    rfl

/-- Lower-level `(δF j a, 1 / a j, 1)`-regularity of `ccSliceBaseComplex` on every `j`-element
cluster subset `S` (`2 ≤ j ≤ k - 1`). -/
lemma isPartitePolyadicRegular_ccSliceBase {k t : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {δF : ℕ → (ℕ → ℕ) → ℝ}
    (hcell_reg : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (ω : CCSliceOmega k t a)
    {j : ℕ} (hj : j ∈ Icc 2 (k - 1)) {S : Finset (Fin t)}
    (hS : S ∈ (univ : Finset (Fin t)).powersetCard j) (hSk : #S ≤ k - 1) :
    (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).IsPartitePolyadicRegular P_W S hSk
      (δF j a) (1 / (a j : ℝ)) 1 := by
  obtain ⟨hj2, hjk1⟩ := mem_Icc.mp hj
  have hSc : #S = j := (mem_powersetCard.mp hS).2
  obtain ⟨u, rfl⟩ : ∃ u, j = u + 2 := ⟨j - 2, by omega⟩
  let J_base := ccSliceBaseComplex hFam hPW_mem hPW_inj ω
  let Phat_S := ccSlicePolyad P_W cell ω u S
  have hprops := ccSlicePolyad_props hFam hPW_mem hPW_inj ω u (by omega) S hS
  let c_idx := ω ⟨⟨u + 2, hj⟩, ⟨S, hS⟩⟩
  have hreg_poly := hcell_reg (u + 2) hj Phat_S hprops.1 c_idx.1 c_idx.2
  rw [isPolyadRegular_iff] at hreg_poly
  rw [isPartitePolyadicRegular_iff]
  intro Qtup hQtup hUpos hUge
  have hQtup_j : ∀ s, Qtup s ⊆ J_base.faces (u + 1) (by omega) := by
    intro s
    have hqs := hQtup s
    rwa [PolyadicCounting.faces_eq_of_eq (ccSliceBaseComplex hFam hPW_mem hPW_inj ω)
      (hb := by omega) (by omega : #S - 1 = u + 1)] at hqs
  let Qtup_P : Fin 1 → Finset (Finset W) := fun s ↦ Qtup s ∩ Phat_S
  have hQtup_P_sub : ∀ s, Qtup_P s ⊆ Phat_S := fun _ ↦ inter_subset_right
  have hU_eq : (univ.biUnion fun s ↦ partiteCliques P_W S (Qtup s)) =
      (univ.biUnion fun s ↦ polyadSupportedCliques P₁ (u + 2) (Qtup_P s)) :=
    biUnion_congr rfl fun s _ ↦
      partiteCliques_ccSliceBase_eq hFam hPW_mem hPW_inj ω hj2 (by omega) hS (hQtup_j s)
  have hK_eq : J_base.partiteSupportedCliques P_W S hSk =
      polyadSupportedCliques P₁ (u + 2) Phat_S := by
    have h1 : J_base.partiteSupportedCliques P_W S hSk =
        partiteCliques P_W S (J_base.faces (u + 2 - 1) (by omega)) := by
      ext e
      rw [mem_partiteSupportedCliques, mem_partiteCliques,
        PolyadicCounting.faces_eq_of_eq J_base (hb := by omega) (by omega : #S - 1 = u + 2 - 1)]
    rw [h1]
    dsimp only [J_base, Phat_S]
    rw [partiteCliques_ccSliceBase_eq hFam hPW_mem hPW_inj ω hj2 (by omega) hS Subset.rfl,
      inter_eq_right.mpr (ccSlicePolyad_subset_baseFaces hFam hPW_mem hPW_inj ω hj2 (by omega) S),
      show u + 2 - 2 = u by omega]
  have hnum_eq : J_base.faces #S hSk ∩ (univ.biUnion fun s ↦ partiteCliques P_W S (Qtup s)) =
      cell (u + 2) Phat_S c_idx.1 ∩
        (univ.biUnion fun s ↦ polyadSupportedCliques P₁ (u + 2) (Qtup_P s)) := by
    rw [PolyadicCounting.faces_eq_of_eq J_base (hb := hjk1) hSc, hU_eq]
    dsimp only [J_base, ccSliceBaseComplex, Phat_S, c_idx]
    have hcell_eq := ccSliceCell_eq_of_mem P_W cell ω u hjk1 hS
    rw [← hcell_eq]
    ext e
    simp only [ccSliceBaseFaces, mem_inter, mem_biUnion]
    constructor
    · rintro ⟨⟨S', hS', heS'⟩, heU⟩
      refine ⟨?_, heU⟩
      rcases heU with ⟨s, _, hes⟩
      have he_pS : e ∈ partCrossEdges (S.image P_W) (u + 2) :=
        hprops.2.1 (polyadSupportedCliques_mono (hQtup_P_sub s) hes)
      have hprops' := ccSlicePolyad_props hFam hPW_mem hPW_inj ω u (by omega) S' hS'
      have he_pS' : e ∈ partCrossEdges (S'.image P_W) (u + 2) :=
        hprops'.2.1 ((hprops'.2.2 hjk1).2 heS')
      have hsub1 : S'.image P_W ⊆ P₁.parts := by
        intro A hA
        rcases mem_image.mp hA with ⟨i, _, rfl⟩
        exact hPW_mem i
      have hsub2 : S.image P_W ⊆ P₁.parts := by
        intro A hA
        rcases mem_image.mp hA with ⟨i, _, rfl⟩
        exact hPW_mem i
      have hIS_eq : S'.image P_W = S.image P_W := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (partCrossEdges_disjoint hsub1 hsub2 hne (u + 2)) he_pS' he_pS
      have hS_eq : S' = S := by
        ext i
        have h1 : P_W i ∈ S'.image P_W ↔ P_W i ∈ S.image P_W := by rw [hIS_eq]
        simpa only [mem_image, hPW_inj.eq_iff, exists_eq_right] using h1
      exact hS_eq ▸ heS'
    · rintro ⟨heC, heU⟩
      exact ⟨⟨S, hS, heC⟩, heU⟩
  rw [hnum_eq, hU_eq]
  rw [hK_eq, hU_eq] at hUge
  exact hreg_poly Qtup_P hQtup_P_sub (hU_eq ▸ hUpos) hUge

/-- Extension of `ccSliceBaseComplex` to a `k`-complex whose `k`-faces are all colour-`b` cross
hyperedges supported on the `(k - 1)`-faces of `ccSliceBaseComplex`. -/
def ccExtendSliceComplex {k t : ℕ} (hk : 3 ≤ k) {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (ω : CCSliceOmega k t a)
    (c' : Finset W → Bool) (b : Bool) : HypergraphComplex k W where
  faces j _ :=
    if hlt : j ≤ k - 1 then
      (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).faces j hlt
    else
      (((complete k W).colorClass c' b).edges ∩ crossEdges P₁ k).filter fun e ↦
        e.powersetCard (k - 1) ⊆ (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).faces (k - 1) le_rfl
  face_card j hj f hf := by
    split_ifs at hf with hlt
    · exact (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).face_card j hlt f hf
    · have hj_eq : j = k := by omega
      subst hj_eq
      exact (mem_powersetCard.mp (mem_crossEdges.mp (mem_inter.mp (mem_filter.mp hf).1).2).1).2
  down_closed j hj f hf g hgf hgk := by
    set J_base := ccSliceBaseComplex hFam hPW_mem hPW_inj ω
    by_cases hj_lt : j ≤ k - 1
    · simp only [hj_lt, ↓reduceDIte] at hf
      have hg_lt : #g ≤ k - 1 := (card_le_card hgf).trans
        ((J_base.face_card j hj_lt f hf).le.trans hj_lt)
      simp only [hg_lt, ↓reduceDIte]
      exact J_base.down_closed j hj_lt f hf g hgf hg_lt
    · simp only [hj_lt, ↓reduceDIte] at hf
      have hcard_f : #f = k :=
        (mem_powersetCard.mp (mem_crossEdges.mp (mem_inter.mp (mem_filter.mp hf).1).2).1).2
      by_cases hg_lt : #g ≤ k - 1
      · simp only [hg_lt, ↓reduceDIte]
        have hne_sdiff : (f \ g).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset hgf, hcard_f]
          omega
        obtain ⟨w, hw⟩ := hne_sdiff
        have hwf : w ∈ f := (mem_sdiff.mp hw).1
        have hwg : w ∉ g := (mem_sdiff.mp hw).2
        let f' := f.erase w
        have hf'_mem : f' ∈ f.powersetCard (k - 1) :=
          mem_powersetCard.mpr ⟨erase_subset w f, by rw [card_erase_of_mem hwf, hcard_f]⟩
        have hf'_face : f' ∈ J_base.faces (k - 1) le_rfl := (mem_filter.mp hf).2 hf'_mem
        have hgf' : g ⊆ f' := fun x hxg ↦ mem_erase.mpr ⟨fun hEq ↦ hwg (hEq ▸ hxg), hgf hxg⟩
        exact J_base.down_closed (k - 1) le_rfl f' hf'_face g hgf' hg_lt
      · simp only [hg_lt, ↓reduceDIte]
        have hgf_eq : g = f := eq_of_subset_of_card_le hgf (by omega)
        exact hgf_eq ▸ hf
  empty_mem := by
    have h0 : 0 ≤ k - 1 := by omega
    simp only [h0, ↓reduceDIte]
    exact (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).empty_mem

/-- Level-`j` face finset of `ccExtendSliceComplex`. -/
@[grind =] lemma faces_ccExtendSliceComplex {k t : ℕ} (hk : 3 ≤ k)
    {W : Type*} [Fintype W] [DecidableEq W]
    {a : ℕ → ℕ} {P₁ : Finpartition (univ : Finset W)}
    {cell : ℕ → Finset (Finset W) → ℕ → Finset (Finset W)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    {P_W : Fin t → Finset W} (hPW_mem : ∀ i : Fin t, P_W i ∈ P₁.parts)
    (hPW_inj : Function.Injective P_W) (ω : CCSliceOmega k t a)
    (c' : Finset W → Bool) (b : Bool) (j : ℕ) (hj : j ≤ k) :
    (ccExtendSliceComplex hk hFam hPW_mem hPW_inj ω c' b).faces j hj =
      if hlt : j ≤ k - 1 then
        (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).faces j hlt
      else
        (((complete k W).colorClass c' b).edges ∩ crossEdges P₁ k).filter fun e ↦
          e.powersetCard (k - 1) ⊆
            (ccSliceBaseComplex hFam hPW_mem hPW_inj ω).faces (k - 1) le_rfl :=
  rfl

/-- Pushforward of a `k`-complex `J` on `W` along an injective vertex embedding `emb : W ↪ V`. -/
def ccImageComplex {k : ℕ} {W V : Type*} [DecidableEq V]
    (J : HypergraphComplex k W) (emb : W ↪ V) : HypergraphComplex k V where
  faces j hj := (J.faces j hj).image (fun f ↦ f.image emb)
  face_card j hj g hg := by
    rcases mem_image.mp hg with ⟨f, hf, rfl⟩
    rw [card_image_of_injective f emb.injective]
    exact J.face_card j hj f hf
  down_closed j hj g hg h hhg hhk := by
    classical
    rcases mem_image.mp hg with ⟨f, hf, rfl⟩
    let f' := f.filter fun w ↦ emb w ∈ h
    have hf'_img : f'.image emb = h := by
      ext v
      simp only [f', mem_image, mem_filter]
      refine ⟨fun ⟨_, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv, fun hv ↦ ?_⟩
      rcases mem_image.mp (hhg hv) with ⟨w, hwf, rfl⟩
      exact ⟨w, ⟨hwf, hv⟩, rfl⟩
    have hf'_card : #f' = #h := by
      rw [← hf'_img, card_image_of_injective f' emb.injective]
    have hf'_mem : f' ∈ J.faces #f' (hf'_card ▸ hhk) :=
      J.down_closed j hj f hf f' (filter_subset _ _) (hf'_card ▸ hhk)
    rw [PolyadicCounting.faces_eq_of_eq J (hb := hhk) hf'_card] at hf'_mem
    exact mem_image.mpr ⟨f', hf'_mem, hf'_img⟩
  empty_mem := mem_image.mpr ⟨∅, J.empty_mem, image_empty emb⟩

/-- Level-`j` face finset of `ccImageComplex J emb`. -/
@[simp, grind =] lemma faces_ccImageComplex {k : ℕ} {W V : Type*} [DecidableEq V]
    (J : HypergraphComplex k W) (emb : W ↪ V) (j : ℕ) (hj : j ≤ k) :
    (ccImageComplex J emb).faces j hj = (J.faces j hj).image (fun f ↦ f.image emb) :=
  rfl

/-- Pushing a `t`-partite `k`-complex `(J, P_W)` forward along `emb : W ↪ V` yields a `t`-partite
`k`-complex on `fun i ↦ (P_W i).image emb`. -/
lemma isPartiteComplex_ccImageComplex {k t : ℕ} {W V : Type*} [DecidableEq W]
    [DecidableEq V] {J : HypergraphComplex k W} {P_W : Fin t → Finset W}
    (hJ : J.IsPartiteComplex P_W) (emb : W ↪ V) :
    (ccImageComplex J emb).IsPartiteComplex (fun i ↦ (P_W i).image emb) := by
  obtain ⟨hdisj, hfaces, h1⟩ := isPartiteComplex_iff.mp hJ
  have hP_disj : Pairwise fun i i' : Fin t ↦
      Disjoint ((P_W i).image emb) ((P_W i').image emb) := by
    intro i i' hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases mem_image.mp hv1 with ⟨w1, hw1, rfl⟩
    rcases mem_image.mp hv2 with ⟨w2, hw2, hEq⟩
    exact Finset.disjoint_left.mp (hdisj hne) hw1 (emb.injective hEq ▸ hw2)
  have hbi_eq : (univ.biUnion fun i ↦ (P_W i).image emb) = (univ.biUnion P_W).image emb := by
    rw [biUnion_image]
  refine isPartiteComplex_iff.mpr ⟨hP_disj, fun j hj g hg ↦ ?_, fun hk1 ↦ ?_⟩
  · rcases mem_image.mp hg with ⟨f, hf, rfl⟩
    obtain ⟨hfsub, hfcross⟩ := hfaces j hj f hf
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hbi_eq]
      exact image_subset_image hfsub
    · have hinter : f.image emb ∩ (P_W i).image emb = (f ∩ P_W i).image emb :=
        (image_inter f (P_W i) emb.injective).symm
      rw [hinter, card_image_of_injective _ emb.injective]
      exact hfcross i
  · change (J.faces 1 hk1).image (fun f ↦ f.image emb) = _
    rw [h1 hk1, hbi_eq]
    ext g
    simp only [mem_image, mem_powersetCard]
    constructor
    · rintro ⟨f, ⟨hfsub, hf1⟩, rfl⟩
      exact ⟨image_subset_image hfsub, by rw [card_image_of_injective f emb.injective, hf1]⟩
    · rintro ⟨hgsub, hg1⟩
      obtain ⟨v, rfl⟩ := card_eq_one.mp hg1
      rcases mem_image.mp (hgsub (mem_singleton_self v)) with ⟨w, hw, rfl⟩
      exact ⟨{w}, ⟨singleton_subset_iff.mpr hw, card_singleton w⟩, image_singleton emb w⟩

private lemma partiteCliques_image_emb {t : ℕ} {W V : Type*} [DecidableEq W] [DecidableEq V]
    (P_W : Fin t → Finset W) (emb : W ↪ V) (S : Finset (Fin t)) (G : Finset (Finset W)) :
    partiteCliques (fun i ↦ (P_W i).image emb) S (G.image fun f ↦ f.image emb) =
      (partiteCliques P_W S G).image (fun e ↦ e.image emb) := by
  have himg_inj : Function.Injective (fun f : Finset W ↦ f.image emb) :=
    image_injective emb.injective
  have hbi_S : (S.biUnion fun i ↦ (P_W i).image emb) = (S.biUnion P_W).image emb := by
    rw [biUnion_image]
  ext g
  simp only [mem_partiteCliques, mem_image]
  constructor
  · rintro ⟨hgp, hcross, hsub⟩
    rcases mem_powersetCard.mp hgp with ⟨hgsub, hgcard⟩
    rw [hbi_S] at hgsub
    let e := (S.biUnion P_W).filter fun w ↦ emb w ∈ g
    have he_img : e.image emb = g := by
      ext v
      simp only [e, mem_image, mem_filter]
      refine ⟨fun ⟨_, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv, fun hv ↦ ?_⟩
      rcases mem_image.mp (hgsub hv) with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨hw, hv⟩, rfl⟩
    have he_card : #e = #S := by
      rw [← card_image_of_injective e emb.injective, he_img, hgcard]
    refine ⟨e, ⟨mem_powersetCard.mpr ⟨filter_subset _ _, he_card⟩, fun i hi ↦ ?_,
      fun f hf ↦ ?_⟩, he_img⟩
    · have hinter : (e ∩ P_W i).image emb = g ∩ (P_W i).image emb := by
        rw [image_inter e (P_W i) emb.injective, he_img]
      rw [← card_image_of_injective _ emb.injective, hinter, hcross i hi]
    · rcases mem_powersetCard.mp hf with ⟨hfe, hfcard⟩
      have hfim : f.image emb ∈ g.powersetCard (#S - 1) :=
        mem_powersetCard.mpr ⟨he_img ▸ image_subset_image hfe,
          by rw [card_image_of_injective f emb.injective, hfcard]⟩
      rcases mem_image.mp (hsub hfim) with ⟨f', hf'G, hf'eq⟩
      exact himg_inj hf'eq ▸ hf'G
  · rintro ⟨e, ⟨hep, hcross, hsub⟩, rfl⟩
    rcases mem_powersetCard.mp hep with ⟨hesub, hecard⟩
    refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, fun i hi ↦ ?_, fun h hh ↦ ?_⟩
    · rw [hbi_S]
      exact image_subset_image hesub
    · rw [card_image_of_injective e emb.injective, hecard]
    · rw [← image_inter e (P_W i) emb.injective, card_image_of_injective _ emb.injective,
        hcross i hi]
    · rcases mem_powersetCard.mp hh with ⟨hhe, hhcard⟩
      let f := e.filter fun w ↦ emb w ∈ h
      have hf_img : f.image emb = h := by
        ext v
        simp only [f, mem_image, mem_filter]
        refine ⟨fun ⟨_, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv, fun hv ↦ ?_⟩
        rcases mem_image.mp (hhe hv) with ⟨w, hwe, rfl⟩
        exact ⟨w, ⟨hwe, hv⟩, rfl⟩
      have hf_card : #f = #S - 1 := by
        rw [← card_image_of_injective f emb.injective, hf_img, hhcard]
      exact mem_image.mpr ⟨f, hsub (mem_powersetCard.mpr ⟨filter_subset _ _, hf_card⟩), hf_img⟩

/-- Pushing a `(δ, d, r)`-regular partite polyad forward along `emb : W ↪ V` preserves
`IsPartitePolyadicRegular` with identical parameters `(δ, d, r)`. -/
lemma isPartitePolyadicRegular_ccImageComplex {k t : ℕ} {W V : Type*} [DecidableEq W]
    [DecidableEq V] {J : HypergraphComplex k W} {P_W : Fin t → Finset W}
    {S : Finset (Fin t)} {hSk : #S ≤ k} {δ d : ℝ} {r : ℕ}
    (hreg : J.IsPartitePolyadicRegular P_W S hSk δ d r) (emb : W ↪ V) :
    (ccImageComplex J emb).IsPartitePolyadicRegular (fun i ↦ (P_W i).image emb) S hSk δ d r := by
  classical
  have himg_inj : Function.Injective (fun f : Finset W ↦ f.image emb) :=
    image_injective emb.injective
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  intro Qtup hQtup hUpos hUge
  let Qtup_W : Fin r → Finset (Finset W) := fun s ↦
    (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hSk)).filter fun f ↦ f.image emb ∈ Qtup s
  have hQW_sub : ∀ s, Qtup_W s ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hSk) :=
    fun _ ↦ filter_subset _ _
  have hQW_img : ∀ s, (Qtup_W s).image (fun f ↦ f.image emb) = Qtup s := by
    intro s
    ext g
    simp only [Qtup_W, mem_image, mem_filter]
    refine ⟨fun ⟨_, ⟨_, hg⟩, hEq⟩ ↦ hEq ▸ hg, fun hg ↦ ?_⟩
    rcases mem_image.mp (hQtup s hg) with ⟨f, hfJ, rfl⟩
    exact ⟨f, ⟨hfJ, hg⟩, rfl⟩
  set U_V := univ.biUnion fun s ↦ partiteCliques (fun i ↦ (P_W i).image emb) S (Qtup s)
  set U_W := univ.biUnion fun s ↦ partiteCliques P_W S (Qtup_W s)
  have hU_img : U_W.image (fun e ↦ e.image emb) = U_V := by
    rw [biUnion_image]
    refine biUnion_congr rfl fun s _ ↦ ?_
    rw [← partiteCliques_image_emb P_W emb S (Qtup_W s), hQW_img s]
  have hU_card : #U_V = #U_W := by
    rw [← hU_img, card_image_of_injective _ himg_inj]
  have hK_card : #((ccImageComplex J emb).partiteSupportedCliques
        (fun i ↦ (P_W i).image emb) S hSk) =
      #(J.partiteSupportedCliques P_W S hSk) := by
    have hK_img : (ccImageComplex J emb).partiteSupportedCliques
          (fun i ↦ (P_W i).image emb) S hSk =
        (J.partiteSupportedCliques P_W S hSk).image (fun e ↦ e.image emb) := by
      have h1 : (ccImageComplex J emb).partiteSupportedCliques
            (fun i ↦ (P_W i).image emb) S hSk =
          partiteCliques (fun i ↦ (P_W i).image emb) S
            ((J.faces (#S - 1) ((Nat.sub_le #S 1).trans hSk)).image fun f ↦ f.image emb) := by
        ext g
        rw [mem_partiteSupportedCliques, mem_partiteCliques]
        rfl
      have h2 : J.partiteSupportedCliques P_W S hSk =
          partiteCliques P_W S (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hSk)) := by
        ext e
        rw [mem_partiteSupportedCliques, mem_partiteCliques]
      rw [h1, h2, partiteCliques_image_emb]
    rw [hK_img, card_image_of_injective _ himg_inj]
  have hnum_card : #((ccImageComplex J emb).faces #S hSk ∩ U_V) =
      #(J.faces #S hSk ∩ U_W) := by
    rw [← hU_img]
    change #((J.faces #S hSk).image (fun f ↦ f.image emb) ∩ U_W.image (fun e ↦ e.image emb)) = _
    rw [← image_inter _ _ himg_inj, card_image_of_injective _ himg_inj]
  change |(#((ccImageComplex J emb).faces #S hSk ∩ U_V) : ℝ) / (#U_V : ℝ) - d| ≤ δ
  rw [hnum_card, hU_card]
  rw [hK_card, show #(univ.biUnion fun s ↦
      partiteCliques (fun i ↦ (P_W i).image emb) S (Qtup s)) = #U_W from hU_card] at hUge
  exact hreg Qtup_W hQW_sub (hU_card ▸ hUpos) hUge

end SliceComplex

end Combinatorics
