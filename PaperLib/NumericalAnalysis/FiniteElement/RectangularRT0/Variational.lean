/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.RectangularRT0.Stiffness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Mixed Variational Formulation, Connectivity, and Well-Posedness for Rectangular `RT₀`

Develops the mixed Robin/Dirichlet/Neumann variational theory for lowest-order rectangular
Raviart–Thomas (`RT₀`) spaces on arbitrary cell subsets `S : Finset G.CellIdx` of a non-uniform
$d$-dimensional Cartesian grid `PaperLib.NumericalAnalysis.TPFA.CartesianGrid d`:

1. **Subgrid mixed variational formulation (`IsRT0MixedSolution`)** and linearity/subtraction API.
2. **Subgrid face-connectivity and rectangular boxes**: `SubCellAdj`, `IsSubgridConnected`,
   `ReachesBoundaryFaces`, `cellBox`, `isSubgridConnected_cellBox`, and `isSubgridConnected_univ`.
3. **Well-posedness and Fredholm solvability**: homogeneous uniqueness
   `eq_zero_of_isRT0MixedSolution_homog`, finite-dimensional existence and uniqueness
   `existsUnique_rt0MixedSolution` (and canonical solution `rt0MixedSolution`), inverse-permeability
   specialization `existsUnique_rt0MixedSolution_inv`, constant-pressure shift invariance
   `IsRT0MixedSolution.add_const_pressure`, and the discrete Fredholm compatibility condition
   `exists_rt0MixedPureNeumann_iff` for connected pure-Neumann subgrids.

## Main declarations

* `FiniteElement.RectangularRT0.IsRT0MixedSolution`,
  `FiniteElement.RectangularRT0.SubCellAdj`,
  `FiniteElement.RectangularRT0.IsSubgridConnected`,
  `FiniteElement.RectangularRT0.ReachesBoundaryFaces`,
  `FiniteElement.RectangularRT0.cellBox`,
  `FiniteElement.RectangularRT0.isSubgridConnected_cellBox`,
  `FiniteElement.RectangularRT0.isSubgridConnected_univ`
* `FiniteElement.RectangularRT0.eq_zero_of_isRT0MixedSolution_homog`,
  `FiniteElement.RectangularRT0.existsUnique_rt0MixedSolution`,
  `FiniteElement.RectangularRT0.rt0MixedSolution`,
  `FiniteElement.RectangularRT0.rt0MixedSolution_spec`,
  `FiniteElement.RectangularRT0.rt0MixedSolution_eq`,
  `FiniteElement.RectangularRT0.existsUnique_rt0MixedSolution_inv`,
  `FiniteElement.RectangularRT0.IsRT0MixedSolution.add_const_pressure`,
  `FiniteElement.RectangularRT0.exists_rt0MixedPureNeumann_iff`
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib.NumericalAnalysis.TPFA Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace FiniteElement.RectangularRT0

section MixedVariational

variable {d : ℕ} (G : CartesianGrid d)

/-- Mixed $\mathrm{RT}_0$ subgrid Robin/Dirichlet/Neumann variational predicate on `S`. -/
def IsRT0MixedSolution (S : Finset G.CellIdx)
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (fluxFaces robinFaces dirFaces : Finset G.FaceIdx)
    (β z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) : Prop :=
  (∀ σ, σ ∉ subFaces G S → φ σ = 0) ∧
  (∀ K, K ∉ S → p K = 0) ∧
  (∀ σ ∈ fluxFaces, subOutSign G S σ * φ σ = z σ) ∧
  (∀ ψ : G.FaceIdx → ℝ, (∀ σ, σ ∉ subFaces G S → ψ σ = 0) → (∀ σ ∈ fluxFaces, ψ σ = 0) →
    (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K)) +
        ∑ σ ∈ robinFaces,
          faceArea G σ * β σ * (subOutSign G S σ * φ σ) * (subOutSign G S σ * ψ σ) =
      -(∑ σ ∈ robinFaces, faceArea G σ * lam σ * (subOutSign G S σ * ψ σ)) -
        ∑ σ ∈ dirFaces, faceArea G σ * g σ * (subOutSign G S σ * ψ σ)) ∧
  (∀ K ∈ S, rt0CellDiv G φ K = f K)

@[simp, grind =]
theorem isRT0MixedSolution_iff (S : Finset G.CellIdx)
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (fluxFaces robinFaces dirFaces : Finset G.FaceIdx)
    (β z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) :
    IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p ↔
      (∀ σ, σ ∉ subFaces G S → φ σ = 0) ∧
      (∀ K, K ∉ S → p K = 0) ∧
      (∀ σ ∈ fluxFaces, subOutSign G S σ * φ σ = z σ) ∧
      (∀ ψ : G.FaceIdx → ℝ, (∀ σ, σ ∉ subFaces G S → ψ σ = 0) → (∀ σ ∈ fluxFaces, ψ σ = 0) →
        (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K)) +
            ∑ σ ∈ robinFaces,
              faceArea G σ * β σ * (subOutSign G S σ * φ σ) * (subOutSign G S σ * ψ σ) =
          -(∑ σ ∈ robinFaces, faceArea G σ * lam σ * (subOutSign G S σ * ψ σ)) -
            ∑ σ ∈ dirFaces, faceArea G σ * g σ * (subOutSign G S σ * ψ σ)) ∧
      (∀ K ∈ S, rt0CellDiv G φ K = f K) := Iff.rfl

theorem IsRT0MixedSolution.sub {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    {β z₁ z₂ lam₁ lam₂ g₁ g₂ : G.FaceIdx → ℝ} {f₁ f₂ : G.CellIdx → ℝ}
    {φ₁ φ₂ : G.FaceIdx → ℝ} {p₁ p₂ : G.CellIdx → ℝ}
    (h₁ : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z₁ lam₁ g₁ f₁ φ₁ p₁)
    (h₂ : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z₂ lam₂ g₂ f₂ φ₂ p₂) :
    IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β (z₁ - z₂) (lam₁ - lam₂)
      (g₁ - g₂) (f₁ - f₂) (φ₁ - φ₂) (p₁ - p₂) := by
  refine ⟨fun σ hσ ↦ by simp [h₁.1 σ hσ, h₂.1 σ hσ],
    fun K hK ↦ by simp [h₁.2.1 K hK, h₂.2.1 K hK],
    fun σ hσ ↦ by simp only [Pi.sub_apply]; rw [mul_sub, h₁.2.2.1 σ hσ, h₂.2.2.1 σ hσ],
    fun ψ hψ1 hψ2 ↦ ?_,
    fun K hK ↦ by
      simp only [Pi.sub_apply, sub_eq_add_neg, show φ₁ + -φ₂ = φ₁ + (-1 : ℝ) • φ₂ by
        ext σ; simp, rt0CellDiv_add, rt0CellDiv_smul, h₁.2.2.2.2 K hK, h₂.2.2.2.2 K hK]
      ring⟩
  have h1m := h₁.2.2.2.1 ψ hψ1 hψ2
  have h2m := h₂.2.2.2.1 ψ hψ1 hψ2
  have hsumL : (∑ K ∈ S, (aCell K (φ₁ - φ₂) ψ -
      cellVolume G K * (p₁ - p₂) K * rt0CellDiv G ψ K)) =
      (∑ K ∈ S, (aCell K φ₁ ψ - cellVolume G K * p₁ K * rt0CellDiv G ψ K)) -
      (∑ K ∈ S, (aCell K φ₂ ψ - cellVolume G K * p₂ K * rt0CellDiv G ψ K)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hsub : φ₁ - φ₂ = φ₁ + (-1 : ℝ) • φ₂ := by ext σ; simp [sub_eq_add_neg]
    have hcell : aCell K (φ₁ - φ₂) ψ = aCell K φ₁ ψ - aCell K φ₂ ψ := by
      rw [hsub, ha.1, ha.2.1]; ring
    simp only [Pi.sub_apply, hcell]; ring
  have hsumR1 : (∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * (φ₁ - φ₂) σ) *
      (subOutSign G S σ * ψ σ)) =
      (∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ₁ σ) *
        (subOutSign G S σ * ψ σ)) -
      (∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ₂ σ) *
        (subOutSign G S σ * ψ σ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Pi.sub_apply]; ring
  have hsumR2 : (∑ σ ∈ robinFaces, faceArea G σ * (lam₁ - lam₂) σ * (subOutSign G S σ * ψ σ)) =
      (∑ σ ∈ robinFaces, faceArea G σ * lam₁ σ * (subOutSign G S σ * ψ σ)) -
      (∑ σ ∈ robinFaces, faceArea G σ * lam₂ σ * (subOutSign G S σ * ψ σ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Pi.sub_apply]; ring
  have hsumR3 : (∑ σ ∈ dirFaces, faceArea G σ * (g₁ - g₂) σ * (subOutSign G S σ * ψ σ)) =
      (∑ σ ∈ dirFaces, faceArea G σ * g₁ σ * (subOutSign G S σ * ψ σ)) -
      (∑ σ ∈ dirFaces, faceArea G σ * g₂ σ * (subOutSign G S σ * ψ σ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Pi.sub_apply]; ring
  rw [hsumL, hsumR1, hsumR2, hsumR3]; linarith

theorem IsRT0MixedSolution.sum_div_eq {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ} {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (h : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p)
    (q : G.CellIdx → ℝ) :
    ∑ K ∈ S, cellVolume G K * q K * rt0CellDiv G φ K =
      ∑ K ∈ S, cellVolume G K * q K * f K :=
  Finset.sum_congr rfl fun K hK ↦ by rw [h.2.2.2.2 K hK]

/-- Cell adjacency inside subgrid `S`: `K ∈ S` and `L ∈ S` share a face in
`subInteriorFaces G S`. -/
def SubCellAdj (S : Finset G.CellIdx) (K L : G.CellIdx) : Prop :=
  K ∈ S ∧ L ∈ S ∧ ∃ σ ∈ subInteriorFaces G S,
    σ ∈ G.cellFacesFinset K ∧ σ ∈ G.cellFacesFinset L

theorem subCellAdj_iff {S : Finset G.CellIdx} {K L : G.CellIdx} :
    SubCellAdj G S K L ↔
      K ∈ S ∧ L ∈ S ∧ ∃ σ ∈ subInteriorFaces G S,
        σ ∈ G.cellFacesFinset K ∧ σ ∈ G.cellFacesFinset L := Iff.rfl

theorem SubCellAdj.symm {S : Finset G.CellIdx} {K L : G.CellIdx}
    (h : SubCellAdj G S K L) : SubCellAdj G S L K :=
  ⟨h.2.1, h.1, h.2.2.choose, h.2.2.choose_spec.1, h.2.2.choose_spec.2.2, h.2.2.choose_spec.2.1⟩

/-- Face-connectivity of a cell subset `S : Finset G.CellIdx`. -/
def IsSubgridConnected (S : Finset G.CellIdx) : Prop :=
  ∀ K ∈ S, ∀ L ∈ S, Relation.ReflTransGen (SubCellAdj G S) K L

theorem isSubgridConnected_iff {S : Finset G.CellIdx} :
    IsSubgridConnected G S ↔
      ∀ K ∈ S, ∀ L ∈ S, Relation.ReflTransGen (SubCellAdj G S) K L := Iff.rfl

/-- Every cell of `S` reaches a cell incident to `bdryFaces ∩ subBoundaryFaces G S` by walking
across interior faces of `S`. -/
def ReachesBoundaryFaces (S : Finset G.CellIdx) (bdryFaces : Finset G.FaceIdx) : Prop :=
  ∀ K ∈ S, ∃ σ ∈ bdryFaces ∩ subBoundaryFaces G S,
    Relation.ReflTransGen (SubCellAdj G S) K (subBoundaryCell G S σ)

theorem reachesBoundaryFaces_iff {S : Finset G.CellIdx} {bdryFaces : Finset G.FaceIdx} :
    ReachesBoundaryFaces G S bdryFaces ↔
      ∀ K ∈ S, ∃ σ ∈ bdryFaces ∩ subBoundaryFaces G S,
        Relation.ReflTransGen (SubCellAdj G S) K (subBoundaryCell G S σ) := Iff.rfl

theorem reachesBoundaryFaces_of_connected {S : Finset G.CellIdx} {bdryFaces : Finset G.FaceIdx}
    (hConn : IsSubgridConnected G S) (hne : (bdryFaces ∩ subBoundaryFaces G S).Nonempty) :
    ReachesBoundaryFaces G S bdryFaces := fun K hK ↦ by
  obtain ⟨σ, hσ⟩ := hne
  exact ⟨σ, hσ, hConn K hK _ (subBoundaryCell_mem G (Finset.mem_inter.1 hσ).2)⟩

/-- Axis-aligned rectangular box of cells `{K | ∀ k, lo k ≤ K k ≤ hi k}`. -/
def cellBox (lo hi : G.CellIdx) : Finset G.CellIdx :=
  Finset.univ.filter fun K ↦ ∀ k : Fin d, lo k ≤ K k ∧ K k ≤ hi k

@[simp, grind =]
theorem mem_cellBox_iff {lo hi K : G.CellIdx} :
    K ∈ cellBox G lo hi ↔ ∀ k : Fin d, lo k ≤ K k ∧ K k ≤ hi k := by
  simp [cellBox]

theorem cellBox_nonempty {lo hi : G.CellIdx} (hle : ∀ k : Fin d, lo k ≤ hi k) :
    (cellBox G lo hi).Nonempty :=
  ⟨lo, (mem_cellBox_iff G).2 fun k ↦ ⟨le_rfl, hle k⟩⟩

private theorem subCellAdj_of_step {S : Finset G.CellIdx} {K L : G.CellIdx} (hK : K ∈ S)
    (hL : L ∈ S) (k : Fin d) (hstep : (K k).1 + 1 = (L k).1)
    (hother : ∀ m ≠ k, K m = L m) : SubCellAdj G S K L := by
  let σ : G.FaceIdx := G.cellSideFace K k true
  have hKσ : σ ∈ G.cellFacesFinset K := cellSideFace_mem_cellFacesFinset G K k true
  have hσ_ax : σ.axis = k := rfl
  have hσ_sl : σ.slice.1 = (K k).1 + 1 := by
    simp [σ, cellSideFace_slice]
  have hpos : 0 < σ.slice.1 := by rw [hσ_sl]; omega
  have hN : σ.slice.1 < G.nCells σ.axis := by
    have hL2 : (L k).1 < G.nCells k := (L k).2
    change σ.slice.1 < G.nCells k
    rw [hσ_sl, hstep]; exact hL2
  have hLσ : σ ∈ G.cellFacesFinset L := by
    rw [mem_cellFacesFinset_iff]
    refine ⟨Or.inl (Fin.ext ?_), fun m hm ↦ ?_⟩
    · simp only [Fin.val_castSucc]
      change σ.slice.1 = (L k).1
      rw [hσ_sl, hstep]
    · have hm' : m ≠ k := fun h ↦ hm (h.trans hσ_ax.symm)
      rw [cellSideFace_trans _ _ _ _ hm', hother m hm']
  have hLoEq : faceLowerCell G σ hpos = K := by
    rcases (mem_cellFacesFinset_iff_eq_lower_or_upper G).1 hKσ with ⟨_, hEq⟩ | ⟨hN', hEq⟩
    · exact hEq.symm
    · exfalso
      have hax := faceUpperCell_axis G σ hN'
      rw [← hEq] at hax
      change (K k).1 = σ.slice.1 at hax
      omega
  have hHiEq : faceUpperCell G σ hN = L := by
    rcases (mem_cellFacesFinset_iff_eq_lower_or_upper G).1 hLσ with ⟨h0', hEq⟩ | ⟨_, hEq⟩
    · exfalso
      have hax := faceLowerCell_axis G σ h0'
      rw [← hEq] at hax
      change (L k).1 + 1 = σ.slice.1 at hax
      omega
    · exact hEq.symm
  have hσInt : σ ∈ subInteriorFaces G S := (mem_subInteriorFaces_iff_lower_upper G).2
    ⟨hpos, hN, hLoEq ▸ hK, hHiEq ▸ hL⟩
  exact ⟨hK, hL, σ, hσInt, hKσ, hLσ⟩

theorem isSubgridConnected_cellBox (lo hi : G.CellIdx) :
    IsSubgridConnected G (cellBox G lo hi) := by
  classical
  have hind : ∀ n : ℕ, ∀ K L : G.CellIdx, K ∈ cellBox G lo hi → L ∈ cellBox G lo hi →
      (∑ k : Fin d, Int.natAbs ((K k : ℤ) - (L k : ℤ))) = n →
      Relation.ReflTransGen (SubCellAdj G (cellBox G lo hi)) K L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K L hK hL hn
      by_cases hKL : K = L
      · subst hKL; exact Relation.ReflTransGen.refl
      · obtain ⟨k, hk⟩ := Function.ne_iff.1 hKL
        have hKmem := (mem_cellBox_iff G).1 hK k
        have hLmem := (mem_cellBox_iff G).1 hL k
        have hne_val : (K k).1 ≠ (L k).1 := Fin.val_ne_of_ne hk
        have hKlo : (lo k).1 ≤ (K k).1 := Fin.le_iff_val_le_val.1 hKmem.1
        have hKhi : (K k).1 ≤ (hi k).1 := Fin.le_iff_val_le_val.1 hKmem.2
        have hLlo : (lo k).1 ≤ (L k).1 := Fin.le_iff_val_le_val.1 hLmem.1
        have hLhi : (L k).1 ≤ (hi k).1 := Fin.le_iff_val_le_val.1 hLmem.2
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · let K' : G.CellIdx := fun m ↦ if hm : m = k then
              hm ▸ ⟨(K k).1 + 1, Nat.lt_of_le_of_lt hlt (L k).2⟩ else K m
          have hK'k : K' k = ⟨(K k).1 + 1, Nat.lt_of_le_of_lt hlt (L k).2⟩ :=
            dite_eq_left rfl
          have hK'm : ∀ m ≠ k, K' m = K m := fun m hm ↦ dite_eq_right hm
          have hK' : K' ∈ cellBox G lo hi := (mem_cellBox_iff G).2 fun m ↦ by
            by_cases hm : m = k
            · rw [hm]
              refine ⟨Fin.le_iff_val_le_val.2 ?_, Fin.le_iff_val_le_val.2 ?_⟩
              · rw [hK'k]; dsimp; omega
              · rw [hK'k]; dsimp; omega
            · simpa [hK'm m hm] using (mem_cellBox_iff G).1 hK m
          have hadj : SubCellAdj G (cellBox G lo hi) K K' :=
            subCellAdj_of_step G hK hK' k (by rw [hK'k]) fun m hm ↦ (hK'm m hm).symm
          have hdist' : (∑ m : Fin d, Int.natAbs ((K' m : ℤ) - (L m : ℤ))) + 1 = n := by
            rw [← hn, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
            have hsum_eq : ∑ m ∈ Finset.univ.erase k, Int.natAbs ((K' m : ℤ) - (L m : ℤ)) =
                ∑ m ∈ Finset.univ.erase k, Int.natAbs ((K m : ℤ) - (L m : ℤ)) :=
              Finset.sum_congr rfl fun m hm ↦ by rw [hK'm m (Finset.mem_erase.1 hm).1]
            rw [hsum_eq, hK'k]; dsimp; omega
          exact Relation.ReflTransGen.head hadj (ih _ (by omega) K' L hK' hL rfl)
        · let K' : G.CellIdx := fun m ↦ if hm : m = k then
              hm ▸ ⟨(K k).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (K k).2⟩ else K m
          have hK'k : K' k = ⟨(K k).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (K k).2⟩ :=
            dite_eq_left rfl
          have hK'm : ∀ m ≠ k, K' m = K m := fun m hm ↦ dite_eq_right hm
          have hK' : K' ∈ cellBox G lo hi := (mem_cellBox_iff G).2 fun m ↦ by
            by_cases hm : m = k
            · rw [hm]
              refine ⟨Fin.le_iff_val_le_val.2 ?_, Fin.le_iff_val_le_val.2 ?_⟩
              · rw [hK'k]; dsimp; omega
              · rw [hK'k]; dsimp; omega
            · simpa [hK'm m hm] using (mem_cellBox_iff G).1 hK m
          have hadj : SubCellAdj G (cellBox G lo hi) K K' :=
            (subCellAdj_of_step G hK' hK k (by rw [hK'k]; dsimp; omega) hK'm).symm
          have hdist' : (∑ m : Fin d, Int.natAbs ((K' m : ℤ) - (L m : ℤ))) + 1 = n := by
            rw [← hn, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
            have hsum_eq : ∑ m ∈ Finset.univ.erase k, Int.natAbs ((K' m : ℤ) - (L m : ℤ)) =
                ∑ m ∈ Finset.univ.erase k, Int.natAbs ((K m : ℤ) - (L m : ℤ)) :=
              Finset.sum_congr rfl fun m hm ↦ by rw [hK'm m (Finset.mem_erase.1 hm).1]
            rw [hsum_eq, hK'k]; dsimp; omega
          exact Relation.ReflTransGen.head hadj (ih _ (by omega) K' L hK' hL rfl)
  exact fun K hK L hL ↦ hind _ K L hK hL rfl

theorem isSubgridConnected_univ : IsSubgridConnected G Finset.univ := by
  have huniv : (Finset.univ : Finset G.CellIdx) =
      cellBox G (fun _ ↦ ⟨0, G.nCells_pos _⟩) (fun k ↦ ⟨G.nCells k - 1, by
        have := G.nCells_pos k; omega⟩) := by
    ext K; simp only [Finset.mem_univ, mem_cellBox_iff, true_iff]
    intro k
    exact ⟨Fin.le_iff_val_le_val.2 (Nat.zero_le _),
      by have := (K k).2; change (K k).1 ≤ G.nCells k - 1; omega⟩
  rw [huniv]; exact isSubgridConnected_cellBox G _ _

private lemma cellVolume_mul_rt0CellDiv_hat_subIncident {S : Finset G.CellIdx}
    (p : G.CellIdx → ℝ) (σ : G.FaceIdx) :
    (∑ K ∈ S, cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ) K) =
      ∑ K ∈ subIncidentCells G S σ, cellFaceSign G K σ * faceArea G σ * p K := by
  classical
  have hfilt : S.filter (fun K ↦ σ ∈ G.cellFacesFinset K) = subIncidentCells G S σ := by
    ext K; rw [Finset.mem_filter, mem_subIncidentCells_iff]
  have hsplit : (∑ K ∈ S, cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ) K) =
      ∑ K ∈ subIncidentCells G S σ, cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ) K := by
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hKσ : σ ∈ G.cellFacesFinset K
    · exact (ite_eq_left hKσ).symm
    · rw [ite_eq_right hKσ, rt0CellDiv_hat_of_notMem G hKσ, mul_zero]
  rw [hsplit]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKmem := ((mem_subIncidentCells_iff G).1 hK).2
  rw [mul_comm (cellVolume G K) (p K), mul_assoc, rt0CellDiv_hat_of_mem G hKmem]; ring

private lemma subIncidentCells_subInterior_eq_pair {S : Finset G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ subInteriorFaces G S) :
    ∃ (h0 : 0 < σ.slice.1) (hN : σ.slice.1 < G.nCells σ.axis),
      faceLowerCell G σ h0 ∈ S ∧ faceUpperCell G σ hN ∈ S ∧
      subIncidentCells G S σ = {faceLowerCell G σ h0, faceUpperCell G σ hN} := by
  obtain ⟨h0, hN, hL, hU⟩ := (mem_subInteriorFaces_iff_lower_upper G).1 hσ
  refine ⟨h0, hN, hL, hU, ?_⟩
  ext K; rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, heq⟩ ↦ Or.inl heq) (fun ⟨_, heq⟩ ↦ Or.inr heq),
    fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨hL, Or.inl ⟨h0, rfl⟩⟩)
      (fun heq ↦ heq ▸ ⟨hU, Or.inr ⟨hN, rfl⟩⟩)⟩

private lemma cellFaceSign_faceLowerCell {σ : G.FaceIdx} (h0 : 0 < σ.slice.1) :
    cellFaceSign G (faceLowerCell G σ h0) σ = 1 := by
  rw [cellFaceSign_def, ite_eq_left (Fin.ext (by rw [Fin.val_succ, faceLowerCell_axis G σ h0]))]

private lemma cellFaceSign_faceUpperCell {σ : G.FaceIdx} (hN : σ.slice.1 < G.nCells σ.axis) :
    cellFaceSign G (faceUpperCell G σ hN) σ = -1 := by
  rw [cellFaceSign_def, ite_eq_right fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_succ, faceUpperCell_axis] at this; omega]

private lemma homog_kernel_properties {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    {β : G.FaceIdx → ℝ} (hβ : ∀ σ ∈ robinFaces, 0 ≤ β σ)
    {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β 0 0 0 0 φ p) :
    φ = 0 ∧
      (∀ {K L : G.CellIdx}, SubCellAdj G S K L → p K = p L) ∧
      (∀ σ ∈ (robinFaces ∪ dirFaces) ∩ subBoundaryFaces G S,
        σ ∉ fluxFaces → p (subBoundaryCell G S σ) = 0) := by
  have hφ_flux : ∀ σ ∈ fluxFaces, φ σ = 0 := fun σ hσ ↦ by
    have hmul : subOutSign G S σ * (subOutSign G S σ * φ σ) = subOutSign G S σ * 0 :=
      congrArg (subOutSign G S σ * ·) (hSol.2.2.1 σ hσ)
    have hsq : subOutSign G S σ * subOutSign G S σ = 1 := by
      simpa only [sq] using subOutSign_sq G S σ
    simpa [← mul_assoc, hsq] using hmul
  have hTestφ := hSol.2.2.2.1 φ hSol.1 hφ_flux
  have hdivφ0 : ∑ K ∈ S, cellVolume G K * p K * rt0CellDiv G φ K = 0 :=
    Finset.sum_eq_zero fun K hK ↦ by simp [hSol.2.2.2.2 K hK]
  have henergy : (∑ K ∈ S, aCell K φ φ) +
      ∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ σ) ^ 2 = 0 := by
    rw [Finset.sum_sub_distrib, hdivφ0, sub_zero] at hTestφ
    simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero]
      at hTestφ
    have hrob : (∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ σ) ^ 2) =
        ∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ σ) *
          (subOutSign G S σ * φ σ) :=
      Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hrob]; exact hTestφ
  have ha0 : ∑ K ∈ S, aCell K φ φ = 0 := by
    have h1 : 0 ≤ ∑ K ∈ S, aCell K φ φ := Finset.sum_nonneg fun K _ ↦ ha.self_nonneg K φ
    have h2 : 0 ≤ ∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ σ) ^ 2 :=
      Finset.sum_nonneg fun σ hσ ↦ mul_nonneg (mul_nonneg (faceArea_pos G σ).le (hβ σ hσ))
        (sq_nonneg _)
    linarith
  have hφ_cell : ∀ K ∈ S, ∀ σ ∈ G.cellFacesFinset K, φ σ = 0 := fun K hK ↦
    (ha.self_eq_zero_iff K φ).1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun K _ ↦ ha.self_nonneg K φ)).1 ha0 K hK)
  have hφ0 : φ = 0 := funext fun σ ↦ by
    by_cases hσ : σ ∈ subFaces G S
    · obtain ⟨K, hKS, hKσ⟩ := (mem_subFaces_iff G).1 hσ
      exact hφ_cell K hKS σ hKσ
    · exact hSol.1 σ hσ
  have hp_hat : ∀ σ : G.FaceIdx, σ ∈ subFaces G S → σ ∉ fluxFaces →
      (∑ K ∈ S, cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ) K) = 0 := fun σ hσ hnf ↦ by
    have hm := hSol.2.2.2.1 (rt0FaceHat G σ)
      (fun τ hτ ↦ rt0FaceHat_apply_ne G (fun heq ↦ hτ (heq ▸ hσ)))
      (fun τ hτ ↦ rt0FaceHat_apply_ne G (fun heq ↦ hnf (heq ▸ hτ)))
    simp only [hφ0, ha.zero_left, zero_sub, Finset.sum_neg_distrib, mul_zero, zero_mul,
      Pi.zero_apply, Finset.sum_const_zero] at hm
    linarith
  refine ⟨hφ0, fun {K L} ⟨hKS, hLS, σ, hσInt, hσK, hσL⟩ ↦ ?_, fun σ hσ hnf ↦ ?_⟩
  · have hσSub : σ ∈ subFaces G S := ((mem_subInteriorFaces_iff G).1 hσInt).1
    have hnf : σ ∉ fluxFaces := fun hf ↦
      Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G S) hσInt (hFluxSub hf)
    have heq0 := hp_hat σ hσSub hnf
    rw [cellVolume_mul_rt0CellDiv_hat_subIncident] at heq0
    obtain ⟨h0, hN, hLinS, hUinS, hpair⟩ := subIncidentCells_subInterior_eq_pair G hσInt
    rw [hpair, Finset.sum_pair (faceLowerCell_ne_faceUpperCell G σ h0 hN),
      cellFaceSign_faceLowerCell G h0, cellFaceSign_faceUpperCell G hN] at heq0
    have ha_pos : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
    have hLU : p (faceLowerCell G σ h0) = p (faceUpperCell G σ hN) :=
      mul_left_cancel₀ ha_pos (by linarith)
    have hKeq : K = faceLowerCell G σ h0 ∨ K = faceUpperCell G σ hN := by
      have hKmem : K ∈ subIncidentCells G S σ := (mem_subIncidentCells_iff G).2 ⟨hKS, hσK⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hKmem; exact hKmem
    have hLeq : L = faceLowerCell G σ h0 ∨ L = faceUpperCell G σ hN := by
      have hLmem : L ∈ subIncidentCells G S σ := (mem_subIncidentCells_iff G).2 ⟨hLS, hσL⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hLmem; exact hLmem
    rcases hKeq with rfl | rfl <;> rcases hLeq with rfl | rfl <;>
      first | rfl | exact hLU | exact hLU.symm
  · have hσB : σ ∈ subBoundaryFaces G S := (Finset.mem_inter.1 hσ).2
    have hσSub : σ ∈ subFaces G S := ((mem_subBoundaryFaces_iff G).1 hσB).1
    have heq0 := hp_hat σ hσSub hnf
    rw [cellVolume_mul_rt0CellDiv_hat_subIncident] at heq0
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 ((mem_subBoundaryFaces_iff G).1 hσB).2
    have hBmem : subBoundaryCell G S σ ∈ subIncidentCells G S σ :=
      (mem_subIncidentCells_iff G).2
        ⟨subBoundaryCell_mem G hσB, subBoundaryCell_mem_cellFacesFinset G hσB⟩
    have hBeq : subBoundaryCell G S σ = B := Finset.mem_singleton.1 (hB ▸ hBmem)
    rw [hB, Finset.sum_singleton, ← hBeq, ← subOutSign_def] at heq0
    have harea : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
    have hsgn : (subOutSign G S σ) ^ 2 = 1 := subOutSign_sq G S σ
    have hsgn0 : subOutSign G S σ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hsgn
      norm_num at hsgn
    have hmul : subOutSign G S σ * p (subBoundaryCell G S σ) = 0 :=
      mul_left_cancel₀ harea (by linarith)
    exact (mul_eq_zero.1 hmul).resolve_left hsgn0

theorem eq_zero_of_isRT0MixedSolution_homog {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (hDisjFR : Disjoint fluxFaces robinFaces) (hDisjFD : Disjoint fluxFaces dirFaces)
    {β : G.FaceIdx → ℝ} (hβ : ∀ σ ∈ robinFaces, 0 ≤ β σ)
    (hReach : ReachesBoundaryFaces G S (robinFaces ∪ dirFaces))
    {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β 0 0 0 0 φ p) :
    φ = 0 ∧ p = 0 := by
  obtain ⟨hφ0, hp_adj, hp_bdry⟩ := homog_kernel_properties G ha hFluxSub hβ hSol
  refine ⟨hφ0, funext fun K ↦ ?_⟩
  by_cases hKS : K ∈ S
  · obtain ⟨σ, hσ, hpath⟩ := hReach K hKS
    have hconst : ∀ {A B}, Relation.ReflTransGen (SubCellAdj G S) A B → p A = p B := fun h ↦ by
      induction h with
      | refl => rfl
      | tail _ hadj ih => exact ih.trans (hp_adj hadj)
    have hnf : σ ∉ fluxFaces := fun hf ↦ by
      rcases Finset.mem_union.1 (Finset.mem_inter.1 hσ).1 with hr | hd
      · exact Finset.disjoint_left.1 hDisjFR hf hr
      · exact Finset.disjoint_left.1 hDisjFD hf hd
    exact (hconst hpath).trans (hp_bdry σ hσ hnf)
  · exact hSol.2.1 K hKS

private def rt0ExtPhi (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (v : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) (σ : G.FaceIdx) : ℝ :=
  if h : σ ∈ subFaces G S \ fluxFaces then v (Sum.inl ⟨σ, h⟩) else 0

private def rt0ExtP (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (v : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) (K : G.CellIdx) : ℝ :=
  if h : K ∈ S then v (Sum.inr ⟨K, h⟩) else 0

private lemma rt0ExtPhi_add (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (u v : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) :
    rt0ExtPhi G S fluxFaces (u + v) =
      rt0ExtPhi G S fluxFaces u + rt0ExtPhi G S fluxFaces v := by
  ext σ; dsimp only [rt0ExtPhi, Pi.add_apply]; split_ifs <;> simp

private lemma rt0ExtPhi_smul (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx) (c : ℝ)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) :
    rt0ExtPhi G S fluxFaces (c • u) = c • rt0ExtPhi G S fluxFaces u := by
  ext σ; dsimp only [rt0ExtPhi, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma rt0ExtP_add (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (u v : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) :
    rt0ExtP G S fluxFaces (u + v) =
      rt0ExtP G S fluxFaces u + rt0ExtP G S fluxFaces v := by
  ext K; dsimp only [rt0ExtP, Pi.add_apply]; split_ifs <;> simp

private lemma rt0ExtP_smul (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx) (c : ℝ)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) :
    rt0ExtP G S fluxFaces (c • u) = c • rt0ExtP G S fluxFaces u := by
  ext K; dsimp only [rt0ExtP, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma rt0ExtPhi_of_notMem (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S}))
    {σ : G.FaceIdx} (h : σ ∉ subFaces G S \ fluxFaces) : rt0ExtPhi G S fluxFaces u σ = 0 :=
  dite_eq_right h

private lemma rt0ExtP_of_notMem (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S}))
    {K : G.CellIdx} (h : K ∉ S) : rt0ExtP G S fluxFaces u K = 0 :=
  dite_eq_right h

private lemma eq_sum_faceHat_subtype (s : Finset G.FaceIdx) {ψ : G.FaceIdx → ℝ}
    (hsupp : ∀ σ ∉ s, ψ σ = 0) :
    ψ = ∑ σ : {σ : G.FaceIdx // σ ∈ s}, ψ σ.1 • rt0FaceHat G σ.1 := by
  ext τ
  rw [Finset.sum_apply]
  by_cases hτ : τ ∈ s
  · rw [Finset.sum_eq_single ⟨τ, hτ⟩
      (fun σ _ hne ↦ by
        simp only [Pi.smul_apply, smul_eq_mul,
          rt0FaceHat_apply_ne G fun h ↦ hne (Subtype.ext h.symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Pi.smul_apply, smul_eq_mul, rt0FaceHat_apply_self, mul_one]
  · rw [hsupp τ hτ, Eq.comm]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : τ ≠ σ.1 := fun h ↦ hτ (h ▸ σ.2)
    simp [rt0FaceHat_apply_ne G hne]

private lemma rt0CellDiv_sum {ι : Type*} (t : Finset ι) (f : ι → G.FaceIdx → ℝ)
    (K : G.CellIdx) : rt0CellDiv G (∑ i ∈ t, f i) K = ∑ i ∈ t, rt0CellDiv G (f i) K := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [rt0CellDiv_zero]
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, rt0CellDiv_add, ih]

private lemma aCell_sum_right {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    (ha : IsCellStiffness G aCell) {ι : Type*} (t : Finset ι) (K : G.CellIdx)
    (φ : G.FaceIdx → ℝ) (f : ι → G.FaceIdx → ℝ) :
    aCell K φ (∑ i ∈ t, f i) = ∑ i ∈ t, aCell K φ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ha.zero_right K φ
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha.add_right, ih]

private lemma rt0CellDiv_eq_sum_subtype (s : Finset G.FaceIdx) {ψ : G.FaceIdx → ℝ}
    (hsupp : ∀ σ ∉ s, ψ σ = 0) (K : G.CellIdx) :
    rt0CellDiv G ψ K =
      ∑ σ : {σ : G.FaceIdx // σ ∈ s}, ψ σ.1 * rt0CellDiv G (rt0FaceHat G σ.1) K := by
  conv_lhs => rw [eq_sum_faceHat_subtype G s hsupp, rt0CellDiv_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ rt0CellDiv_smul G (ψ σ.1) (rt0FaceHat G σ.1) K

private lemma aCell_eq_sum_subtype {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    (ha : IsCellStiffness G aCell) (s : Finset G.FaceIdx) {φ ψ : G.FaceIdx → ℝ}
    (hsupp : ∀ σ ∉ s, ψ σ = 0) (K : G.CellIdx) :
    aCell K φ ψ =
      ∑ σ : {σ : G.FaceIdx // σ ∈ s}, ψ σ.1 * aCell K φ (rt0FaceHat G σ.1) := by
  conv_lhs => rw [eq_sum_faceHat_subtype G s hsupp, aCell_sum_right G ha]
  exact Finset.sum_congr rfl fun σ _ ↦ ha.smul_right K (ψ σ.1) φ (rt0FaceHat G σ.1)

private def rt0MixedLinOp (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (fluxFaces robinFaces : Finset G.FaceIdx) (β : G.FaceIdx → ℝ) :
    EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S}) →ₗ[ℝ]
    EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S}) where
  toFun v :=
    let φ := rt0ExtPhi G S fluxFaces v
    let p := rt0ExtP G S fluxFaces v
    WithLp.toLp 2 (Sum.elim
      (fun σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ↦
        (∑ K ∈ S, (aCell K φ (rt0FaceHat G σ.1) -
          cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
        if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 * φ σ.1 else 0)
      (fun K : {K : G.CellIdx // K ∈ S} ↦ -(cellVolume G K.1 * rt0CellDiv G φ K.1)))
  map_add' u v := by
    ext idx; rcases idx with σ | K
    · dsimp only [PiLp.add_apply, Sum.elim_inl]
      rw [rt0ExtPhi_add, rt0ExtP_add]
      have hbody : (∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u + rt0ExtPhi G S fluxFaces v)
          (rt0FaceHat G σ.1) - cellVolume G K * (rt0ExtP G S fluxFaces u +
            rt0ExtP G S fluxFaces v) K * rt0CellDiv G (rt0FaceHat G σ.1) K)) =
          (∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u) (rt0FaceHat G σ.1) -
            cellVolume G K * rt0ExtP G S fluxFaces u K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
          ∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces v) (rt0FaceHat G σ.1) -
            cellVolume G K * rt0ExtP G S fluxFaces v K *
              rt0CellDiv G (rt0FaceHat G σ.1) K) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [ha.1, Pi.add_apply]; ring
      have hite : (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
          (rt0ExtPhi G S fluxFaces u + rt0ExtPhi G S fluxFaces v) σ.1 else 0) =
          (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
            rt0ExtPhi G S fluxFaces u σ.1 else 0) +
          (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
            rt0ExtPhi G S fluxFaces v σ.1 else 0) := by
        by_cases hR : σ.1 ∈ robinFaces
        · simp only [hR, ↓reduceIte, Pi.add_apply]; ring
        · simp only [hR, ↓reduceIte, add_zero]
      rw [hbody, hite, add_add_add_comm]
    · dsimp only [PiLp.add_apply, Sum.elim_inr]
      rw [rt0ExtPhi_add, rt0CellDiv_add]; ring
  map_smul' c u := by
    ext idx; rcases idx with σ | K
    · dsimp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Sum.elim_inl]
      rw [rt0ExtPhi_smul, rt0ExtP_smul]
      have hbody : (∑ K ∈ S, (aCell K (c • rt0ExtPhi G S fluxFaces u) (rt0FaceHat G σ.1) -
          cellVolume G K * (c • rt0ExtP G S fluxFaces u) K *
            rt0CellDiv G (rt0FaceHat G σ.1) K)) =
          c * ∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u) (rt0FaceHat G σ.1) -
            cellVolume G K * rt0ExtP G S fluxFaces u K *
              rt0CellDiv G (rt0FaceHat G σ.1) K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [ha.2.1, Pi.smul_apply, smul_eq_mul]; ring
      have hite : (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
          (c • rt0ExtPhi G S fluxFaces u) σ.1 else 0) =
          c * (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
            rt0ExtPhi G S fluxFaces u σ.1 else 0) := by
        by_cases hR : σ.1 ∈ robinFaces
        · simp only [hR, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [hR, ↓reduceIte, mul_zero]
      rw [hbody, hite, mul_add]
    · dsimp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Sum.elim_inr]
      rw [rt0ExtPhi_smul, rt0CellDiv_smul]; ring

private lemma rt0MixedLinOp_inner_eq (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (fluxFaces robinFaces : Finset G.FaceIdx) (β : G.FaceIdx → ℝ)
    (u v : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) :
    ⟪rt0MixedLinOp G S ha fluxFaces robinFaces β u, v⟫ =
      (∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u) (rt0ExtPhi G S fluxFaces v) -
        cellVolume G K * rt0ExtP G S fluxFaces u K *
          rt0CellDiv G (rt0ExtPhi G S fluxFaces v) K -
        cellVolume G K * rt0ExtP G S fluxFaces v K *
          rt0CellDiv G (rt0ExtPhi G S fluxFaces u) K)) +
      ∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
        (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
          rt0ExtPhi G S fluxFaces u σ.1 * rt0ExtPhi G S fluxFaces v σ.1 else 0) := by
  let φ := rt0ExtPhi G S fluxFaces u
  let p := rt0ExtP G S fluxFaces u
  let ψ := rt0ExtPhi G S fluxFaces v
  let q := rt0ExtP G S fluxFaces v
  have hψ : ∀ σ ∉ subFaces G S \ fluxFaces, ψ σ = 0 := fun σ hσ ↦
    rt0ExtPhi_of_notMem G S fluxFaces v hσ
  have hface_eq : ∀ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
      v (Sum.inl σ) = ψ σ.1 := fun σ ↦ by
    dsimp only [ψ, rt0ExtPhi]; rw [dite_eq_left σ.2]
  have hcell_eq : ∀ K : {K : G.CellIdx // K ∈ S}, v (Sum.inr K) = q K.1 := fun K ↦ by
    dsimp only [q, rt0ExtP]; rw [dite_eq_left K.2]
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, rt0MixedLinOp, LinearMap.coe_mk,
    AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
  have hF1 : (∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
      v (Sum.inl σ) * ((∑ K ∈ S, (aCell K φ (rt0FaceHat G σ.1) -
        cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
        if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 * φ σ.1 else 0)) =
      (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K)) +
      ∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
        (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 * φ σ.1 * ψ σ.1 else 0) := by
    have hstep : (∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
        v (Sum.inl σ) * ((∑ K ∈ S, (aCell K φ (rt0FaceHat G σ.1) -
          cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
          if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 * φ σ.1 else 0)) =
        (∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces}, ∑ K ∈ S,
          (ψ σ.1 * aCell K φ (rt0FaceHat G σ.1) -
            cellVolume G K * p K * (ψ σ.1 * rt0CellDiv G (rt0FaceHat G σ.1) K))) +
        ∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
          (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 * φ σ.1 * ψ σ.1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hface_eq σ, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun K _ ↦ ?_; ring
      · split_ifs <;> ring
    rw [hstep, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.sum_sub_distrib, ← aCell_eq_sum_subtype G ha _ hψ K,
      ← Finset.mul_sum, ← rt0CellDiv_eq_sum_subtype G _ hψ K]
  have hF2 : (∑ K : {K : G.CellIdx // K ∈ S},
      v (Sum.inr K) * -(cellVolume G K.1 * rt0CellDiv G φ K.1)) =
      ∑ K ∈ S, -(cellVolume G K * q K * rt0CellDiv G φ K) := by
    calc (∑ K : {K : G.CellIdx // K ∈ S},
          v (Sum.inr K) * -(cellVolume G K.1 * rt0CellDiv G φ K.1))
        = ∑ K : {K : G.CellIdx // K ∈ S}, -(cellVolume G K.1 * q K.1 * rt0CellDiv G φ K.1) := by
          refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [hcell_eq K]; ring
      _ = ∑ K ∈ S.attach, -(cellVolume G K.1 * q K.1 * rt0CellDiv G φ K.1) := rfl
      _ = ∑ K ∈ S, -(cellVolume G K * q K * rt0CellDiv G φ K) :=
          Finset.sum_attach S fun K ↦ -(cellVolume G K * q K * rt0CellDiv G φ K)
  have hsum : (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K)) +
      ∑ K ∈ S, -(cellVolume G K * q K * rt0CellDiv G φ K) =
      ∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K -
        cellVolume G K * q K * rt0CellDiv G φ K) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K _ ↦ by ring
  rw [hF1, hF2]; linarith [hsum]

private lemma rt0MixedLinOp_isSymmetric (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (fluxFaces robinFaces : Finset G.FaceIdx) (β : G.FaceIdx → ℝ) :
    (rt0MixedLinOp G S ha fluxFaces robinFaces β).IsSymmetric := fun u v ↦ by
  rw [rt0MixedLinOp_inner_eq]
  conv_rhs => rw [real_inner_comm, rt0MixedLinOp_inner_eq]
  congr 1
  · refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [ha.2.2.1 K (rt0ExtPhi G S fluxFaces u)]; ring
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> ring

private def rt0ZLift (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (z : G.FaceIdx → ℝ) (σ : G.FaceIdx) : ℝ :=
  if σ ∈ fluxFaces then subOutSign G S σ * z σ else 0

private def rt0MixedRhs (S : Finset G.CellIdx)
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (fluxFaces robinFaces dirFaces : Finset G.FaceIdx)
    (z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ) :
    EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S}) :=
  let zLift := rt0ZLift G S fluxFaces z
  WithLp.toLp 2 (Sum.elim
    (fun σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ↦
      -(∑ K ∈ S, aCell K zLift (rt0FaceHat G σ.1)) -
      (if σ.1 ∈ robinFaces then faceArea G σ.1 * lam σ.1 * subOutSign G S σ.1 else 0) -
      (if σ.1 ∈ dirFaces then faceArea G σ.1 * g σ.1 * subOutSign G S σ.1 else 0))
    (fun K : {K : G.CellIdx // K ∈ S} ↦ -(cellVolume G K.1 * (f K.1 - rt0CellDiv G zLift K.1))))

private lemma rt0MixedLinOp_eq_rhs_iff_coords (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (fluxFaces robinFaces dirFaces : Finset G.FaceIdx) (β z lam g : G.FaceIdx → ℝ)
    (f : G.CellIdx → ℝ)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) :
    rt0MixedLinOp G S ha fluxFaces robinFaces β u =
      rt0MixedRhs G S aCell fluxFaces robinFaces dirFaces z lam g f ↔
      (∀ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
        (∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z)
            (rt0FaceHat G σ.1) -
          cellVolume G K * rt0ExtP G S fluxFaces u K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
        (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
          rt0ExtPhi G S fluxFaces u σ.1 else 0) =
        -(if σ.1 ∈ robinFaces then faceArea G σ.1 * lam σ.1 * subOutSign G S σ.1 else 0) -
        (if σ.1 ∈ dirFaces then faceArea G σ.1 * g σ.1 * subOutSign G S σ.1 else 0)) ∧
      (∀ K : {K : G.CellIdx // K ∈ S},
        rt0CellDiv G (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z) K.1 = f K.1) := by
  rw [PiLp.ext_iff, Sum.forall]
  refine and_congr (forall_congr' fun σ ↦ ?_) (forall_congr' fun K ↦ ?_)
  · dsimp only [rt0MixedLinOp, rt0MixedRhs, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
    have ha_sum : (∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z)
          (rt0FaceHat G σ.1) -
        cellVolume G K * rt0ExtP G S fluxFaces u K * rt0CellDiv G (rt0FaceHat G σ.1) K)) =
        (∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u) (rt0FaceHat G σ.1) -
          cellVolume G K * rt0ExtP G S fluxFaces u K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
        ∑ K ∈ S, aCell K (rt0ZLift G S fluxFaces z) (rt0FaceHat G σ.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [ha.1]; ring
    rw [ha_sum]; constructor <;> intro h <;> linarith
  · dsimp only [rt0MixedLinOp, rt0MixedRhs, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    have hvol : cellVolume G K.1 ≠ 0 := (cellVolume_pos G K.1).ne'
    have hdiv : rt0CellDiv G (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z) K.1 =
        rt0CellDiv G (rt0ExtPhi G S fluxFaces u) K.1 +
          rt0CellDiv G (rt0ZLift G S fluxFaces z) K.1 :=
      rt0CellDiv_add G _ _ K.1
    rw [hdiv]; constructor <;> intro h
    · have heq : rt0CellDiv G (rt0ExtPhi G S fluxFaces u) K.1 =
          f K.1 - rt0CellDiv G (rt0ZLift G S fluxFaces z) K.1 :=
        mul_left_cancel₀ hvol (by linarith)
      linarith
    · have heq : rt0CellDiv G (rt0ExtPhi G S fluxFaces u) K.1 =
          f K.1 - rt0CellDiv G (rt0ZLift G S fluxFaces z) K.1 := by linarith
      rw [heq]

private lemma rt0MixedLinOp_eq_rhs_mp (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces : Finset G.FaceIdx} (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (robinFaces dirFaces : Finset G.FaceIdx) (β z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S}))
    (hcoords : (∀ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces},
        (∑ K ∈ S, (aCell K (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z)
            (rt0FaceHat G σ.1) -
          cellVolume G K * rt0ExtP G S fluxFaces u K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
        (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
          rt0ExtPhi G S fluxFaces u σ.1 else 0) =
        -(if σ.1 ∈ robinFaces then faceArea G σ.1 * lam σ.1 * subOutSign G S σ.1 else 0) -
        (if σ.1 ∈ dirFaces then faceArea G σ.1 * g σ.1 * subOutSign G S σ.1 else 0)) ∧
      (∀ K : {K : G.CellIdx // K ∈ S},
        rt0CellDiv G (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z) K.1 = f K.1)) :
    IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f
      (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z) (rt0ExtP G S fluxFaces u) := by
  let φ := rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z
  let p := rt0ExtP G S fluxFaces u
  have h1 : ∀ σ, σ ∉ subFaces G S → φ σ = 0 := fun σ hσ ↦ by
    have hnf : σ ∉ fluxFaces := fun hf ↦ hσ ((mem_subBoundaryFaces_iff G).1 (hFluxSub hf)).1
    have hex0 := rt0ExtPhi_of_notMem G S fluxFaces u (fun h ↦ hσ (Finset.mem_sdiff.1 h).1)
    change rt0ExtPhi G S fluxFaces u σ + (if σ ∈ fluxFaces then subOutSign G S σ * z σ else 0) = 0
    rw [hex0, ite_eq_right hnf, zero_add]
  have h2 : ∀ K, K ∉ S → p K = 0 := fun K hK ↦ rt0ExtP_of_notMem G S fluxFaces u hK
  have h3 : ∀ σ ∈ fluxFaces, subOutSign G S σ * φ σ = z σ := fun σ hσ ↦ by
    have hns : σ ∉ subFaces G S \ fluxFaces := fun h ↦ (Finset.mem_sdiff.1 h).2 hσ
    have hsq : subOutSign G S σ * subOutSign G S σ = 1 := by
      simpa only [sq] using subOutSign_sq G S σ
    have hex0 := rt0ExtPhi_of_notMem G S fluxFaces u hns
    change subOutSign G S σ * (rt0ExtPhi G S fluxFaces u σ +
      (if σ ∈ fluxFaces then subOutSign G S σ * z σ else 0)) = z σ
    rw [hex0, zero_add, ite_eq_left hσ, ← mul_assoc, hsq, one_mul]
  refine ⟨h1, h2, h3, fun ψ hψ1 hψ2 ↦ ?_, fun K hK ↦ hcoords.2 ⟨K, hK⟩⟩
  have hψ : ∀ σ ∉ subFaces G S \ fluxFaces, ψ σ = 0 := fun σ hσ ↦ by
    by_cases hsub : σ ∈ subFaces G S
    · exact hψ2 σ (by_contra fun hnf ↦ hσ (Finset.mem_sdiff.2 ⟨hsub, hnf⟩))
    · exact hψ1 σ hsub
  have hRobL : (∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ σ) *
      (subOutSign G S σ * ψ σ)) =
      ∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces}, ψ σ.1 *
        (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
          rt0ExtPhi G S fluxFaces u σ.1 else 0) := by
    have hsubL : (∑ σ ∈ robinFaces, faceArea G σ * β σ * (subOutSign G S σ * φ σ) *
        (subOutSign G S σ * ψ σ)) =
        ∑ σ ∈ (subFaces G S \ fluxFaces).filter (· ∈ robinFaces),
          faceArea G σ * β σ * (subOutSign G S σ * φ σ) * (subOutSign G S σ * ψ σ) := by
      symm
      refine Finset.sum_subset (fun σ hσ ↦ (Finset.mem_filter.1 hσ).2) fun σ hσ hnot ↦ ?_
      have hns : σ ∉ subFaces G S \ fluxFaces := fun hs ↦ hnot (Finset.mem_filter.2 ⟨hs, hσ⟩)
      rw [hψ σ hns, mul_zero, mul_zero]
    rw [hsubL, Finset.sum_filter,
      ← Finset.sum_coe_sort (subFaces G S \ fluxFaces) (fun σ ↦
        if σ ∈ robinFaces then faceArea G σ * β σ * (subOutSign G S σ * φ σ) *
          (subOutSign G S σ * ψ σ) else 0)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hσR
    · have hsq : (subOutSign G S σ.1) ^ 2 = 1 := subOutSign_sq G S σ.1
      have hnf : σ.1 ∉ fluxFaces := (Finset.mem_sdiff.1 σ.2).2
      have hφeq : φ σ.1 = rt0ExtPhi G S fluxFaces u σ.1 := by
        change rt0ExtPhi G S fluxFaces u σ.1 +
          (if σ.1 ∈ fluxFaces then subOutSign G S σ.1 * z σ.1 else 0) = _
        rw [ite_eq_right hnf, add_zero]
      rw [hφeq]
      calc faceArea G σ.1 * β σ.1 * (subOutSign G S σ.1 * rt0ExtPhi G S fluxFaces u σ.1) *
            (subOutSign G S σ.1 * ψ σ.1)
          = faceArea G σ.1 * β σ.1 * rt0ExtPhi G S fluxFaces u σ.1 * ψ σ.1 *
              (subOutSign G S σ.1) ^ 2 := by ring
        _ = ψ σ.1 * (faceArea G σ.1 * β σ.1 * rt0ExtPhi G S fluxFaces u σ.1) := by
            rw [hsq]; ring
    · simp
  have hBdryTerm (bdry : Finset G.FaceIdx) (coeff : G.FaceIdx → ℝ) :
      (∑ σ ∈ bdry, faceArea G σ * coeff σ * (subOutSign G S σ * ψ σ)) =
      ∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces}, ψ σ.1 *
        (if σ.1 ∈ bdry then faceArea G σ.1 * coeff σ.1 * subOutSign G S σ.1 else 0) := by
    have hsubB : (∑ σ ∈ bdry, faceArea G σ * coeff σ * (subOutSign G S σ * ψ σ)) =
        ∑ σ ∈ (subFaces G S \ fluxFaces).filter (· ∈ bdry),
          faceArea G σ * coeff σ * (subOutSign G S σ * ψ σ) := by
      symm
      refine Finset.sum_subset (fun σ hσ ↦ (Finset.mem_filter.1 hσ).2) fun σ hσ hnot ↦ ?_
      have hns : σ ∉ subFaces G S \ fluxFaces := fun hs ↦ hnot (Finset.mem_filter.2 ⟨hs, hσ⟩)
      rw [hψ σ hns, mul_zero, mul_zero]
    rw [hsubB, Finset.sum_filter,
      ← Finset.sum_coe_sort (subFaces G S \ fluxFaces) (fun σ ↦
        if σ ∈ bdry then faceArea G σ * coeff σ * (subOutSign G S σ * ψ σ) else 0)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> ring
  have hCellL : (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K)) =
      ∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces}, ψ σ.1 *
        ∑ K ∈ S, (aCell K φ (rt0FaceHat G σ.1) -
          cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ.1) K) := by
    calc (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K))
        = ∑ K ∈ S, ∑ σ : {σ // σ ∈ subFaces G S \ fluxFaces},
            (ψ σ.1 * aCell K φ (rt0FaceHat G σ.1) -
              cellVolume G K * p K * (ψ σ.1 * rt0CellDiv G (rt0FaceHat G σ.1) K)) := by
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [aCell_eq_sum_subtype G ha _ hψ K, rt0CellDiv_eq_sum_subtype G _ hψ K,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ σ : {σ // σ ∈ subFaces G S \ fluxFaces}, ∑ K ∈ S,
            ψ σ.1 * (aCell K φ (rt0FaceHat G σ.1) -
              cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ.1) K) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun K _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hCellL, hRobL, hBdryTerm robinFaces lam, hBdryTerm dirFaces g, ← Finset.sum_add_distrib]
  have hneg1 : -(∑ σ : {σ // σ ∈ subFaces G S \ fluxFaces}, ψ σ.1 *
      (if σ.1 ∈ robinFaces then faceArea G σ.1 * lam σ.1 * subOutSign G S σ.1 else 0)) -
      ∑ σ : {σ // σ ∈ subFaces G S \ fluxFaces}, ψ σ.1 *
      (if σ.1 ∈ dirFaces then faceArea G σ.1 * g σ.1 * subOutSign G S σ.1 else 0) =
      ∑ σ : {σ // σ ∈ subFaces G S \ fluxFaces}, (-(ψ σ.1 *
        (if σ.1 ∈ robinFaces then faceArea G σ.1 * lam σ.1 * subOutSign G S σ.1 else 0)) -
        ψ σ.1 * (if σ.1 ∈ dirFaces then
          faceArea G σ.1 * g σ.1 * subOutSign G S σ.1 else 0)) := by
    simp_rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [hneg1]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hσ := hcoords.1 σ
  calc ψ σ.1 * (∑ K ∈ S, (aCell K φ (rt0FaceHat G σ.1) -
          cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
        ψ σ.1 * (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
          rt0ExtPhi G S fluxFaces u σ.1 else 0)
      = ψ σ.1 * ((∑ K ∈ S, (aCell K φ (rt0FaceHat G σ.1) -
          cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ.1) K)) +
          (if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
            rt0ExtPhi G S fluxFaces u σ.1 else 0)) := by ring
    _ = ψ σ.1 * (-(if σ.1 ∈ robinFaces then
          faceArea G σ.1 * lam σ.1 * subOutSign G S σ.1 else 0) -
          (if σ.1 ∈ dirFaces then
            faceArea G σ.1 * g σ.1 * subOutSign G S σ.1 else 0)) := by rw [hσ]
    _ = _ := by ring

private lemma rt0MixedLinOp_eq_rhs_iff (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces : Finset G.FaceIdx} (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (robinFaces dirFaces : Finset G.FaceIdx) (β z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S})) :
    rt0MixedLinOp G S ha fluxFaces robinFaces β u =
      rt0MixedRhs G S aCell fluxFaces robinFaces dirFaces z lam g f ↔
      IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f
        (rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z) (rt0ExtP G S fluxFaces u) := by
  rw [rt0MixedLinOp_eq_rhs_iff_coords G S ha]
  refine ⟨rt0MixedLinOp_eq_rhs_mp G S ha hFluxSub robinFaces dirFaces β z lam g f u, fun hSol ↦
    ⟨fun σ ↦ ?_, fun K ↦ hSol.2.2.2.2 K.1 K.2⟩⟩
  let φ := rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z
  have hhat := hSol.2.2.2.1 (rt0FaceHat G σ.1)
    (fun τ hτ ↦ rt0FaceHat_apply_ne G fun heq ↦ hτ (heq ▸ (Finset.mem_sdiff.1 σ.2).1))
    (fun τ hτ ↦ rt0FaceHat_apply_ne G fun heq ↦ (Finset.mem_sdiff.1 σ.2).2 (heq ▸ hτ))
  have hRobTerm : (∑ τ ∈ robinFaces, faceArea G τ * β τ * (subOutSign G S τ * φ τ) *
      (subOutSign G S τ * rt0FaceHat G σ.1 τ)) =
      if σ.1 ∈ robinFaces then faceArea G σ.1 * β σ.1 *
        rt0ExtPhi G S fluxFaces u σ.1 else 0 := by
    by_cases hσR : σ.1 ∈ robinFaces
    · rw [ite_eq_left hσR, Finset.sum_eq_single σ.1
        (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero])
        (fun h ↦ absurd hσR h)]
      have hsq : (subOutSign G S σ.1) ^ 2 = 1 := subOutSign_sq G S σ.1
      have hnf : σ.1 ∉ fluxFaces := (Finset.mem_sdiff.1 σ.2).2
      have hφeq : φ σ.1 = rt0ExtPhi G S fluxFaces u σ.1 := by
        change rt0ExtPhi G S fluxFaces u σ.1 +
          (if σ.1 ∈ fluxFaces then subOutSign G S σ.1 * z σ.1 else 0) = _
        rw [ite_eq_right hnf, add_zero]
      rw [rt0FaceHat_apply_self, mul_one, hφeq]
      calc faceArea G σ.1 * β σ.1 * (subOutSign G S σ.1 * rt0ExtPhi G S fluxFaces u σ.1) *
            subOutSign G S σ.1
          = faceArea G σ.1 * β σ.1 * rt0ExtPhi G S fluxFaces u σ.1 *
              (subOutSign G S σ.1) ^ 2 := by ring
        _ = faceArea G σ.1 * β σ.1 * rt0ExtPhi G S fluxFaces u σ.1 := by rw [hsq, mul_one]
    · rw [ite_eq_right hσR]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hne : τ ≠ σ.1 := fun heq ↦ hσR (heq ▸ hτ)
      rw [rt0FaceHat_apply_ne G hne, mul_zero, mul_zero]
  have hBdrySingle (bdry : Finset G.FaceIdx) (coeff : G.FaceIdx → ℝ) :
      (∑ τ ∈ bdry, faceArea G τ * coeff τ * (subOutSign G S τ * rt0FaceHat G σ.1 τ)) =
      if σ.1 ∈ bdry then faceArea G σ.1 * coeff σ.1 * subOutSign G S σ.1 else 0 := by
    by_cases hσB : σ.1 ∈ bdry
    · rw [ite_eq_left hσB, Finset.sum_eq_single σ.1
        (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero])
        (fun h ↦ absurd hσB h), rt0FaceHat_apply_self, mul_one]
    · rw [ite_eq_right hσB]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hne : τ ≠ σ.1 := fun heq ↦ hσB (heq ▸ hτ)
      rw [rt0FaceHat_apply_ne G hne, mul_zero, mul_zero]
  rw [hRobTerm, hBdrySingle robinFaces lam, hBdrySingle dirFaces g] at hhat
  exact hhat

private def rt0MixedPack (S : Finset G.CellIdx) (fluxFaces : Finset G.FaceIdx)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) :
    EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ fluxFaces} ⊕
      {K : G.CellIdx // K ∈ S}) :=
  WithLp.toLp 2 (Sum.elim (fun σ ↦ φ σ.1) (fun K ↦ p K.1))

private lemma rt0MixedPack_eq {S : Finset G.CellIdx} {fluxFaces : Finset G.FaceIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    {robinFaces dirFaces : Finset G.FaceIdx} {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ}
    {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p) :
    rt0ExtPhi G S fluxFaces (rt0MixedPack G S fluxFaces φ p) + rt0ZLift G S fluxFaces z = φ ∧
      rt0ExtP G S fluxFaces (rt0MixedPack G S fluxFaces φ p) = p := by
  refine ⟨funext fun σ ↦ ?_, funext fun K ↦ ?_⟩
  · change rt0ExtPhi G S fluxFaces (rt0MixedPack G S fluxFaces φ p) σ +
      (if σ ∈ fluxFaces then subOutSign G S σ * z σ else 0) = φ σ
    by_cases hσ : σ ∈ subFaces G S \ fluxFaces
    · have hnf : σ ∉ fluxFaces := (Finset.mem_sdiff.1 hσ).2
      have hphi : rt0ExtPhi G S fluxFaces (rt0MixedPack G S fluxFaces φ p) σ = φ σ :=
        dite_eq_left hσ
      rw [hphi, ite_eq_right hnf, add_zero]
    · rw [rt0ExtPhi_of_notMem G S fluxFaces _ hσ, zero_add]
      by_cases hf : σ ∈ fluxFaces
      · have hsq : subOutSign G S σ * subOutSign G S σ = 1 := by
          simpa only [sq] using subOutSign_sq G S σ
        rw [ite_eq_left hf, ← hSol.2.2.1 σ hf, ← mul_assoc, hsq, one_mul]
      · have hns : σ ∉ subFaces G S := fun hsub ↦ hσ (Finset.mem_sdiff.2 ⟨hsub, hf⟩)
        rw [ite_eq_right hf, hSol.1 σ hns]
  · by_cases hK : K ∈ S
    · exact dite_eq_left hK
    · exact (rt0ExtP_of_notMem G S fluxFaces _ hK).trans (hSol.2.1 K hK).symm

/-- Existence and uniqueness of the mixed $\mathrm{RT}_0$ subgrid solution on `S` when every cell
of `S` reaches a Dirichlet or Robin face (`ReachesBoundaryFaces G S (robinFaces ∪ dirFaces)`),
`fluxFaces` lies on the subgrid boundary disjointly from `robinFaces ∪ dirFaces`, and `β ≥ 0`
on `robinFaces`. -/
theorem existsUnique_rt0MixedSolution {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (hDisjFR : Disjoint fluxFaces robinFaces) (hDisjFD : Disjoint fluxFaces dirFaces)
    {β : G.FaceIdx → ℝ} (hβ : ∀ σ ∈ robinFaces, 0 ≤ β σ)
    (hReach : ReachesBoundaryFaces G S (robinFaces ∪ dirFaces))
    (z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ) :
    ∃! sol : (G.FaceIdx → ℝ) × (G.CellIdx → ℝ),
      IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f sol.1 sol.2 := by
  have hInj : Function.Injective (rt0MixedLinOp G S ha fluxFaces robinFaces β) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hsol0 : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β 0 0 0 0
        (rt0ExtPhi G S fluxFaces u) (rt0ExtP G S fluxFaces u) := by
      have hz0 : rt0ZLift G S fluxFaces 0 = 0 := by ext σ; simp [rt0ZLift]
      have hr0 : rt0MixedRhs G S aCell fluxFaces robinFaces dirFaces 0 0 0 0 = 0 := by
        ext idx; rcases idx with σ | K
        · simp [rt0MixedRhs, hz0, ha.zero_left]
        · simp [rt0MixedRhs, hz0]
      have heq := (rt0MixedLinOp_eq_rhs_iff G S ha hFluxSub robinFaces dirFaces β 0 0 0 0 u).1
        (hu.trans hr0.symm)
      simpa [hz0] using heq
    obtain ⟨hφ0, hp0⟩ := eq_zero_of_isRT0MixedSolution_homog G ha hFluxSub hDisjFR hDisjFD
      hβ hReach hsol0
    ext idx; rcases idx with σ | K
    · have h1 := congrFun hφ0 σ.1
      simpa [rt0ExtPhi, σ.2] using h1
    · have h1 := congrFun hp0 K.1
      simpa [rt0ExtP, K.2] using h1
  have hSurj := LinearMap.injective_iff_surjective.1 hInj
  obtain ⟨u, hu⟩ := hSurj (rt0MixedRhs G S aCell fluxFaces robinFaces dirFaces z lam g f)
  refine ⟨(rt0ExtPhi G S fluxFaces u + rt0ZLift G S fluxFaces z, rt0ExtP G S fluxFaces u),
    (rt0MixedLinOp_eq_rhs_iff G S ha hFluxSub robinFaces dirFaces β z lam g f u).1 hu, ?_⟩
  rintro ⟨φ, p⟩ hsol
  have hdiff := IsRT0MixedSolution.sub G ha hsol
    ((rt0MixedLinOp_eq_rhs_iff G S ha hFluxSub robinFaces dirFaces β z lam g f u).1 hu)
  simp only [sub_self] at hdiff
  obtain ⟨hφ0, hp0⟩ := eq_zero_of_isRT0MixedSolution_homog G ha hFluxSub hDisjFR hDisjFD
    hβ hReach hdiff
  exact Prod.ext (sub_eq_zero.1 hφ0) (sub_eq_zero.1 hp0)

/-- Canonical unique solution pair `(φ, p)` to the well-posed mixed $\mathrm{RT}_0$ subgrid
problem `IsRT0MixedSolution`. -/
def rt0MixedSolution {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (hDisjFR : Disjoint fluxFaces robinFaces) (hDisjFD : Disjoint fluxFaces dirFaces)
    {β : G.FaceIdx → ℝ} (hβ : ∀ σ ∈ robinFaces, 0 ≤ β σ)
    (hReach : ReachesBoundaryFaces G S (robinFaces ∪ dirFaces))
    (z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ) :
    (G.FaceIdx → ℝ) × (G.CellIdx → ℝ) :=
  Classical.choose
    (existsUnique_rt0MixedSolution G ha hFluxSub hDisjFR hDisjFD hβ hReach z lam g f).exists

theorem rt0MixedSolution_spec {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (hDisjFR : Disjoint fluxFaces robinFaces) (hDisjFD : Disjoint fluxFaces dirFaces)
    {β : G.FaceIdx → ℝ} (hβ : ∀ σ ∈ robinFaces, 0 ≤ β σ)
    (hReach : ReachesBoundaryFaces G S (robinFaces ∪ dirFaces))
    (z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ) :
    IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f
      (rt0MixedSolution G ha hFluxSub hDisjFR hDisjFD hβ hReach z lam g f).1
      (rt0MixedSolution G ha hFluxSub hDisjFR hDisjFD hβ hReach z lam g f).2 :=
  Classical.choose_spec
    (existsUnique_rt0MixedSolution G ha hFluxSub hDisjFR hDisjFD hβ hReach z lam g f).exists

theorem rt0MixedSolution_eq {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (hDisjFR : Disjoint fluxFaces robinFaces) (hDisjFD : Disjoint fluxFaces dirFaces)
    {β : G.FaceIdx → ℝ} (hβ : ∀ σ ∈ robinFaces, 0 ≤ β σ)
    (hReach : ReachesBoundaryFaces G S (robinFaces ∪ dirFaces))
    {z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ} {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hsol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p) :
    (φ, p) = rt0MixedSolution G ha hFluxSub hDisjFR hDisjFD hβ hReach z lam g f :=
  (existsUnique_rt0MixedSolution G ha hFluxSub hDisjFR hDisjFD hβ hReach z lam g f).unique hsol
    (rt0MixedSolution_spec G ha hFluxSub hDisjFR hDisjFD hβ hReach z lam g f)

/-- Well-posedness specialization for the exact $L^2$-integral inverse-permeability form
`rt0MatrixCellInner G (fun x ↦ (KMat x)⁻¹)` induced by any measurable uniformly elliptic SPD
permeability tensor `KMat`. -/
theorem existsUnique_rt0MixedSolution_inv {S : Finset G.CellIdx}
    {KMat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {cMin cMax : ℝ}
    (hcMin : 0 < cMin) (hMeas : ∀ K, AEStronglyMeasurable KMat (volume.restrict (G.cellSet K)))
    (hSymm : ∀ K, ∀ x ∈ G.cellSet K, (KMat x).IsSymm)
    (hLo : ∀ K, ∀ x ∈ G.cellSet K, ∀ v, cMin * ‖v‖ ^ 2 ≤ ⟪(KMat x).toEuclideanLin v, v⟫)
    (hUp : ∀ K, ∀ x ∈ G.cellSet K, ∀ v, ⟪(KMat x).toEuclideanLin v, v⟫ ≤ cMax * ‖v‖ ^ 2)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (hDisjFR : Disjoint fluxFaces robinFaces) (hDisjFD : Disjoint fluxFaces dirFaces)
    {β : G.FaceIdx → ℝ} (hβ : ∀ σ ∈ robinFaces, 0 ≤ β σ)
    (hReach : ReachesBoundaryFaces G S (robinFaces ∪ dirFaces))
    (z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ) :
    ∃! sol : (G.FaceIdx → ℝ) × (G.CellIdx → ℝ),
      IsRT0MixedSolution G S (rt0MatrixCellInner G fun x ↦ (KMat x)⁻¹)
        fluxFaces robinFaces dirFaces β z lam g f sol.1 sol.2 :=
  existsUnique_rt0MixedSolution G
    (isCellStiffness_rt0MatrixCellInner_inv G hcMin hMeas hSymm hLo hUp)
    hFluxSub hDisjFR hDisjFD hβ hReach z lam g f

/-- Adding a constant `c` to pressure on all cells in `S` preserves pure-Neumann subgrid
solutions (where all boundary faces of `S` carry prescribed normal fluxes). -/
theorem IsRT0MixedSolution.add_const_pressure {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ}
    {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ} (c : ℝ)
    (hsol : IsRT0MixedSolution G S aCell (subBoundaryFaces G S) ∅ ∅ β z lam g f φ p) :
    IsRT0MixedSolution G S aCell (subBoundaryFaces G S) ∅ ∅ β z lam g f φ
      (fun K ↦ if K ∈ S then p K + c else 0) := by
  refine ⟨hsol.1, fun K hK ↦ ite_eq_right hK, hsol.2.2.1, fun ψ hψ1 hψ2 ↦ ?_, hsol.2.2.2.2⟩
  have hdiv0 : ∑ K ∈ S, cellVolume G K * c * rt0CellDiv G ψ K = 0 := by
    rw [sum_sub_cellVolume_mul_rt0CellDiv G S ψ (fun _ ↦ c)]
    have h1 : (∑ σ ∈ subInteriorFaces G S, ∑ K ∈ subIncidentCells G S σ,
        cellFaceSign G K σ * faceArea G σ * ψ σ * c) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        simp_rw [mul_assoc]
        rw [← Finset.sum_mul, cellFaceSign_subInteriorFaces_add G hσ, zero_mul]
    have h2 : (∑ σ ∈ subBoundaryFaces G S,
        subOutSign G S σ * faceArea G σ * ψ σ * c) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by rw [hψ2 σ hσ, mul_zero, zero_mul]
    rw [h1, h2, add_zero]
  have hL : (∑ K ∈ S, (aCell K φ ψ -
      cellVolume G K * (if K ∈ S then p K + c else 0) * rt0CellDiv G ψ K)) =
      (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K)) := by
    calc (∑ K ∈ S, (aCell K φ ψ -
          cellVolume G K * (if K ∈ S then p K + c else 0) * rt0CellDiv G ψ K))
        = ∑ K ∈ S, ((aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K) -
            cellVolume G K * c * rt0CellDiv G ψ K) := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          rw [ite_eq_left hK]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, hdiv0, sub_zero]
  have hbase := hsol.2.2.2.1 ψ hψ1 hψ2
  simpa only [Finset.sum_empty, add_zero] using hL.trans (by simpa using hbase)

private lemma range_eq_ker_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    LinearMap.range T = (LinearMap.ker T)ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x, rfl⟩ y hy
    rw [LinearMap.mem_ker] at hy
    rw [real_inner_comm, hT x y, hy, inner_zero_right]
  · have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
    omega

private lemma mem_ker_rt0MixedLinOp_pureNeumann_iff {S : Finset G.CellIdx}
    (hConn : IsSubgridConnected G S)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (β : G.FaceIdx → ℝ)
    (u : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ subBoundaryFaces G S} ⊕
      {K : G.CellIdx // K ∈ S})) :
    u ∈ LinearMap.ker (rt0MixedLinOp G S ha (subBoundaryFaces G S) ∅ β) ↔
      rt0ExtPhi G S (subBoundaryFaces G S) u = 0 ∧
      ∃ c : ℝ, ∀ K ∈ S, rt0ExtP G S (subBoundaryFaces G S) u K = c := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hu
    have hsol0 : IsRT0MixedSolution G S aCell (subBoundaryFaces G S) ∅ ∅ β 0 0 0 0
        (rt0ExtPhi G S (subBoundaryFaces G S) u)
        (rt0ExtP G S (subBoundaryFaces G S) u) := by
      have hz0 : rt0ZLift G S (subBoundaryFaces G S) 0 = 0 := by ext σ; simp [rt0ZLift]
      have hr0 : rt0MixedRhs G S aCell (subBoundaryFaces G S) ∅ ∅ 0 0 0 0 = 0 := by
        ext idx; rcases idx with σ | K
        · simp [rt0MixedRhs, hz0, ha.zero_left]
        · simp [rt0MixedRhs, hz0]
      have heq := (rt0MixedLinOp_eq_rhs_iff G S ha Finset.Subset.rfl ∅ ∅ β 0 0 0 0 u).1
        (hu.trans hr0.symm)
      simpa [hz0] using heq
    obtain ⟨hφ0, hp_adj, _⟩ := homog_kernel_properties G ha Finset.Subset.rfl
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) hsol0
    refine ⟨hφ0, ?_⟩
    by_cases hne : S.Nonempty
    · obtain ⟨K₀, hK₀⟩ := hne
      refine ⟨rt0ExtP G S (subBoundaryFaces G S) u K₀, fun K hK ↦ ?_⟩
      have hconst : ∀ {A B}, Relation.ReflTransGen (SubCellAdj G S) A B →
          rt0ExtP G S (subBoundaryFaces G S) u A =
            rt0ExtP G S (subBoundaryFaces G S) u B := fun h ↦ by
        induction h with
        | refl => rfl
        | tail _ hadj ih => exact ih.trans (hp_adj hadj)
      exact hconst (hConn K hK K₀ hK₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun K hK ↦ absurd (hne ▸ hK) (Finset.notMem_empty _)⟩
  · rintro ⟨hφ0, c, hc⟩
    ext idx; rcases idx with σ | K
    · simp only [rt0MixedLinOp, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        PiLp.zero_apply, hφ0, ha.zero_left, zero_sub, Finset.notMem_empty, ↓reduceIte, add_zero]
      have hsum : (∑ K ∈ S, -(cellVolume G K * rt0ExtP G S (subBoundaryFaces G S) u K *
          rt0CellDiv G (rt0FaceHat G σ.1) K)) = 0 := by
        have h1 : ∀ K ∈ S, -(cellVolume G K * rt0ExtP G S (subBoundaryFaces G S) u K *
            rt0CellDiv G (rt0FaceHat G σ.1) K) =
            -c * (cellVolume G K * (1 : ℝ) * rt0CellDiv G (rt0FaceHat G σ.1) K) :=
          fun K hK ↦ by rw [hc K hK]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
          cellVolume_mul_rt0CellDiv_hat_subIncident]
        have hσInt : σ.1 ∈ subInteriorFaces G S := by
          have hmem : σ.1 ∈ subInteriorFaces G S ∪ subBoundaryFaces G S :=
            (subInteriorFaces_union_subBoundaryFaces G S).symm ▸ (Finset.mem_sdiff.1 σ.2).1
          exact (Finset.mem_union.1 hmem).resolve_right (Finset.mem_sdiff.1 σ.2).2
        have hint : (∑ K ∈ subIncidentCells G S σ.1,
            cellFaceSign G K σ.1 * faceArea G σ.1) = 0 := by
          rw [← Finset.sum_mul, cellFaceSign_subInteriorFaces_add G hσInt, zero_mul]
        simp_rw [mul_one]
        rw [hint, mul_zero]
      exact hsum
    · simp only [rt0MixedLinOp, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
        PiLp.zero_apply, hφ0, rt0CellDiv_zero, mul_zero, neg_zero]

private lemma sum_cellVolume_mul_rt0CellDiv_zLift (S : Finset G.CellIdx) (z : G.FaceIdx → ℝ) :
    ∑ K ∈ S, cellVolume G K * rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K =
      ∑ σ ∈ subBoundaryFaces G S, faceArea G σ * z σ := by
  have h1 : (∑ K ∈ S, cellVolume G K * rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K) =
      ∑ K ∈ S, cellVolume G K * (1 : ℝ) *
        rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K :=
    Finset.sum_congr rfl fun K _ ↦ by ring
  rw [h1, sum_sub_cellVolume_mul_rt0CellDiv]
  have hint : (∑ σ ∈ subInteriorFaces G S, ∑ K ∈ subIncidentCells G S σ,
      cellFaceSign G K σ * faceArea G σ * rt0ZLift G S (subBoundaryFaces G S) z σ * 1) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      simp_rw [mul_one, mul_assoc]
      rw [← Finset.sum_mul, cellFaceSign_subInteriorFaces_add G hσ, zero_mul]
  rw [hint, zero_add]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hsq : subOutSign G S σ * subOutSign G S σ = 1 := by
    simpa only [sq] using subOutSign_sq G S σ
  change subOutSign G S σ * faceArea G σ *
    (if σ ∈ subBoundaryFaces G S then subOutSign G S σ * z σ else 0) * 1 = _
  rw [ite_eq_left hσ, mul_one]
  calc subOutSign G S σ * faceArea G σ * (subOutSign G S σ * z σ)
      = faceArea G σ * z σ * (subOutSign G S σ * subOutSign G S σ) := by ring
    _ = faceArea G σ * z σ := by rw [hsq, mul_one]

/-- Discrete Fredholm compatibility theorem for connected pure-Neumann subgrids:
a mixed $\mathrm{RT}_0$ solution on `S` with prescribed boundary fluxes `z` exists iff the source
integral balances the outward boundary flux, `∑ K ∈ S, |K| f_K = ∑ σ ∈ ∂S, |σ| z_σ`. -/
theorem exists_rt0MixedPureNeumann_iff {S : Finset G.CellIdx} (hConn : IsSubgridConnected G S)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (β z lam g : G.FaceIdx → ℝ) (f : G.CellIdx → ℝ) :
    (∃ φ p, IsRT0MixedSolution G S aCell (subBoundaryFaces G S) ∅ ∅ β z lam g f φ p) ↔
      ∑ K ∈ S, cellVolume G K * f K = ∑ σ ∈ subBoundaryFaces G S, faceArea G σ * z σ := by
  let L := rt0MixedLinOp G S ha (subBoundaryFaces G S) ∅ β
  let rhs := rt0MixedRhs G S aCell (subBoundaryFaces G S) ∅ ∅ z lam g f
  have hzDiv := sum_cellVolume_mul_rt0CellDiv_zLift G S z
  constructor
  · rintro ⟨φ, p, hsol⟩
    have hu : L (rt0MixedPack G S (subBoundaryFaces G S) φ p) = rhs :=
      (rt0MixedLinOp_eq_rhs_iff G S ha Finset.Subset.rfl ∅ ∅ β z lam g f _).2
        (by
          have heq := rt0MixedPack_eq G hsol
          rwa [heq.1, heq.2])
    have hrhs_mem : rhs ∈ (LinearMap.ker L)ᗮ := by
      rw [← range_eq_ker_orthogonal (rt0MixedLinOp_isSymmetric G S ha (subBoundaryFaces G S) ∅ β)]
      exact ⟨_, hu⟩
    let oneP : EuclideanSpace ℝ ({σ : G.FaceIdx // σ ∈ subFaces G S \ subBoundaryFaces G S} ⊕
        {K : G.CellIdx // K ∈ S}) := WithLp.toLp 2 (Sum.elim
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
    have hone_ker : oneP ∈ LinearMap.ker L :=
      (mem_ker_rt0MixedLinOp_pureNeumann_iff G hConn ha β oneP).2 ⟨funext fun σ ↦ by
        by_cases hσ : σ ∈ subFaces G S \ subBoundaryFaces G S
        · simp [rt0ExtPhi, hσ, oneP]
        · simp [rt0ExtPhi, hσ], 1, fun K hK ↦ by simp [rt0ExtP, hK, oneP]⟩
    have hinner0 := hrhs_mem oneP hone_ker
    rw [real_inner_comm, PiLp.inner_apply, Fintype.sum_sum_type] at hinner0
    simp only [RCLike.inner_apply, conj_trivial, oneP, Sum.elim_inl,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, one_mul, rhs, rt0MixedRhs]
      at hinner0
    have hsum : (∑ K : {K : G.CellIdx // K ∈ S},
        -(cellVolume G K.1 * (f K.1 -
          rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K.1))) =
        -(∑ K ∈ S, cellVolume G K * f K -
          ∑ K ∈ S, cellVolume G K *
            rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact (Finset.sum_attach S fun K ↦
        -(cellVolume G K * (f K - rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K))).trans
        (Finset.sum_congr rfl fun K _ ↦ by ring)
    rw [hsum, hzDiv] at hinner0
    linarith
  · intro hbal
    have hrhs_mem : rhs ∈ (LinearMap.ker L)ᗮ := fun u hu ↦ by
      obtain ⟨hφ0, c, hc⟩ := (mem_ker_rt0MixedLinOp_pureNeumann_iff G hConn ha β u).1 hu
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      have h1 : (∑ σ : {σ : G.FaceIdx // σ ∈ subFaces G S \ subBoundaryFaces G S},
          inner ℝ (u (Sum.inl σ)) (rhs (Sum.inl σ))) = 0 :=
        Finset.sum_eq_zero fun σ _ ↦ by
          have hσ0 := congrFun hφ0 σ.1
          have hu0 : u (Sum.inl σ) = 0 := by simpa [rt0ExtPhi, σ.2] using hσ0
          simp [hu0]
      have h2 : (∑ K : {K : G.CellIdx // K ∈ S},
          inner ℝ (u (Sum.inr K)) (rhs (Sum.inr K))) =
          -c * (∑ K ∈ S, cellVolume G K * f K -
            ∑ K ∈ S, cellVolume G K *
              rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K) := by
        simp only [RCLike.inner_apply, conj_trivial, rhs, rt0MixedRhs, Sum.elim_inr]
        have hstep : (∑ K : {K : G.CellIdx // K ∈ S},
            -(cellVolume G K.1 * (f K.1 -
              rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K.1)) * u (Sum.inr K)) =
            ∑ K ∈ S, (-c) * (cellVolume G K * f K -
              cellVolume G K * rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K) := by
          calc (∑ K : {K : G.CellIdx // K ∈ S},
                -(cellVolume G K.1 * (f K.1 -
                  rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K.1)) * u (Sum.inr K))
              = ∑ K ∈ S.attach, (-c) * (cellVolume G K.1 * f K.1 -
                  cellVolume G K.1 *
                    rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K.1) := by
                refine Finset.sum_congr rfl fun K _ ↦ ?_
                have hKeq : u (Sum.inr K) = c := by simpa [rt0ExtP, K.2] using hc K.1 K.2
                rw [hKeq]; ring
            _ = _ := Finset.sum_attach S fun K ↦ (-c) * (cellVolume G K * f K -
                  cellVolume G K * rt0CellDiv G (rt0ZLift G S (subBoundaryFaces G S) z) K)
        rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h1, h2, zero_add, hzDiv, hbal, sub_self, mul_zero]
    rw [← range_eq_ker_orthogonal (rt0MixedLinOp_isSymmetric G S ha (subBoundaryFaces G S) ∅ β)]
      at hrhs_mem
    obtain ⟨u, hu⟩ := hrhs_mem
    exact ⟨_, _, (rt0MixedLinOp_eq_rhs_iff G S ha Finset.Subset.rfl ∅ ∅ β z lam g f u).1 hu⟩

end MixedVariational

end FiniteElement.RectangularRT0
