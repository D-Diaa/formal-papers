/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.SpectralFortin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Oversampled Constrained Energy Minimizing Mixed Basis and Global Coincidence

Develops coarse-aligned rectangular sub-patches (`IsCoarseAligned`), the divergence-constrained
graph norm (`graphNormSqOn`, `graphNormOn`), the auxiliary-orthogonal velocity kernel
(`divOrthSubmodule`), the saddle-point constrained energy minimizing (CEM) multiscale basis
operators on arbitrary coarse-aligned patches (`cemBasisMap`, `cemBasisVel`, `cemBasisPress`),
the global and oversampled CEM velocity spaces (`globalCemSubmodule`, `oversampledCemSubmodule`),
the global weighted-projected source identity (`sProjSource`, `IsMixedCemGalerkinSol`),
contrast-free a priori velocity error bounds via the spectral Fortin lifting, and the Céa
best-approximation and Pythagorean orthogonality theorems. All declarations are proved under
standard Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.IsCoarseAligned`, `FiniteElement.MixedCEM.graphNormSqOn`,
  `FiniteElement.MixedCEM.graphNormOn`, `FiniteElement.MixedCEM.divOrthSubmodule`:
  coarse-aligned sub-rectangles, constrained graph norm, and auxiliary-orthogonal velocity kernel.
* `FiniteElement.MixedCEM.cemBasisMap`, `FiniteElement.MixedCEM.cemBasisVel`,
  `FiniteElement.MixedCEM.cemBasisPress`, `FiniteElement.MixedCEM.globalCemBasisVel`,
  `FiniteElement.MixedCEM.localCemBasisVel`, `FiniteElement.MixedCEM.globalCemSubmodule`,
  `FiniteElement.MixedCEM.oversampledCemSubmodule`:
  CEM basis saddle-point well-posedness, energy stability, and oversampled/global basis spaces.
* `FiniteElement.MixedCEM.sProjSource`, `FiniteElement.MixedCEM.IsMixedCemGalerkinSol`,
  `FiniteElement.MixedCEM.exists_unique_globalCemGalerkinSol`,
  `FiniteElement.MixedCEM.darcyNormOn_sub_globalCem_le`,
  `FiniteElement.MixedCEM.darcyNormOn_sub_globalCem_auxWeight_le`,
  `FiniteElement.MixedCEM.darcyNormOn_sub_globalCem_auxWeight_le_l2`:
  global CEM Galerkin coincidence and contrast-free global error bounds.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

/-! ### 1. Coarse-Aligned Patches, Constrained Graph Norm, and Auxiliary-Orthogonal Kernel -/

/-- A fine sub-rectangle `S` is coarse-aligned when all four index bounds are multiples of the
coarse refinement factors `G.subN1` and `G.subN2`, i.e., `S` is a union of coarse blocks. -/
def IsCoarseAligned (G : NestedGrid2D) (S : FineSubRect G) : Prop :=
  G.subN1 ∣ S.i0 ∧ G.subN1 ∣ S.i1 ∧ G.subN2 ∣ S.j0 ∧ G.subN2 ∣ S.j1

lemma isCoarseAligned_def (G : NestedGrid2D) (S : FineSubRect G) :
    IsCoarseAligned G S ↔
      G.subN1 ∣ S.i0 ∧ G.subN1 ∣ S.i1 ∧ G.subN2 ∣ S.j0 ∧ G.subN2 ∣ S.j1 := Iff.rfl

@[simp, grind =] lemma isCoarseAligned_iff {G : NestedGrid2D} {S : FineSubRect G} :
    IsCoarseAligned G S ↔
      G.subN1 ∣ S.i0 ∧ G.subN1 ∣ S.i1 ∧ G.subN2 ∣ S.j0 ∧ G.subN2 ∣ S.j1 := Iff.rfl

theorem isCoarseAligned_fullRect (G : NestedGrid2D) : IsCoarseAligned G G.fullRect := by
  simp only [isCoarseAligned_iff, G.fullRect_i0, G.fullRect_i1, G.fullRect_j0, G.fullRect_j1]
  change G.subN1 ∣ 0 ∧ G.subN1 ∣ G.coarseN1 * G.subN1 ∧
    G.subN2 ∣ 0 ∧ G.subN2 ∣ G.coarseN2 * G.subN2
  exact ⟨dvd_zero _, ⟨G.coarseN1, mul_comm _ _⟩, dvd_zero _, ⟨G.coarseN2, mul_comm _ _⟩⟩

theorem isCoarseAligned_coarseRect (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2) :
    IsCoarseAligned G (G.coarseRect I J) := by
  simp only [isCoarseAligned_iff, G.coarseRect_i0, G.coarseRect_i1, G.coarseRect_j0,
    G.coarseRect_j1]
  exact ⟨⟨I.1, mul_comm _ _⟩, ⟨I.1 + 1, mul_comm _ _⟩, ⟨J.1, mul_comm _ _⟩,
    ⟨J.1 + 1, mul_comm _ _⟩⟩

theorem isCoarseAligned_patchRect (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (ℓ : ℕ) : IsCoarseAligned G (G.patchRect I J ℓ) := by
  simp only [isCoarseAligned_iff, G.patchRect_i0, G.patchRect_i1, G.patchRect_j0,
    G.patchRect_j1]
  exact ⟨⟨I.1 - ℓ, mul_comm _ _⟩, ⟨min (I.1 + ℓ + 1) G.coarseN1, mul_comm _ _⟩,
    ⟨J.1 - ℓ, mul_comm _ _⟩, ⟨min (J.1 + ℓ + 1) G.coarseN2, mul_comm _ _⟩⟩

private def coarseBlockFilter (G : NestedGrid2D) (S : FineSubRect G) :
    Finset (Fin G.coarseN1 × Fin G.coarseN2) :=
  Finset.univ.filter fun p ↦
    S.i0 / G.subN1 ≤ p.1.1 ∧ p.1.1 < S.i1 / G.subN1 ∧
      S.j0 / G.subN2 ≤ p.2.1 ∧ p.2.1 < S.j1 / G.subN2

private lemma coarseRect_cells_subset_or_disjoint_of_isCoarseAligned {G : NestedGrid2D}
    {S : FineSubRect G} (hS : IsCoarseAligned G S) (p : Fin G.coarseN1 × Fin G.coarseN2) :
    (p ∈ coarseBlockFilter G S → (G.coarseRect p.1 p.2).cells ⊆ S.cells) ∧
      (p ∉ coarseBlockFilter G S → Disjoint (G.coarseRect p.1 p.2).cells S.cells) := by
  obtain ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨l0, hl0⟩, ⟨l1, hl1⟩⟩ := hS
  have hi0 : S.i0 / G.subN1 = k0 := by rw [hk0, mul_comm, Nat.mul_div_cancel _ G.subN1_pos]
  have hi1 : S.i1 / G.subN1 = k1 := by rw [hk1, mul_comm, Nat.mul_div_cancel _ G.subN1_pos]
  have hj0 : S.j0 / G.subN2 = l0 := by rw [hl0, mul_comm, Nat.mul_div_cancel _ G.subN2_pos]
  have hj1 : S.j1 / G.subN2 = l1 := by rw [hl1, mul_comm, Nat.mul_div_cancel _ G.subN2_pos]
  constructor
  · intro hp c hc
    simp only [coarseBlockFilter, Finset.mem_filter, Finset.mem_univ, true_and,
      hi0, hi1, hj0, hj1] at hp
    simp only [FineSubRect.mem_cells_iff, G.coarseRect_i0, G.coarseRect_i1,
      G.coarseRect_j0, G.coarseRect_j1] at hc ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hk0, mul_comm]; exact (Nat.mul_le_mul_right G.subN1 hp.1).trans hc.1
    · rw [hk1, mul_comm]; exact hc.2.1.trans_le (Nat.mul_le_mul_right G.subN1 hp.2.1)
    · rw [hl0, mul_comm]; exact (Nat.mul_le_mul_right G.subN2 hp.2.2.1).trans hc.2.2.1
    · rw [hl1, mul_comm]; exact hc.2.2.2.trans_le (Nat.mul_le_mul_right G.subN2 hp.2.2.2)
  · intro hp
    simp only [coarseBlockFilter, Finset.mem_filter, Finset.mem_univ, true_and,
      hi0, hi1, hj0, hj1, not_and, not_lt] at hp
    rw [Finset.disjoint_left]; intro c hc hcS
    simp only [FineSubRect.mem_cells_iff, G.coarseRect_i0, G.coarseRect_i1,
      G.coarseRect_j0, G.coarseRect_j1] at hc hcS
    by_cases h1 : k0 ≤ p.1.1
    · by_cases h2 : p.1.1 < k1
      · by_cases h3 : l0 ≤ p.2.1
        · have h4 := hp h1 h2 h3
          have : S.j1 ≤ c.2.1 := by
            rw [hl1, mul_comm]; exact (Nat.mul_le_mul_right G.subN2 h4).trans hc.2.2.1
          omega
        · have h3' : p.2.1 + 1 ≤ l0 := by omega
          have : c.2.1 < S.j0 := by
            rw [hl0, mul_comm]; exact hc.2.2.2.trans_le (Nat.mul_le_mul_right G.subN2 h3')
          omega
      · have h2' : k1 ≤ p.1.1 := by omega
        have : S.i1 ≤ c.1.1 := by
          rw [hk1, mul_comm]; exact (Nat.mul_le_mul_right G.subN1 h2').trans hc.1
        omega
    · have h1' : p.1.1 + 1 ≤ k0 := by omega
      have : c.1.1 < S.i0 := by
        rw [hk0, mul_comm]; exact hc.2.1.trans_le (Nat.mul_le_mul_right G.subN1 h1')
      omega

private lemma cells_eq_biUnion_coarseBlockFilter_of_isCoarseAligned {G : NestedGrid2D}
    {S : FineSubRect G} (hS : IsCoarseAligned G S) :
    S.cells = (coarseBlockFilter G S).biUnion fun p ↦ (G.coarseRect p.1 p.2).cells := by
  ext c
  constructor
  · intro hc
    have hfull : c ∈ G.fullCells := by simp
    rw [← G.biUnion_coarseRect_cells, Finset.mem_biUnion] at hfull
    obtain ⟨p, _, hp⟩ := hfull
    refine Finset.mem_biUnion.2 ⟨p, ?_, hp⟩
    by_contra hnot
    exact Finset.disjoint_left.1
      ((coarseRect_cells_subset_or_disjoint_of_isCoarseAligned hS p).2 hnot) hp hc
  · intro hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨p, hp, hc'⟩ := hc
    exact (coarseRect_cells_subset_or_disjoint_of_isCoarseAligned hS p).1 hp hc'

theorem rectIndicator_mem_auxPressureSubmodule_of_isCoarseAligned {G : NestedGrid2D}
    {S : FineSubRect G} (hS : IsCoarseAligned G S) (κ w : P0Space G.fineN1 G.fineN2)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    rectIndicator G S ∈ auxPressureSubmodule G κ w Jcount := by
  classical
  have hsum : rectIndicator G S = ∑ p ∈ coarseBlockFilter G S, coarseIndicator G p.1 p.2 := by
    ext i j; rw [Finset.sum_apply, Finset.sum_apply, rectIndicator_apply]
    have hmem : (i, j) ∈ S.cells ↔
        (G.coarseColOfFine i, G.coarseRowOfFine j) ∈ coarseBlockFilter G S := by
      rw [cells_eq_biUnion_coarseBlockFilter_of_isCoarseAligned hS, Finset.mem_biUnion]
      exact ⟨fun ⟨p, hp, hij⟩ ↦ by
        obtain ⟨h1, h2⟩ := (G.mem_coarseRect_cells_iff p.1 p.2 i j).1 hij
        rwa [h1, h2], fun hp ↦ ⟨_, hp, G.mem_coarseRect_coarseOfFine i j⟩⟩
    have hite : ∀ p ∈ coarseBlockFilter G S, coarseIndicator G p.1 p.2 i j =
        if p = (G.coarseColOfFine i, G.coarseRowOfFine j) then 1 else 0 := fun p _ ↦ by
      rw [coarseIndicator_apply]
      split_ifs with h1 h2 h2
      · rfl
      · obtain ⟨ha, hb⟩ := (G.mem_coarseRect_cells_iff p.1 p.2 i j).1 h1
        exact absurd (Prod.ext ha.symm hb.symm) h2
      · subst h2; exact absurd (G.mem_coarseRect_coarseOfFine i j) h1
      · rfl
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
    split_ifs with h1 h2 h2 <;> [rfl; exact absurd (hmem.1 h1) h2; exact absurd (hmem.2 h2) h1; rfl]
  rw [hsum]
  exact Submodule.sum_mem _ fun p _ ↦
    coarseIndicator_mem_auxPressureSubmodule G p.1 p.2 κ w (hJ p.1 p.2)

private lemma localSProj_eq_localSProj_restrictPressure (G : NestedGrid2D) (I : Fin G.coarseN1)
    (J : Fin G.coarseN2) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    localSProj G I J κ w (Jcount I J) q =
      localSProj G I J κ w (Jcount I J) (restrictPressure G (G.coarseRect I J) q) := by
  have hL := restrictPressure_sProj_coarseRect G I J κ w Jcount q
  have hR : restrictPressure G (G.coarseRect I J) (sProj G κ w Jcount q) =
      localSProj G I J κ w (Jcount I J) q := by
    rw [sProj_eq_sum_localSProj, map_sum, Finset.sum_eq_single (I, J)]
    · exact restrictPressure_eq_self (localSProj_mem_rectPressure G I J κ w (Jcount I J) q)
    · intro x _ hne; ext i j; rw [restrictPressure_apply]; split_ifs with hij
      · exact mem_rectPressureSubmodule_iff.1
          (localSProj_mem_rectPressure G x.1 x.2 κ w (Jcount x.1 x.2) q) i j
          (Finset.disjoint_right.1 (G.coarseRect_cells_disjoint hne) hij)
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact hR.symm.trans hL

private lemma localSProj_restrictPressure_eq_ite_of_isCoarseAligned {G : NestedGrid2D}
    {S : FineSubRect G} (hS : IsCoarseAligned G S) (p : Fin G.coarseN1 × Fin G.coarseN2)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (q : P0Space G.fineN1 G.fineN2) :
    localSProj G p.1 p.2 κ w (Jcount p.1 p.2) (restrictPressure G S q) =
      if p ∈ coarseBlockFilter G S then localSProj G p.1 p.2 κ w (Jcount p.1 p.2) q else 0 := by
  rw [localSProj_eq_localSProj_restrictPressure]
  split_ifs with hp
  · have hsub := (coarseRect_cells_subset_or_disjoint_of_isCoarseAligned hS p).1 hp
    have hres : restrictPressure G (G.coarseRect p.1 p.2) (restrictPressure G S q) =
        restrictPressure G (G.coarseRect p.1 p.2) q := by
      ext i j; simp only [restrictPressure_apply]
      split_ifs with hc hs
      · rfl
      · exact absurd (hsub hc) hs
      · rfl
    rw [hres, ← localSProj_eq_localSProj_restrictPressure]
  · have hdisj := (coarseRect_cells_subset_or_disjoint_of_isCoarseAligned hS p).2 hp
    have hres : restrictPressure G (G.coarseRect p.1 p.2) (restrictPressure G S q) = 0 := by
      ext i j; simp only [restrictPressure_apply, Pi.zero_apply]
      split_ifs with hc hs
      · exact absurd hs (Finset.disjoint_left.1 hdisj hc)
      · rfl
      · rfl
    rw [hres, map_zero]

lemma sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned {G : NestedGrid2D}
    {S : FineSubRect G} (hS : IsCoarseAligned G S) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sProj G κ w Jcount (restrictPressure G S q) =
      restrictPressure G S (sProj G κ w Jcount q) := by
  rw [sProj_eq_sum_localSProj, sProj_eq_sum_localSProj, map_sum (restrictPressure G S)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [localSProj_restrictPressure_eq_ite_of_isCoarseAligned hS p κ w Jcount q]
  split_ifs with hp
  · symm; refine restrictPressure_eq_self ?_
    have hsub := (coarseRect_cells_subset_or_disjoint_of_isCoarseAligned hS p).1 hp
    exact mem_rectPressureSubmodule_iff.2 fun i j hij ↦ mem_rectPressureSubmodule_iff.1
      (localSProj_mem_rectPressure G p.1 p.2 κ w (Jcount p.1 p.2) q) i j fun hc ↦ hij (hsub hc)
  · symm; ext i j; rw [restrictPressure_apply]; split_ifs with hij
    · have hdisj := (coarseRect_cells_subset_or_disjoint_of_isCoarseAligned hS p).2 hp
      exact mem_rectPressureSubmodule_iff.1
        (localSProj_mem_rectPressure G p.1 p.2 κ w (Jcount p.1 p.2) q) i j
        (Finset.disjoint_right.1 hdisj hij)
    · rfl

theorem sProj_mem_rectPressure_of_isCoarseAligned {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) {q : P0Space G.fineN1 G.fineN2}
    (hq : q ∈ rectPressureSubmodule G S) :
    sProj G κ w Jcount q ∈ rectPressureSubmodule G S := by
  rw [← restrictPressure_eq_self hq,
    sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS]
  exact restrictPressure_mem G S _

private lemma sFormOn_fullCells_restrictPressure_eq {G : NestedGrid2D} (S : FineSubRect G)
    (w p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w G.fullCells (restrictPressure G S p) q = sFormOn G w S.cells p q := by
  simp only [sFormOn_def]
  rw [← Finset.sum_subset (show S.cells ⊆ G.fullCells from fun c _ ↦ by simp)]
  · exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]
  · intro c _ hc; simp [hc]

theorem sFormOn_sProj_eq_on_cells_of_isCoarseAligned {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w S.cells (sProj G κ w Jcount p) (sProj G κ w Jcount q) =
      sFormOn G w G.fullCells (sProj G κ w Jcount (restrictPressure G S p))
        (sProj G κ w Jcount (restrictPressure G S q)) := by
  rw [sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS,
    sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS,
    sFormOn_fullCells_restrictPressure_eq, sFormOn_restrictPressure_right]

lemma sFormOn_cells_sProj_right_of_isCoarseAligned {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (p q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w S.cells (sProj G κ w Jcount p) (sProj G κ w Jcount q) =
      sFormOn G w S.cells (sProj G κ w Jcount p) q := by
  rw [sFormOn_sProj_eq_on_cells_of_isCoarseAligned hS, sFormOn_symm_sProj,
    sProj_idem hκ hw, sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS,
    sFormOn_fullCells_restrictPressure_eq, sFormOn_symm G w S.cells,
    sFormOn_restrictPressure_left, ← sFormOn_fullCells_restrictPressure_eq,
    ← sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS,
    sFormOn_symm_sProj, sFormOn_fullCells_restrictPressure_eq, sFormOn_symm]

lemma restrictPressure_mem_auxPressureSubmodule_of_isCoarseAligned {G : NestedGrid2D}
    {S : FineSubRect G} (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ w Jcount) :
    restrictPressure G S p ∈ auxPressureSubmodule G κ w Jcount := by
  rw [← sProj_eq_self_of_mem hκ hw hp,
    ← sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS]
  exact sProj_mem_auxPressure G κ w Jcount _

/-- Constrained graph bilinear form
$a_T(\kappa; u, v) + \int_T w^{-1} (\mathrm{div}_h\, u)(\mathrm{div}_h\, v)\,dx$ on cell subset
`T`. -/
def graphFormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) : ℝ :=
  darcyFormOn G T κ u v +
    ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
      RT0Space.divOp G u c.1 c.2 * RT0Space.divOp G v c.1 c.2

lemma graphFormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G T κ w u v =
      darcyFormOn G T κ u v +
        ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
          RT0Space.divOp G u c.1 c.2 * RT0Space.divOp G v c.1 c.2 := by rfl

/-- Squared constrained graph norm
$\|v\|_{a(T)}^2 + \|w^{-1/2} \mathrm{div}_h\, v\|_{L^2(T)}^2$ on cell subset `T`. -/
def graphNormSqOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) : ℝ :=
  darcyNormSqOn G T κ v +
    ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G v c.1 c.2) ^ 2

lemma graphNormSqOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    graphNormSqOn G T κ w v =
      darcyNormSqOn G T κ v +
        ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G v c.1 c.2) ^ 2 := by
  rfl

lemma graphNormSqOn_eq_graphFormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    graphNormSqOn G T κ w v = graphFormOn G T κ w v v := by
  simp only [graphNormSqOn_def, graphFormOn_def, darcyNormSqOn_eq]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Constrained graph norm $\|v\|_{\mathrm{graph},T}$ on cell subset `T`. -/
def graphNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) : ℝ :=
  Real.sqrt (graphNormSqOn G T κ w v)

lemma graphNormOn_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    graphNormOn G T κ w v = Real.sqrt (graphNormSqOn G T κ w v) := by rfl

lemma graphNormSqOn_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 ≤ w i j)
    (v : RT0Space G.fineN1 G.fineN2) : 0 ≤ graphNormSqOn G T κ w v := by
  rw [graphNormSqOn_def, darcyNormSqOn_eq]
  refine add_nonneg (darcyFormOn_self_nonneg G T hκ v) (Finset.sum_nonneg fun c _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (G.cellArea_pos c.1 c.2).le (inv_nonneg.2 (hw c.1 c.2)))
    (sq_nonneg _)

lemma graphNormOn_nonneg (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    0 ≤ graphNormOn G T κ w v := Real.sqrt_nonneg _

lemma sq_graphNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 ≤ w i j)
    (v : RT0Space G.fineN1 G.fineN2) :
    graphNormOn G T κ w v ^ 2 = graphNormSqOn G T κ w v :=
  Real.sq_sqrt (graphNormSqOn_nonneg G T hκ hw v)

lemma darcyNormSqOn_le_graphNormSqOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 ≤ w i j)
    (v : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T κ v ≤ graphNormSqOn G T κ w v := by
  rw [graphNormSqOn_def]; refine le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (G.cellArea_pos c.1 c.2).le (inv_nonneg.2 (hw c.1 c.2)))
    (sq_nonneg _)

theorem darcyNormOn_le_graphNormOn (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ : P0Space G.fineN1 G.fineN2) {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 ≤ w i j)
    (v : RT0Space G.fineN1 G.fineN2) :
    darcyNormOn G T κ v ≤ graphNormOn G T κ w v := by
  rw [darcyNormOn_def, graphNormOn_def]
  exact Real.sqrt_le_sqrt (darcyNormSqOn_le_graphNormSqOn G T κ hw v)

lemma graphNormSqOn_mono (G : NestedGrid2D) {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (h : T₁ ⊆ T₂) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 ≤ w i j) (v : RT0Space G.fineN1 G.fineN2) :
    graphNormSqOn G T₁ κ w v ≤ graphNormSqOn G T₂ κ w v := by
  rw [graphNormSqOn_def, graphNormSqOn_def]
  refine add_le_add (darcyNormSqOn_mono G h hκ v) (Finset.sum_le_sum_of_subset_of_nonneg h ?_)
  intro c _ _
  exact mul_nonneg (mul_nonneg (G.cellArea_pos c.1 c.2).le (inv_nonneg.2 (hw c.1 c.2)))
    (sq_nonneg _)

lemma graphNormOn_mono (G : NestedGrid2D) {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (h : T₁ ⊆ T₂) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 ≤ w i j) (v : RT0Space G.fineN1 G.fineN2) :
    graphNormOn G T₁ κ w v ≤ graphNormOn G T₂ κ w v := by
  rw [graphNormOn_def, graphNormOn_def]
  exact Real.sqrt_le_sqrt (graphNormSqOn_mono G h hκ hw v)

lemma graphNormSqOn_union_disjoint (G : NestedGrid2D)
    {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)} (h : Disjoint T₁ T₂)
    (κ w : P0Space G.fineN1 G.fineN2) (v : RT0Space G.fineN1 G.fineN2) :
    graphNormSqOn G (T₁ ∪ T₂) κ w v =
      graphNormSqOn G T₁ κ w v + graphNormSqOn G T₂ κ w v := by
  classical
  simp only [graphNormSqOn_def, darcyNormSqOn_eq, darcyFormOn_union_disjoint G h,
    Finset.sum_union h]
  ring

private lemma graphFormOn_symm (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G T κ w u v = graphFormOn G T κ w v u := by
  simp only [graphFormOn_def, darcyFormOn_symm G T κ u v]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma graphFormOn_add_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (u₁ u₂ v : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G T κ w (u₁ + u₂) v =
      graphFormOn G T κ w u₁ v + graphFormOn G T κ w u₂ v := by
  simp only [graphFormOn_def, darcyFormOn_add_left, map_add, Pi.add_apply,
    mul_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma graphFormOn_add_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (u v₁ v₂ : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G T κ w u (v₁ + v₂) =
      graphFormOn G T κ w u v₁ + graphFormOn G T κ w u v₂ := by
  rw [graphFormOn_symm, graphFormOn_add_left, graphFormOn_symm G T κ w v₁ u,
    graphFormOn_symm G T κ w v₂ u]

private lemma graphFormOn_smul_left (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G T κ w (c • u) v = c * graphFormOn G T κ w u v := by
  simp only [graphFormOn_def, darcyFormOn_smul_left, map_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_add]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma graphFormOn_smul_right (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (c : ℝ) (u v : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G T κ w u (c • v) = c * graphFormOn G T κ w u v := by
  rw [graphFormOn_symm, graphFormOn_smul_left, graphFormOn_symm]

private lemma graphFormOn_self_nonneg (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 ≤ w i j) (u : RT0Space G.fineN1 G.fineN2) :
    0 ≤ graphFormOn G T κ w u u := by
  rw [← graphNormSqOn_eq_graphFormOn]; exact graphNormSqOn_nonneg G T hκ hw u

theorem abs_graphFormOn_le_mul_graphNormOn (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 ≤ w i j) (u v : RT0Space G.fineN1 G.fineN2) :
    |graphFormOn G T κ w u v| ≤ graphNormOn G T κ w u * graphNormOn G T κ w v := by
  have hsq : graphFormOn G T κ w u v ^ 2 ≤
      graphNormSqOn G T κ w u * graphNormSqOn G T κ w v := by
    rw [graphNormSqOn_eq_graphFormOn, graphNormSqOn_eq_graphFormOn]
    have hpos := graphFormOn_self_nonneg G T hκ hw
    have hexp (t : ℝ) : 0 ≤ graphFormOn G T κ w u u + 2 * t * graphFormOn G T κ w u v +
        t ^ 2 * graphFormOn G T κ w v v := by
      have heq : graphFormOn G T κ w (u + t • v) (u + t • v) =
          graphFormOn G T κ w u u + 2 * t * graphFormOn G T κ w u v +
            t ^ 2 * graphFormOn G T κ w v v := by
        rw [graphFormOn_add_left, graphFormOn_add_right, graphFormOn_add_right,
          graphFormOn_smul_left, graphFormOn_smul_right, graphFormOn_smul_right,
          graphFormOn_smul_left, graphFormOn_symm G T κ w v u]; ring
      exact heq ▸ hpos (u + t • v)
    by_cases hvv : graphFormOn G T κ w v v = 0
    · have huv : graphFormOn G T κ w u v = 0 := by
        by_contra hne
        have h1 := hexp (-(graphFormOn G T κ w u u + 1) / (2 * graphFormOn G T κ w u v))
        rw [hvv, mul_zero, add_zero] at h1
        have h2 : 2 * (-(graphFormOn G T κ w u u + 1) / (2 * graphFormOn G T κ w u v)) *
            graphFormOn G T κ w u v = -(graphFormOn G T κ w u u + 1) := by field_simp
        linarith
      simp [huv, hvv]
    · have hvv_pos : 0 < graphFormOn G T κ w v v := lt_of_le_of_ne (hpos v) (Ne.symm hvv)
      have h1 := mul_nonneg hvv_pos.le (hexp (-graphFormOn G T κ w u v / graphFormOn G T κ w v v))
      have h2 : graphFormOn G T κ w v v * (graphFormOn G T κ w u u +
          2 * (-graphFormOn G T κ w u v / graphFormOn G T κ w v v) * graphFormOn G T κ w u v +
          (-graphFormOn G T κ w u v / graphFormOn G T κ w v v) ^ 2 *
            graphFormOn G T κ w v v) =
          graphFormOn G T κ w u u * graphFormOn G T κ w v v -
            graphFormOn G T κ w u v ^ 2 := by field_simp; ring
      linarith
  rw [graphNormOn_def, graphNormOn_def, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (graphNormSqOn_nonneg G T hκ hw u)]
  exact Real.sqrt_le_sqrt hsq

theorem graphNormOn_add_le (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 ≤ w i j)
    (u v : RT0Space G.fineN1 G.fineN2) :
    graphNormOn G T κ w (u + v) ≤ graphNormOn G T κ w u + graphNormOn G T κ w v := by
  have hcs := abs_graphFormOn_le_mul_graphNormOn G T hκ hw u v
  rw [graphNormOn_def]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (graphNormOn_nonneg _ _ _ _ _)
    (graphNormOn_nonneg _ _ _ _ _), ?_⟩
  have hexp : graphNormSqOn G T κ w (u + v) =
      graphNormSqOn G T κ w u + 2 * graphFormOn G T κ w u v + graphNormSqOn G T κ w v := by
    simp only [graphNormSqOn_eq_graphFormOn]
    rw [graphFormOn_add_left, graphFormOn_add_right, graphFormOn_add_right,
      graphFormOn_symm G T κ w v u]; ring
  rw [add_sq, sq_graphNormOn G T hκ hw u, sq_graphNormOn G T hκ hw v, hexp]
  linarith [le_abs_self (graphFormOn G T κ w u v)]

/-- Auxiliary-orthogonal velocity kernel $V_{h,0}^{\mathrm{orth}} \subseteq V_{h,0}(\Omega)$
consisting of global no-flow fields whose divergence vanishes against `ker (sProj G κ w Jcount)`. -/
def divOrthSubmodule (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    Submodule ℝ (RT0Space G.fineN1 G.fineN2) where
  carrier := {v | v ∈ globalNoFlowSubmodule G ∧
    ∀ r, sProj G κ w Jcount r = 0 → bFormOn G G.fullCells v r = 0}
  zero_mem' := ⟨(globalNoFlowSubmodule G).zero_mem, fun _ _ ↦ bFormOn_zero_left _ _ _⟩
  add_mem' {u v} hu hv := ⟨(globalNoFlowSubmodule G).add_mem hu.1 hv.1,
    fun r hr ↦ by rw [bFormOn_add_left, hu.2 r hr, hv.2 r hr, add_zero]⟩
  smul_mem' c {v} hv := ⟨(globalNoFlowSubmodule G).smul_mem c hv.1,
    fun r hr ↦ by rw [bFormOn_smul_left, hv.2 r hr, mul_zero]⟩

@[simp, grind =] lemma mem_divOrthSubmodule_iff {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    {v : RT0Space G.fineN1 G.fineN2} :
    v ∈ divOrthSubmodule G κ w Jcount ↔
      v ∈ globalNoFlowSubmodule G ∧
        ∀ r, sProj G κ w Jcount r = 0 → bFormOn G G.fullCells v r = 0 := Iff.rfl

lemma divOrthSubmodule_le_globalNoFlowSubmodule (G : NestedGrid2D)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    divOrthSubmodule G κ w Jcount ≤ globalNoFlowSubmodule G := fun _ hv ↦ hv.1

private lemma sFormOn_eq_zero_iff_of_mem_rectPressure {G : NestedGrid2D} {S : FineSubRect G}
    {w : P0Space G.fineN1 G.fineN2} (hw : ∀ i j, 0 < w i j)
    {q : P0Space G.fineN1 G.fineN2} (hq : q ∈ rectPressureSubmodule G S) :
    sFormOn G w S.cells q q = 0 ↔ q = 0 := by
  constructor
  · intro hz
    have hnn : ∀ c ∈ S.cells, 0 ≤ G.cellArea c.1 c.2 * w c.1 c.2 * q c.1 c.2 * q c.1 c.2 :=
      fun c _ ↦ by
        have : G.cellArea c.1 c.2 * w c.1 c.2 * q c.1 c.2 * q c.1 c.2 =
            G.cellArea c.1 c.2 * w c.1 c.2 * (q c.1 c.2) ^ 2 := by ring
        rw [this]; exact mul_nonneg (mul_nonneg (G.cellArea_pos c.1 c.2).le (hw c.1 c.2).le)
          (sq_nonneg _)
    rw [sFormOn_def, Finset.sum_eq_zero_iff_of_nonneg hnn] at hz
    ext i j
    by_cases hij : (i, j) ∈ S.cells
    · have h0 := hz (i, j) hij
      have hpos : 0 < G.cellArea i j * w i j := mul_pos (G.cellArea_pos i j) (hw i j)
      have hsq : (q i j) ^ 2 = 0 := by nlinarith
      exact (pow_eq_zero_iff two_ne_zero).1 hsq
    · exact (mem_rectPressureSubmodule_iff.1 hq) i j hij
  · rintro rfl; exact sFormOn_zero_left G w S.cells 0

theorem mem_divOrthSubmodule_iff_inv_mul_divOp_mem {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} {v : RT0Space G.fineN1 G.fineN2} :
    v ∈ divOrthSubmodule G κ w Jcount ↔
      v ∈ globalNoFlowSubmodule G ∧
        (fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v i j) ∈ auxPressureSubmodule G κ w Jcount := by
  let qv : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v i j
  have hbv (r : P0Space G.fineN1 G.fineN2) :
      bFormOn G G.fullCells v r = sFormOn G w G.fullCells qv r := by
    simp only [bFormOn_def, sFormOn_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hwc : w c.1 c.2 ≠ 0 := (hw c.1 c.2).ne'
    dsimp [qv]; field_simp
  refine and_congr_right fun _ ↦ ⟨fun horth ↦ ?_, fun hq r hr ↦ ?_⟩
  · have hproj0 : sProj G κ w Jcount (qv - sProj G κ w Jcount qv) = 0 := by
      rw [map_sub, sProj_idem hκ hw, sub_self]
    have h0 := horth (qv - sProj G κ w Jcount qv) hproj0
    have hsym := sFormOn_sub_sProj_eq_zero hκ hw qv (sProj_mem_auxPressure G κ w Jcount qv)
    have hdiff : sFormOn G w G.fullCells (qv - sProj G κ w Jcount qv)
        (qv - sProj G κ w Jcount qv) = 0 := by
      rw [sFormOn_sub_left, ← hbv, h0, zero_sub, neg_eq_zero, sFormOn_symm, hsym]
    rw [← G.fullRect_cells] at hdiff
    have hfull : qv - sProj G κ w Jcount qv = 0 :=
      (sFormOn_eq_zero_iff_of_mem_rectPressure hw (by simp)).1 hdiff
    change qv ∈ auxPressureSubmodule G κ w Jcount
    rw [sub_eq_zero.1 hfull]
    exact sProj_mem_auxPressure G κ w Jcount qv
  · change qv ∈ auxPressureSubmodule G κ w Jcount at hq
    rw [hbv, ← sProj_eq_self_of_mem hκ hw hq, sFormOn_symm_sProj, hr, sFormOn_zero_right]

/-! ### 2. Constrained Energy Minimizing Basis Operator on Coarse-Aligned Patches -/

/-- Saddle-point CEM basis operator on `V_{h,0}(S) × Q_h(S)` sending `(ψ, q)` to the linear
functional
`(v, r) ↦ a_S(κ; ψ, v) - b_S(v, q) + b_S(ψ, r) + s_S(w; π_s q, π_s r)`. -/
def cemBasisMap (G : NestedGrid2D) (S : FineSubRect G) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    (↥(patchBubbleSubmodule G S) × ↥(rectPressureSubmodule G S)) →ₗ[ℝ]
      Module.Dual ℝ (↥(patchBubbleSubmodule G S) × ↥(rectPressureSubmodule G S)) where
  toFun x :=
    { toFun := fun y ↦
        darcyFormOn G S.cells κ x.1.1 y.1.1 - bFormOn G S.cells y.1.1 x.2.1 +
          bFormOn G S.cells x.1.1 y.2.1 +
          sFormOn G w S.cells (sProj G κ w Jcount x.2.1) (sProj G κ w Jcount y.2.1)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, darcyFormOn_add_right,
          bFormOn_add_left, bFormOn_add_right, map_add, sFormOn_add_right]; ring
      map_smul' := fun c y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, darcyFormOn_smul_right,
          bFormOn_smul_left, bFormOn_smul_right, map_smul, sFormOn_smul_right,
          RingHom.id_apply, smul_eq_mul]; ring }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, darcyFormOn_add_left, bFormOn_add_right, bFormOn_add_left,
      map_add, sFormOn_add_left]; ring
  map_smul' c x := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, darcyFormOn_smul_left, bFormOn_smul_right, bFormOn_smul_left,
      map_smul, sFormOn_smul_left, RingHom.id_apply, smul_eq_mul]; ring

@[simp, grind =] lemma cemBasisMap_apply (G : NestedGrid2D) (S : FineSubRect G)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (x y : ↥(patchBubbleSubmodule G S) × ↥(rectPressureSubmodule G S)) :
    cemBasisMap G S κ w Jcount x y =
      darcyFormOn G S.cells κ x.1.1 y.1.1 - bFormOn G S.cells y.1.1 x.2.1 +
        bFormOn G S.cells x.1.1 y.2.1 +
        sFormOn G w S.cells (sProj G κ w Jcount x.2.1) (sProj G κ w Jcount y.2.1) := by rfl

/-- Injectivity (`ker = ⊥`) of `cemBasisMap` on any coarse-aligned patch `S` whenever `κ, w > 0`
and `∀ I J, 1 ≤ Jcount I J`. -/
theorem ker_cemBasisMap_eq_bot {G : NestedGrid2D} {S : FineSubRect G} (hS : IsCoarseAligned G S)
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    LinearMap.ker (cemBasisMap G S κ w Jcount) = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro ⟨ψ, q⟩ hx; rw [LinearMap.mem_ker] at hx
  have hdiag : darcyNormSqOn G S.cells κ ψ.1 +
      sFormOn G w S.cells (sProj G κ w Jcount q.1) (sProj G κ w Jcount q.1) = 0 := by
    have ht := LinearMap.congr_fun hx (ψ, q)
    simp only [cemBasisMap_apply, LinearMap.zero_apply] at ht; rw [darcyNormSqOn_eq]; linarith
  have hd_nn : 0 ≤ darcyNormSqOn G S.cells κ ψ.1 := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G S.cells hκ ψ.1
  have hs_nn := sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) S.cells (sProj G κ w Jcount q.1)
  have hψ0 : ψ = 0 := by
    by_contra hne
    exact (darcyNormSqOn_pos_of_mem_patchBubble hκ ψ.2 fun h ↦ hne (Subtype.ext h)).ne'
      (by linarith)
  subst hψ0
  have hproj0 : sProj G κ w Jcount q.1 = 0 := (sFormOn_eq_zero_iff_of_mem_rectPressure hw
    (sProj_mem_rectPressure_of_isCoarseAligned hS κ w Jcount q.2)).1 (by linarith)
  have hzm : zeroMeanProj G S q.1 = 0 :=
    zeroMeanProj_eq_zero_of_forall_bFormOn_eq_zero fun v hv ↦ by
      have ht := LinearMap.congr_fun hx (⟨v, hv⟩, 0)
      simpa [cemBasisMap_apply] using ht
  have hq_const : q.1 = rectMean G S q.1 • rectIndicator G S := by
    ext i j; have hzm_ij := congrFun (congrFun hzm i) j; rw [zeroMeanProj_apply] at hzm_ij
    change _ = rectMean G S q.1 * rectIndicator G S i j; rw [rectIndicator_apply]
    split_ifs at hzm_ij ⊢ with hij
    · change q.1 i j - rectMean G S q.1 = 0 at hzm_ij; linarith
    · rw [mul_zero]; exact (mem_rectPressureSubmodule_iff.1 q.2) i j hij
  have hq_aux : q.1 ∈ auxPressureSubmodule G κ w Jcount := hq_const ▸
    (auxPressureSubmodule G κ w Jcount).smul_mem _
      (rectIndicator_mem_auxPressureSubmodule_of_isCoarseAligned hS κ w hJ)
  have hq0 : q = 0 := Subtype.ext (show q.1 = 0 by
    rw [← sProj_eq_self_of_mem hκ hw hq_aux, hproj0])
  subst hq0; rfl

private def cemBasisEquiv {G : NestedGrid2D} {S : FineSubRect G} (hS : IsCoarseAligned G S)
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    (↥(patchBubbleSubmodule G S) × ↥(rectPressureSubmodule G S)) ≃ₗ[ℝ]
      Module.Dual ℝ (↥(patchBubbleSubmodule G S) × ↥(rectPressureSubmodule G S)) := by
  have hinj : Function.Injective (cemBasisMap G S κ w Jcount) :=
    LinearMap.ker_eq_bot.1 (ker_cemBasisMap_eq_bot hS hκ hw hJ)
  have hsurj : Function.Surjective (cemBasisMap G S κ w Jcount) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  exact LinearEquiv.ofBijective (cemBasisMap G S κ w Jcount) ⟨hinj, hsurj⟩

private def cemBasisRhs (G : NestedGrid2D) (S : FineSubRect G) (w : P0Space G.fineN1 G.fineN2) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ]
      Module.Dual ℝ (↥(patchBubbleSubmodule G S) × ↥(rectPressureSubmodule G S)) where
  toFun p :=
    { toFun := fun y ↦ sFormOn G w S.cells p y.2.1
      map_add' := fun y₁ y₂ ↦ by simp [sFormOn_add_right]
      map_smul' := fun c y ↦ by simp [sFormOn_smul_right] }
  map_add' p₁ p₂ := LinearMap.ext fun y ↦ by simp [sFormOn_add_left]
  map_smul' c p := LinearMap.ext fun y ↦ by simp [sFormOn_smul_left]

private def cemBasisSolOp (G : NestedGrid2D) (S : FineSubRect G) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ]
      ↥(patchBubbleSubmodule G S) × ↥(rectPressureSubmodule G S) := by
  classical
  exact if h : IsCoarseAligned G S ∧ (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j) ∧
      (∀ I J, 1 ≤ Jcount I J) then
    (cemBasisEquiv h.1 h.2.1 h.2.2.1 h.2.2.2).symm.toLinearMap.comp (cemBasisRhs G S w)
  else 0

/-- Velocity component $\psi_S(p) \in V_{h,0}(S)$ of the constrained energy minimizing basis map
on coarse-aligned patch `S`. -/
def cemBasisVel (G : NestedGrid2D) (S : FineSubRect G) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 :=
  (patchBubbleSubmodule G S).subtype.comp
    ((LinearMap.fst ℝ _ _).comp (cemBasisSolOp G S κ w Jcount))

/-- Lagrange multiplier pressure component $q_S(p) \in Q_h(S)$ of the constrained energy
minimizing basis map on coarse-aligned patch `S`. -/
def cemBasisPress (G : NestedGrid2D) (S : FineSubRect G) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 :=
  (rectPressureSubmodule G S).subtype.comp
    ((LinearMap.snd ℝ _ _).comp (cemBasisSolOp G S κ w Jcount))

theorem cemBasisVel_mem_patchBubble (G : NestedGrid2D) (S : FineSubRect G)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (p : P0Space G.fineN1 G.fineN2) :
    cemBasisVel G S κ w Jcount p ∈ patchBubbleSubmodule G S :=
  (cemBasisSolOp G S κ w Jcount p).1.2

theorem cemBasisPress_mem_rectPressure (G : NestedGrid2D) (S : FineSubRect G)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (p : P0Space G.fineN1 G.fineN2) :
    cemBasisPress G S κ w Jcount p ∈ rectPressureSubmodule G S :=
  (cemBasisSolOp G S κ w Jcount p).2.2

private lemma cemBasisMap_sol_eq {G : NestedGrid2D} {S : FineSubRect G} (hS : IsCoarseAligned G S)
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (p : P0Space G.fineN1 G.fineN2) :
    cemBasisMap G S κ w Jcount (cemBasisSolOp G S κ w Jcount p) = cemBasisRhs G S w p := by
  classical
  dsimp [cemBasisSolOp]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hS, hκ, hw, hJ⟩)]
  exact (cemBasisEquiv hS hκ hw hJ).apply_symm_apply (cemBasisRhs G S w p)

/-- First CEM variational equation:
$a_S(\kappa; \psi_S(p), v) - b_S(v, q_S(p)) = 0$ for all $v \in V_{h,0}(S)$. -/
theorem darcyFormOn_cemBasisVel_sub_bFormOn_eq_zero {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) (p : P0Space G.fineN1 G.fineN2)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S) :
    darcyFormOn G S.cells κ (cemBasisVel G S κ w Jcount p) v -
      bFormOn G S.cells v (cemBasisPress G S κ w Jcount p) = 0 := by
  have h := LinearMap.congr_fun (cemBasisMap_sol_eq hS hκ hw hJ p) (⟨v, hv⟩, 0)
  simp only [cemBasisMap_apply, Submodule.coe_zero, bFormOn_zero_right, add_zero, map_zero,
    sFormOn_zero_right] at h
  have hrhs : cemBasisRhs G S w p (⟨v, hv⟩, 0) = 0 := by simp [cemBasisRhs]
  rw [hrhs] at h; exact h

/-- Second CEM variational equation on `Q_h(S)` and all of `Q_h`:
$s_S(w; \pi_s q_S(p), \pi_s r) + b_S(\psi_S(p), r) = s_S(w; p, r)$ for all $r \in Q_h$. -/
theorem sFormOn_sProj_cemBasisPress_add_bFormOn_eq {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) (p r : P0Space G.fineN1 G.fineN2) :
    sFormOn G w S.cells (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p))
        (sProj G κ w Jcount r) +
      bFormOn G S.cells (cemBasisVel G S κ w Jcount p) r =
      sFormOn G w S.cells p r := by
  let rr : ↥(rectPressureSubmodule G S) := ⟨restrictPressure G S r, restrictPressure_mem G S r⟩
  have h := LinearMap.congr_fun (cemBasisMap_sol_eq hS hκ hw hJ p) (0, rr)
  simp only [cemBasisMap_apply, Submodule.coe_zero, darcyFormOn_zero_right, bFormOn_zero_left,
    sub_zero, zero_add] at h
  have hrhs : cemBasisRhs G S w p (0, rr) = sFormOn G w S.cells p rr.1 := rfl
  rw [hrhs] at h
  change bFormOn G S.cells (cemBasisVel G S κ w Jcount p) (restrictPressure G S r) +
      sFormOn G w S.cells (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p))
        (sProj G κ w Jcount (restrictPressure G S r)) =
      sFormOn G w S.cells p (restrictPressure G S r) at h
  rw [bFormOn_restrictPressure, sFormOn_restrictPressure_right,
    sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS,
    sFormOn_restrictPressure_right] at h
  linarith

/-- Uniqueness of the CEM basis pair `(cemBasisVel, cemBasisPress)` on coarse-aligned `S`. -/
theorem eq_cemBasis_of_equations {G : NestedGrid2D} {S : FineSubRect G} (hS : IsCoarseAligned G S)
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (p : P0Space G.fineN1 G.fineN2) {ψ : RT0Space G.fineN1 G.fineN2}
    {q : P0Space G.fineN1 G.fineN2} (hψ : ψ ∈ patchBubbleSubmodule G S)
    (hq : q ∈ rectPressureSubmodule G S)
    (h1 : ∀ v ∈ patchBubbleSubmodule G S, darcyFormOn G S.cells κ ψ v - bFormOn G S.cells v q = 0)
    (h2 : ∀ r ∈ rectPressureSubmodule G S,
      sFormOn G w S.cells (sProj G κ w Jcount q) (sProj G κ w Jcount r) +
        bFormOn G S.cells ψ r = sFormOn G w S.cells p r) :
    ψ = cemBasisVel G S κ w Jcount p ∧ q = cemBasisPress G S κ w Jcount p := by
  have hmap : cemBasisMap G S κ w Jcount (⟨ψ, hψ⟩, ⟨q, hq⟩) =
      cemBasisMap G S κ w Jcount (cemBasisSolOp G S κ w Jcount p) := by
    rw [cemBasisMap_sol_eq hS hκ hw hJ p]
    refine LinearMap.ext fun ⟨v, r⟩ ↦ ?_
    simp only [cemBasisMap_apply]
    have hv := h1 v.1 v.2
    have hr := h2 r.1 r.2
    have hrhs : cemBasisRhs G S w p (v, r) = sFormOn G w S.cells p r.1 := rfl
    rw [hrhs]; linarith
  have hinj : Function.Injective (cemBasisMap G S κ w Jcount) :=
    LinearMap.ker_eq_bot.1 (ker_cemBasisMap_eq_bot hS hκ hw hJ)
  have heq := hinj hmap
  exact ⟨congrArg (fun x ↦ x.1.1) heq, congrArg (fun x ↦ x.2.1) heq⟩

/-- Pointwise divergence identity on `S.cells`:
$\mathrm{div}_h\,\psi_S(p) = w\,(p - \pi_s q_S(p))$. -/
theorem divOp_cemBasisVel_eq {G : NestedGrid2D} {S : FineSubRect G} (hS : IsCoarseAligned G S)
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (p : P0Space G.fineN1 G.fineN2) {c : Fin G.fineN1 × Fin G.fineN2} (hc : c ∈ S.cells) :
    RT0Space.divOp G (cemBasisVel G S κ w Jcount p) c.1 c.2 =
      w c.1 c.2 * (p c.1 c.2 - sProj G κ w Jcount (cemBasisPress G S κ w Jcount p) c.1 c.2) := by
  classical
  let r : P0Space G.fineN1 G.fineN2 := fun i j ↦ if (i, j) = c then 1 else 0
  have heq := sFormOn_sProj_cemBasisPress_add_bFormOn_eq hS hκ hw hJ p r
  rw [sFormOn_cells_sProj_right_of_isCoarseAligned hS hκ hw Jcount] at heq
  have hsum (f : Fin G.fineN1 → Fin G.fineN2 → ℝ) :
      ∑ d ∈ S.cells, f d.1 d.2 * r d.1 d.2 = f c.1 c.2 := by
    have h1 : ∀ d ∈ S.cells, f d.1 d.2 * r d.1 d.2 = if d = c then f c.1 c.2 else 0 :=
      fun d _ ↦ by
        dsimp [r]; split_ifs with hdc
        · rw [(Prod.ext_iff.1 hdc).1, (Prod.ext_iff.1 hdc).2, mul_one]
        · ring
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' S.cells c,
      ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  have htb : bFormOn G S.cells (cemBasisVel G S κ w Jcount p) r =
      G.cellArea c.1 c.2 * RT0Space.divOp G (cemBasisVel G S κ w Jcount p) c.1 c.2 := by
    rw [bFormOn_def]; exact hsum fun i j ↦ G.cellArea i j * RT0Space.divOp G _ i j
  have hts (q : P0Space G.fineN1 G.fineN2) :
      sFormOn G w S.cells q r = G.cellArea c.1 c.2 * w c.1 c.2 * q c.1 c.2 := by
    rw [sFormOn_def]; exact hsum fun i j ↦ G.cellArea i j * w i j * q i j
  rw [htb, hts, hts] at heq
  exact mul_left_cancel₀ (G.cellArea_pos c.1 c.2).ne' (by linarith)

/-- Whenever `p ∈ auxPressureSubmodule G κ w Jcount`, `cemBasisVel G S κ w Jcount p` is
orthogonal to `ker (sProj G κ w Jcount)` (hence lies in `divOrthSubmodule`). -/
theorem bFormOn_cemBasisVel_eq_zero_of_sProj_eq_zero {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ w Jcount) {r : P0Space G.fineN1 G.fineN2}
    (hr : sProj G κ w Jcount r = 0) :
    bFormOn G G.fullCells (cemBasisVel G S κ w Jcount p) r = 0 := by
  have hsub : S.cells ⊆ G.fullCells := fun c _ ↦ by simp
  rw [bFormOn_eq_of_mem_patchBubble hsub (cemBasisVel_mem_patchBubble G S κ w Jcount p)]
  have heq := sFormOn_sProj_cemBasisPress_add_bFormOn_eq hS hκ hw hJ p r
  rw [hr, sFormOn_zero_right, zero_add] at heq
  rw [heq, ← sFormOn_fullCells_restrictPressure_eq, ← sProj_eq_self_of_mem hκ hw hp,
    ← sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned hS,
    sFormOn_symm_sProj, hr, sFormOn_zero_right]

lemma cemBasisVel_mem_divOrthSubmodule {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ w Jcount) :
    cemBasisVel G S κ w Jcount p ∈ divOrthSubmodule G κ w Jcount :=
  ⟨patchBubbleSubmodule_le_globalNoFlowSubmodule G S (cemBasisVel_mem_patchBubble G S κ w Jcount p),
    fun _ hr ↦ bFormOn_cemBasisVel_eq_zero_of_sProj_eq_zero hS hκ hw hJ hp hr⟩

/-- Energy identity for CEM basis functions:
$\|\psi_S(p)\|_{a(S)}^2 + \|\pi_s q_S(p)\|_{s(S)}^2 = s_S(w; p, q_S(p))$. -/
theorem darcyNormSqOn_cemBasisVel_add_sFormOn_eq_press {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) (p : P0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G S.cells κ (cemBasisVel G S κ w Jcount p) +
        sFormOn G w S.cells (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p))
          (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p)) =
      sFormOn G w S.cells p (cemBasisPress G S κ w Jcount p) := by
  have h1 := darcyFormOn_cemBasisVel_sub_bFormOn_eq_zero hS hκ hw hJ p
    (cemBasisVel_mem_patchBubble G S κ w Jcount p)
  have h2 := sFormOn_sProj_cemBasisPress_add_bFormOn_eq hS hκ hw hJ p
    (cemBasisPress G S κ w Jcount p)
  rw [darcyNormSqOn_eq]
  linarith

/-- Energy identity for CEM basis functions with `p ∈ auxPressureSubmodule`:
$\|\psi_S(p)\|_{a(S)}^2 + \|\pi_s q_S(p)\|_{s(S)}^2 = s_S(w; p, \pi_s q_S(p))$. -/
theorem darcyNormSqOn_cemBasisVel_add_sFormOn_eq {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ w Jcount) :
    darcyNormSqOn G S.cells κ (cemBasisVel G S κ w Jcount p) +
        sFormOn G w S.cells (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p))
          (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p)) =
      sFormOn G w S.cells p (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p)) := by
  have heq := darcyNormSqOn_cemBasisVel_add_sFormOn_eq_press hS hκ hw hJ p
  let q := cemBasisPress G S κ w Jcount p
  have hrhs : sFormOn G w S.cells p q = sFormOn G w S.cells p (sProj G κ w Jcount q) := by
    conv_lhs => rw [← sProj_eq_self_of_mem hκ hw hp]
    rw [← sFormOn_cells_sProj_right_of_isCoarseAligned hS hκ hw Jcount p q,
      sProj_eq_self_of_mem hκ hw hp]
  exact heq.trans hrhs

/-- Energy stability bound when `p ∈ auxPressureSubmodule`:
$\|\psi_S(p)\|_{a(S)}^2 + \|\pi_s q_S(p)\|_{s(S)}^2 \le \|p\|_{s(S)}^2$. -/
theorem darcyNormSqOn_cemBasisVel_add_sFormOn_le {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ w Jcount) :
    darcyNormSqOn G S.cells κ (cemBasisVel G S κ w Jcount p) +
        sFormOn G w S.cells (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p))
          (sProj G κ w Jcount (cemBasisPress G S κ w Jcount p)) ≤
      sFormOn G w S.cells p p := by
  have heq := darcyNormSqOn_cemBasisVel_add_sFormOn_eq hS hκ hw hJ hp
  let q := sProj G κ w Jcount (cemBasisPress G S κ w Jcount p)
  have hdiff := sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) S.cells (p - q)
  rw [sFormOn_sub_left, sFormOn_sub_right, sFormOn_sub_right, sFormOn_symm G w S.cells q p]
    at hdiff
  have hd_nn : 0 ≤ darcyNormSqOn G S.cells κ (cemBasisVel G S κ w Jcount p) := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G S.cells hκ _
  dsimp [q] at hdiff
  linarith

/-- Constrained graph norm bound: when `p ∈ auxPressureSubmodule`,
$\|\psi_S(p)\|_{\mathrm{graph},S}^2 \le \|p\|_{s(S)}^2$. -/
theorem graphNormSqOn_cemBasisVel_le {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ w Jcount) :
    graphNormSqOn G S.cells κ w (cemBasisVel G S κ w Jcount p) ≤ sFormOn G w S.cells p p := by
  let q := sProj G κ w Jcount (cemBasisPress G S κ w Jcount p)
  have hdiv : ∑ c ∈ S.cells, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
        (RT0Space.divOp G (cemBasisVel G S κ w Jcount p) c.1 c.2) ^ 2 =
      sFormOn G w S.cells (p - q) (p - q) := by
    rw [sFormOn_def]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [divOp_cemBasisVel_eq hS hκ hw hJ p hc]; have hwc : w c.1 c.2 ≠ 0 := (hw c.1 c.2).ne'
    dsimp [q]; change G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * _ =
      G.cellArea c.1 c.2 * w c.1 c.2 * (p c.1 c.2 - _) * (p c.1 c.2 - _)
    field_simp
  have hstab := darcyNormSqOn_cemBasisVel_add_sFormOn_eq hS hκ hw hJ hp
  have hsq : sFormOn G w S.cells (p - q) (p - q) =
      sFormOn G w S.cells p p - 2 * sFormOn G w S.cells p q + sFormOn G w S.cells q q := by
    rw [sFormOn_sub_left, sFormOn_sub_right, sFormOn_sub_right, sFormOn_symm G w S.cells q p]; ring
  have hd_nn : 0 ≤ darcyNormSqOn G S.cells κ (cemBasisVel G S κ w Jcount p) := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G S.cells hκ _
  have hq_nn : 0 ≤ sFormOn G w S.cells q q := sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) _ _
  rw [graphNormSqOn_def, hdiv, hsq]; dsimp [q] at hstab hq_nn ⊢; linarith

/-- Global CEM basis velocity map $\psi_{\Omega}(p) \in V_{h,0}(\Omega)$. -/
def globalCemBasisVel (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 :=
  cemBasisVel G G.fullRect κ w Jcount

lemma globalCemBasisVel_def (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    globalCemBasisVel G κ w Jcount = cemBasisVel G G.fullRect κ w Jcount := by rfl

/-- Global CEM basis Lagrange multiplier map $q_{\Omega}(p) \in Q_h$. -/
def globalCemBasisPress (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 :=
  cemBasisPress G G.fullRect κ w Jcount

lemma globalCemBasisPress_def (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    globalCemBasisPress G κ w Jcount = cemBasisPress G G.fullRect κ w Jcount := by rfl

/-- Oversampled CEM basis velocity map $\psi_{I,J,\ell}(p) \in V_{h,0}(K_{I,J,\ell})$. -/
def localCemBasisVel (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 :=
  cemBasisVel G (G.patchRect I J ℓ) κ w Jcount

lemma localCemBasisVel_def (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    localCemBasisVel G I J ℓ κ w Jcount = cemBasisVel G (G.patchRect I J ℓ) κ w Jcount := by rfl

/-- Oversampled CEM basis Lagrange multiplier map $q_{I,J,\ell}(p) \in Q_h(K_{I,J,\ell})$. -/
def localCemBasisPress (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2)
    (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] P0Space G.fineN1 G.fineN2 :=
  cemBasisPress G (G.patchRect I J ℓ) κ w Jcount

lemma localCemBasisPress_def (G : NestedGrid2D) (I : Fin G.coarseN1) (J : Fin G.coarseN2) (ℓ : ℕ)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    localCemBasisPress G I J ℓ κ w Jcount = cemBasisPress G (G.patchRect I J ℓ) κ w Jcount := by
  rfl

/-- Global multiscale CEM velocity space $V_{\mathrm{ms}}^{\mathrm{glo}}$. -/
def globalCemSubmodule (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    Submodule ℝ (RT0Space G.fineN1 G.fineN2) :=
  Submodule.map (globalCemBasisVel G κ w Jcount) (auxPressureSubmodule G κ w Jcount)

lemma globalCemSubmodule_def (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    globalCemSubmodule G κ w Jcount =
      Submodule.map (globalCemBasisVel G κ w Jcount) (auxPressureSubmodule G κ w Jcount) := by rfl

/-- $\ell$-layer oversampled multiscale CEM velocity space $V_{\mathrm{ms}}$. -/
def oversampledCemSubmodule (G : NestedGrid2D) (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    Submodule ℝ (RT0Space G.fineN1 G.fineN2) :=
  ⨆ p : Fin G.coarseN1 × Fin G.coarseN2,
    Submodule.map (localCemBasisVel G p.1 p.2 ℓ κ w Jcount)
      (localAuxSubmodule G p.1 p.2 κ w (Jcount p.1 p.2))

lemma oversampledCemSubmodule_def (G : NestedGrid2D) (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    oversampledCemSubmodule G ℓ κ w Jcount =
      ⨆ p : Fin G.coarseN1 × Fin G.coarseN2,
        Submodule.map (localCemBasisVel G p.1 p.2 ℓ κ w Jcount)
          (localAuxSubmodule G p.1 p.2 κ w (Jcount p.1 p.2)) := by rfl

theorem globalCemSubmodule_le_divOrthSubmodule {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    globalCemSubmodule G κ w Jcount ≤ divOrthSubmodule G κ w Jcount := by
  rintro _ ⟨p, hp, rfl⟩
  exact cemBasisVel_mem_divOrthSubmodule (isCoarseAligned_fullRect G) hκ hw hJ hp

theorem oversampledCemSubmodule_le_divOrthSubmodule {G : NestedGrid2D} (ℓ : ℕ)
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J) :
    oversampledCemSubmodule G ℓ κ w Jcount ≤ divOrthSubmodule G κ w Jcount := by
  refine iSup_le fun x ↦ ?_; rintro _ ⟨p, hp, rfl⟩
  exact cemBasisVel_mem_divOrthSubmodule (isCoarseAligned_patchRect G x.1 x.2 ℓ) hκ hw hJ
    (localAuxSubmodule_le_auxPressureSubmodule G x.1 x.2 κ w Jcount hp)

theorem oversampledCemSubmodule_eq_globalCemSubmodule_of_full {G : NestedGrid2D} {ℓ : ℕ}
    (h1 : G.coarseN1 ≤ ℓ) (h2 : G.coarseN2 ≤ ℓ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    oversampledCemSubmodule G ℓ κ w Jcount = globalCemSubmodule G κ w Jcount := by
  have hloc : ∀ x : Fin G.coarseN1 × Fin G.coarseN2,
      localCemBasisVel G x.1 x.2 ℓ κ w Jcount = globalCemBasisVel G κ w Jcount := fun x ↦ by
    rw [localCemBasisVel, globalCemBasisVel, G.patchRect_full x.1 x.2 h1 h2]
  simp_rw [oversampledCemSubmodule, hloc, ← Submodule.map_iSup]; classical
  by_cases hpos : (∀ i j, 0 < κ i j) ∧ (∀ i j, 0 < w i j)
  · have haux : (⨆ p : Fin G.coarseN1 × Fin G.coarseN2,
        localAuxSubmodule G p.1 p.2 κ w (Jcount p.1 p.2)) = auxPressureSubmodule G κ w Jcount := by
      refine le_antisymm (iSup_le fun p ↦
        localAuxSubmodule_le_auxPressureSubmodule G p.1 p.2 κ w Jcount) fun q hq ↦ ?_
      rw [← sProj_eq_self_of_mem hpos.1 hpos.2 hq, sProj_eq_sum_localSProj]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p
        (localSProj_mem_localAuxSubmodule G p.1 p.2 κ w (Jcount p.1 p.2) q)
    rw [haux]; rfl
  · have hzero : globalCemBasisVel G κ w Jcount = 0 := LinearMap.ext fun p ↦ by
      change ((patchBubbleSubmodule G G.fullRect).subtype
        ((LinearMap.fst ℝ _ _) (cemBasisSolOp G G.fullRect κ w Jcount p))) = 0
      have hsol : cemBasisSolOp G G.fullRect κ w Jcount p = 0 := by
        dsimp [cemBasisSolOp]
        rw [dite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2.1⟩ hpos]; rfl
      rw [hsol, map_zero, map_zero]
    rw [hzero, globalCemSubmodule, hzero, Submodule.map_zero, Submodule.map_zero]

/-! ### 3. Global Weighted-Projected Source, Galerkin Coincidence, and Error Bounds -/

/-- Weighted $s$-projected source $F_{\mathrm{ms}} \coloneqq w\,\pi_s(w^{-1} F)$ for global CEM. -/
def sProjSource (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (F : P0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ w i j * sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s) i j

lemma sProjSource_def (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (F : P0Space G.fineN1 G.fineN2) :
    sProjSource G κ w Jcount F =
      fun i j ↦ w i j * sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s) i j := by rfl

@[simp, grind =] lemma sProjSource_apply (G : NestedGrid2D) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (F : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    sProjSource G κ w Jcount F i j =
      w i j * sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s) i j := by rfl

lemma inv_mul_sProjSource_mem_auxPressure {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hw : ∀ i j, 0 < w i j) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (F : P0Space G.fineN1 G.fineN2) :
    (fun i j ↦ (w i j)⁻¹ * sProjSource G κ w Jcount F i j) ∈
      auxPressureSubmodule G κ w Jcount := by
  rw [show (fun i j ↦ (w i j)⁻¹ * sProjSource G κ w Jcount F i j) =
      sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s) from by
    ext i j; rw [sProjSource_apply, ← mul_assoc, inv_mul_cancel₀ (hw i j).ne', one_mul]]
  exact sProj_mem_auxPressure G κ w Jcount _

private lemma sFormOn_inv_mul_eq_l2 {G : NestedGrid2D} {w : P0Space G.fineN1 G.fineN2}
    (hw : ∀ i j, 0 < w i j) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (F r : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T (fun i j ↦ (w i j)⁻¹ * F i j) r = l2PressureFormOn G T F r := by
  rw [sFormOn_def, l2PressureFormOn_def]
  exact Finset.sum_congr rfl fun c _ ↦ by have hwc := (hw c.1 c.2).ne'; field_simp

private lemma l2_sProjSource_eq_sFormOn {G : NestedGrid2D} (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (F r : P0Space G.fineN1 G.fineN2) :
    l2PressureFormOn G T (sProjSource G κ w Jcount F) r =
      sFormOn G w T (sProj G κ w Jcount (fun a b ↦ (w a b)⁻¹ * F a b)) r := by
  rw [l2PressureFormOn_def, sFormOn_def]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [sProjSource_apply]; ring

/-- Mixed CEM Galerkin variational problem on `Vms ⊆ V_h` and `Q_ms ∩ Q_{h,0}(Ω)`. -/
def IsMixedCemGalerkinSol (G : NestedGrid2D) (Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2))
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (F : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2)
    (p : P0Space G.fineN1 G.fineN2) : Prop :=
  u ∈ Vms ∧ p ∈ auxPressureSubmodule G κ w Jcount ∧ rectIntegral G G.fullRect p = 0 ∧
    (∀ v ∈ Vms, darcyFormOn G G.fullCells κ u v - bFormOn G G.fullCells v p = 0) ∧
    (∀ q ∈ auxPressureSubmodule G κ w Jcount,
      bFormOn G G.fullCells u q = l2PressureFormOn G G.fullCells F q)

@[simp, grind =] lemma isMixedCemGalerkinSol_iff {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} {κ w : P0Space G.fineN1 G.fineN2}
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} {F : P0Space G.fineN1 G.fineN2}
    {u : RT0Space G.fineN1 G.fineN2} {p : P0Space G.fineN1 G.fineN2} :
    IsMixedCemGalerkinSol G Vms κ w Jcount F u p ↔
      u ∈ Vms ∧ p ∈ auxPressureSubmodule G κ w Jcount ∧ rectIntegral G G.fullRect p = 0 ∧
        (∀ v ∈ Vms, darcyFormOn G G.fullCells κ u v - bFormOn G G.fullCells v p = 0) ∧
        (∀ q ∈ auxPressureSubmodule G κ w Jcount,
          bFormOn G G.fullCells u q = l2PressureFormOn G G.fullCells F q) := Iff.rfl

/-- Testing `sProjSource G κ w Jcount F` against `r ∈ auxPressureSubmodule` equals testing `F`. -/
theorem l2PressureFormOn_sProjSource_eq_of_mem_auxPressure {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (F : P0Space G.fineN1 G.fineN2)
    {r : P0Space G.fineN1 G.fineN2} (hr : r ∈ auxPressureSubmodule G κ w Jcount) :
    l2PressureFormOn G G.fullCells (sProjSource G κ w Jcount F) r =
      l2PressureFormOn G G.fullCells F r := by
  rw [l2_sProjSource_eq_sFormOn, sFormOn_symm_sProj,
    sProj_eq_self_of_mem hκ hw hr, sFormOn_inv_mul_eq_l2 hw]

/-- When `∀ I J, 1 ≤ Jcount I J`, `sProjSource` preserves the global integral of `F`. -/
theorem rectIntegral_sProjSource_eq {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (F : P0Space G.fineN1 G.fineN2) :
    rectIntegral G G.fullRect (sProjSource G κ w Jcount F) = rectIntegral G G.fullRect F := by
  rw [rectIntegral_eq_l2PressureFormOn_const, rectIntegral_eq_l2PressureFormOn_const,
    G.fullRect_cells]
  exact l2PressureFormOn_sProjSource_eq_of_mem_auxPressure hκ hw F
    (one_mem_auxPressureSubmodule G κ w hJ)

/-- For a zero-mean source `F`, `mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)`
belongs to `globalCemSubmodule G κ w Jcount`. -/
theorem mixedDarcyVel_sProjSource_mem_globalCemSubmodule {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0) :
    mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F) ∈
      globalCemSubmodule G κ w Jcount := by
  let F' := sProjSource G κ w Jcount F; let p' := mixedDarcyPress G G.fullRect κ F'
  let pCem := sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s) + sProj G κ w Jcount p'
  have hF' : rectIntegral G G.fullRect F' = 0 := by rw [rectIntegral_sProjSource_eq hκ hw hJ F, hF]
  have hpCem : pCem ∈ auxPressureSubmodule G κ w Jcount :=
    (auxPressureSubmodule G κ w Jcount).add_mem
      (sProj_mem_auxPressure G κ w Jcount _) (sProj_mem_auxPressure G κ w Jcount _)
  have heq := eq_cemBasis_of_equations (isCoarseAligned_fullRect G) hκ hw hJ pCem
    (mixedDarcyVel_mem_patchBubble G G.fullRect κ F') (zeroMeanSubmodule_le_rectPressureSubmodule
      G G.fullRect (mixedDarcyPress_mem_zeroMean G G.fullRect κ F'))
    (fun v hv ↦ darcyFormOn_mixedDarcyVel_eq hκ F' hv) fun r _ ↦ by
      rw [bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hF' r, G.fullRect_cells, sFormOn_symm_sProj,
        sProj_idem hκ hw, ← sFormOn_symm_sProj, l2_sProjSource_eq_sFormOn, add_comm,
        ← sFormOn_add_left]
  exact ⟨pCem, hpCem, heq.1.symm⟩

private lemma isMixedCemGalerkinSol_globalCem {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0) :
    IsMixedCemGalerkinSol G (globalCemSubmodule G κ w Jcount) κ w Jcount F
      (mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)) (zeroMeanProj G G.fullRect
        (sProj G κ w Jcount (mixedDarcyPress G G.fullRect κ (sProjSource G κ w Jcount F)))) := by
  let F' := sProjSource G κ w Jcount F; let p' := mixedDarcyPress G G.fullRect κ F'
  have hF' : rectIntegral G G.fullRect F' = 0 := by rw [rectIntegral_sProjSource_eq hκ hw hJ F, hF]
  have hp_mem : zeroMeanProj G G.fullRect (sProj G κ w Jcount p') ∈
      auxPressureSubmodule G κ w Jcount := by
    rw [zeroMeanProj_eq_restrictPressure_sub, restrictPressure_eq_self (by simp)]
    exact (auxPressureSubmodule G κ w Jcount).sub_mem (sProj_mem_auxPressure G κ w Jcount _)
      ((auxPressureSubmodule G κ w Jcount).smul_mem _ (one_mem_auxPressureSubmodule G κ w hJ))
  refine ⟨mixedDarcyVel_sProjSource_mem_globalCemSubmodule hκ hw hJ hF, hp_mem,
    (mem_zeroMeanSubmodule_iff.1 (zeroMeanProj_mem G G.fullRect _)).2, fun v hv ↦ ?_,
    fun q hq ↦ ?_⟩
  · have hvd := globalCemSubmodule_le_divOrthSubmodule hκ hw hJ hv
    have hvpb := mem_globalNoFlowSubmodule_iff_patchBubble.1
      (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount hvd)
    have hb2 := hvd.2 (p' - sProj G κ w Jcount p') (by rw [map_sub, sProj_idem hκ hw, sub_self])
    rw [bFormOn_sub_right] at hb2
    rw [← G.fullRect_cells, bFormOn_zeroMeanProj_of_mem_patchBubble hvpb _, G.fullRect_cells,
      show bFormOn G G.fullCells v (sProj G κ w Jcount p') = bFormOn G G.fullCells v p' from by
        linarith, ← G.fullRect_cells]
    exact darcyFormOn_mixedDarcyVel_eq hκ F' hvpb
  · rw [← G.fullRect_cells, bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hF' q, G.fullRect_cells]
    exact l2PressureFormOn_sProjSource_eq_of_mem_auxPressure hκ hw F hq

private lemma globalCemGalerkinSol_eq {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0)
    {u : RT0Space G.fineN1 G.fineN2} {p : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G (globalCemSubmodule G κ w Jcount) κ w Jcount F u p) :
    u = mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F) ∧
      p = zeroMeanProj G G.fullRect (sProj G κ w Jcount
        (mixedDarcyPress G G.fullRect κ (sProjSource G κ w Jcount F))) := by
  have hsol0 := isMixedCemGalerkinSol_globalCem hκ hw hJ hF
  let du := u - mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)
  let dp := p - zeroMeanProj G G.fullRect (sProj G κ w Jcount
    (mixedDarcyPress G G.fullRect κ (sProjSource G κ w Jcount F)))
  have hdu_mem := (globalCemSubmodule G κ w Jcount).sub_mem hsol.1 hsol0.1
  have hdp_mem := (auxPressureSubmodule G κ w Jcount).sub_mem hsol.2.1 hsol0.2.1
  have h1 : ∀ v ∈ globalCemSubmodule G κ w Jcount,
      darcyFormOn G G.fullCells κ du v - bFormOn G G.fullCells v dp = 0 := fun v hv ↦ by
    have ha := hsol.2.2.2.1 v hv; have hb := hsol0.2.2.2.1 v hv
    rw [darcyFormOn_sub_left, bFormOn_sub_right]; linarith
  have hdu0 : du = 0 := by
    have hdu_pb := mem_globalNoFlowSubmodule_iff_patchBubble.1
      (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount
        (globalCemSubmodule_le_divOrthSubmodule hκ hw hJ hdu_mem))
    have hdu_sq : darcyNormSqOn G G.fullCells κ du = 0 := by
      have ha := h1 du hdu_mem; have hb1 := hsol.2.2.2.2 dp hdp_mem; have hb2 := hsol0.2.2.2.2 dp
        hdp_mem
      rw [darcyNormSqOn_eq]; rw [bFormOn_sub_left] at *; linarith
    by_contra hne
    exact (darcyNormSqOn_pos_of_mem_patchBubble hκ hdu_pb hne).ne' (by rwa [G.fullRect_cells])
  have hdp_sq : l2PressureFormOn G G.fullRect.cells dp dp = 0 := by
    have hdp_int : rectIntegral G G.fullRect dp = 0 := by
      rw [rectIntegral_sub, hsol.2.2.1, hsol0.2.2.1, sub_zero]
    have hdp_s : rectIntegral G G.fullRect (sProjSource G κ w Jcount dp) = 0 := by
      rw [rectIntegral_sProjSource_eq hκ hw hJ dp, hdp_int]
    have ht := h1 _ (mixedDarcyVel_sProjSource_mem_globalCemSubmodule hκ hw hJ hdp_int)
    rw [hdu0, darcyFormOn_zero_left, zero_sub, neg_eq_zero] at ht
    rw [G.fullRect_cells, ← l2PressureFormOn_sProjSource_eq_of_mem_auxPressure hκ hw dp hdp_mem,
      ← G.fullRect_cells, ← bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hdp_s dp, G.fullRect_cells, ht]
  exact ⟨sub_eq_zero.1 hdu0,
    sub_eq_zero.1 ((l2PressureFormOn_eq_zero_iff_of_mem_rectPressure (by simp)).1 hdp_sq)⟩

/-- Existence and uniqueness of the global mixed CEM Galerkin solution. -/
theorem exists_unique_globalCemGalerkinSol {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0) :
    ∃! sol : RT0Space G.fineN1 G.fineN2 × P0Space G.fineN1 G.fineN2,
      IsMixedCemGalerkinSol G (globalCemSubmodule G κ w Jcount) κ w Jcount F sol.1 sol.2 :=
  ⟨(_, _), isMixedCemGalerkinSol_globalCem hκ hw hJ hF, fun _ hsol ↦
    Prod.ext (globalCemGalerkinSol_eq hκ hw hJ hF hsol).1
      (globalCemGalerkinSol_eq hκ hw hJ hF hsol).2⟩

/-- Global Galerkin coincidence: any velocity solution of `IsMixedCemGalerkinSol` on
`globalCemSubmodule` equals `mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)`. -/
theorem eq_mixedDarcyVel_sProjSource_of_globalCemGalerkinSol {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0)
    {u : RT0Space G.fineN1 G.fineN2} {p : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G (globalCemSubmodule G κ w Jcount) κ w Jcount F u p) :
    u = mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F) :=
  (globalCemGalerkinSol_eq hκ hw hJ hF hsol).1

/-- Global CEM Darcy error bound in terms of `sNormOn` of `(1/w) F - π_s((1/w) F)`. -/
theorem darcyNormOn_sub_globalCem_le {G : NestedGrid2D} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (F : P0Space G.fineN1 G.fineN2) {Λ₀ : ℝ} (hΛ : 0 < Λ₀)
    (hgap : ∀ I J (m : Fin (G.subN1 * G.subN2)),
      Jcount I J ≤ m.1 → Λ₀ ≤ localEigenval G I J κ w m) :
    darcyNormOn G G.fullCells κ
        (mixedDarcyVel G G.fullRect κ F -
          mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)) ≤
      (Real.sqrt Λ₀)⁻¹ *
        sNormOn G w G.fullCells
          ((fun r s ↦ (w r s)⁻¹ * F r s) -
            sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s)) := by
  let F' := sProjSource G κ w Jcount F
  let Fw : P0Space G.fineN1 G.fineN2 := fun r s ↦ (w r s)⁻¹ * F r s
  let q := Fw - sProj G κ w Jcount Fw
  have hq0 : sProj G κ w Jcount q = 0 := by rw [map_sub, sProj_idem hκ hw, sub_self]
  have hmin := darcyNormOn_mixedDarcyVel_le_of_bFormOn_eq hκ (F - F')
    (mem_globalNoFlowSubmodule_iff_patchBubble.1
      (spectralFortinLift_mem_globalNoFlow G κ w Jcount q)) fun r _ ↦ by
    rw [G.fullRect_cells, bFormOn_spectralFortinLift_of_sProj_eq_zero hκ hw hJ hq0 r,
      sFormOn_sub_left, sFormOn_inv_mul_eq_l2 hw, ← l2_sProjSource_eq_sFormOn,
      l2PressureFormOn_sub_left]
  rw [sub_eq_add_neg, ← neg_one_smul ℝ F', mixedDarcyVel_add, mixedDarcyVel_smul,
    neg_one_smul, ← sub_eq_add_neg, G.fullRect_cells] at hmin
  exact hmin.trans (darcyNormOn_spectralFortinLift_le hκ hw hJ hΛ hgap hq0)

/-- Global CEM Darcy error bound using `spectralGap G κ w Jcount` and the `w⁻¹`-weighted
$L^2$ source norm. -/
theorem darcyNormOn_sub_globalCem_spectralGap_le {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (F : P0Space G.fineN1 G.fineN2) :
    darcyNormOn G G.fullCells κ
        (mixedDarcyVel G G.fullRect κ F -
          mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)) ≤
      (Real.sqrt (spectralGap G κ w Jcount))⁻¹ *
        Real.sqrt (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2) := by
  let Fw : P0Space G.fineN1 G.fineN2 := fun r s ↦ (w r s)⁻¹ * F r s
  have hbase := darcyNormOn_sub_globalCem_le hκ hw hJ F (spectralGap_pos hκ hw hJ)
    (fun I J m hm ↦ spectralGap_le_localEigenval κ w Jcount I J hm)
  have hpyth := sFormOn_eq_sProj_add_sub_sProj hκ hw Jcount Fw
  have hp_nn := sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) G.fullCells (sProj G κ w Jcount Fw)
  have hs_eq : sFormOn G w G.fullCells Fw Fw =
      ∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2 := by
    rw [sFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hwc := (hw c.1 c.2).ne'; dsimp [Fw]; field_simp
  have hs_le : sNormOn G w G.fullCells (Fw - sProj G κ w Jcount Fw) ≤
      Real.sqrt (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2) := by
    rw [sNormOn_def, ← hs_eq]; exact Real.sqrt_le_sqrt (by linarith)
  exact hbase.trans (mul_le_mul_of_nonneg_left hs_le (inv_nonneg.2 (Real.sqrt_nonneg _)))

/-- Contrast-free global CEM Darcy error bound for `w = auxWeight G κ`. -/
theorem darcyNormOn_sub_globalCem_auxWeight_le {G : NestedGrid2D}
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (F : P0Space G.fineN1 G.fineN2) :
    darcyNormOn G G.fullCells κ
        (mixedDarcyVel G G.fullRect κ F -
          mixedDarcyVel G G.fullRect κ (sProjSource G κ (auxWeight G κ) Jcount F)) ≤
      G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount) *
        Real.sqrt (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2) := by
  have hbase := darcyNormOn_sub_globalCem_spectralGap_le hκ (auxWeight_pos G hκ) hJ F
  have hsum : ∑ c ∈ G.fullCells,
        G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2 ≤
      G.coarseMeshSize ^ 2 / 2 *
        ∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    have h := inv_anti₀ (mul_pos (div_pos zero_lt_two (sq_pos_of_pos G.coarseMeshSize_pos))
      (hκ c.1 c.2)) (two_div_coarseMeshSize_sq_mul_le_auxWeight G (hκ c.1 c.2).le)
    rw [mul_inv, inv_div] at h
    nlinarith [mul_nonneg (G.cellArea_pos c.1 c.2).le (sq_nonneg (F c.1 c.2))]
  have hs := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) zero_le_two), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq G.coarseMeshSize_pos.le] at hs
  have hmul := hbase.trans (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Real.sqrt_nonneg _)))
  rwa [← mul_assoc, show (Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount))⁻¹ *
      (G.coarseMeshSize / Real.sqrt 2) =
      G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount) from by
    rw [Real.sqrt_mul zero_le_two]; ring] at hmul

/-- Contrast-free $L^2$-source global CEM Darcy error bound for `w = auxWeight G κ` when
`0 < κmin ≤ κ`. -/
theorem darcyNormOn_sub_globalCem_auxWeight_le_l2 {G : NestedGrid2D}
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (F : P0Space G.fineN1 G.fineN2) :
    darcyNormOn G G.fullCells κ
        (mixedDarcyVel G G.fullRect κ F -
          mixedDarcyVel G G.fullRect κ (sProjSource G κ (auxWeight G κ) Jcount F)) ≤
      G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells F := by
  have hsum : ∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2 ≤
      κmin⁻¹ * l2PressureFormOn G G.fullCells F F := by
    rw [l2PressureFormOn_def, Finset.mul_sum]; refine Finset.sum_le_sum fun c hc ↦ ?_
    have h := inv_anti₀ hκmin_pos (hκmin c hc)
    nlinarith [mul_nonneg (G.cellArea_pos c.1 c.2).le (sq_nonneg (F c.1 c.2))]
  have hs := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (inv_nonneg.2 hκmin_pos.le), Real.sqrt_inv, ← l2PressureNormOn_def] at hs
  have hmul := (darcyNormOn_sub_globalCem_auxWeight_le (fun i j ↦ hκmin_pos.trans_le
    (hκmin (i, j) (by simp))) hJ F).trans (mul_le_mul_of_nonneg_left hs
    (div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _)))
  rwa [← mul_assoc] at hmul

private lemma bFormOn_eq_zero_of_mem_divOrth {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} {v : RT0Space G.fineN1 G.fineN2}
    (hv : v ∈ divOrthSubmodule G κ w Jcount)
    (hb : ∀ q ∈ auxPressureSubmodule G κ w Jcount, bFormOn G G.fullCells v q = 0)
    (r : P0Space G.fineN1 G.fineN2) : bFormOn G G.fullCells v r = 0 := by
  have h1 := hb _ (sProj_mem_auxPressure G κ w Jcount r)
  have h2 := hv.2 (r - sProj G κ w Jcount r) (by rw [map_sub, sProj_idem hκ hw, sub_self])
  rw [bFormOn_sub_right] at h2; linarith

private lemma darcyNormSqOn_add_of_orth {G : NestedGrid2D} {κ : P0Space G.fineN1 G.fineN2}
    {a b : RT0Space G.fineN1 G.fineN2} (ho : darcyFormOn G G.fullCells κ a b = 0) :
    darcyNormSqOn G G.fullCells κ (a + b) =
      darcyNormSqOn G G.fullCells κ a + darcyNormSqOn G G.fullCells κ b := by
  rw [darcyNormSqOn_eq, darcyFormOn_add_left, darcyFormOn_add_right, darcyFormOn_add_right,
    darcyFormOn_symm G G.fullCells κ b a, ho, ← darcyNormSqOn_eq, ← darcyNormSqOn_eq]; ring

/-- Pythagorean orthogonality splitting the mixed CEM velocity error into global projection error
and localization discrepancy for any `Vms ≤ divOrthSubmodule`. -/
theorem darcyNormSqOn_sub_eq_add_sub_globalCem {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hVms : Vms ≤ divOrthSubmodule G κ w Jcount)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0)
    {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G Vms κ w Jcount F ums pms) :
    darcyNormSqOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - ums) =
      darcyNormSqOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F -
          mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)) +
        darcyNormSqOn G G.fullCells κ
          (mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F) - ums) := by
  let uh := mixedDarcyVel G G.fullRect κ F; let F' := sProjSource G κ w Jcount F
  let uglo := mixedDarcyVel G G.fullRect κ F'
  have hF' : rectIntegral G G.fullRect F' = 0 := by rw [rectIntegral_sProjSource_eq hκ hw hJ F, hF]
  have hw_mem := (divOrthSubmodule G κ w Jcount).sub_mem (globalCemSubmodule_le_divOrthSubmodule
    hκ hw hJ (mixedDarcyVel_sProjSource_mem_globalCemSubmodule hκ hw hJ hF)) (hVms hsol.1)
  have hw_b : ∀ q ∈ auxPressureSubmodule G κ w Jcount, bFormOn G G.fullCells (uglo - ums) q = 0 :=
    fun q hq ↦ by
      rw [bFormOn_sub_left, ← G.fullRect_cells, bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hF' q,
        G.fullRect_cells, l2PressureFormOn_sProjSource_eq_of_mem_auxPressure hκ hw F hq,
        hsol.2.2.2.2 q hq, sub_self]
  have hw_pb := mem_globalNoFlowSubmodule_iff_patchBubble.1
    (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount hw_mem)
  have h1 := darcyFormOn_mixedDarcyVel_eq hκ F hw_pb
  have h2 := darcyFormOn_mixedDarcyVel_eq hκ F' hw_pb
  rw [G.fullRect_cells, bFormOn_eq_zero_of_mem_divOrth hκ hw hw_mem hw_b] at h1 h2
  have horth : darcyFormOn G G.fullCells κ (uh - uglo) (uglo - ums) = 0 := by
    rw [darcyFormOn_sub_left]; linarith
  simpa only [sub_add_sub_cancel] using darcyNormSqOn_add_of_orth horth

private lemma darcyNormOn_mixedDarcyVel_sub_le_of_galerkin {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hVms : Vms ≤ divOrthSubmodule G κ w Jcount) {F : P0Space G.fineN1 G.fineN2}
    (F₀ : P0Space G.fineN1 G.fineN2) {ums : RT0Space G.fineN1 G.fineN2}
    {pms : P0Space G.fineN1 G.fineN2} (hsol : IsMixedCemGalerkinSol G Vms κ w Jcount F ums pms)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ Vms) (hbv : ∀ q ∈ auxPressureSubmodule G κ w Jcount,
      bFormOn G G.fullCells v q = l2PressureFormOn G G.fullCells F q) :
    darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F₀ - ums) ≤
      darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F₀ - v) := by
  have hv_mem := Vms.sub_mem hv hsol.1; have hw_mem := hVms hv_mem
  have hw_pb := mem_globalNoFlowSubmodule_iff_patchBubble.1
    (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount hw_mem)
  have hw_b : ∀ q ∈ auxPressureSubmodule G κ w Jcount, bFormOn G G.fullCells (v - ums) q = 0 :=
    fun q hq ↦ by rw [bFormOn_sub_left, hbv q hq, hsol.2.2.2.2 q hq, sub_self]
  have h1 := darcyFormOn_mixedDarcyVel_eq hκ F₀ hw_pb
  rw [G.fullRect_cells, bFormOn_eq_zero_of_mem_divOrth hκ hw hw_mem hw_b] at h1
  have h2 := hsol.2.2.2.1 (v - ums) hv_mem; rw [hw_b pms hsol.2.1] at h2
  have h12 : darcyFormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F₀ - ums) (v - ums) = 0 :=
    by rw [darcyFormOn_sub_left]; linarith
  have horth : darcyFormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F₀ - ums) (ums - v) =
      0 := by rw [show ums - v = (-1 : ℝ) • (v - ums) by rw [neg_one_smul, neg_sub],
    darcyFormOn_smul_right, h12, mul_zero]
  have hnn : 0 ≤ darcyNormSqOn G G.fullCells κ (ums - v) := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G G.fullCells hκ _
  rw [darcyNormOn_def, darcyNormOn_def, show mixedDarcyVel G G.fullRect κ F₀ - v =
      (mixedDarcyVel G G.fullRect κ F₀ - ums) + (ums - v) by abel, darcyNormSqOn_add_of_orth horth]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Céa best-approximation optimality in the Darcy energy norm for any `Vms ≤ divOrthSubmodule`
relative to the fine-scale mixed Darcy velocity. -/
theorem darcyNormOn_sub_le_of_isMixedCemGalerkinSol {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hVms : Vms ≤ divOrthSubmodule G κ w Jcount) {F : P0Space G.fineN1 G.fineN2}
    {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G Vms κ w Jcount F ums pms) {v : RT0Space G.fineN1 G.fineN2}
    (hv : v ∈ Vms) (hbv : ∀ q ∈ auxPressureSubmodule G κ w Jcount,
      bFormOn G G.fullCells v q = l2PressureFormOn G G.fullCells F q) :
    darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - ums) ≤
      darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - v) :=
  darcyNormOn_mixedDarcyVel_sub_le_of_galerkin hκ hw hVms F hsol hv hbv

/-- Céa best-approximation optimality relative to the global CEM velocity
`mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F)`. -/
theorem darcyNormOn_globalCem_sub_le_of_isMixedCemGalerkinSol {G : NestedGrid2D}
    {Vms : Submodule ℝ (RT0Space G.fineN1 G.fineN2)} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hVms : Vms ≤ divOrthSubmodule G κ w Jcount) {F : P0Space G.fineN1 G.fineN2}
    {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G Vms κ w Jcount F ums pms) {v : RT0Space G.fineN1 G.fineN2}
    (hv : v ∈ Vms) (hbv : ∀ q ∈ auxPressureSubmodule G κ w Jcount,
      bFormOn G G.fullCells v q = l2PressureFormOn G G.fullCells F q) :
    darcyNormOn G G.fullCells κ
        (mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F) - ums) ≤
      darcyNormOn G G.fullCells κ
        (mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F) - v) :=
  darcyNormOn_mixedDarcyVel_sub_le_of_galerkin hκ hw hVms (sProjSource G κ w Jcount F) hsol hv hbv

end FiniteElement.MixedCEM
