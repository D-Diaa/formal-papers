/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.RectangularRT0.Variational

/-!
# Edge-Pressure Traces, Restriction, Stitching, and Witnesses for Rectangular `RT₀`

Develops the hybridized edge-pressure trace calculus, subgrid restriction, subdomain stitching,
and 2D mixed/pure-Neumann witnesses on arbitrary non-uniform $d$-dimensional Cartesian grids
`PaperLib.NumericalAnalysis.TPFA.CartesianGrid d`:

1. **Cell and subdomain edge-pressure traces**: `rt0CellEdgePressure` and `rt0SubEdgePressure`,
   exact cellwise algebraic integration-by-parts decomposition `sum_sub_cell_mixed_eq_edgePressure`,
   inter-cell continuity `rt0CellEdgePressure_lower_eq_upper`, and boundary trace recovery
   (`rt0CellEdgePressure_dirFaces`, `rt0CellEdgePressure_robinFaces`).
2. **Domain decomposition restriction and stitching**: `rt0Restriction_isRT0MixedSolution`
   (restricting a mixed solution on `Sbig` to any `S ⊆ Sbig` with natural Robin interface trace
   $\lambda_\sigma = -\beta_\sigma (\mathbf{u}_h \cdot \mathbf{n}^S) + \pi_\sigma$) and
   `rt0SubdomainStitch_isRT0MixedSolution` (gluing compatible local subdomain Robin solutions on a
   partition back to a mixed solution on `subs.biUnion Ω`).
3. **Nontrivial 2D mixed and pure-Neumann witnesses**: `witnessGrid2x1`,
   `exists_rt0Mixed_robin_unique_2D`, and `exists_rt0Mixed_pureNeumann_2D`.

## Main declarations

* `FiniteElement.RectangularRT0.rt0CellEdgePressure`,
  `FiniteElement.RectangularRT0.sum_sub_cell_mixed_eq_edgePressure`,
  `FiniteElement.RectangularRT0.rt0CellEdgePressure_lower_eq_upper`,
  `FiniteElement.RectangularRT0.rt0CellEdgePressure_dirFaces`,
  `FiniteElement.RectangularRT0.rt0CellEdgePressure_robinFaces`,
  `FiniteElement.RectangularRT0.rt0SubEdgePressure`
* `FiniteElement.RectangularRT0.rt0Restriction_isRT0MixedSolution`,
  `FiniteElement.RectangularRT0.rt0SubdomainStitch_isRT0MixedSolution`
* `FiniteElement.RectangularRT0.witnessGrid2x1`,
  `FiniteElement.RectangularRT0.exists_rt0Mixed_robin_unique_2D`,
  `FiniteElement.RectangularRT0.exists_rt0Mixed_pureNeumann_2D`
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib.NumericalAnalysis.TPFA Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace FiniteElement.RectangularRT0

section EdgePressure

variable {d : ℕ} (G : CartesianGrid d)

/-- Cellwise hybridized edge-pressure trace recovered from cell pressure `p K` and cellwise
velocity reaction `aCell K φ (rt0FaceHat G σ)` on face `σ`:
$\pi_K(\phi, p; \sigma) = p_K - s_{K,\sigma}\,\frac{a_K(\phi, \mathbf{e}_\sigma)}{|\sigma|}$. -/
def rt0CellEdgePressure (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) (K : G.CellIdx) (σ : G.FaceIdx) : ℝ :=
  p K - cellFaceSign G K σ * (aCell K φ (rt0FaceHat G σ) / faceArea G σ)

theorem rt0CellEdgePressure_def (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) (K : G.CellIdx) (σ : G.FaceIdx) :
    rt0CellEdgePressure G aCell φ p K σ =
      p K - cellFaceSign G K σ * (aCell K φ (rt0FaceHat G σ) / faceArea G σ) := rfl

theorem rt0CellEdgePressure_zero {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    (ha : IsCellStiffness G aCell) (K : G.CellIdx) (σ : G.FaceIdx) :
    rt0CellEdgePressure G aCell 0 0 K σ = 0 := by
  simp [rt0CellEdgePressure_def, ha.zero_left]

theorem rt0CellEdgePressure_add {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    (ha : IsCellStiffness G aCell) (φ₁ φ₂ : G.FaceIdx → ℝ) (p₁ p₂ : G.CellIdx → ℝ)
    (K : G.CellIdx) (σ : G.FaceIdx) :
    rt0CellEdgePressure G aCell (φ₁ + φ₂) (p₁ + p₂) K σ =
      rt0CellEdgePressure G aCell φ₁ p₁ K σ + rt0CellEdgePressure G aCell φ₂ p₂ K σ := by
  simp only [rt0CellEdgePressure_def, Pi.add_apply, ha.1]
  ring

theorem rt0CellEdgePressure_smul {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}
    (ha : IsCellStiffness G aCell) (c : ℝ) (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ)
    (K : G.CellIdx) (σ : G.FaceIdx) :
    rt0CellEdgePressure G aCell (c • φ) (c • p) K σ =
      c * rt0CellEdgePressure G aCell φ p K σ := by
  simp only [rt0CellEdgePressure_def, Pi.smul_apply, smul_eq_mul, ha.2.1]
  ring

theorem cellFaceSign_mul_faceArea_mul_rt0CellEdgePressure
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) {K : G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ G.cellFacesFinset K) :
    cellFaceSign G K σ * faceArea G σ * rt0CellEdgePressure G aCell φ p K σ =
      -(aCell K φ (rt0FaceHat G σ) -
        cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ) K) := by
  have hdiv : cellVolume G K * rt0CellDiv G (rt0FaceHat G σ) K =
      cellFaceSign G K σ * faceArea G σ :=
    rt0CellDiv_hat_of_mem G hσ
  have hsq : (cellFaceSign G K σ) ^ 2 = 1 := cellFaceSign_sq G K σ
  have harea : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
  rw [rt0CellEdgePressure_def]
  calc cellFaceSign G K σ * faceArea G σ *
        (p K - cellFaceSign G K σ * (aCell K φ (rt0FaceHat G σ) / faceArea G σ))
      = cellFaceSign G K σ * faceArea G σ * p K -
          (cellFaceSign G K σ) ^ 2 * (faceArea G σ / faceArea G σ) *
            aCell K φ (rt0FaceHat G σ) := by ring
    _ = cellFaceSign G K σ * faceArea G σ * p K - aCell K φ (rt0FaceHat G σ) := by
        rw [hsq, div_self harea]; ring
    _ = -(aCell K φ (rt0FaceHat G σ) -
          cellVolume G K * rt0CellDiv G (rt0FaceHat G σ) K * p K) := by rw [hdiv]; ring
    _ = _ := by ring

private lemma cell_mixed_eq_sum_edgePressure
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (φ ψ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) (K : G.CellIdx) :
    aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K =
      ∑ σ ∈ G.cellFacesFinset K,
        -(cellFaceSign G K σ * faceArea G σ * rt0CellEdgePressure G aCell φ p K σ * ψ σ) := by
  have ha_sum : aCell K φ ψ =
      ∑ σ ∈ G.cellFacesFinset K, ψ σ * aCell K φ (rt0FaceHat G σ) :=
    ha.2.2.2.1 K φ ψ
  have hd_sum : cellVolume G K * p K * rt0CellDiv G ψ K =
      ∑ σ ∈ G.cellFacesFinset K,
        ψ σ * (cellVolume G K * p K * rt0CellDiv G (rt0FaceHat G σ) K) := by
    rw [mul_assoc, mul_comm (p K), ← mul_assoc, cellVolume_mul_rt0CellDiv_eq_sum_cellFaces,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    calc cellFaceSign G K σ * faceArea G σ * ψ σ * p K
        = ψ σ * (cellFaceSign G K σ * faceArea G σ * p K) := by ring
      _ = ψ σ * (cellVolume G K * rt0CellDiv G (rt0FaceHat G σ) K * p K) := by
          rw [rt0CellDiv_hat_of_mem G hσ]
      _ = _ := by ring
  rw [ha_sum, hd_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [cellFaceSign_mul_faceArea_mul_rt0CellEdgePressure G aCell φ p hσ]
  ring

private lemma sum_sub_cellFaces_swap (S : Finset G.CellIdx) (h : G.CellIdx → G.FaceIdx → ℝ) :
    (∑ K ∈ S, ∑ σ ∈ G.cellFacesFinset K, h K σ) =
      (∑ σ ∈ subInteriorFaces G S, ∑ K ∈ subIncidentCells G S σ, h K σ) +
      ∑ σ ∈ subBoundaryFaces G S, h (subBoundaryCell G S σ) σ := by
  classical
  have hswap : (∑ K ∈ S, ∑ σ ∈ G.cellFacesFinset K, h K σ) =
      ∑ σ ∈ subFaces G S, ∑ K ∈ subIncidentCells G S σ, h K σ := by
    have hfilt (σ : G.FaceIdx) :
        subIncidentCells G S σ = S.filter (fun K ↦ σ ∈ G.cellFacesFinset K) := by
      ext K; simp [mem_subIncidentCells_iff]
    simp_rw [hfilt, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hset : (subFaces G S).filter (· ∈ G.cellFacesFinset K) = G.cellFacesFinset K := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]
      exact fun _ hσ ↦ (mem_subFaces_iff G).2 ⟨K, hK, hσ⟩
    rw [← Finset.sum_filter, hset]
  rw [hswap, ← subInteriorFaces_union_subBoundaryFaces G S,
    Finset.sum_union (disjoint_subInteriorFaces_subBoundaryFaces G S)]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  obtain ⟨K, hK⟩ := Finset.card_eq_one.1 ((mem_subBoundaryFaces_iff G).1 hσ).2
  have hBmem : subBoundaryCell G S σ ∈ subIncidentCells G S σ :=
    (mem_subIncidentCells_iff G).2
      ⟨subBoundaryCell_mem G hσ, subBoundaryCell_mem_cellFacesFinset G hσ⟩
  have hBK : subBoundaryCell G S σ = K := Finset.mem_singleton.1 (hK ▸ hBmem)
  rw [hK, Finset.sum_singleton, hBK]

/-- Pure algebraic subgrid integration-by-parts decomposition expressing the cellwise mixed
volume pairing on `S` in terms of interior edge-pressure jumps and boundary edge pressures. -/
theorem sum_sub_cell_mixed_eq_edgePressure (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (φ ψ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) :
    (∑ K ∈ S, (aCell K φ ψ - cellVolume G K * p K * rt0CellDiv G ψ K)) =
      -(∑ σ ∈ subInteriorFaces G S, faceArea G σ * ψ σ *
          ∑ K ∈ subIncidentCells G S σ,
            cellFaceSign G K σ * rt0CellEdgePressure G aCell φ p K σ) -
        ∑ σ ∈ subBoundaryFaces G S, faceArea G σ * (subOutSign G S σ * ψ σ) *
          rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ := by
  simp_rw [cell_mixed_eq_sum_edgePressure G ha φ ψ p]
  rw [sum_sub_cellFaces_swap G S fun K σ ↦
    -(cellFaceSign G K σ * faceArea G σ * rt0CellEdgePressure G aCell φ p K σ * ψ σ)]
  have hInt : (∑ σ ∈ subInteriorFaces G S, ∑ K ∈ subIncidentCells G S σ,
      -(cellFaceSign G K σ * faceArea G σ * rt0CellEdgePressure G aCell φ p K σ * ψ σ)) =
      -(∑ σ ∈ subInteriorFaces G S, faceArea G σ * ψ σ *
        ∑ K ∈ subIncidentCells G S σ,
          cellFaceSign G K σ * rt0CellEdgePressure G aCell φ p K σ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun K _ ↦ by ring
  have hBdry : (∑ σ ∈ subBoundaryFaces G S,
      -(cellFaceSign G (subBoundaryCell G S σ) σ * faceArea G σ *
        rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ * ψ σ)) =
      -(∑ σ ∈ subBoundaryFaces G S, faceArea G σ * (subOutSign G S σ * ψ σ) *
        rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← subOutSign_def]; ring
  rw [hInt, hBdry, sub_eq_add_neg]

private lemma rt0CellEdgePressure_test_hat {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ} {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p)
    {σ : G.FaceIdx} (hσSub : σ ∈ subFaces G S) (hnFlux : σ ∉ fluxFaces) :
    (∑ τ ∈ subInteriorFaces G S, faceArea G τ * rt0FaceHat G σ τ *
        ∑ K ∈ subIncidentCells G S τ,
          cellFaceSign G K τ * rt0CellEdgePressure G aCell φ p K τ) +
      (∑ τ ∈ subBoundaryFaces G S, faceArea G τ * (subOutSign G S τ * rt0FaceHat G σ τ) *
        rt0CellEdgePressure G aCell φ p (subBoundaryCell G S τ) τ) =
      (if σ ∈ robinFaces then faceArea G σ * β σ * (subOutSign G S σ * φ σ) * subOutSign G S σ +
        faceArea G σ * lam σ * subOutSign G S σ else 0) +
      (if σ ∈ dirFaces then faceArea G σ * g σ * subOutSign G S σ else 0) := by
  have hhat := hSol.2.2.2.1 (rt0FaceHat G σ)
    (fun τ hτ ↦ rt0FaceHat_apply_ne G fun heq ↦ hτ (heq ▸ hσSub))
    (fun τ hτ ↦ rt0FaceHat_apply_ne G fun heq ↦ hnFlux (heq ▸ hτ))
  rw [sum_sub_cell_mixed_eq_edgePressure G _ ha] at hhat
  have hRob : (∑ τ ∈ robinFaces, faceArea G τ * β τ * (subOutSign G S τ * φ τ) *
      (subOutSign G S τ * rt0FaceHat G σ τ)) =
      if σ ∈ robinFaces then
        faceArea G σ * β σ * (subOutSign G S σ * φ σ) * subOutSign G S σ else 0 := by
    by_cases hσR : σ ∈ robinFaces
    · rw [ite_eq_left hσR, Finset.sum_eq_single σ
        (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero])
        (fun h ↦ absurd hσR h), rt0FaceHat_apply_self, mul_one]
    · rw [ite_eq_right hσR]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      rw [rt0FaceHat_apply_ne G (fun heq ↦ by subst heq; exact hσR hτ), mul_zero, mul_zero]
  have hSingle (bdry : Finset G.FaceIdx) (coeff : G.FaceIdx → ℝ) :
      (∑ τ ∈ bdry, faceArea G τ * coeff τ * (subOutSign G S τ * rt0FaceHat G σ τ)) =
      if σ ∈ bdry then faceArea G σ * coeff σ * subOutSign G S σ else 0 := by
    by_cases hσB : σ ∈ bdry
    · rw [ite_eq_left hσB, Finset.sum_eq_single σ
        (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero])
        (fun h ↦ absurd hσB h), rt0FaceHat_apply_self, mul_one]
    · rw [ite_eq_right hσB]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      rw [rt0FaceHat_apply_ne G (fun heq ↦ by subst heq; exact hσB hτ), mul_zero, mul_zero]
  rw [hRob, hSingle robinFaces lam, hSingle dirFaces g] at hhat
  by_cases hR : σ ∈ robinFaces <;> by_cases hD : σ ∈ dirFaces <;>
    simp only [hR, hD, ↓reduceIte] at hhat ⊢ <;> linarith

private lemma sum_subIncidentCells_subInterior_cellFaceSign {S : Finset G.CellIdx}
    {σ : G.FaceIdx} (hσ : σ ∈ subInteriorFaces G S) (val : G.CellIdx → ℝ) :
    let h0N := (mem_subInteriorFaces_iff_lower_upper G).1 hσ
    (∑ K ∈ subIncidentCells G S σ, cellFaceSign G K σ * val K) =
      val (faceLowerCell G σ h0N.1) - val (faceUpperCell G σ h0N.2.1) := by
  intro h0N
  have hpair : subIncidentCells G S σ =
      {faceLowerCell G σ h0N.1, faceUpperCell G σ h0N.2.1} := by
    ext K; rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, he⟩ ↦ Or.inl he) (fun ⟨_, he⟩ ↦ Or.inr he),
      fun h ↦ h.elim (fun he ↦ he ▸ ⟨h0N.2.2.1, Or.inl ⟨h0N.1, rfl⟩⟩)
        (fun he ↦ he ▸ ⟨h0N.2.2.2, Or.inr ⟨h0N.2.1, rfl⟩⟩)⟩
  rw [hpair, Finset.sum_pair (faceLowerCell_ne_faceUpperCell G σ h0N.1 h0N.2.1),
    cellFaceSign_def,
    ite_eq_left (Fin.ext (by rw [Fin.val_succ, faceLowerCell_axis G σ h0N.1])),
    cellFaceSign_def, ite_eq_right fun h ↦ by
      have := congrArg Fin.val h; rw [Fin.val_succ, faceUpperCell_axis] at this; omega]
  ring

/-- Inter-cell continuity of hybridized edge pressures across every interior face `σ` of `S`
not carrying a face-boundary condition (`σ ∉ fluxFaces ∪ robinFaces ∪ dirFaces`). -/
theorem rt0CellEdgePressure_lower_eq_upper {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ} {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p)
    {σ : G.FaceIdx} (hσ : σ ∈ subInteriorFaces G S)
    (hnFlux : σ ∉ fluxFaces) (hnRob : σ ∉ robinFaces) (hnDir : σ ∉ dirFaces) :
    let h0N := (mem_subInteriorFaces_iff_lower_upper G).1 hσ
    rt0CellEdgePressure G aCell φ p (faceLowerCell G σ h0N.1) σ =
      rt0CellEdgePressure G aCell φ p (faceUpperCell G σ h0N.2.1) σ := by
  intro h0N
  have hσSub : σ ∈ subFaces G S := ((mem_subInteriorFaces_iff G).1 hσ).1
  have htest := rt0CellEdgePressure_test_hat G ha hSol hσSub hnFlux
  rw [ite_eq_right hnRob, ite_eq_right hnDir, add_zero] at htest
  have hB0 : (∑ τ ∈ subBoundaryFaces G S, faceArea G τ * (subOutSign G S τ * rt0FaceHat G σ τ) *
      rt0CellEdgePressure G aCell φ p (subBoundaryCell G S τ) τ) = 0 :=
    Finset.sum_eq_zero fun τ hτ ↦ by
      have hne : τ ≠ σ := fun heq ↦
        Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G S) hσ (heq ▸ hτ)
      rw [rt0FaceHat_apply_ne G hne, mul_zero, mul_zero, zero_mul]
  rw [hB0, add_zero, Finset.sum_eq_single σ
    (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, zero_mul])
    (fun h ↦ absurd hσ h), rt0FaceHat_apply_self, mul_one,
    sum_subIncidentCells_subInterior_cellFaceSign G hσ] at htest
  have harea : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
  have hdiff := (mul_eq_zero.1 htest).resolve_left harea
  linarith

/-- On Dirichlet boundary faces (`σ ∈ dirFaces ∩ subBoundaryFaces G S` disjoint from `fluxFaces`
and `robinFaces`), the hybridized edge pressure recovers the prescribed Dirichlet datum `g σ`. -/
theorem rt0CellEdgePressure_dirFaces {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ} {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p)
    {σ : G.FaceIdx} (hσB : σ ∈ subBoundaryFaces G S) (hσD : σ ∈ dirFaces)
    (hnFlux : σ ∉ fluxFaces) (hnRob : σ ∉ robinFaces) :
    rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ = g σ := by
  have hσSub : σ ∈ subFaces G S := ((mem_subBoundaryFaces_iff G).1 hσB).1
  have htest := rt0CellEdgePressure_test_hat G ha hSol hσSub hnFlux
  rw [ite_eq_right hnRob, zero_add, ite_eq_left hσD] at htest
  have hI0 : (∑ τ ∈ subInteriorFaces G S, faceArea G τ * rt0FaceHat G σ τ *
      ∑ K ∈ subIncidentCells G S τ,
        cellFaceSign G K τ * rt0CellEdgePressure G aCell φ p K τ) = 0 :=
    Finset.sum_eq_zero fun τ hτ ↦ by
      have hne : τ ≠ σ := fun heq ↦
        Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G S) (heq ▸ hτ) hσB
      rw [rt0FaceHat_apply_ne G hne, mul_zero, zero_mul]
  rw [hI0, zero_add, Finset.sum_eq_single σ
    (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero, zero_mul])
    (fun h ↦ absurd hσB h), rt0FaceHat_apply_self, mul_one] at htest
  have harea : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
  have hsgn0 : subOutSign G S σ ≠ 0 := fun h0 ↦ by
    have hsq := subOutSign_sq G S σ; rw [h0] at hsq; norm_num at hsq
  have hmul : faceArea G σ * subOutSign G S σ *
      (rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ - g σ) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left (mul_ne_zero harea hsgn0))

/-- On Robin boundary faces (`σ ∈ robinFaces ∩ subBoundaryFaces G S` disjoint from `fluxFaces`
and `dirFaces`), the hybridized edge pressure satisfies the Robin law
`-β σ * (subOutSign G S σ * φ σ) + π_σ = lam σ`. -/
theorem rt0CellEdgePressure_robinFaces {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ} {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p)
    {σ : G.FaceIdx} (hσB : σ ∈ subBoundaryFaces G S) (hσR : σ ∈ robinFaces)
    (hnFlux : σ ∉ fluxFaces) (hnDir : σ ∉ dirFaces) :
    -(β σ * (subOutSign G S σ * φ σ)) +
        rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ = lam σ := by
  have hσSub : σ ∈ subFaces G S := ((mem_subBoundaryFaces_iff G).1 hσB).1
  have htest := rt0CellEdgePressure_test_hat G ha hSol hσSub hnFlux
  rw [ite_eq_left hσR, ite_eq_right hnDir, add_zero] at htest
  have hI0 : (∑ τ ∈ subInteriorFaces G S, faceArea G τ * rt0FaceHat G σ τ *
      ∑ K ∈ subIncidentCells G S τ,
        cellFaceSign G K τ * rt0CellEdgePressure G aCell φ p K τ) = 0 :=
    Finset.sum_eq_zero fun τ hτ ↦ by
      have hne : τ ≠ σ := fun heq ↦
        Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G S) (heq ▸ hτ) hσB
      rw [rt0FaceHat_apply_ne G hne, mul_zero, zero_mul]
  rw [hI0, zero_add, Finset.sum_eq_single σ
    (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero, zero_mul])
    (fun h ↦ absurd hσB h), rt0FaceHat_apply_self, mul_one] at htest
  have hsq : (subOutSign G S σ) ^ 2 = 1 := subOutSign_sq G S σ
  have harea : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
  have hsgn0 : subOutSign G S σ ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
  have hrob : faceArea G σ * β σ * (subOutSign G S σ * φ σ) * subOutSign G S σ =
      faceArea G σ * subOutSign G S σ * (β σ * (subOutSign G S σ * φ σ)) := by ring
  have hmul : faceArea G σ * subOutSign G S σ *
      (-(β σ * (subOutSign G S σ * φ σ)) +
        rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ - lam σ) = 0 := by
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left (mul_ne_zero harea hsgn0))

/-- Canonical subdomain hybridized edge-pressure trace $\pi^S(\phi, p; \sigma)$ on all faces
`σ ∈ subFaces G S` (`0` outside `subFaces G S`). -/
def rt0SubEdgePressure (S : Finset G.CellIdx)
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) (σ : G.FaceIdx) : ℝ := by
  classical
  exact if σ ∈ subBoundaryFaces G S then
    rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ
  else if hI : σ ∈ subInteriorFaces G S then
    rt0CellEdgePressure G aCell φ p
      (faceLowerCell G σ ((mem_subInteriorFaces_iff_lower_upper G).1 hI).1) σ
  else 0

theorem rt0SubEdgePressure_of_mem_subBoundaryFaces {S : Finset G.CellIdx}
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) {σ : G.FaceIdx}
    (hσ : σ ∈ subBoundaryFaces G S) :
    rt0SubEdgePressure G S aCell φ p σ =
      rt0CellEdgePressure G aCell φ p (subBoundaryCell G S σ) σ := by
  classical
  simp [rt0SubEdgePressure, hσ]

theorem rt0SubEdgePressure_of_mem_subInteriorFaces {S : Finset G.CellIdx}
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) {σ : G.FaceIdx}
    (hσ : σ ∈ subInteriorFaces G S) :
    rt0SubEdgePressure G S aCell φ p σ =
      rt0CellEdgePressure G aCell φ p
        (faceLowerCell G σ ((mem_subInteriorFaces_iff_lower_upper G).1 hσ).1) σ := by
  classical
  have hnB : σ ∉ subBoundaryFaces G S :=
    Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G S) hσ
  rw [rt0SubEdgePressure, ite_eq_right hnB, dite_eq_left hσ]

theorem rt0SubEdgePressure_of_notMem {S : Finset G.CellIdx}
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) {σ : G.FaceIdx}
    (hσ : σ ∉ subFaces G S) :
    rt0SubEdgePressure G S aCell φ p σ = 0 := by
  classical
  have hB : σ ∉ subBoundaryFaces G S := fun h ↦ hσ ((mem_subBoundaryFaces_iff G).1 h).1
  have hI : σ ∉ subInteriorFaces G S := fun h ↦ hσ ((mem_subInteriorFaces_iff G).1 h).1
  simp [rt0SubEdgePressure, hB, hI]

@[simp, grind =]
theorem rt0SubEdgePressure_empty
    (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ)
    (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) (σ : G.FaceIdx) :
    rt0SubEdgePressure G ∅ aCell φ p σ = 0 :=
  rt0SubEdgePressure_of_notMem G aCell φ p fun h ↦ by simp at h

theorem rt0SubEdgePressure_zero (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (σ : G.FaceIdx) : rt0SubEdgePressure G S aCell 0 0 σ = 0 := by
  classical
  by_cases hB : σ ∈ subBoundaryFaces G S
  · simp [rt0SubEdgePressure_of_mem_subBoundaryFaces G _ _ _ hB, rt0CellEdgePressure_zero G ha]
  · by_cases hI : σ ∈ subInteriorFaces G S
    · simp [rt0SubEdgePressure_of_mem_subInteriorFaces G _ _ _ hI, rt0CellEdgePressure_zero G ha]
    · have hn : σ ∉ subFaces G S := by
        rw [← subInteriorFaces_union_subBoundaryFaces G S, Finset.mem_union]
        exact not_or.2 ⟨hI, hB⟩
      exact rt0SubEdgePressure_of_notMem G _ _ _ hn

theorem rt0SubEdgePressure_add (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (φ₁ φ₂ : G.FaceIdx → ℝ) (p₁ p₂ : G.CellIdx → ℝ) (σ : G.FaceIdx) :
    rt0SubEdgePressure G S aCell (φ₁ + φ₂) (p₁ + p₂) σ =
      rt0SubEdgePressure G S aCell φ₁ p₁ σ + rt0SubEdgePressure G S aCell φ₂ p₂ σ := by
  classical
  by_cases hB : σ ∈ subBoundaryFaces G S
  · simp [rt0SubEdgePressure_of_mem_subBoundaryFaces G _ _ _ hB, rt0CellEdgePressure_add G ha]
  · by_cases hI : σ ∈ subInteriorFaces G S
    · simp [rt0SubEdgePressure_of_mem_subInteriorFaces G _ _ _ hI, rt0CellEdgePressure_add G ha]
    · have hn : σ ∉ subFaces G S := by
        rw [← subInteriorFaces_union_subBoundaryFaces G S, Finset.mem_union]
        exact not_or.2 ⟨hI, hB⟩
      simp [rt0SubEdgePressure_of_notMem G _ _ _ hn]

theorem rt0SubEdgePressure_smul (S : Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    (c : ℝ) (φ : G.FaceIdx → ℝ) (p : G.CellIdx → ℝ) (σ : G.FaceIdx) :
    rt0SubEdgePressure G S aCell (c • φ) (c • p) σ =
      c * rt0SubEdgePressure G S aCell φ p σ := by
  classical
  by_cases hB : σ ∈ subBoundaryFaces G S
  · simp [rt0SubEdgePressure_of_mem_subBoundaryFaces G _ _ _ hB, rt0CellEdgePressure_smul G ha]
  · by_cases hI : σ ∈ subInteriorFaces G S
    · simp [rt0SubEdgePressure_of_mem_subInteriorFaces G _ _ _ hI, rt0CellEdgePressure_smul G ha]
    · have hn : σ ∉ subFaces G S := by
        rw [← subInteriorFaces_union_subBoundaryFaces G S, Finset.mem_union]
        exact not_or.2 ⟨hI, hB⟩
      simp [rt0SubEdgePressure_of_notMem G _ _ _ hn]

theorem rt0SubEdgePressure_eq_cellEdgePressure {S : Finset G.CellIdx}
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxFaces robinFaces dirFaces : Finset G.FaceIdx}
    (hFluxSub : fluxFaces ⊆ subBoundaryFaces G S)
    (hRobSub : robinFaces ⊆ subBoundaryFaces G S)
    (hDirSub : dirFaces ⊆ subBoundaryFaces G S)
    {β z lam g : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ} {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G S aCell fluxFaces robinFaces dirFaces β z lam g f φ p)
    {K : G.CellIdx} (hKS : K ∈ S) {σ : G.FaceIdx} (hKσ : σ ∈ G.cellFacesFinset K) :
    rt0SubEdgePressure G S aCell φ p σ = rt0CellEdgePressure G aCell φ p K σ := by
  classical
  have hσSub : σ ∈ subFaces G S := (mem_subFaces_iff G).2 ⟨K, hKS, hKσ⟩
  rw [← subInteriorFaces_union_subBoundaryFaces G S, Finset.mem_union] at hσSub
  rcases hσSub with hInt | hB
  · have hnB : σ ∉ subBoundaryFaces G S :=
      Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G S) hInt
    rw [rt0SubEdgePressure_of_mem_subInteriorFaces G aCell φ p hInt]
    have hnFlux : σ ∉ fluxFaces := fun hf ↦ hnB (hFluxSub hf)
    have hnRob : σ ∉ robinFaces := fun hr ↦ hnB (hRobSub hr)
    have hnDir : σ ∉ dirFaces := fun hd ↦ hnB (hDirSub hd)
    have hEq := rt0CellEdgePressure_lower_eq_upper G ha hSol hInt hnFlux hnRob hnDir
    rcases (mem_cellFacesFinset_iff_eq_lower_or_upper G).1 hKσ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact hEq
  · rw [rt0SubEdgePressure_of_mem_subBoundaryFaces G aCell φ p hB,
      eq_subBoundaryCell_of_mem G hB hKS hKσ]

end EdgePressure

section RestrictionAndStitching

variable {d : ℕ} (G : CartesianGrid d)

private lemma subBoundaryCell_eq_of_subset {S Sbig : Finset G.CellIdx} (hSub : S ⊆ Sbig)
    {σ : G.FaceIdx} (hσS : σ ∈ subBoundaryFaces G S) (hσBig : σ ∈ subBoundaryFaces G Sbig) :
    subBoundaryCell G S σ = subBoundaryCell G Sbig σ :=
  eq_subBoundaryCell_of_mem G hσBig (hSub (subBoundaryCell_mem G hσS))
    (subBoundaryCell_mem_cellFacesFinset G hσS)

private lemma subOutSign_eq_of_subset {S Sbig : Finset G.CellIdx} (hSub : S ⊆ Sbig)
    {σ : G.FaceIdx} (hσS : σ ∈ subBoundaryFaces G S) (hσBig : σ ∈ subBoundaryFaces G Sbig) :
    subOutSign G S σ = subOutSign G Sbig σ := by
  rw [subOutSign_def, subOutSign_def, subBoundaryCell_eq_of_subset G hSub hσS hσBig]

private lemma rt0Restriction_bdry_term_eq {S Sbig : Finset G.CellIdx} (hSub : S ⊆ Sbig)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxBig robinBig dirBig : Finset G.FaceIdx}
    (hFluxSub : fluxBig ⊆ subBoundaryFaces G Sbig)
    (hRobSub : robinBig ⊆ subBoundaryFaces G Sbig)
    (hDirSub : dirBig ⊆ subBoundaryFaces G Sbig)
    (hDisjRD : Disjoint robinBig dirBig)
    (hDisjFR : Disjoint fluxBig robinBig)
    (hDisjFD : Disjoint fluxBig dirBig)
    {βBig zBig lamBig gBig βNew : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ}
    {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G Sbig aCell fluxBig robinBig dirBig βBig zBig lamBig gBig f φ p)
    {φS : G.FaceIdx → ℝ} {pS : G.CellIdx → ℝ}
    (hφS : ∀ σ ∈ subFaces G S, φS σ = φ σ)
    (hEdgeLoc : ∀ σ ∈ subBoundaryFaces G S,
      rt0CellEdgePressure G aCell φS pS (subBoundaryCell G S σ) σ =
        rt0SubEdgePressure G Sbig aCell φ p σ)
    {ψ : G.FaceIdx → ℝ} (hψ2 : ∀ σ ∈ fluxBig ∩ subBoundaryFaces G S, ψ σ = 0)
    {σ : G.FaceIdx} (hσB : σ ∈ subBoundaryFaces G S) :
    let newRobin := subBoundaryFaces G S ∩ subInteriorFaces G Sbig
    let robinS := (robinBig ∩ subBoundaryFaces G S) ∪ newRobin
    let dirS := dirBig ∩ subBoundaryFaces G S
    let βS : G.FaceIdx → ℝ := fun τ ↦ if τ ∈ robinBig ∩ subBoundaryFaces G S then βBig τ else βNew τ
    let lamS : G.FaceIdx → ℝ := fun τ ↦
      if τ ∈ robinBig ∩ subBoundaryFaces G S then lamBig τ
      else -(βNew τ * (subOutSign G S τ * φ τ)) + rt0SubEdgePressure G Sbig aCell φ p τ;
    -(faceArea G σ * (subOutSign G S σ * ψ σ) *
        rt0CellEdgePressure G aCell φS pS (subBoundaryCell G S σ) σ) +
      (if σ ∈ robinS then
        faceArea G σ * βS σ * (subOutSign G S σ * φS σ) * (subOutSign G S σ * ψ σ) else 0) =
      -(if σ ∈ robinS then faceArea G σ * lamS σ * (subOutSign G S σ * ψ σ) else 0) -
      (if σ ∈ dirS then faceArea G σ * gBig σ * (subOutSign G S σ * ψ σ) else 0) := by
  classical
  intro newRobin robinS dirS βS lamS
  have hdisjRob : Disjoint (robinBig ∩ subBoundaryFaces G S) newRobin :=
    Finset.disjoint_left.2 fun τ h1 h2 ↦
      Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sbig)
        (Finset.mem_inter.1 h2).2 (hRobSub (Finset.mem_inter.1 h1).1)
  have hσSubS : σ ∈ subFaces G S := ((mem_subBoundaryFaces_iff G).1 hσB).1
  by_cases hσF : σ ∈ fluxBig
  · have hψ0 : ψ σ = 0 := hψ2 σ (Finset.mem_inter.2 ⟨hσF, hσB⟩)
    have hnR : σ ∉ robinS := fun hR ↦ by
      rcases Finset.mem_union.1 hR with h | h
      · exact Finset.disjoint_left.1 hDisjFR hσF (Finset.mem_inter.1 h).1
      · exact Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sbig)
          (Finset.mem_inter.1 h).2 (hFluxSub hσF)
    have hnD : σ ∉ dirS := fun hD ↦
      Finset.disjoint_left.1 hDisjFD hσF (Finset.mem_inter.1 hD).1
    simp [hψ0, hnR, hnD]
  · have hσSbig : σ ∈ subFaces G Sbig :=
      (mem_subFaces_iff G).2
        ⟨subBoundaryCell G S σ, hSub (subBoundaryCell_mem G hσB),
          subBoundaryCell_mem_cellFacesFinset G hσB⟩
    rw [← subInteriorFaces_union_subBoundaryFaces G Sbig, Finset.mem_union] at hσSbig
    rcases hσSbig with hIntBig | hBbig
    · have hNew : σ ∈ newRobin := Finset.mem_inter.2 ⟨hσB, hIntBig⟩
      have hσR : σ ∈ robinS := Finset.mem_union_right _ hNew
      have hnD : σ ∉ dirS := fun hD ↦
        Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sbig)
          hIntBig (hDirSub (Finset.mem_inter.1 hD).1)
      have hnRB : σ ∉ robinBig ∩ subBoundaryFaces G S := fun h ↦
        Finset.disjoint_left.1 hdisjRob h hNew
      have hβeq : βS σ = βNew σ := ite_eq_right hnRB
      have hleq : lamS σ = -(βNew σ * (subOutSign G S σ * φ σ)) +
          rt0SubEdgePressure G Sbig aCell φ p σ := ite_eq_right hnRB
      rw [ite_eq_left hσR, ite_eq_left hσR, ite_eq_right hnD, hβeq, hleq, hEdgeLoc σ hσB,
        hφS σ hσSubS]
      ring
    · have hSeq : subOutSign G S σ = subOutSign G Sbig σ :=
        subOutSign_eq_of_subset G hSub hσB hBbig
      by_cases hσRB : σ ∈ robinBig
      · have hσRB_S : σ ∈ robinBig ∩ subBoundaryFaces G S := Finset.mem_inter.2 ⟨hσRB, hσB⟩
        have hσR : σ ∈ robinS := Finset.mem_union_left _ hσRB_S
        have hnDB : σ ∉ dirBig := Finset.disjoint_left.1 hDisjRD hσRB
        have hnD : σ ∉ dirS := fun hD ↦ hnDB (Finset.mem_inter.1 hD).1
        have hrobLaw := rt0CellEdgePressure_robinFaces G ha hSol hBbig hσRB hσF hnDB
        have hEL := hEdgeLoc σ hσB
        rw [rt0SubEdgePressure_of_mem_subBoundaryFaces G aCell φ p hBbig] at hEL
        rw [ite_eq_left hσR, ite_eq_left hσR, ite_eq_right hnD,
          show βS σ = βBig σ from ite_eq_left hσRB_S,
          show lamS σ = lamBig σ from ite_eq_left hσRB_S, hEL, hφS σ hσSubS, hSeq]
        have hpi : rt0CellEdgePressure G aCell φ p (subBoundaryCell G Sbig σ) σ =
            lamBig σ + βBig σ * (subOutSign G Sbig σ * φ σ) := by linarith
        rw [hpi]; ring
      · have hnRB_S : σ ∉ robinBig ∩ subBoundaryFaces G S := fun h ↦
          hσRB (Finset.mem_inter.1 h).1
        have hnNew : σ ∉ newRobin := fun h ↦
          Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sbig)
            (Finset.mem_inter.1 h).2 hBbig
        have hnR : σ ∉ robinS := fun h ↦
          (Finset.mem_union.1 h).elim hnRB_S hnNew
        by_cases hσDB : σ ∈ dirBig
        · have hσD : σ ∈ dirS := Finset.mem_inter.2 ⟨hσDB, hσB⟩
          have hdirLaw := rt0CellEdgePressure_dirFaces G ha hSol hBbig hσDB hσF hσRB
          have hEL := hEdgeLoc σ hσB
          rw [rt0SubEdgePressure_of_mem_subBoundaryFaces G aCell φ p hBbig] at hEL
          rw [ite_eq_right hnR, ite_eq_right hnR, ite_eq_left hσD, hEL, hdirLaw]
          ring
        · have hnD : σ ∉ dirS := fun hD ↦ hσDB (Finset.mem_inter.1 hD).1
          have htest := rt0CellEdgePressure_test_hat G ha hSol
            ((mem_subBoundaryFaces_iff G).1 hBbig).1 hσF
          rw [ite_eq_right hσRB, ite_eq_right hσDB, add_zero] at htest
          have hI0 : (∑ τ ∈ subInteriorFaces G Sbig, faceArea G τ * rt0FaceHat G σ τ *
              ∑ K ∈ subIncidentCells G Sbig τ,
                cellFaceSign G K τ * rt0CellEdgePressure G aCell φ p K τ) = 0 :=
            Finset.sum_eq_zero fun τ hτ ↦ by
              have hne : τ ≠ σ := fun heq ↦
                Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sbig)
                  (heq ▸ hτ) hBbig
              rw [rt0FaceHat_apply_ne G hne, mul_zero, zero_mul]
          rw [hI0, zero_add, Finset.sum_eq_single σ
            (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero, zero_mul])
            (fun h ↦ absurd hBbig h), rt0FaceHat_apply_self, mul_one] at htest
          have harea : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
          have hsgn0 : subOutSign G Sbig σ ≠ 0 := fun h0 ↦ by
            have hsq := subOutSign_sq G Sbig σ; rw [h0] at hsq; norm_num at hsq
          have hpi0 : rt0CellEdgePressure G aCell φ p (subBoundaryCell G Sbig σ) σ = 0 :=
            (mul_eq_zero.1 htest).resolve_left (mul_ne_zero harea hsgn0)
          have hEL := hEdgeLoc σ hσB
          rw [rt0SubEdgePressure_of_mem_subBoundaryFaces G aCell φ p hBbig, hpi0] at hEL
          rw [ite_eq_right hnR, ite_eq_right hnR, ite_eq_right hnD, hEL]
          ring

/-- Restriction of a mixed $\mathrm{RT}_0$ solution `(φ, p)` on `Sbig` to any subset `S ⊆ Sbig`:
interior interfaces `∂S ∩ int(Sbig)` inherit natural Robin boundary conditions with arbitrary
positive coefficient `βNew` and exact trace
$\lambda_\sigma = -\beta_{\mathrm{new}}(\sigma)\,(\mathbf{u}_h \cdot \mathbf{n}^S)_\sigma +
\pi^{S_{\mathrm{big}}}(\phi, p; \sigma)$. -/
theorem rt0Restriction_isRT0MixedSolution {S Sbig : Finset G.CellIdx} (hSub : S ⊆ Sbig)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxBig robinBig dirBig : Finset G.FaceIdx}
    (hFluxSub : fluxBig ⊆ subBoundaryFaces G Sbig)
    (hRobSub : robinBig ⊆ subBoundaryFaces G Sbig)
    (hDirSub : dirBig ⊆ subBoundaryFaces G Sbig)
    (hDisjRD : Disjoint robinBig dirBig)
    (hDisjFR : Disjoint fluxBig robinBig)
    (hDisjFD : Disjoint fluxBig dirBig)
    {βBig zBig lamBig gBig βNew : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ}
    {φ : G.FaceIdx → ℝ} {p : G.CellIdx → ℝ}
    (hSol : IsRT0MixedSolution G Sbig aCell fluxBig robinBig dirBig βBig zBig lamBig gBig f φ p) :
    let fluxS := fluxBig ∩ subBoundaryFaces G S
    let dirS := dirBig ∩ subBoundaryFaces G S
    let newRobin := subBoundaryFaces G S ∩ subInteriorFaces G Sbig
    let robinS := (robinBig ∩ subBoundaryFaces G S) ∪ newRobin
    let βS : G.FaceIdx → ℝ := fun σ ↦ if σ ∈ robinBig ∩ subBoundaryFaces G S then βBig σ else βNew σ
    let lamS : G.FaceIdx → ℝ := fun σ ↦
      if σ ∈ robinBig ∩ subBoundaryFaces G S then lamBig σ
      else -(βNew σ * (subOutSign G S σ * φ σ)) + rt0SubEdgePressure G Sbig aCell φ p σ
    IsRT0MixedSolution G S aCell fluxS robinS dirS βS zBig lamS gBig f
      (fun σ ↦ if σ ∈ subFaces G S then φ σ else 0) (fun K ↦ if K ∈ S then p K else 0) := by
  classical
  intro fluxS dirS newRobin robinS βS lamS
  let φS : G.FaceIdx → ℝ := fun σ ↦ if σ ∈ subFaces G S then φ σ else 0
  let pS : G.CellIdx → ℝ := fun K ↦ if K ∈ S then p K else 0
  have hφ_eq : ∀ K ∈ S, ∀ σ ∈ G.cellFacesFinset K, φS σ = φ σ := fun K hKS σ hKσ ↦
    ite_eq_left ((mem_subFaces_iff G).2 ⟨K, hKS, hKσ⟩)
  have h1 : ∀ σ, σ ∉ subFaces G S → φS σ = 0 := fun σ hσ ↦ ite_eq_right hσ
  have h2 : ∀ K, K ∉ S → pS K = 0 := fun K hK ↦ ite_eq_right hK
  have h3 : ∀ σ ∈ fluxS, subOutSign G S σ * φS σ = zBig σ := fun σ hσ ↦ by
    obtain ⟨hσF, hσB⟩ := Finset.mem_inter.1 hσ
    have hσSub : σ ∈ subFaces G S := ((mem_subBoundaryFaces_iff G).1 hσB).1
    rw [show φS σ = φ σ from ite_eq_left hσSub,
      subOutSign_eq_of_subset G hSub hσB (hFluxSub hσF), hSol.2.2.1 σ hσF]
  have h5 : ∀ K ∈ S, rt0CellDiv G φS K = f K := fun K hK ↦ by
    have hdiv : rt0CellDiv G φS K = rt0CellDiv G φ K := by
      simp only [rt0CellDiv_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hφ_eq K hK _ (cellSideFace_mem_cellFacesFinset G K j true),
        hφ_eq K hK _ (cellSideFace_mem_cellFacesFinset G K j false)]
    rw [hdiv, hSol.2.2.2.2 K (hSub hK)]
  have hEdgeS (K : G.CellIdx) (hKS : K ∈ S) (σ : G.FaceIdx) :
      rt0CellEdgePressure G aCell φS pS K σ = rt0CellEdgePressure G aCell φ p K σ := by
    simp only [rt0CellEdgePressure_def, show pS K = p K from ite_eq_left hKS]
    have ha_eq : aCell K φS (rt0FaceHat G σ) = aCell K φ (rt0FaceHat G σ) :=
      ha.eq_of_eqOn K (fun τ hτ ↦ hφ_eq K hKS τ hτ) (rt0FaceHat G σ)
    rw [ha_eq]
  refine ⟨h1, h2, h3, fun ψ _ hψ2 ↦ ?_, h5⟩
  rw [sum_sub_cell_mixed_eq_edgePressure G _ ha]
  have hInt0 : (∑ σ ∈ subInteriorFaces G S, faceArea G σ * ψ σ *
      ∑ K ∈ subIncidentCells G S σ,
        cellFaceSign G K σ * rt0CellEdgePressure G aCell φS pS K σ) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      have h0N := (mem_subInteriorFaces_iff_lower_upper G).1 hσ
      have hIntBig : σ ∈ subInteriorFaces G Sbig :=
        (mem_subInteriorFaces_iff_lower_upper G).2
          ⟨h0N.1, h0N.2.1, hSub h0N.2.2.1, hSub h0N.2.2.2⟩
      have hnBig : σ ∉ subBoundaryFaces G Sbig :=
        Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sbig) hIntBig
      have heq := rt0CellEdgePressure_lower_eq_upper G ha hSol hIntBig
        (fun hf ↦ hnBig (hFluxSub hf)) (fun hr ↦ hnBig (hRobSub hr))
        (fun hd ↦ hnBig (hDirSub hd))
      rw [sum_subIncidentCells_subInterior_cellFaceSign G hσ,
        hEdgeS _ h0N.2.2.1 σ, hEdgeS _ h0N.2.2.2 σ, heq]
      ring
  rw [hInt0, neg_zero, zero_sub]
  have hEdgeLoc (σ : G.FaceIdx) (hσB : σ ∈ subBoundaryFaces G S) :
      rt0CellEdgePressure G aCell φS pS (subBoundaryCell G S σ) σ =
        rt0SubEdgePressure G Sbig aCell φ p σ := by
    rw [hEdgeS _ (subBoundaryCell_mem G hσB) σ]
    exact (rt0SubEdgePressure_eq_cellEdgePressure G ha hFluxSub hRobSub hDirSub hSol
      (hSub (subBoundaryCell_mem G hσB)) (subBoundaryCell_mem_cellFacesFinset G hσB)).symm
  have hsubRob : robinS ⊆ subBoundaryFaces G S := fun σ hσ ↦ by
    rcases Finset.mem_union.1 hσ with h | h
    · exact (Finset.mem_inter.1 h).2
    · exact (Finset.mem_inter.1 h).1
  have hsubDir : dirS ⊆ subBoundaryFaces G S := Finset.inter_subset_right
  have hsumAll := Finset.sum_congr rfl fun σ hσB ↦
    rt0Restriction_bdry_term_eq G hSub ha hFluxSub hRobSub hDirSub hDisjRD hDisjFR hDisjFD hSol
      (βNew := βNew) (fun τ hτ ↦ ite_eq_left hτ) hEdgeLoc hψ2 hσB
  have hsumR_ext : (∑ σ ∈ subBoundaryFaces G S,
      if σ ∈ robinS then
        faceArea G σ * βS σ * (subOutSign G S σ * φS σ) * (subOutSign G S σ * ψ σ) else 0) =
      ∑ σ ∈ robinS,
        faceArea G σ * βS σ * (subOutSign G S σ * φS σ) * (subOutSign G S σ * ψ σ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsubRob]
  have hsumLam_ext : (∑ σ ∈ subBoundaryFaces G S,
      if σ ∈ robinS then faceArea G σ * lamS σ * (subOutSign G S σ * ψ σ) else 0) =
      ∑ σ ∈ robinS, faceArea G σ * lamS σ * (subOutSign G S σ * ψ σ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsubRob]
  have hsumDir_ext : (∑ σ ∈ subBoundaryFaces G S,
      if σ ∈ dirS then faceArea G σ * gBig σ * (subOutSign G S σ * ψ σ) else 0) =
      ∑ σ ∈ dirS, faceArea G σ * gBig σ * (subOutSign G S σ * ψ σ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsubDir]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsumR_ext,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsumLam_ext, hsumDir_ext] at hsumAll
  exact hsumAll

private lemma rt0SubdomainStitch_bdry_of_mem {ι : Type*}
    (subs : Finset ι) (Ω : ι → Finset G.CellIdx)
    {i : ι} (hi : i ∈ subs) {σ : G.FaceIdx}
    (hσB : σ ∈ subBoundaryFaces G (subs.biUnion Ω)) (hσi : σ ∈ subFaces G (Ω i)) :
    σ ∈ subBoundaryFaces G (Ω i) ∧
      subBoundaryCell G (Ω i) σ = subBoundaryCell G (subs.biUnion Ω) σ ∧
      subOutSign G (Ω i) σ = subOutSign G (subs.biUnion Ω) σ := by
  have hsubInc : subIncidentCells G (Ω i) σ ⊆ subIncidentCells G (subs.biUnion Ω) σ :=
    fun K hK ↦ by
      rw [mem_subIncidentCells_iff] at hK ⊢
      exact ⟨Finset.mem_biUnion.2 ⟨i, hi, hK.1⟩, hK.2⟩
  have hcard_pos := card_subIncidentCells_pos_of_mem G hσi
  have hcard_le := Finset.card_le_card hsubInc
  have hcard_one := ((mem_subBoundaryFaces_iff G).1 hσB).2
  have hcard_i : (subIncidentCells G (Ω i) σ).card = 1 := by omega
  have hBi : σ ∈ subBoundaryFaces G (Ω i) := (mem_subBoundaryFaces_iff G).2 ⟨hσi, hcard_i⟩
  have hSub : Ω i ⊆ subs.biUnion Ω := Finset.subset_biUnion_of_mem Ω hi
  exact ⟨hBi, subBoundaryCell_eq_of_subset G hSub hBi hσB,
    subOutSign_eq_of_subset G hSub hBi hσB⟩

private lemma rt0SubdomainStitch_interior_sum_zero {ι : Type*}
    (subs : Finset ι) (Ω : ι → Finset G.CellIdx)
    (hDisj : (subs : Set ι).PairwiseDisjoint Ω)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxBig robinBig dirBig : Finset G.FaceIdx}
    (hFluxSub : fluxBig ⊆ subBoundaryFaces G (subs.biUnion Ω))
    (hRobSub : robinBig ⊆ subBoundaryFaces G (subs.biUnion Ω))
    (hDirSub : dirBig ⊆ subBoundaryFaces G (subs.biUnion Ω))
    {βBig zBig lamBig gBig : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ}
    (βLoc : ι → G.FaceIdx → ℝ) (lamLoc : ι → G.FaceIdx → ℝ)
    (φLoc : ι → G.FaceIdx → ℝ) (pLoc : ι → G.CellIdx → ℝ)
    (hLoc : ∀ i ∈ subs,
      IsRT0MixedSolution G (Ω i) aCell
        (fluxBig ∩ subBoundaryFaces G (Ω i))
        ((robinBig ∩ subBoundaryFaces G (Ω i)) ∪
          (subBoundaryFaces G (Ω i) ∩ subInteriorFaces G (subs.biUnion Ω)))
        (dirBig ∩ subBoundaryFaces G (Ω i))
        (fun σ ↦ if σ ∈ robinBig ∩ subBoundaryFaces G (Ω i) then βBig σ else βLoc i σ)
        zBig
        (fun σ ↦ if σ ∈ robinBig ∩ subBoundaryFaces G (Ω i) then lamBig σ else lamLoc i σ)
        gBig f (φLoc i) (pLoc i))
    (hRobinMatch : ∀ i ∈ subs, ∀ j ∈ subs, i ≠ j →
      ∀ σ ∈ subBoundaryFaces G (Ω i) ∩ subBoundaryFaces G (Ω j),
        βLoc i σ * (subOutSign G (Ω i) σ * φLoc i σ) + lamLoc i σ =
          βLoc j σ * (subOutSign G (Ω j) σ * φLoc j σ) + lamLoc j σ)
    {φAll : G.FaceIdx → ℝ} {pAll : G.CellIdx → ℝ}
    (hEdge_eq : ∀ {i : ι}, i ∈ subs → ∀ {K : G.CellIdx}, K ∈ Ω i → ∀ σ : G.FaceIdx,
      rt0CellEdgePressure G aCell φAll pAll K σ =
        rt0CellEdgePressure G aCell (φLoc i) (pLoc i) K σ)
    {σ : G.FaceIdx} (hσ : σ ∈ subInteriorFaces G (subs.biUnion Ω)) :
    (∑ K ∈ subIncidentCells G (subs.biUnion Ω) σ,
      cellFaceSign G K σ * rt0CellEdgePressure G aCell φAll pAll K σ) = 0 := by
  classical
  let Sall := subs.biUnion Ω
  have h0N := (mem_subInteriorFaces_iff_lower_upper G).1 hσ
  set L := faceLowerCell G σ h0N.1
  set U := faceUpperCell G σ h0N.2.1
  obtain ⟨i, hi, hLi⟩ := Finset.mem_biUnion.1 h0N.2.2.1
  obtain ⟨j, hj, hUj⟩ := Finset.mem_biUnion.1 h0N.2.2.2
  have hσL : σ ∈ G.cellFacesFinset L := faceLowerCell_mem_cellFacesFinset G σ h0N.1
  have hσU : σ ∈ G.cellFacesFinset U := faceUpperCell_mem_cellFacesFinset G σ h0N.2.1
  rw [sum_subIncidentCells_subInterior_cellFaceSign G hσ,
    hEdge_eq hi hLi σ, hEdge_eq hj hUj σ]
  have hLU_edge :
      rt0CellEdgePressure G aCell (φLoc i) (pLoc i) L σ =
        rt0CellEdgePressure G aCell (φLoc j) (pLoc j) U σ := by
    by_cases hij : i = j
    · subst hij
      have hInti : σ ∈ subInteriorFaces G (Ω i) :=
        (mem_subInteriorFaces_iff_lower_upper G).2 ⟨h0N.1, h0N.2.1, hLi, hUj⟩
      have hnBi : σ ∉ subBoundaryFaces G (Ω i) :=
        Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G (Ω i)) hInti
      exact rt0CellEdgePressure_lower_eq_upper G ha (hLoc i hi) hInti
        (fun h ↦ hnBi (Finset.mem_inter.1 h).2)
        (fun h ↦ by
          rcases Finset.mem_union.1 h with h1 | h1
          · exact hnBi (Finset.mem_inter.1 h1).2
          · exact hnBi (Finset.mem_inter.1 h1).1)
        (fun h ↦ hnBi (Finset.mem_inter.1 h).2)
    · have hBi : σ ∈ subBoundaryFaces G (Ω i) := by
        refine (mem_subBoundaryFaces_iff G).2
          ⟨(mem_subFaces_iff G).2 ⟨L, hLi, hσL⟩, ?_⟩
        have hsubInc : subIncidentCells G (Ω i) σ ⊆ {L} := fun K hK ↦ by
          rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
          rcases hK.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_singleton_self _
          · exfalso; exact Finset.disjoint_left.1 (hDisj hi hj hij) hK.1 hUj
        have hle := Finset.card_le_card hsubInc
        have hpos := card_subIncidentCells_pos_of_mem G ((mem_subFaces_iff G).2 ⟨L, hLi, hσL⟩)
        simp only [Finset.card_singleton] at hle; omega
      have hBj : σ ∈ subBoundaryFaces G (Ω j) := by
        refine (mem_subBoundaryFaces_iff G).2
          ⟨(mem_subFaces_iff G).2 ⟨U, hUj, hσU⟩, ?_⟩
        have hsubInc : subIncidentCells G (Ω j) σ ⊆ {U} := fun K hK ↦ by
          rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
          rcases hK.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exfalso; exact Finset.disjoint_left.1 (hDisj hj hi (Ne.symm hij)) hK.1 hLi
          · exact Finset.mem_singleton_self _
        have hle := Finset.card_le_card hsubInc
        have hpos := card_subIncidentCells_pos_of_mem G ((mem_subFaces_iff G).2 ⟨U, hUj, hσU⟩)
        simp only [Finset.card_singleton] at hle; omega
      have hnB : σ ∉ subBoundaryFaces G Sall :=
        Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sall) hσ
      have hnFlux_i : σ ∉ fluxBig ∩ subBoundaryFaces G (Ω i) := fun h ↦
        hnB (hFluxSub (Finset.mem_inter.1 h).1)
      have hnDir_i : σ ∉ dirBig ∩ subBoundaryFaces G (Ω i) := fun h ↦
        hnB (hDirSub (Finset.mem_inter.1 h).1)
      have hnRob_i : σ ∉ robinBig ∩ subBoundaryFaces G (Ω i) := fun h ↦
        hnB (hRobSub (Finset.mem_inter.1 h).1)
      have hnFlux_j : σ ∉ fluxBig ∩ subBoundaryFaces G (Ω j) := fun h ↦
        hnB (hFluxSub (Finset.mem_inter.1 h).1)
      have hnDir_j : σ ∉ dirBig ∩ subBoundaryFaces G (Ω j) := fun h ↦
        hnB (hDirSub (Finset.mem_inter.1 h).1)
      have hnRob_j : σ ∉ robinBig ∩ subBoundaryFaces G (Ω j) := fun h ↦
        hnB (hRobSub (Finset.mem_inter.1 h).1)
      have hRi := rt0CellEdgePressure_robinFaces G ha (hLoc i hi) hBi
        (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hBi, hσ⟩)) hnFlux_i hnDir_i
      have hRj := rt0CellEdgePressure_robinFaces G ha (hLoc j hj) hBj
        (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hBj, hσ⟩)) hnFlux_j hnDir_j
      simp only [ite_eq_right hnRob_i] at hRi
      simp only [ite_eq_right hnRob_j] at hRj
      have hCL := (eq_subBoundaryCell_of_mem G hBi hLi hσL).symm
      have hCU := (eq_subBoundaryCell_of_mem G hBj hUj hσU).symm
      have hMatch := hRobinMatch i hi j hj hij σ (Finset.mem_inter.2 ⟨hBi, hBj⟩)
      rw [hCL] at hRi; rw [hCU] at hRj; linarith
  rw [hLU_edge, sub_self]

private lemma rt0SubdomainStitch_bdry_term_eq {ι : Type*}
    (subs : Finset ι) (Ω : ι → Finset G.CellIdx)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxBig robinBig dirBig : Finset G.FaceIdx}
    (hDisjRD : Disjoint robinBig dirBig)
    (hDisjFR : Disjoint fluxBig robinBig)
    (hDisjFD : Disjoint fluxBig dirBig)
    {βBig zBig lamBig gBig : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ}
    (βLoc : ι → G.FaceIdx → ℝ) (lamLoc : ι → G.FaceIdx → ℝ)
    (φLoc : ι → G.FaceIdx → ℝ) (pLoc : ι → G.CellIdx → ℝ)
    (hLoc : ∀ i ∈ subs,
      IsRT0MixedSolution G (Ω i) aCell
        (fluxBig ∩ subBoundaryFaces G (Ω i))
        ((robinBig ∩ subBoundaryFaces G (Ω i)) ∪
          (subBoundaryFaces G (Ω i) ∩ subInteriorFaces G (subs.biUnion Ω)))
        (dirBig ∩ subBoundaryFaces G (Ω i))
        (fun σ ↦ if σ ∈ robinBig ∩ subBoundaryFaces G (Ω i) then βBig σ else βLoc i σ)
        zBig
        (fun σ ↦ if σ ∈ robinBig ∩ subBoundaryFaces G (Ω i) then lamBig σ else lamLoc i σ)
        gBig f (φLoc i) (pLoc i))
    {φAll : G.FaceIdx → ℝ} {pAll : G.CellIdx → ℝ}
    (hφ_eq : ∀ {i : ι}, i ∈ subs → ∀ {σ : G.FaceIdx}, σ ∈ subFaces G (Ω i) → φAll σ = φLoc i σ)
    (hEdge_eq : ∀ {i : ι}, i ∈ subs → ∀ {K : G.CellIdx}, K ∈ Ω i → ∀ σ : G.FaceIdx,
      rt0CellEdgePressure G aCell φAll pAll K σ =
        rt0CellEdgePressure G aCell (φLoc i) (pLoc i) K σ)
    {ψ : G.FaceIdx → ℝ} (hψ2 : ∀ σ ∈ fluxBig, ψ σ = 0)
    {σ : G.FaceIdx} (hσB : σ ∈ subBoundaryFaces G (subs.biUnion Ω)) :
    let Sall := subs.biUnion Ω;
    -(faceArea G σ * (subOutSign G Sall σ * ψ σ) *
        rt0CellEdgePressure G aCell φAll pAll (subBoundaryCell G Sall σ) σ) +
      (if σ ∈ robinBig then
        faceArea G σ * βBig σ * (subOutSign G Sall σ * φAll σ) * (subOutSign G Sall σ * ψ σ)
        else 0) =
      -(if σ ∈ robinBig then faceArea G σ * lamBig σ * (subOutSign G Sall σ * ψ σ) else 0) -
      (if σ ∈ dirBig then faceArea G σ * gBig σ * (subOutSign G Sall σ * ψ σ) else 0) := by
  classical
  intro Sall
  by_cases hσF : σ ∈ fluxBig
  · have hψ0 : ψ σ = 0 := hψ2 σ hσF
    have hnR : σ ∉ robinBig := fun hr ↦ Finset.disjoint_left.1 hDisjFR hσF hr
    have hnD : σ ∉ dirBig := fun hd ↦ Finset.disjoint_left.1 hDisjFD hσF hd
    simp [hψ0, hnR, hnD]
  · have hK := subBoundaryCell_mem G hσB
    have hKσ := subBoundaryCell_mem_cellFacesFinset G hσB
    obtain ⟨i, hi, hKi⟩ := Finset.mem_biUnion.1 hK
    have hσi : σ ∈ subFaces G (Ω i) := (mem_subFaces_iff G).2 ⟨_, hKi, hKσ⟩
    obtain ⟨hBi, hCellEq, hSignEq⟩ := rt0SubdomainStitch_bdry_of_mem G subs Ω hi hσB hσi
    rw [hEdge_eq hi hKi σ, ← hCellEq, hφ_eq hi hσi, ← hSignEq]
    have hnFlux_i : σ ∉ fluxBig ∩ subBoundaryFaces G (Ω i) := fun h ↦
      hσF (Finset.mem_inter.1 h).1
    have hnIntS : σ ∉ subInteriorFaces G Sall :=
      Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G Sall).symm hσB
    have hnNew_i : σ ∉ subBoundaryFaces G (Ω i) ∩ subInteriorFaces G Sall := fun h ↦
      hnIntS (Finset.mem_inter.1 h).2
    by_cases hσR : σ ∈ robinBig
    · have hnD : σ ∉ dirBig := Finset.disjoint_left.1 hDisjRD hσR
      have hnD_i : σ ∉ dirBig ∩ subBoundaryFaces G (Ω i) := fun h ↦
        hnD (Finset.mem_inter.1 h).1
      have hσRB_i : σ ∈ robinBig ∩ subBoundaryFaces G (Ω i) := Finset.mem_inter.2 ⟨hσR, hBi⟩
      have hlaw := rt0CellEdgePressure_robinFaces G ha (hLoc i hi) hBi
        (Finset.mem_union_left _ hσRB_i) hnFlux_i hnD_i
      simp only [ite_eq_left hσRB_i] at hlaw
      rw [ite_eq_left hσR, ite_eq_left hσR, ite_eq_right hnD]
      have hpi : rt0CellEdgePressure G aCell (φLoc i) (pLoc i) (subBoundaryCell G (Ω i) σ) σ =
          lamBig σ + βBig σ * (subOutSign G (Ω i) σ * φLoc i σ) := by linarith
      rw [hpi]; ring
    · have hnR_i : σ ∉ robinBig ∩ subBoundaryFaces G (Ω i) := fun h ↦
        hσR (Finset.mem_inter.1 h).1
      have hnRobUnion : σ ∉ (robinBig ∩ subBoundaryFaces G (Ω i)) ∪
          (subBoundaryFaces G (Ω i) ∩ subInteriorFaces G Sall) := fun h ↦
        (Finset.mem_union.1 h).elim hnR_i hnNew_i
      by_cases hσD : σ ∈ dirBig
      · have hlaw := rt0CellEdgePressure_dirFaces G ha (hLoc i hi) hBi
          (Finset.mem_inter.2 ⟨hσD, hBi⟩) hnFlux_i hnRobUnion
        rw [ite_eq_right hσR, ite_eq_right hσR, ite_eq_left hσD, hlaw]
        ring
      · have htest := rt0CellEdgePressure_test_hat G ha (hLoc i hi) hσi hnFlux_i
        have hnD_i : σ ∉ dirBig ∩ subBoundaryFaces G (Ω i) := fun h ↦
          hσD (Finset.mem_inter.1 h).1
        rw [ite_eq_right hnRobUnion, ite_eq_right hnD_i, add_zero] at htest
        have hI0 : (∑ τ ∈ subInteriorFaces G (Ω i), faceArea G τ * rt0FaceHat G σ τ *
            ∑ K ∈ subIncidentCells G (Ω i) τ,
              cellFaceSign G K τ * rt0CellEdgePressure G aCell (φLoc i) (pLoc i) K τ) = 0 :=
          Finset.sum_eq_zero fun τ hτ ↦ by
            have hne : τ ≠ σ := fun heq ↦
              Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G (Ω i))
                (heq ▸ hτ) hBi
            rw [rt0FaceHat_apply_ne G hne, mul_zero, zero_mul]
        rw [hI0, zero_add, Finset.sum_eq_single σ
          (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero, mul_zero, zero_mul])
          (fun h ↦ absurd hBi h), rt0FaceHat_apply_self, mul_one] at htest
        have harea : faceArea G σ ≠ 0 := (faceArea_pos G σ).ne'
        have hsgn0 : subOutSign G (Ω i) σ ≠ 0 := fun h0 ↦ by
          have hsq := subOutSign_sq G (Ω i) σ; rw [h0] at hsq; norm_num at hsq
        have hpi0 : rt0CellEdgePressure G aCell (φLoc i) (pLoc i)
            (subBoundaryCell G (Ω i) σ) σ = 0 :=
          (mul_eq_zero.1 htest).resolve_left (mul_ne_zero harea hsgn0)
        rw [ite_eq_right hσR, ite_eq_right hσR, ite_eq_right hσD, hpi0]
        ring

/-- Subdomain stitching theorem: given a pairwise-disjoint family `Ω` of subgrids covering
`Sall = subs.biUnion Ω`, local mixed Robin solutions `(φLoc i, pLoc i)` that agree in normal
flux (`φLoc i σ = φLoc j σ`) and Robin boundary trace
(`βLoc i σ * (out_i φLoc i σ) + lamLoc i σ = βLoc j σ * (out_j φLoc j σ) + lamLoc j σ`)
across every shared inter-subdomain face assemble into a single mixed solution on `Sall`. -/
theorem rt0SubdomainStitch_isRT0MixedSolution {ι : Type*}
    (subs : Finset ι) (Ω : ι → Finset G.CellIdx)
    (hDisj : (subs : Set ι).PairwiseDisjoint Ω)
    {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} (ha : IsCellStiffness G aCell)
    {fluxBig robinBig dirBig : Finset G.FaceIdx}
    (hFluxSub : fluxBig ⊆ subBoundaryFaces G (subs.biUnion Ω))
    (hRobSub : robinBig ⊆ subBoundaryFaces G (subs.biUnion Ω))
    (hDirSub : dirBig ⊆ subBoundaryFaces G (subs.biUnion Ω))
    (hDisjRD : Disjoint robinBig dirBig)
    (hDisjFR : Disjoint fluxBig robinBig)
    (hDisjFD : Disjoint fluxBig dirBig)
    {βBig zBig lamBig gBig : G.FaceIdx → ℝ} {f : G.CellIdx → ℝ}
    (βLoc : ι → G.FaceIdx → ℝ) (lamLoc : ι → G.FaceIdx → ℝ)
    (φLoc : ι → G.FaceIdx → ℝ) (pLoc : ι → G.CellIdx → ℝ)
    (hLoc : ∀ i ∈ subs,
      IsRT0MixedSolution G (Ω i) aCell
        (fluxBig ∩ subBoundaryFaces G (Ω i))
        ((robinBig ∩ subBoundaryFaces G (Ω i)) ∪
          (subBoundaryFaces G (Ω i) ∩ subInteriorFaces G (subs.biUnion Ω)))
        (dirBig ∩ subBoundaryFaces G (Ω i))
        (fun σ ↦ if σ ∈ robinBig ∩ subBoundaryFaces G (Ω i) then βBig σ else βLoc i σ)
        zBig
        (fun σ ↦ if σ ∈ robinBig ∩ subBoundaryFaces G (Ω i) then lamBig σ else lamLoc i σ)
        gBig f (φLoc i) (pLoc i))
    (hFluxMatch : ∀ i ∈ subs, ∀ j ∈ subs, ∀ σ ∈ subFaces G (Ω i) ∩ subFaces G (Ω j),
      φLoc i σ = φLoc j σ)
    (hRobinMatch : ∀ i ∈ subs, ∀ j ∈ subs, i ≠ j →
      ∀ σ ∈ subBoundaryFaces G (Ω i) ∩ subBoundaryFaces G (Ω j),
        βLoc i σ * (subOutSign G (Ω i) σ * φLoc i σ) + lamLoc i σ =
          βLoc j σ * (subOutSign G (Ω j) σ * φLoc j σ) + lamLoc j σ) :
    let Sall := subs.biUnion Ω
    let φAll : G.FaceIdx → ℝ := fun σ ↦
      if h : ∃ i ∈ subs, σ ∈ subFaces G (Ω i) then φLoc h.choose σ else 0
    let pAll : G.CellIdx → ℝ := fun K ↦
      if h : ∃ i ∈ subs, K ∈ Ω i then pLoc h.choose K else 0
    IsRT0MixedSolution G Sall aCell fluxBig robinBig dirBig βBig zBig lamBig gBig f φAll pAll := by
  classical
  intro Sall φAll pAll
  have hmem_unique : ∀ {K : G.CellIdx} {i j : ι},
      i ∈ subs → j ∈ subs → K ∈ Ω i → K ∈ Ω j → i = j := fun hi hj hKi hKj ↦
    by_contra fun hij ↦ Finset.disjoint_left.1 (hDisj hi hj hij) hKi hKj
  have hp_eq : ∀ {i : ι} (hi : i ∈ subs) {K : G.CellIdx} (hK : K ∈ Ω i), pAll K = pLoc i K := by
    intro i hi K hK
    have hex : ∃ j ∈ subs, K ∈ Ω j := ⟨i, hi, hK⟩
    rw [show pAll K = pLoc hex.choose K from dite_eq_left hex]
    rw [hmem_unique hex.choose_spec.1 hi hex.choose_spec.2 hK]
  have hφ_eq : ∀ {i : ι} (hi : i ∈ subs) {σ : G.FaceIdx} (hσ : σ ∈ subFaces G (Ω i)),
      φAll σ = φLoc i σ := by
    intro i hi σ hσ
    have hex : ∃ j ∈ subs, σ ∈ subFaces G (Ω j) := ⟨i, hi, hσ⟩
    rw [show φAll σ = φLoc hex.choose σ from dite_eq_left hex]
    exact hFluxMatch hex.choose hex.choose_spec.1 i hi σ
      (Finset.mem_inter.2 ⟨hex.choose_spec.2, hσ⟩)
  have h1 : ∀ σ, σ ∉ subFaces G Sall → φAll σ = 0 := fun σ hσ ↦ by
    have hnex : ¬ ∃ i ∈ subs, σ ∈ subFaces G (Ω i) := fun ⟨i, hi, hσi⟩ ↦ by
      obtain ⟨K, hKi, hKσ⟩ := (mem_subFaces_iff G).1 hσi
      exact hσ ((mem_subFaces_iff G).2 ⟨K, Finset.mem_biUnion.2 ⟨i, hi, hKi⟩, hKσ⟩)
    exact dite_eq_right hnex
  have h2 : ∀ K, K ∉ Sall → pAll K = 0 := fun K hK ↦ by
    have hnex : ¬ ∃ i ∈ subs, K ∈ Ω i := fun ⟨i, hi, hKi⟩ ↦
      hK (Finset.mem_biUnion.2 ⟨i, hi, hKi⟩)
    exact dite_eq_right hnex
  have h3 : ∀ σ ∈ fluxBig, subOutSign G Sall σ * φAll σ = zBig σ := fun σ hσ ↦ by
    have hσB := hFluxSub hσ
    have hK := subBoundaryCell_mem G hσB
    have hKσ := subBoundaryCell_mem_cellFacesFinset G hσB
    obtain ⟨i, hi, hKi⟩ := Finset.mem_biUnion.1 hK
    have hσi : σ ∈ subFaces G (Ω i) := (mem_subFaces_iff G).2 ⟨_, hKi, hKσ⟩
    obtain ⟨hBi, _, hSign⟩ := rt0SubdomainStitch_bdry_of_mem G subs Ω hi hσB hσi
    rw [← hSign, hφ_eq hi hσi]
    exact (hLoc i hi).2.2.1 σ (Finset.mem_inter.2 ⟨hσ, hBi⟩)
  have h5 : ∀ K ∈ Sall, rt0CellDiv G φAll K = f K := fun K hK ↦ by
    obtain ⟨i, hi, hKi⟩ := Finset.mem_biUnion.1 hK
    have hdiv : rt0CellDiv G φAll K = rt0CellDiv G (φLoc i) K := by
      simp only [rt0CellDiv_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hφ_eq hi (cellSideFace_mem_subFaces G hKi j true),
        hφ_eq hi (cellSideFace_mem_subFaces G hKi j false)]
    rw [hdiv]
    exact (hLoc i hi).2.2.2.2 K hKi
  have hEdge_eq : ∀ {i : ι} (hi : i ∈ subs) {K : G.CellIdx} (hK : K ∈ Ω i) (σ : G.FaceIdx),
      rt0CellEdgePressure G aCell φAll pAll K σ =
        rt0CellEdgePressure G aCell (φLoc i) (pLoc i) K σ := by
    intro i hi K hK σ
    simp only [rt0CellEdgePressure_def, hp_eq hi hK]
    have ha_eq : aCell K φAll (rt0FaceHat G σ) = aCell K (φLoc i) (rt0FaceHat G σ) :=
      ha.eq_of_eqOn K (fun τ hτ ↦ hφ_eq hi ((mem_subFaces_iff G).2 ⟨K, hK, hτ⟩))
        (rt0FaceHat G σ)
    rw [ha_eq]
  refine ⟨h1, h2, h3, fun ψ _ hψ2 ↦ ?_, h5⟩
  rw [sum_sub_cell_mixed_eq_edgePressure G _ ha]
  have hInt0 : (∑ σ ∈ subInteriorFaces G Sall, faceArea G σ * ψ σ *
      ∑ K ∈ subIncidentCells G Sall σ,
        cellFaceSign G K σ * rt0CellEdgePressure G aCell φAll pAll K σ) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      rw [rt0SubdomainStitch_interior_sum_zero G subs Ω hDisj ha hFluxSub hRobSub hDirSub βLoc
        lamLoc φLoc pLoc hLoc hRobinMatch hEdge_eq hσ, mul_zero]
  rw [hInt0, neg_zero, zero_sub]
  have hsumAll := Finset.sum_congr rfl fun σ hσB ↦
    rt0SubdomainStitch_bdry_term_eq G subs Ω ha hDisjRD hDisjFR hDisjFD βLoc lamLoc φLoc
      pLoc hLoc hφ_eq hEdge_eq hψ2 hσB
  have hsumRob : (∑ σ ∈ subBoundaryFaces G Sall,
      if σ ∈ robinBig then
        faceArea G σ * βBig σ * (subOutSign G Sall σ * φAll σ) * (subOutSign G Sall σ * ψ σ)
        else 0) =
      ∑ σ ∈ robinBig,
        faceArea G σ * βBig σ * (subOutSign G Sall σ * φAll σ) * (subOutSign G Sall σ * ψ σ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRobSub]
  have hsumLam : (∑ σ ∈ subBoundaryFaces G Sall,
      if σ ∈ robinBig then faceArea G σ * lamBig σ * (subOutSign G Sall σ * ψ σ) else 0) =
      ∑ σ ∈ robinBig, faceArea G σ * lamBig σ * (subOutSign G Sall σ * ψ σ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRobSub]
  have hsumDir : (∑ σ ∈ subBoundaryFaces G Sall,
      if σ ∈ dirBig then faceArea G σ * gBig σ * (subOutSign G Sall σ * ψ σ) else 0) =
      ∑ σ ∈ dirBig, faceArea G σ * gBig σ * (subOutSign G Sall σ * ψ σ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hDirSub]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsumRob,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsumLam, hsumDir] at hsumAll
  exact hsumAll

end RestrictionAndStitching

section Witnesses

/-- Concrete 2D non-uniform `2 × 1` Cartesian grid with widths `(1, 1/2)` along `x₀` and `1`
along `x₁`, Dirichlet boundary on `x₀ = 0`, and Neumann boundaries elsewhere. -/
def witnessGrid2x1 : CartesianGrid 2 where
  dim_pos := by decide
  nCells k := if k = 0 then 2 else 1
  nCells_pos k := by fin_cases k <;> decide
  width k j := if k = 0 ∧ j.1 = 1 then 1 / 2 else 1
  width_pos k j := by
    by_cases h : k = 0 ∧ j.1 = 1
    · rw [ite_eq_left h]; norm_num
    · rw [ite_eq_right h]; norm_num
  isDirichlet k s := decide (k = 0 ∧ s = false)

@[simp]
theorem witnessGrid2x1_nCells (k : Fin 2) :
    witnessGrid2x1.nCells k = if k = 0 then 2 else 1 := rfl

@[simp]
theorem witnessGrid2x1_isDirichlet (k : Fin 2) (s : Bool) :
    witnessGrid2x1.isDirichlet k s = decide (k = 0 ∧ s = false) := rfl

/-- Non-vacuity witness: `witnessGrid2x1` admits a unique nontrivial Robin/Dirichlet/Neumann
`RT₀` mixed solution with `φ ≠ 0` and `p ≠ 0`. -/
theorem exists_rt0Mixed_robin_unique_2D :
    let G := witnessGrid2x1
    let aCell := rt0MatrixCellInner G fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∃! sol : (G.FaceIdx → ℝ) × (G.CellIdx → ℝ),
      IsRT0MixedSolution G Finset.univ aCell G.neuFacesFinset G.dirFacesFinset ∅
        (fun _ ↦ 1) 0 0 0 (fun _ ↦ 1) sol.1 sol.2 ∧
      sol.1 ≠ 0 ∧ sol.2 ≠ 0 := by
  let G := witnessGrid2x1
  let aCell := rt0MatrixCellInner G fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have ha : IsCellStiffness G aCell :=
    isCellStiffness_rt0MatrixCellInner G (cMax := 1) zero_lt_one
      (fun _ ↦ aestronglyMeasurable_const) (fun _ _ _ ↦ Matrix.isSymm_one)
      (fun _ _ v ↦ by simp) (fun _ _ v ↦ by simp)
  have hFluxSub : G.neuFacesFinset ⊆ subBoundaryFaces G Finset.univ := by
    rw [subBoundaryFaces_univ]; exact Finset.subset_union_right
  have hDisjFR : Disjoint G.neuFacesFinset G.dirFacesFinset := by
    rw [Finset.disjoint_left]
    intro σ hN hD
    rw [mem_neuFacesFinset_iff, isNeuFace_iff] at hN
    rw [mem_dirFacesFinset_iff, isDirFace_iff] at hD
    rcases hN with ⟨h0, hf⟩ | ⟨hN, ht⟩ <;> rcases hD with ⟨h0', hf'⟩ | ⟨hN', ht'⟩
    · rw [hf] at hf'; cases hf'
    · have : 0 < G.nCells σ.axis := G.nCells_pos _; omega
    · have : 0 < G.nCells σ.axis := G.nCells_pos _; omega
    · rw [ht] at ht'; cases ht'
  have hDisjFD : Disjoint G.neuFacesFinset ∅ := Finset.disjoint_empty_right _
  have hβ : ∀ σ ∈ G.dirFacesFinset, (0 : ℝ) ≤ (fun _ : G.FaceIdx ↦ (1 : ℝ)) σ := fun _ _ ↦
    zero_le_one
  let σ₀ : G.FaceIdx := ⟨0, ⟨0, by decide⟩, fun _ _ ↦ ⟨0, G.nCells_pos _⟩⟩
  have hσ₀Dir : σ₀ ∈ G.dirFacesFinset :=
    (mem_dirFacesFinset_iff G).2 ((isDirFace_iff G).2 (Or.inl ⟨rfl, rfl⟩))
  have hσ₀B : σ₀ ∈ subBoundaryFaces G Finset.univ := by
    rw [subBoundaryFaces_univ]; exact Finset.mem_union_left _ hσ₀Dir
  have hReach : ReachesBoundaryFaces G Finset.univ (G.dirFacesFinset ∪ ∅) :=
    reachesBoundaryFaces_of_connected G (isSubgridConnected_univ G)
      ⟨σ₀, Finset.mem_inter.2 ⟨Finset.mem_union_left _ hσ₀Dir, hσ₀B⟩⟩
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_rt0MixedSolution G ha hFluxSub hDisjFR hDisjFD
    hβ hReach 0 0 0 (fun _ ↦ 1)
  have hnz : sol.1 ≠ 0 ∧ sol.2 ≠ 0 := by
    let K₀ : G.CellIdx := fun k ↦ ⟨0, G.nCells_pos k⟩
    have hφnz : sol.1 ≠ 0 := fun hφ0 ↦ by
      have hdiv := hsol.2.2.2.2 K₀ (Finset.mem_univ K₀)
      rw [hφ0, rt0CellDiv_zero] at hdiv; norm_num at hdiv
    have hpnz : sol.2 ≠ 0 := fun hp0 ↦ by
      have htest := hsol.2.2.2.1 sol.1 hsol.1 fun σ hσ ↦ by
        have hz := hsol.2.2.1 σ hσ
        have hsq := subOutSign_sq G Finset.univ σ
        have hs0 : subOutSign G Finset.univ σ ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
        exact (mul_eq_zero.1 hz).resolve_left hs0
      simp only [hp0, Pi.zero_apply, mul_zero, zero_mul, sub_zero, neg_zero,
        Finset.sum_const_zero] at htest
      have ha_nn : 0 ≤ ∑ K ∈ Finset.univ, aCell K sol.1 sol.1 :=
        Finset.sum_nonneg fun K _ ↦ ha.self_nonneg K sol.1
      have hrob_nn : 0 ≤ ∑ σ ∈ G.dirFacesFinset,
          faceArea G σ * (1 : ℝ) * (subOutSign G Finset.univ σ * sol.1 σ) *
            (subOutSign G Finset.univ σ * sol.1 σ) :=
        Finset.sum_nonneg fun σ _ ↦ by
          have ha_pos := (faceArea_pos G σ).le
          nlinarith [sq_nonneg (subOutSign G Finset.univ σ * sol.1 σ)]
      have ha0 : aCell K₀ sol.1 sol.1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun K _ ↦ ha.self_nonneg K sol.1)).1
          (by linarith : (∑ K ∈ Finset.univ, aCell K sol.1 sol.1) = 0) K₀ (Finset.mem_univ K₀)
      have hcell0 := (ha.self_eq_zero_iff K₀ sol.1).1 ha0
      have hdiv0 : rt0CellDiv G sol.1 K₀ = 0 := by
        simp only [rt0CellDiv_def]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hcell0 _ (cellSideFace_mem_cellFacesFinset G K₀ j true),
            hcell0 _ (cellSideFace_mem_cellFacesFinset G K₀ j false), sub_self, zero_div]
      have hdiv1 := hsol.2.2.2.2 K₀ (Finset.mem_univ K₀)
      rw [hdiv0] at hdiv1; norm_num at hdiv1
    exact ⟨hφnz, hpnz⟩
  exact ⟨sol, ⟨hsol, hnz⟩, fun y hy ↦ huniq y hy.1⟩

/-- Connected pure-Neumann witness on `witnessGrid2x1`: exhibits both constant-pressure shift
non-uniqueness (`p ≠ p + 1`) and Fredholm incompatibility when source and boundary flux fail
conservation. -/
theorem exists_rt0Mixed_pureNeumann_2D :
    let G := witnessGrid2x1
    let aCell := rt0MatrixCellInner G fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∃ φ p p', φ = 0 ∧ p ≠ p' ∧
      IsRT0MixedSolution G Finset.univ aCell (subBoundaryFaces G Finset.univ) ∅ ∅
        0 0 0 0 0 φ p ∧
      IsRT0MixedSolution G Finset.univ aCell (subBoundaryFaces G Finset.univ) ∅ ∅
        0 0 0 0 0 φ p') ∧
    ¬ ∃ φ p, IsRT0MixedSolution G Finset.univ aCell (subBoundaryFaces G Finset.univ) ∅ ∅
      0 0 0 0 (fun _ ↦ 1) φ p := by
  let G := witnessGrid2x1
  let aCell := rt0MatrixCellInner G fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have ha : IsCellStiffness G aCell :=
    isCellStiffness_rt0MatrixCellInner G (cMax := 1) zero_lt_one
      (fun _ ↦ aestronglyMeasurable_const) (fun _ _ _ ↦ Matrix.isSymm_one)
      (fun _ _ v ↦ by simp) (fun _ _ v ↦ by simp)
  let K₀ : G.CellIdx := fun k ↦ ⟨0, G.nCells_pos k⟩
  have hbase : IsRT0MixedSolution G Finset.univ aCell (subBoundaryFaces G Finset.univ) ∅ ∅
      0 0 0 0 0 (0 : G.FaceIdx → ℝ) (0 : G.CellIdx → ℝ) :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ mul_zero _, fun ψ _ _ ↦ by
      simp_rw [ha.zero_left]; simp, fun _ _ ↦ rt0CellDiv_zero G _⟩
  refine ⟨⟨0, 0, fun _ ↦ 1, rfl, ?_, hbase, ?_⟩, ?_⟩
  · intro h0; have := congrFun h0 K₀; norm_num at this
  · have hshift := hbase.add_const_pressure (G := G) 1
    simpa only [Finset.mem_univ, ↓reduceIte, Pi.zero_apply, zero_add] using hshift
  · rw [exists_rt0MixedPureNeumann_iff G (isSubgridConnected_univ G) ha]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_one]
    have hpos : 0 < ∑ K ∈ (Finset.univ : Finset G.CellIdx), cellVolume G K :=
      Finset.sum_pos (fun K _ ↦ cellVolume_pos G K) ⟨K₀, Finset.mem_univ K₀⟩
    exact hpos.ne'

end Witnesses

end FiniteElement.RectangularRT0
