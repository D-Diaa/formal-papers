module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Product

import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Block Lower-Triangular Lattice Bounds and Small-Shear Reduction

Analyzes block lower-triangular deformations `[[B₁, 0], [H, B₂]]` of product lattices and
Voronoi's spanning theorem on top of
`PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Product`:

1. Block lower-triangular generator matrices `blockLowerMatrix` and the sequential suboptimal
   quantizer `lowerBlockQuantizer`, yielding `G(Λ([[B₁, 0], [H, B₂]])) ≤ G(Λ(B₁) × Λ(B₂))` and
   the `ℤ²` unimodular shear sharpness witness (`H = [1] ≠ 0` with `G(Λ) = G(Λ₁ × Λ₂)`).
2. Voronoi's spanning theorem (`span_voronoiRelevantVectors_eq`) and strict NSM decrease under
   every sufficiently small nonzero shear perturbation `H ≠ 0`
   (`exists_pos_forall_nonzero_blockLower_voronoiNSM_lt`).

## Main declarations

- `PaperLib.InformationTheory.blockLowerMatrix`, `PaperLib.InformationTheory.det_blockLowerMatrix`,
  `PaperLib.InformationTheory.blockLowerMatrix_zero_euclideanRowLattice`
- `PaperLib.InformationTheory.lowerBlockQuantizer`,
  `PaperLib.InformationTheory.isLatticeQuantizer_lowerBlockQuantizer`,
  `PaperLib.InformationTheory.quantizerRegion_lowerBlockQuantizer`,
  `PaperLib.InformationTheory.quantizerSecondMoment_lowerBlockQuantizer`,
  `PaperLib.InformationTheory.quantizerNSM_lowerBlockQuantizer`,
  `PaperLib.InformationTheory.quantizerCorrelationMatrix_lowerBlockQuantizer`,
  `PaperLib.InformationTheory.voronoiNSM_blockLowerMatrix_le_orthSum`,
  `PaperLib.InformationTheory.voronoiNSM_blockLowerMatrix_zero`,
  `PaperLib.InformationTheory.voronoiNSM_blockLowerMatrix_one_one_one`
- `PaperLib.InformationTheory.voronoiRelevantVectors`,
  `PaperLib.InformationTheory.span_voronoiRelevantVectors_eq`,
  `PaperLib.InformationTheory.exists_pos_forall_nonzero_blockLower_voronoiNSM_lt`
-/

public section

open Filter Function MeasureTheory Module Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

open PaperLib.Matrix

section BlockLowerUpperBound
variable {n₁ n₂ : ℕ}

/-- Block lower-triangular generator matrix `[[B₁, 0], [H, B₂]]` reindexed onto `Fin (n₁ + n₂)`. -/
def blockLowerMatrix (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (H : Matrix (Fin n₂) (Fin n₁) ℝ) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 H B₂)

/-- Definitional unfolding of `PaperLib.InformationTheory.blockLowerMatrix`. -/
theorem blockLowerMatrix_def (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (H : Matrix (Fin n₂) (Fin n₁) ℝ) :
    blockLowerMatrix B₁ B₂ H =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 H B₂) := by rfl

@[simp] theorem blockLowerMatrix_castAdd_castAdd (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ) (i j : Fin n₁) :
    blockLowerMatrix B₁ B₂ H (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = B₁ i j := by
  simp [blockLowerMatrix_def]

@[simp] theorem blockLowerMatrix_castAdd_natAdd (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ) (i : Fin n₁)
    (j : Fin n₂) : blockLowerMatrix B₁ B₂ H (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockLowerMatrix_def]

@[simp] theorem blockLowerMatrix_natAdd_castAdd (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ) (i : Fin n₂)
    (j : Fin n₁) : blockLowerMatrix B₁ B₂ H (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = H i j := by
  simp [blockLowerMatrix_def]

@[simp] theorem blockLowerMatrix_natAdd_natAdd (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ) (i j : Fin n₂) :
    blockLowerMatrix B₁ B₂ H (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = B₂ i j := by
  simp [blockLowerMatrix_def]

/-- Determinant of `blockLowerMatrix`: `det([[B₁, 0], [H, B₂]]) = det B₁ * det B₂`. -/
@[simp] theorem det_blockLowerMatrix (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ) :
    (blockLowerMatrix B₁ B₂ H).det = B₁.det * B₂.det := by
  rw [blockLowerMatrix_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

private lemma finAddProdIso_blockLowerMatrix_transpose_mulVec (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ) (w : Fin (n₁ + n₂) → ℝ) :
    let w₁ : Fin n₁ → ℝ := fun i ↦ w (Fin.castAdd n₂ i)
    let w₂ : Fin n₂ → ℝ := fun j ↦ w (Fin.natAdd n₁ j)
    let p := finAddProdIso n₁ n₂ (WithLp.toLp 2 ((blockLowerMatrix B₁ B₂ H)ᵀ *ᵥ w))
    p.fst = WithLp.toLp 2 (B₁ᵀ *ᵥ w₁) + WithLp.toLp 2 (Hᵀ *ᵥ w₂) ∧
      p.snd = WithLp.toLp 2 (B₂ᵀ *ᵥ w₂) := by
  intro w₁ w₂ p
  constructor
  · ext i
    simp only [p, finAddProdIso_apply_fst_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_add, blockLowerMatrix_castAdd_castAdd, blockLowerMatrix_natAdd_castAdd,
      PiLp.add_apply]
    rfl
  · ext j
    simp only [p, finAddProdIso_apply_snd_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_add, blockLowerMatrix_castAdd_natAdd, blockLowerMatrix_natAdd_natAdd, zero_mul,
      Finset.sum_const_zero, zero_add]
    rfl

private lemma finAddProdIso_symm_mem_blockLowerMatrix (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    (u₁ : Fin n₁ → ℤ) (u₂ : Fin n₂ → ℤ) :
    (finAddProdIso n₁ n₂).symm (WithLp.toLp 2
      (WithLp.toLp 2 (B₁ᵀ *ᵥ fun i ↦ (u₁ i : ℝ)) + WithLp.toLp 2 (Hᵀ *ᵥ fun j ↦ (u₂ j : ℝ)),
        WithLp.toLp 2 (B₂ᵀ *ᵥ fun j ↦ (u₂ j : ℝ)))) ∈
      (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) := by
  rw [mem_euclideanRowLattice_iff]
  let u : Fin (n₁ + n₂) → ℤ := Fin.addCases u₁ u₂
  refine ⟨u, (finAddProdIso n₁ n₂).injective ?_⟩
  have hsplit := finAddProdIso_blockLowerMatrix_transpose_mulVec B₁ B₂ H (fun k ↦ (u k : ℝ))
  have hu₁' : (fun i ↦ (u (Fin.castAdd n₂ i) : ℝ)) = fun i ↦ (u₁ i : ℝ) := by
    ext i; simp [u]
  have hu₂' : (fun j ↦ (u (Fin.natAdd n₁ j) : ℝ)) = fun j ↦ (u₂ j : ℝ) := by
    ext j; simp [u]
  apply WithLp.ofLp_injective 2
  rw [(finAddProdIso n₁ n₂).apply_symm_apply, WithLp.ofLp_toLp]
  refine Prod.ext ?_ ?_
  · rw [WithLp.ofLp_fst]
    exact hsplit.1.trans (by rw [hu₁', hu₂'])
  · rw [WithLp.ofLp_snd]
    exact hsplit.2.trans (by rw [hu₂'])

/-- At `H = 0`, the row lattice of `blockLowerMatrix B₁ B₂ 0` equals `orthSumFin`. -/
theorem blockLowerMatrix_zero_euclideanRowLattice (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    (euclideanRowLattice (blockLowerMatrix B₁ B₂ 0)) =
      orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂) := by
  ext x
  rw [mem_euclideanRowLattice_iff, mem_orthSumFin_iff, mem_euclideanRowLattice_iff,
    mem_euclideanRowLattice_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hsplit := finAddProdIso_blockLowerMatrix_transpose_mulVec B₁ B₂ 0 (fun k ↦ (z k : ℝ))
    refine ⟨⟨fun i ↦ z (Fin.castAdd n₂ i), ?_⟩, ⟨fun j ↦ z (Fin.natAdd n₁ j), hsplit.2.symm⟩⟩
    simpa [Matrix.transpose_zero, Matrix.zero_mulVec] using hsplit.1.symm
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    have hmem := finAddProdIso_symm_mem_blockLowerMatrix B₁ B₂ 0 u₁ u₂
    rw [show (WithLp.toLp 2 (B₁ᵀ *ᵥ fun i ↦ (u₁ i : ℝ)) +
          WithLp.toLp 2 ((0 : Matrix (Fin n₂) (Fin n₁) ℝ)ᵀ *ᵥ fun j ↦ (u₂ j : ℝ)),
          WithLp.toLp 2 (B₂ᵀ *ᵥ fun j ↦ (u₂ j : ℝ))) =
        ((finAddProdIso n₁ n₂ x).ofLp) by
      rw [Matrix.transpose_zero, Matrix.zero_mulVec, WithLp.toLp_zero, add_zero, hu₁, hu₂]; rfl,
      WithLp.toLp_ofLp, (finAddProdIso n₁ n₂).symm_apply_apply] at hmem
    exact (mem_euclideanRowLattice_iff _ _).mp hmem

/-- Sequential lower-block quantizer `Q̃(x₁, x₂) = (Q₁(x₁ - z₁) + z₁, Q₂(x₂))` where
`z₁ = Q₂(x₂) B₂⁻¹ H`, sharing the product fundamental decision region `Ω(Q₁) × Ω(Q₂)`. -/
def lowerBlockQuantizer (Q₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (Q₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂))
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  let p := finAddProdIso n₁ n₂ x
  let xhat₂ := Q₂ p.snd
  let z₁ := Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ xhat₂)
  let xhat₁ := Q₁ (p.fst - z₁)
  (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (xhat₁ + z₁, xhat₂))

/-- Definitional unfolding of `PaperLib.InformationTheory.lowerBlockQuantizer`. -/
theorem lowerBlockQuantizer_def (Q₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (Q₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂))
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    lowerBlockQuantizer Q₁ Q₂ B₂ H x = (finAddProdIso n₁ n₂).symm (WithLp.toLp 2
      (Q₁ ((finAddProdIso n₁ n₂ x).fst -
          Matrix.toEuclideanLin Hᵀ
            (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ (finAddProdIso n₁ n₂ x).snd))) +
        Matrix.toEuclideanLin Hᵀ
          (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ (finAddProdIso n₁ n₂ x).snd)),
        Q₂ (finAddProdIso n₁ n₂ x).snd)) := by rfl

private lemma toEuclideanLin_inv_transpose_mulVec {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (v : Fin d → ℝ) :
    Matrix.toEuclideanLin (B⁻¹)ᵀ (WithLp.toLp 2 (Bᵀ *ᵥ v)) = WithLp.toLp 2 v := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one, Matrix.one_mulVec]

/-- `lowerBlockQuantizer Q₁ Q₂ B₂ H` is a Borel-measurable lattice quantizer for the row lattice of
`blockLowerMatrix B₁ B₂ H`. -/
theorem isLatticeQuantizer_lowerBlockQuantizer {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ}
    {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hB₂ : B₂.det ≠ 0) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    {Q₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {Q₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂)}
    (hQ₁ : IsLatticeQuantizer (euclideanRowLattice B₁) Q₁)
    (hQ₂ : IsLatticeQuantizer (euclideanRowLattice B₂) Q₂) :
    IsLatticeQuantizer (euclideanRowLattice (blockLowerMatrix B₁ B₂ H))
      (lowerBlockQuantizer Q₁ Q₂ B₂ H) := by
  refine (isLatticeQuantizer_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · have hφ : Continuous (finAddProdIso n₁ n₂) := (finAddProdIso n₁ n₂).continuous
    have hψ : Continuous (finAddProdIso n₁ n₂).symm := (finAddProdIso n₁ n₂).symm.continuous
    have hf : Continuous fun p : WithLp 2
        (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) ↦ p.fst :=
      @WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)) _ _
    have hs : Continuous fun p : WithLp 2
        (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) ↦ p.snd :=
      @WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)) _ _
    have hx₂ : Measurable fun x ↦ Q₂ (finAddProdIso n₁ n₂ x).snd :=
      hQ₂.measurable.comp (hs.measurable.comp hφ.measurable)
    have hz₁ : Measurable fun x ↦ Matrix.toEuclideanLin Hᵀ
        (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ (finAddProdIso n₁ n₂ x).snd)) :=
      (LinearMap.continuous_of_finiteDimensional _).measurable.comp
        ((LinearMap.continuous_of_finiteDimensional _).measurable.comp hx₂)
    have hx₁ : Measurable fun x ↦ Q₁ ((finAddProdIso n₁ n₂ x).fst - Matrix.toEuclideanLin Hᵀ
        (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ (finAddProdIso n₁ n₂ x).snd))) :=
      hQ₁.measurable.comp ((hf.measurable.comp hφ.measurable).sub hz₁)
    exact hψ.measurable.comp ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n₁))
      (EuclideanSpace ℝ (Fin n₂))).measurable.comp ((hx₁.add hz₁).prodMk hx₂))
  · intro x
    let p := finAddProdIso n₁ n₂ x
    obtain ⟨u₂, hu₂⟩ := (mem_euclideanRowLattice_iff B₂ _).mp (hQ₂.map_mem p.snd)
    obtain ⟨u₁, hu₁⟩ := (mem_euclideanRowLattice_iff B₁ _).mp
      (hQ₁.map_mem (p.fst - Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ p.snd))))
    have hz₁ : Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ p.snd)) =
        WithLp.toLp 2 (Hᵀ *ᵥ fun j ↦ (u₂ j : ℝ)) := by
      rw [← hu₂, toEuclideanLin_inv_transpose_mulVec hB₂, Matrix.toLpLin_apply]
    rw [lowerBlockQuantizer_def]
    rw [show Q₁ (p.fst - Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ p.snd))) =
        WithLp.toLp 2 (B₁ᵀ *ᵥ fun i ↦ (u₁ i : ℝ)) from hu₁.symm,
      hz₁, show Q₂ p.snd = WithLp.toLp 2 (B₂ᵀ *ᵥ fun j ↦ (u₂ j : ℝ)) from hu₂.symm]
    exact finAddProdIso_symm_mem_blockLowerMatrix B₁ B₂ H u₁ u₂
  · intro x y hy
    obtain ⟨v, rfl⟩ := (mem_euclideanRowLattice_iff (blockLowerMatrix B₁ B₂ H) _).mp hy
    let v₁ : Fin n₁ → ℤ := fun i ↦ v (Fin.castAdd n₂ i)
    let v₂ : Fin n₂ → ℤ := fun j ↦ v (Fin.natAdd n₁ j)
    let y₁ : EuclideanSpace ℝ (Fin n₁) := WithLp.toLp 2 (B₁ᵀ *ᵥ fun i ↦ (v₁ i : ℝ))
    let y₂ : EuclideanSpace ℝ (Fin n₂) := WithLp.toLp 2 (B₂ᵀ *ᵥ fun j ↦ (v₂ j : ℝ))
    let yH : EuclideanSpace ℝ (Fin n₁) := WithLp.toLp 2 (Hᵀ *ᵥ fun j ↦ (v₂ j : ℝ))
    have hy₁_mem : y₁ ∈ (euclideanRowLattice B₁) :=
      (mem_euclideanRowLattice_iff B₁ _).mpr ⟨v₁, rfl⟩
    have hy₂_mem : y₂ ∈ (euclideanRowLattice B₂) :=
      (mem_euclideanRowLattice_iff B₂ _).mpr ⟨v₂, rfl⟩
    have hsplit := finAddProdIso_blockLowerMatrix_transpose_mulVec B₁ B₂ H (fun k ↦ (v k : ℝ))
    have hyH_eq : Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ y₂) = yH := by
      rw [toEuclideanLin_inv_transpose_mulVec hB₂, Matrix.toLpLin_apply]
    have hfst (a b : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
        (a + b).fst = a.fst + b.fst := by rfl
    have hsnd (a b : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
        (a + b).snd = a.snd + b.snd := by rfl
    apply (finAddProdIso n₁ n₂).injective
    apply WithLp.ofLp_injective 2
    rw [lowerBlockQuantizer_def, lowerBlockQuantizer_def, map_add,
      (finAddProdIso n₁ n₂).apply_symm_apply, map_add, (finAddProdIso n₁ n₂).apply_symm_apply,
      WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hfst, hsnd,
      hsplit.1, hsplit.2, hQ₂.map_add_mem _ hy₂_mem,
      map_add, map_add, hyH_eq,
      show (finAddProdIso n₁ n₂ x).fst +
            (WithLp.toLp 2 (B₁ᵀ *ᵥ fun i ↦ (v (Fin.castAdd n₂ i) : ℝ)) +
          WithLp.toLp 2 (Hᵀ *ᵥ fun j ↦ (v (Fin.natAdd n₁ j) : ℝ))) -
          (Matrix.toEuclideanLin Hᵀ
            (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ (finAddProdIso n₁ n₂ x).snd)) + yH) =
        ((finAddProdIso n₁ n₂ x).fst - Matrix.toEuclideanLin Hᵀ
          (Matrix.toEuclideanLin (B₂⁻¹)ᵀ (Q₂ (finAddProdIso n₁ n₂ x).snd))) + y₁ by
        change (finAddProdIso n₁ n₂ x).fst + (y₁ + yH) - _ = _; abel,
      hQ₁.map_add_mem _ hy₁_mem]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, WithLp.ofLp_fst, hsplit.1]; change _ = _ + (y₁ + yH); abel
    · simp only [Prod.snd_add, WithLp.ofLp_snd, hsplit.2]; rfl

/-- The fundamental decision region of `lowerBlockQuantizer Q₁ Q₂ B₂ H` matches `Ω(Q₁) × Ω(Q₂)`. -/
theorem quantizerRegion_lowerBlockQuantizer
    (Q₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (Q₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂))
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin n₂) (Fin n₁) ℝ) :
    quantizerRegion (lowerBlockQuantizer Q₁ Q₂ B₂ H) =
      finAddProdIso n₁ n₂ ⁻¹' (WithLp.ofLp ⁻¹' (quantizerRegion Q₁ ×ˢ quantizerRegion Q₂)) := by
  ext x
  rw [mem_quantizerRegion_iff, Set.mem_preimage, Set.mem_preimage, Set.mem_prod,
    mem_quantizerRegion_iff, mem_quantizerRegion_iff, WithLp.ofLp_fst, WithLp.ofLp_snd,
    lowerBlockQuantizer_def, ← (finAddProdIso n₁ n₂).injective.eq_iff, map_zero,
    (finAddProdIso n₁ n₂).apply_symm_apply, ← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_toLp,
    WithLp.ofLp_zero, Prod.zero_eq_mk, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [h2, map_zero, map_zero, sub_zero, add_zero] at h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [h2, map_zero, map_zero, sub_zero, add_zero, h1], h2⟩⟩

private lemma quantizerRegion_lowerBlock_ae_eq_orthSumFin
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    [DiscreteTopology (euclideanRowLattice B₁)] [DiscreteTopology (euclideanRowLattice B₂)] :
    quantizerRegion (lowerBlockQuantizer (lexVoronoiQuantizer (euclideanRowLattice B₁))
        (lexVoronoiQuantizer (euclideanRowLattice B₂)) B₂ H) =ᵐ[volume]
      ZLattice.voronoiCell (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
  have hlat1 : IsZLattice ℝ (euclideanRowLattice B₁) := isZLattice_euclideanRowLattice hB₁
  have hlat2 : IsZLattice ℝ (euclideanRowLattice B₂) := isZLattice_euclideanRowLattice hB₂
  have hQ₁ : IsMinDistQuantizer (euclideanRowLattice B₁)
      (lexVoronoiQuantizer (euclideanRowLattice B₁)) :=
    isMinDistQuantizer_lexVoronoiQuantizer (euclideanRowLattice B₁)
  have hQ₂ : IsMinDistQuantizer (euclideanRowLattice B₂)
      (lexVoronoiQuantizer (euclideanRowLattice B₂)) :=
    isMinDistQuantizer_lexVoronoiQuantizer (euclideanRowLattice B₂)
  let Q := lowerBlockQuantizer (lexVoronoiQuantizer (euclideanRowLattice B₁))
    (lexVoronoiQuantizer (euclideanRowLattice B₂)) B₂ H
  have hdet : (blockLowerMatrix B₁ B₂ H).det ≠ 0 := by
    rw [det_blockLowerMatrix]; exact mul_ne_zero hB₁ hB₂
  have hdisc : DiscreteTopology (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) :=
    PaperLib.Matrix.discreteTopology_euclideanRowLattice hdet
  have hlat : IsZLattice ℝ (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) :=
    isZLattice_euclideanRowLattice hdet
  have hQ : IsLatticeQuantizer (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) Q :=
    isLatticeQuantizer_lowerBlockQuantizer hB₂ H hQ₁.toIsLatticeQuantizer hQ₂.toIsLatticeQuantizer
  have hsub : quantizerRegion Q ⊆
      ZLattice.voronoiCell (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
    rw [quantizerRegion_lowerBlockQuantizer, voronoiCell_orthSumFin]
    intro x hx
    exact ⟨hQ₁.quantizerRegion_subset_voronoiCell hx.1,
      hQ₂.quantizerRegion_subset_voronoiCell hx.2⟩
  have hvol_eq : volume (quantizerRegion Q) =
      volume (ZLattice.voronoiCell
        (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂))) := by
    have hV : ZLattice.covolume (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) volume =
        ZLattice.covolume
          (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) volume := by
      rw [PaperLib.Matrix.covolume_euclideanRowLattice hdet, det_blockLowerMatrix, abs_mul,
        covolume_orthSumFin, PaperLib.Matrix.covolume_euclideanRowLattice hB₁,
        PaperLib.Matrix.covolume_euclideanRowLattice hB₂]
    have h1 := hQ.volume_quantizerRegion_eq_ofReal_covolume
    have h2 : volume (ZLattice.voronoiCell
          (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂))) =
        ENNReal.ofReal (ZLattice.covolume
          (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) volume) := by
      rw [← ZLattice.volume_voronoiCell_eq_covolume, measureReal_def,
        ENNReal.ofReal_toReal (ZLattice.isCompact_voronoiCell _).measure_lt_top.ne]
    rw [h1, h2, hV]
  have hdiff0 : volume (ZLattice.voronoiCell
      (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) \ quantizerRegion Q) = 0 := by
    rw [measure_sdiff hsub hQ.measurableSet_quantizerRegion.nullMeasurableSet
      hQ.volume_quantizerRegion_ne_top, hvol_eq, tsub_self]
  exact (ae_eq_set.mpr ⟨hdiff0, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩).symm

/-- Moment invariance for the sequential lower-block quantizer using lexicographic Voronoi factors:
`E(Q̃) = E(Λ₁ × Λ₂)`. -/
theorem quantizerSecondMoment_lowerBlockQuantizer
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    [DiscreteTopology (euclideanRowLattice B₁)] [DiscreteTopology (euclideanRowLattice B₂)] :
    quantizerSecondMoment (lowerBlockQuantizer (lexVoronoiQuantizer (euclideanRowLattice B₁))
        (lexVoronoiQuantizer (euclideanRowLattice B₂)) B₂ H) =
      voronoiSecondMoment (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
  have _ : IsZLattice ℝ (euclideanRowLattice B₁) := isZLattice_euclideanRowLattice hB₁
  have _ : IsZLattice ℝ (euclideanRowLattice B₂) := isZLattice_euclideanRowLattice hB₂
  have hae := quantizerRegion_lowerBlock_ae_eq_orthSumFin hB₁ hB₂ H
  rw [quantizerSecondMoment_def, voronoiSecondMoment_def, setIntegral_congr_set hae,
    measureReal_congr hae]

/-- NSM invariance for the sequential lower-block quantizer using lexicographic Voronoi factors:
`G(Q̃) = G(Λ₁ × Λ₂)`. -/
theorem quantizerNSM_lowerBlockQuantizer
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    [DiscreteTopology (euclideanRowLattice B₁)] [DiscreteTopology (euclideanRowLattice B₂)] :
    quantizerNSM (lowerBlockQuantizer (lexVoronoiQuantizer (euclideanRowLattice B₁))
        (lexVoronoiQuantizer (euclideanRowLattice B₂)) B₂ H) =
      voronoiNSM (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
  have _ : IsZLattice ℝ (euclideanRowLattice B₁) := isZLattice_euclideanRowLattice hB₁
  have _ : IsZLattice ℝ (euclideanRowLattice B₂) := isZLattice_euclideanRowLattice hB₂
  have hae := quantizerRegion_lowerBlock_ae_eq_orthSumFin hB₁ hB₂ H
  rw [quantizerNSM_def, voronoiNSM_def, quantizerSecondMoment_lowerBlockQuantizer hB₁ hB₂ H,
    measureReal_congr hae]

/-- Correlation-matrix invariance for the sequential lower-block quantizer using lexicographic
Voronoi factors: `R(Q̃) = R(Λ₁ × Λ₂)`. -/
theorem quantizerCorrelationMatrix_lowerBlockQuantizer
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    [DiscreteTopology (euclideanRowLattice B₁)] [DiscreteTopology (euclideanRowLattice B₂)] :
    quantizerCorrelationMatrix (lowerBlockQuantizer (lexVoronoiQuantizer (euclideanRowLattice B₁))
        (lexVoronoiQuantizer (euclideanRowLattice B₂)) B₂ H) =
      voronoiCorrelationMatrix (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
  have _ : IsZLattice ℝ (euclideanRowLattice B₁) := isZLattice_euclideanRowLattice hB₁
  have _ : IsZLattice ℝ (euclideanRowLattice B₂) := isZLattice_euclideanRowLattice hB₂
  have hae := quantizerRegion_lowerBlock_ae_eq_orthSumFin hB₁ hB₂ H
  ext i j; simp only [quantizerCorrelationMatrix_apply, voronoiCorrelationMatrix_apply,
    setIntegral_congr_set hae, measureReal_congr hae]

/-- **Block lower-triangular NSM upper bound**: `G(Λ(B)) ≤ G(Λ(B₁) × Λ(B₂))` for `0 < n₁ + n₂`. -/
theorem voronoiNSM_blockLowerMatrix_le_orthSum (hn : 0 < n₁ + n₂)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0) (H : Matrix (Fin n₂) (Fin n₁) ℝ) :
    voronoiNSM (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) ≤
      voronoiNSM (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
  have hdisc1 : DiscreteTopology (euclideanRowLattice B₁) :=
    PaperLib.Matrix.discreteTopology_euclideanRowLattice hB₁
  have hdisc2 : DiscreteTopology (euclideanRowLattice B₂) :=
    PaperLib.Matrix.discreteTopology_euclideanRowLattice hB₂
  have hlat1 : IsZLattice ℝ (euclideanRowLattice B₁) := isZLattice_euclideanRowLattice hB₁
  have hlat2 : IsZLattice ℝ (euclideanRowLattice B₂) := isZLattice_euclideanRowLattice hB₂
  have hdet : (blockLowerMatrix B₁ B₂ H).det ≠ 0 := by
    rw [det_blockLowerMatrix]; exact mul_ne_zero hB₁ hB₂
  have hdisc : DiscreteTopology (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) :=
    PaperLib.Matrix.discreteTopology_euclideanRowLattice hdet
  have hlat : IsZLattice ℝ (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) :=
    isZLattice_euclideanRowLattice hdet
  have hQ₁ := isMinDistQuantizer_lexVoronoiQuantizer (euclideanRowLattice B₁)
  have hQ₂ := isMinDistQuantizer_lexVoronoiQuantizer (euclideanRowLattice B₂)
  let Q := lowerBlockQuantizer (lexVoronoiQuantizer (euclideanRowLattice B₁))
    (lexVoronoiQuantizer (euclideanRowLattice B₂)) B₂ H
  have hQ : IsLatticeQuantizer (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) Q :=
    isLatticeQuantizer_lowerBlockQuantizer hB₂ H hQ₁.toIsLatticeQuantizer hQ₂.toIsLatticeQuantizer
  have hsub : quantizerRegion Q ⊆
      ZLattice.voronoiCell (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
    rw [quantizerRegion_lowerBlockQuantizer, voronoiCell_orthSumFin]
    intro x hx
    exact ⟨hQ₁.quantizerRegion_subset_voronoiCell hx.1,
      hQ₂.quantizerRegion_subset_voronoiCell hx.2⟩
  have hbdd : Bornology.IsBounded (quantizerRegion Q) :=
    (ZLattice.isCompact_voronoiCell _).isBounded.subset hsub
  rw [← quantizerNSM_lowerBlockQuantizer hB₁ hB₂ H]
  exact voronoiNSM_le_quantizerNSM_of_isBounded
    (by simpa [finrank_euclideanSpace_fin] using hn) hQ hbdd

/-- Equality holds in `voronoiNSM_blockLowerMatrix_le_orthSum` whenever `H = 0`. -/
theorem voronoiNSM_blockLowerMatrix_zero (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    voronoiNSM (euclideanRowLattice (blockLowerMatrix B₁ B₂ 0)) =
      voronoiNSM (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
  rw [blockLowerMatrix_zero_euclideanRowLattice]

/-- **Shear sharpness counterexample**: for `B₁ = [1]`, `B₂ = [1]`, `H = [1]`, one has `H ≠ 0`
while `Λ([[1, 0], [1, 1]]) = ℤ² = Λ₁ × Λ₂` and `G(Λ) = G(Λ₁ × Λ₂) = 1 / 12`. -/
theorem voronoiNSM_blockLowerMatrix_one_one_one :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 ∧
      euclideanRowLattice (blockLowerMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) =
        ZLattice.stdEuclideanLattice 2 ∧
      voronoiNSM (euclideanRowLattice (blockLowerMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) =
        voronoiNSM (orthSumFin (euclideanRowLattice (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (euclideanRowLattice (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hlat : euclideanRowLattice (blockLowerMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) =
      ZLattice.stdEuclideanLattice 2 := by
    ext x; rw [mem_euclideanRowLattice_iff, ZLattice.mem_stdEuclideanLattice_iff]
    constructor
    · rintro ⟨z, rfl⟩ i
      fin_cases i
      · exact ⟨z (Fin.castAdd 1 0) + z (Fin.natAdd 1 0), by
          change ((blockLowerMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)ᵀ *ᵥ fun i ↦ (z i : ℝ)) (Fin.castAdd 1 0) = _
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_add,
            Fin.sum_univ_one, blockLowerMatrix_castAdd_castAdd,
            blockLowerMatrix_natAdd_castAdd, Matrix.one_apply_eq, Int.cast_add]
          ring⟩
      · exact ⟨z 1, by
          change ((blockLowerMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)ᵀ *ᵥ fun i ↦ (z i : ℝ)) (Fin.natAdd 1 0) = _
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_add,
            Fin.sum_univ_one, blockLowerMatrix_castAdd_natAdd, blockLowerMatrix_natAdd_natAdd,
            Matrix.one_apply_eq, zero_mul, zero_add, one_mul]
          rfl⟩
    · intro hx
      obtain ⟨m₀, hm₀⟩ := hx 0
      obtain ⟨m₁, hm₁⟩ := hx 1
      refine ⟨Fin.addCases (fun _ ↦ m₀ - m₁) (fun _ ↦ m₁), ?_⟩
      ext i; fin_cases i
      · change ((blockLowerMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)ᵀ *ᵥ
          fun k ↦ ((Fin.addCases (fun _ ↦ m₀ - m₁) (fun _ ↦ m₁) k : ℤ) : ℝ))
          (Fin.castAdd 1 0) = _
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_add,
          Fin.sum_univ_one, blockLowerMatrix_castAdd_castAdd, blockLowerMatrix_natAdd_castAdd,
          Matrix.one_apply_eq, Fin.addCases_left, Fin.addCases_right, Int.cast_sub]
        change 1 * ((m₀ : ℝ) - m₁) + 1 * (m₁ : ℝ) = x.ofLp 0
        rw [hm₀]; ring
      · change ((blockLowerMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)ᵀ *ᵥ
          fun k ↦ ((Fin.addCases (fun _ ↦ m₀ - m₁) (fun _ ↦ m₁) k : ℤ) : ℝ))
          (Fin.natAdd 1 0) = _
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_add,
          Fin.sum_univ_one, blockLowerMatrix_castAdd_natAdd, blockLowerMatrix_natAdd_natAdd,
          Matrix.one_apply_eq, Fin.addCases_left, Fin.addCases_right, zero_mul, zero_add, one_mul]
        exact hm₁.symm
  have horth : orthSumFin (euclideanRowLattice (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (euclideanRowLattice (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ZLattice.stdEuclideanLattice 2 := by
    ext x
    simp only [mem_orthSumFin_iff, ← PaperLib.Matrix.stdEuclideanLattice_eq_euclideanRowLattice_one,
      ZLattice.mem_stdEuclideanLattice_iff, Fin.forall_fin_one, finAddProdIso_apply_fst_apply,
      finAddProdIso_apply_snd_apply, Fin.forall_fin_two]
    rfl
  refine ⟨one_ne_zero, hlat, ?_⟩
  rw [hlat, horth]

end BlockLowerUpperBound

section VoronoiRelevantAndSmallShear

/-- The set of Voronoi-relevant vectors `S(L) = {v ∈ L | (1/2) • v ∈ ZLattice.voronoiCell L}`. -/
def voronoiRelevantVectors {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) : Set E :=
  {v ∈ L | (1 / 2 : ℝ) • v ∈ ZLattice.voronoiCell L}

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiRelevantVectors`. -/
theorem voronoiRelevantVectors_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) :
    voronoiRelevantVectors L = {v ∈ L | (1 / 2 : ℝ) • v ∈ ZLattice.voronoiCell L} := by rfl

@[simp, grind =] theorem mem_voronoiRelevantVectors_iff {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (L : Submodule ℤ E) (v : E) :
    v ∈ voronoiRelevantVectors L ↔ v ∈ L ∧ (1 / 2 : ℝ) • v ∈ ZLattice.voronoiCell L := by
  exact Iff.rfl

/-- **Voronoi spanning theorem**: the Voronoi-relevant vectors generate `L` over `ℤ`. -/
theorem span_voronoiRelevantVectors_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] :
    Submodule.span ℤ (voronoiRelevantVectors L) = L := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hv ↦ hv.1) fun v hvL ↦ ?_
  have hmain : ∀ m : ℕ, ∀ v ∈ L,
      Set.ncard {u ∈ (L : Set E) | ‖u‖ ≤ ‖v‖} ≤ m →
        v ∈ Submodule.span ℤ (voronoiRelevantVectors L) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hvL hm
      by_cases hrel : (1 / 2 : ℝ) • v ∈ ZLattice.voronoiCell L
      · exact Submodule.subset_span ⟨hvL, hrel⟩
      · rw [ZLattice.mem_voronoiCell_iff] at hrel
        push Not at hrel
        obtain ⟨w, hwL, hwnorm⟩ := hrel
        have hw_sq : ‖w‖ ^ 2 < ⟪v, w⟫ := by
          have hsq : ‖(1 / 2 : ℝ) • v - w‖ ^ 2 < ‖(1 / 2 : ℝ) • v‖ ^ 2 :=
            sq_lt_sq'
              (by linarith [norm_nonneg ((1 / 2 : ℝ) • v - w), norm_nonneg ((1 / 2 : ℝ) • v)])
              hwnorm
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
            real_inner_smul_left] at hsq
          linarith
        have hw0 : w ≠ 0 := by
          intro h0; rw [h0, norm_zero, inner_zero_right] at hw_sq; norm_num at hw_sq
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hw_lt : ‖w‖ < ‖v‖ := by
          have hcs := hw_sq.trans_le (real_inner_le_norm v w)
          nlinarith
        have hvw_lt : ‖v - w‖ < ‖v‖ := by
          have hsq : ‖v - w‖ ^ 2 < ‖v‖ ^ 2 := by
            rw [norm_sub_sq_real]; nlinarith [hw_sq, hw_pos]
          nlinarith [norm_nonneg (v - w), norm_nonneg v]
        have hfin : {u ∈ (L : Set E) | ‖u‖ ≤ ‖v‖}.Finite :=
          (L.toAddSubgroup.finite_inter
            (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖v‖))).subset
            fun u ⟨huL, hu⟩ ↦ ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu, huL⟩
        have hsub_w : {u ∈ (L : Set E) | ‖u‖ ≤ ‖w‖} ⊂ {u ∈ (L : Set E) | ‖u‖ ≤ ‖v‖} :=
          ⟨fun u ⟨huL, hu⟩ ↦ ⟨huL, hu.trans hw_lt.le⟩,
            fun h ↦ absurd (h ⟨hvL, le_rfl⟩).2 (not_le.mpr hw_lt)⟩
        have hsub_vw : {u ∈ (L : Set E) | ‖u‖ ≤ ‖v - w‖} ⊂ {u ∈ (L : Set E) | ‖u‖ ≤ ‖v‖} :=
          ⟨fun u ⟨huL, hu⟩ ↦ ⟨huL, hu.trans hvw_lt.le⟩,
            fun h ↦ absurd (h ⟨hvL, le_rfl⟩).2 (not_le.mpr hvw_lt)⟩
        have hm_w : Set.ncard {u ∈ (L : Set E) | ‖u‖ ≤ ‖w‖} < m :=
          (Set.ncard_lt_ncard hsub_w hfin).trans_le hm
        have hm_vw : Set.ncard {u ∈ (L : Set E) | ‖u‖ ≤ ‖v - w‖} < m :=
          (Set.ncard_lt_ncard hsub_vw hfin).trans_le hm
        have hw_mem := ih _ hm_w w hwL le_rfl
        have hvw_mem := ih _ hm_vw (v - w) (L.sub_mem hvL hwL) le_rfl
        simpa using Submodule.add_mem _ hw_mem hvw_mem
  exact hmain _ v hvL le_rfl

private lemma exists_relevant_shear_nonzero {n₁ n₂ : ℕ}
    {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hB₂ : B₂.det ≠ 0)
    {H : Matrix (Fin n₂) (Fin n₁) ℝ} (hH : H ≠ 0)
    [DiscreteTopology (euclideanRowLattice B₂)] :
    ∃ v₂ ∈ voronoiRelevantVectors (euclideanRowLattice B₂),
      Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ v₂) ≠ 0 := by
  have hlat2 : IsZLattice ℝ (euclideanRowLattice B₂) := isZLattice_euclideanRowLattice hB₂
  by_contra hall
  push Not at hall
  let f : EuclideanSpace ℝ (Fin n₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin n₁) :=
    (Matrix.toEuclideanLin Hᵀ).comp (Matrix.toEuclideanLin (B₂⁻¹)ᵀ)
  have hsub_Z : (euclideanRowLattice B₂) ≤ (LinearMap.ker f).restrictScalars ℤ := by
    rw [← span_voronoiRelevantVectors_eq (euclideanRowLattice B₂), Submodule.span_le]
    intro v₂ hv₂; exact hall v₂ hv₂
  have hsub_R : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n₂))) ≤ LinearMap.ker f := by
    rw [← hlat2.span_top, Submodule.span_le]
    exact hsub_Z
  apply hH; ext i j
  let w : EuclideanSpace ℝ (Fin n₂) :=
    Matrix.toEuclideanLin B₂ᵀ (EuclideanSpace.single i 1)
  have hwker : f w = 0 := hsub_R Submodule.mem_top
  have hw_eval : Matrix.toEuclideanLin (B₂⁻¹)ᵀ w = EuclideanSpace.single i 1 := by
    apply WithLp.ofLp_injective 2
    change (B₂⁻¹)ᵀ *ᵥ (B₂ᵀ *ᵥ (EuclideanSpace.single i 1).ofLp) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv B₂ (isUnit_iff_ne_zero.mpr hB₂),
      Matrix.transpose_one, Matrix.one_mulVec]
  have hf_w : (f w) j = H i j := by
    change (Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ w)) j = H i j
    rw [hw_eval, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec]
    simp [dotProduct]
  have hzero := congrArg (fun u : EuclideanSpace ℝ (Fin n₁) ↦ u j) hwker
  simpa [hf_w] using hzero

private lemma norm_shear_offset_lt {n₁ n₂ : ℕ}
    {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} {H : Matrix (Fin n₂) (Fin n₁) ℝ}
    {δ₁ R₂ ε : ℝ} (hδ₁ : 0 < δ₁)
    (hR₂ : ZLattice.voronoiCell (euclideanRowLattice B₂) ⊆ Metric.closedBall 0 R₂)
    {v₂ : EuclideanSpace ℝ (Fin n₂)}
    (hv₂ : (1 / 2 : ℝ) • v₂ ∈ ZLattice.voronoiCell (euclideanRowLattice B₂))
    (hε_eq : ε = δ₁ / (Real.sqrt n₁ * (n₂ : ℝ) *
      (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B₂⁻¹)ᵀ)‖ + 1) *
      (2 * (max R₂ 0 + 1)) + 1))
    (hH_eps : ∀ i j, |H i j| < ε) :
    ‖Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ v₂)‖ < δ₁ := by
  let T₂ : EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin n₂) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B₂⁻¹)ᵀ)
  let C₂ : ℝ := ‖T₂‖
  let M₂ : ℝ := max R₂ 0 + 1
  let denom : ℝ := Real.sqrt n₁ * (n₂ : ℝ) * (C₂ + 1) * (2 * M₂) + 1
  have hdenom_pos : 0 < denom := by positivity
  have hε_pos : 0 < ε := hε_eq ▸ div_pos hδ₁ hdenom_pos
  have hv₂_norm_le : ‖v₂‖ ≤ 2 * M₂ := by
    have hhalf := hR₂ hv₂
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hhalf
    have hRM : R₂ ≤ M₂ := (le_max_left R₂ 0).trans (le_add_of_nonneg_right zero_le_one)
    linarith
  let Δ₁ : EuclideanSpace ℝ (Fin n₁) :=
    Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ v₂)
  let w₂ := Matrix.toEuclideanLin (B₂⁻¹)ᵀ v₂
  have hw₂ : ‖w₂‖ ≤ C₂ * ‖v₂‖ := T₂.le_opNorm v₂
  have hcoord : ∀ j : Fin n₁, ‖Δ₁ j‖ ^ 2 ≤ ((n₂ : ℝ) * ε * ‖w₂‖) ^ 2 := fun j ↦ by
    have habs : |Δ₁ j| ≤ (n₂ : ℝ) * ε * ‖w₂‖ := by
      change |((Matrix.toEuclideanLin Hᵀ w₂) j)| ≤ _
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec]
      calc |dotProduct (Hᵀ j) w₂.ofLp|
          = |∑ i : Fin n₂, H i j * w₂ i| := by simp [dotProduct, Matrix.transpose_apply]
        _ ≤ ∑ i : Fin n₂, |H i j * w₂ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n₂, ε * ‖w₂‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hH_eps i j).le (PiLp.norm_apply_le w₂ i) (abs_nonneg _)
              hε_pos.le
        _ = (n₂ : ℝ) * ε * ‖w₂‖ := by simp [mul_assoc]
    rw [Real.norm_eq_abs]
    exact sq_le_sq' (by nlinarith [abs_nonneg (Δ₁ j), norm_nonneg w₂, hε_pos]) habs
  have hnorm_le : ‖Δ₁‖ ≤ Real.sqrt n₁ * ((n₂ : ℝ) * ε * ‖w₂‖) := by
    have hsq : ‖Δ₁‖ ^ 2 ≤ (Real.sqrt n₁ * ((n₂ : ℝ) * ε * ‖w₂‖)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n₁)]
      exact (Finset.sum_le_sum fun j _ ↦ hcoord j).trans (by simp)
    have hrhs_nn : 0 ≤ Real.sqrt n₁ * ((n₂ : ℝ) * ε * ‖w₂‖) := by positivity
    nlinarith [norm_nonneg Δ₁, hrhs_nn]
  have hC2_nn : 0 ≤ C₂ := norm_nonneg _
  have hsqrt_nn : 0 ≤ Real.sqrt n₁ := Real.sqrt_nonneg _
  calc ‖Δ₁‖ ≤ Real.sqrt n₁ * ((n₂ : ℝ) * ε * ‖w₂‖) := hnorm_le
    _ ≤ Real.sqrt n₁ * ((n₂ : ℝ) * ε * (C₂ * (2 * M₂))) := by
        have hw2_le : ‖w₂‖ ≤ C₂ * (2 * M₂) :=
          hw₂.trans (mul_le_mul_of_nonneg_left hv₂_norm_le hC2_nn)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw2_le (by positivity)) hsqrt_nn
    _ = ε * (Real.sqrt n₁ * n₂ * C₂ * (2 * M₂)) := by ring
    _ < ε * denom := by
        refine mul_lt_mul_of_pos_left ?_ hε_pos
        nlinarith
    _ = δ₁ := by rw [hε_eq]; exact div_mul_cancel₀ δ₁ hdenom_pos.ne'

private lemma shear_lattice_mem_blockLowerMatrix {n₁ n₂ : ℕ}
    (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₂ : B₂.det ≠ 0) (H : Matrix (Fin n₂) (Fin n₁) ℝ)
    {v₂ : EuclideanSpace ℝ (Fin n₂)} (hv₂ : v₂ ∈ (euclideanRowLattice B₂)) :
    (finAddProdIso n₁ n₂).symm (WithLp.toLp 2
        (Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ v₂), v₂)) ∈
      (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) := by
  obtain ⟨u₂, hu₂⟩ := (mem_euclideanRowLattice_iff B₂ _).mp hv₂
  have hΔ₁' : WithLp.toLp 2 (B₁ᵀ *ᵥ fun i ↦ ((0 : Fin n₁ → ℤ) i : ℝ)) +
      WithLp.toLp 2 (Hᵀ *ᵥ fun j ↦ (u₂ j : ℝ)) =
      Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ v₂) := by
    have hzero : (fun i ↦ ((0 : Fin n₁ → ℤ) i : ℝ)) = 0 := by ext; simp
    rw [hzero, Matrix.mulVec_zero, WithLp.toLp_zero, zero_add, ← hu₂,
      toEuclideanLin_inv_transpose_mulVec hB₂, Matrix.toLpLin_apply]
  have hmem := finAddProdIso_symm_mem_blockLowerMatrix B₁ B₂ H 0 u₂
  rwa [hΔ₁', hu₂] at hmem

private lemma norm_sub_shear_lattice_lt {n₁ n₂ : ℕ}
    {Δ₁ : EuclideanSpace ℝ (Fin n₁)} {v₂ : EuclideanSpace ℝ (Fin n₂)}
    (hΔ_pos : 0 < ‖Δ₁‖) (hv₂_pos : 0 < ‖v₂‖) {η : ℝ}
    (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hη_le : η ≤ (1 / 8 : ℝ) * (‖Δ₁‖ ^ 2 / ‖v₂‖ ^ 2)) :
    ‖(finAddProdIso n₁ n₂).symm
        (WithLp.toLp 2 ((3 / 4 : ℝ) • Δ₁, ((1 / 2 : ℝ) - η) • v₂)) -
        (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (Δ₁, v₂))‖ <
      ‖(finAddProdIso n₁ n₂).symm
        (WithLp.toLp 2 ((3 / 4 : ℝ) • Δ₁, ((1 / 2 : ℝ) - η) • v₂))‖ := by
  let x₁ : EuclideanSpace ℝ (Fin n₁) := (3 / 4 : ℝ) • Δ₁
  let x₂ : EuclideanSpace ℝ (Fin n₂) := ((1 / 2 : ℝ) - η) • v₂
  let x₀ := (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (x₁, x₂))
  let lam₀ := (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (Δ₁, v₂))
  have hiso1 : ‖x₀ - lam₀‖ ^ 2 = ‖x₁ - Δ₁‖ ^ 2 + ‖x₂ - v₂‖ ^ 2 := by
    rw [← (finAddProdIso n₁ n₂).norm_map, map_sub,
      (finAddProdIso n₁ n₂).apply_symm_apply, (finAddProdIso n₁ n₂).apply_symm_apply,
      WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hiso0 : ‖x₀‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [← (finAddProdIso n₁ n₂).norm_map, (finAddProdIso n₁ n₂).apply_symm_apply,
      WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have h1 : ‖x₁ - Δ₁‖ ^ 2 - ‖x₁‖ ^ 2 = -(1 / 2 : ℝ) * ‖Δ₁‖ ^ 2 := by
    have hsub : x₁ - Δ₁ = (-(1 / 4 : ℝ)) • Δ₁ := by dsimp only [x₁]; module
    dsimp only [x₁]
    rw [hsub, norm_smul, norm_smul, norm_neg,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    ring
  have h2 : ‖x₂ - v₂‖ ^ 2 - ‖x₂‖ ^ 2 = 2 * η * ‖v₂‖ ^ 2 := by
    have hsub : x₂ - v₂ = (-((1 / 2 : ℝ) + η)) • v₂ := by dsimp only [x₂]; module
    dsimp only [x₂]
    rw [hsub, norm_smul, norm_smul, norm_neg,
      Real.norm_of_nonneg (by linarith [hη_pos]),
      Real.norm_of_nonneg (by linarith [hη_lt_half])]
    ring
  have hdiff_lt : ‖x₀ - lam₀‖ ^ 2 - ‖x₀‖ ^ 2 < 0 := by
    rw [hiso1, hiso0]
    have hη_bound : 2 * η * ‖v₂‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖Δ₁‖ ^ 2 := by
      have hle := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ 2 * ‖v₂‖ ^ 2)
      have heq : 2 * ‖v₂‖ ^ 2 * ((1 / 8 : ℝ) * (‖Δ₁‖ ^ 2 / ‖v₂‖ ^ 2)) =
          (1 / 4 : ℝ) * ‖Δ₁‖ ^ 2 := by field_simp [hv₂_pos.ne']; ring
      linarith [hle, heq]
    have hΔ_sq : 0 < ‖Δ₁‖ ^ 2 := sq_pos_of_pos hΔ_pos
    linarith [h1, h2, hη_bound, hΔ_sq]
  nlinarith [norm_nonneg (x₀ - lam₀), norm_nonneg x₀]

private lemma ball_subset_voronoiCell_orthSumFin {n₁ n₂ : ℕ}
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂)))
    {δ₁ δ₂ η ρ : ℝ} {Δ₁ : EuclideanSpace ℝ (Fin n₁)} {v₂ : EuclideanSpace ℝ (Fin n₂)}
    (hδ₁ : 0 < δ₁)
    (hball₁ : Metric.ball (0 : EuclideanSpace ℝ (Fin n₁)) δ₁ ⊆ ZLattice.voronoiCell L₁)
    (hball₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n₂)) δ₂ ⊆ ZLattice.voronoiCell L₂)
    (hΔ_lt : ‖Δ₁‖ < δ₁) (hv₂_mem : (1 / 2 : ℝ) • v₂ ∈ ZLattice.voronoiCell L₂)
    (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hρ₁ : ρ ≤ (δ₁ - ‖Δ₁‖) / 2) (hρ₂ : ρ ≤ 2 * η * δ₂) :
    Metric.ball ((finAddProdIso n₁ n₂).symm
        (WithLp.toLp 2 ((3 / 4 : ℝ) • Δ₁, ((1 / 2 : ℝ) - η) • v₂))) ρ ⊆
      ZLattice.voronoiCell (orthSumFin L₁ L₂) := by
  let x₁ : EuclideanSpace ℝ (Fin n₁) := (3 / 4 : ℝ) • Δ₁
  let x₂ : EuclideanSpace ℝ (Fin n₂) := ((1 / 2 : ℝ) - η) • v₂
  let x₀ := (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (x₁, x₂))
  intro x hx
  rw [voronoiCell_orthSumFin, Set.mem_preimage, Set.mem_preimage, Set.mem_prod]
  have hdx : dist (finAddProdIso n₁ n₂ x) (finAddProdIso n₁ n₂ x₀) < ρ := by
    rw [Metric.mem_ball] at hx
    rwa [(finAddProdIso n₁ n₂).dist_map x x₀]
  have hdx1 : dist (finAddProdIso n₁ n₂ x).fst x₁ < (δ₁ - ‖Δ₁‖) / 2 := by
    have h1 : dist (finAddProdIso n₁ n₂ x).fst (finAddProdIso n₁ n₂ x₀).fst ≤
        dist (finAddProdIso n₁ n₂ x) (finAddProdIso n₁ n₂ x₀) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖(finAddProdIso n₁ n₂ x).fst - (finAddProdIso n₁ n₂ x₀).fst‖ ^ 2 ≤
          ‖finAddProdIso n₁ n₂ x - finAddProdIso n₁ n₂ x₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      nlinarith [norm_nonneg ((finAddProdIso n₁ n₂ x).fst - (finAddProdIso n₁ n₂ x₀).fst),
        norm_nonneg (finAddProdIso n₁ n₂ x - finAddProdIso n₁ n₂ x₀)]
    have h0 : (finAddProdIso n₁ n₂ x₀).fst = x₁ := by
      simp [x₀, (finAddProdIso n₁ n₂).apply_symm_apply]
    rw [← h0]; exact h1.trans_lt (hdx.trans_le hρ₁)
  have hdx2 : dist (finAddProdIso n₁ n₂ x).snd x₂ < 2 * η * δ₂ := by
    have h2 : dist (finAddProdIso n₁ n₂ x).snd (finAddProdIso n₁ n₂ x₀).snd ≤
        dist (finAddProdIso n₁ n₂ x) (finAddProdIso n₁ n₂ x₀) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖(finAddProdIso n₁ n₂ x).snd - (finAddProdIso n₁ n₂ x₀).snd‖ ^ 2 ≤
          ‖finAddProdIso n₁ n₂ x - finAddProdIso n₁ n₂ x₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [norm_nonneg ((finAddProdIso n₁ n₂ x).snd - (finAddProdIso n₁ n₂ x₀).snd),
        norm_nonneg (finAddProdIso n₁ n₂ x - finAddProdIso n₁ n₂ x₀)]
    have h0 : (finAddProdIso n₁ n₂ x₀).snd = x₂ := by
      simp [x₀, (finAddProdIso n₁ n₂).apply_symm_apply]
    rw [← h0]; exact h2.trans_lt (hdx.trans_le hρ₂)
  constructor
  · refine hball₁ ?_
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(finAddProdIso n₁ n₂ x).fst‖ < δ₁
    have hx1_le : ‖(finAddProdIso n₁ n₂ x).fst‖ ≤
        ‖(finAddProdIso n₁ n₂ x).fst - x₁‖ + ‖x₁‖ := by
      simpa using norm_add_le ((finAddProdIso n₁ n₂ x).fst - x₁) x₁
    have hx1_norm : ‖x₁‖ = (3 / 4 : ℝ) * ‖Δ₁‖ := by
      dsimp only [x₁]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [dist_eq_norm] at hdx1
    linarith [hx1_le, hx1_norm, hdx1, hΔ_lt, hδ₁]
  · let u := (finAddProdIso n₁ n₂ x).snd
    let w := (2 * η)⁻¹ • (u - x₂)
    have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n₂)) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [dist_eq_norm] at hdx2
      exact (mul_lt_mul_of_pos_left hdx2 (inv_pos.mpr (by positivity))).trans_eq
        (by field_simp [hη_pos.ne'])
    have hcomb : (1 - 2 * η) • ((1 / 2 : ℝ) • v₂) + (2 * η) • w = u := by
      change (1 - 2 * η) • ((1 / 2 : ℝ) • v₂) +
        (2 * η) • ((2 * η)⁻¹ • (u - ((1 / 2 : ℝ) - η) • v₂)) = u
      rw [smul_smul (2 * η), mul_inv_cancel₀ (by positivity), one_smul]
      module
    change u ∈ ZLattice.voronoiCell L₂
    rw [← hcomb]
    exact ZLattice.convex_voronoiCell L₂ hv₂_mem (hball₂ hw_ball)
      (by linarith) (by positivity) (by ring)

/-- **Strict NSM decrease under small nonzero shear**: for invertible `B₁, B₂` in positive
dimensions, there exists `ε > 0` such that every nonzero matrix `H` with `|H i j| < ε` strictly
lowers the Voronoi NSM: `G(Λ([[B₁, 0], [H, B₂]])) < G(Λ(B₁) × Λ(B₂))`. -/
theorem exists_pos_forall_nonzero_blockLower_voronoiNSM_lt {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ}
    {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0) :
    ∃ ε > 0, ∀ H : Matrix (Fin n₂) (Fin n₁) ℝ, H ≠ 0 → (∀ i j, |H i j| < ε) →
      voronoiNSM (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) <
        voronoiNSM (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) := by
  have hdisc1 : DiscreteTopology (euclideanRowLattice B₁) :=
    PaperLib.Matrix.discreteTopology_euclideanRowLattice hB₁
  have hdisc2 : DiscreteTopology (euclideanRowLattice B₂) :=
    PaperLib.Matrix.discreteTopology_euclideanRowLattice hB₂
  have hlat1 : IsZLattice ℝ (euclideanRowLattice B₁) := isZLattice_euclideanRowLattice hB₁
  have hlat2 : IsZLattice ℝ (euclideanRowLattice B₂) := isZLattice_euclideanRowLattice hB₂
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (ZLattice.zero_mem_interior_voronoiCell (euclideanRowLattice B₁)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (ZLattice.zero_mem_interior_voronoiCell (euclideanRowLattice B₂)))
  obtain ⟨R₂, hR₂⟩ :=
    (ZLattice.isCompact_voronoiCell (euclideanRowLattice B₂)).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n₂))
  let C₂ : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B₂⁻¹)ᵀ)‖
  let denom : ℝ := Real.sqrt n₁ * (n₂ : ℝ) * (C₂ + 1) * (2 * (max R₂ 0 + 1)) + 1
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := δ₁ / denom
  refine ⟨ε, div_pos hδ₁ hdenom_pos, fun H hH hH_eps ↦ ?_⟩
  obtain ⟨v₂, hv₂_rel, hΔ_ne⟩ := exists_relevant_shear_nonzero hB₂ hH
  let Δ₁ : EuclideanSpace ℝ (Fin n₁) :=
    Matrix.toEuclideanLin Hᵀ (Matrix.toEuclideanLin (B₂⁻¹)ᵀ v₂)
  have hΔ_pos : 0 < ‖Δ₁‖ := norm_pos_iff.mpr hΔ_ne
  have hΔ_lt : ‖Δ₁‖ < δ₁ := norm_shear_offset_lt hδ₁ hR₂ hv₂_rel.2 rfl hH_eps
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hΔ_ne (by simp only [h0, map_zero])
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
  let η : ℝ := min (1 / 4 : ℝ) ((1 / 8 : ℝ) * (‖Δ₁‖ ^ 2 / ‖v₂‖ ^ 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt_half : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let x₀ := (finAddProdIso n₁ n₂).symm
    (WithLp.toLp 2 ((3 / 4 : ℝ) • Δ₁, ((1 / 2 : ℝ) - η) • v₂))
  let lam₀ := (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (Δ₁, v₂))
  have hlam₀_mem : lam₀ ∈ (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) :=
    shear_lattice_mem_blockLowerMatrix B₁ hB₂ H hv₂_rel.1
  have hx₀_lt : ‖x₀ - lam₀‖ < ‖x₀‖ :=
    norm_sub_shear_lattice_lt hΔ_pos hv₂_pos hη_pos hη_lt_half (min_le_right _ _)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.continuousAt_iff.mp
    ((continuous_id.sub continuous_const).norm.continuousAt : ContinuousAt (fun x ↦ ‖x - lam₀‖) x₀)
    ((‖x₀‖ - ‖x₀ - lam₀‖) / 2) (half_pos (sub_pos.mpr hx₀_lt))
  obtain ⟨ρ₀', hρ₀'_pos, hρ₀'⟩ := Metric.continuousAt_iff.mp
    (continuous_norm.continuousAt :
      ContinuousAt (fun x : EuclideanSpace ℝ (Fin (n₁ + n₂)) ↦ ‖x‖) x₀)
    ((‖x₀‖ - ‖x₀ - lam₀‖) / 2) (half_pos (sub_pos.mpr hx₀_lt))
  let ρ₁ : ℝ := (δ₁ - ‖Δ₁‖) / 2
  have hρ₁_pos : 0 < ρ₁ := half_pos (sub_pos.mpr hΔ_lt)
  let ρ₂ : ℝ := 2 * η * δ₂
  have hρ₂_pos : 0 < ρ₂ := by positivity
  let ρ : ℝ := min (min ρ₀ ρ₀') (min ρ₁ ρ₂)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₀_pos hρ₀'_pos) (lt_min hρ₁_pos hρ₂_pos)
  let Q := lowerBlockQuantizer (lexVoronoiQuantizer (euclideanRowLattice B₁))
    (lexVoronoiQuantizer (euclideanRowLattice B₂)) B₂ H
  let U : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))) := Metric.ball x₀ ρ ∩ quantizerRegion Q
  have hdet : (blockLowerMatrix B₁ B₂ H).det ≠ 0 := by
    rw [det_blockLowerMatrix]; exact mul_ne_zero hB₁ hB₂
  have hdisc := PaperLib.Matrix.discreteTopology_euclideanRowLattice hdet
  have hlat := isZLattice_euclideanRowLattice hdet
  have hQ₁ := isMinDistQuantizer_lexVoronoiQuantizer (euclideanRowLattice B₁)
  have hQ₂ := isMinDistQuantizer_lexVoronoiQuantizer (euclideanRowLattice B₂)
  have hQ : IsLatticeQuantizer (euclideanRowLattice (blockLowerMatrix B₁ B₂ H)) Q :=
    isLatticeQuantizer_lowerBlockQuantizer hB₂ H hQ₁.toIsLatticeQuantizer hQ₂.toIsLatticeQuantizer
  have hU_meas : MeasurableSet U :=
    Metric.isOpen_ball.measurableSet.inter hQ.measurableSet_quantizerRegion
  have hball_sub_orth : Metric.ball x₀ ρ ⊆
      ZLattice.voronoiCell (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) :=
    ball_subset_voronoiCell_orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂) hδ₁ hball₁
      hball₂ hΔ_lt hv₂_rel.2 hη_pos hη_lt_half ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  have hU_pos : 0 < volume U := by
    have hdiff0 : volume (ZLattice.voronoiCell
        (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) \ quantizerRegion Q) = 0 :=
      (ae_eq_set.mp (quantizerRegion_lowerBlock_ae_eq_orthSumFin hB₁ hB₂ H).symm).1
    have hsub_u : Metric.ball x₀ ρ ⊆ U ∪ (ZLattice.voronoiCell
        (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂)) \ quantizerRegion Q) :=
      fun x hx ↦ by
        by_cases hxQ : x ∈ quantizerRegion Q
        · exact Or.inl ⟨hx, hxQ⟩
        · exact Or.inr ⟨hball_sub_orth hx, hxQ⟩
    have hle : volume (Metric.ball x₀ ρ) ≤ volume U :=
      (measure_mono hsub_u).trans ((measure_union_le _ _).trans_eq (by rw [hdiff0, add_zero]))
    exact (Metric.measure_ball_pos volume x₀ hρ_pos).trans_le hle
  have hU_lt : ∀ x ∈ U, ‖x - lam₀‖ < ‖x‖ := fun x ⟨hxball, _⟩ ↦ by
    have h1 := hρ₀ ((hxball.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    have h2 := hρ₀' ((hxball.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h1 h2
    have h1' : ‖x - lam₀‖ - ‖x₀ - lam₀‖ < (‖x₀‖ - ‖x₀ - lam₀‖) / 2 := by simpa using h1.2
    linarith [h1', h2.1]
  have hbdd : Bornology.IsBounded (quantizerRegion Q) := by
    refine (ZLattice.isCompact_voronoiCell
      (orthSumFin (euclideanRowLattice B₁) (euclideanRowLattice B₂))).isBounded.subset fun x hx ↦ ?_
    rw [quantizerRegion_lowerBlockQuantizer] at hx
    rw [voronoiCell_orthSumFin]
    exact ⟨hQ₁.quantizerRegion_subset_voronoiCell hx.1,
      hQ₂.quantizerRegion_subset_voronoiCell hx.2⟩
  rw [← quantizerNSM_lowerBlockQuantizer hB₁ hB₂ H]
  exact voronoiNSM_lt_quantizerNSM_of_exists_lt_of_isBounded
    (by simp only [finrank_euclideanSpace_fin]; exact Nat.add_pos_left hn₁ _)
    hQ hbdd hU_meas Set.inter_subset_right hU_pos hlam₀_mem hU_lt

end VoronoiRelevantAndSmallShear

end PaperLib.InformationTheory
end
