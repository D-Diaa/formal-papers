module

public import PaperLib.NumberTheory.GeometryOfNumbers.BarnesSloaneAlgebra
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Barnes–Sloane Voronoi Second-Moment Formula and Global Optimality of BCC

Geometric theory of the Barnes–Sloane normalized second moment for three-dimensional Euclidean
lattice Voronoi cells, combining `SellingSuperbase` and `BarnesSloaneAlgebra` with `VoronoiCovering`
to prove the exact rational formula in Selling parameters via a 16-parallelotope lifted-zonotope
decomposition of the dual Voronoi cell, together with the unconditional global optimality and
uniqueness (up to positive scaling and linear isometry) of the body-centered cubic (`BCC` / $D_3^*$)
lattice quantizer.

## Main declarations

- **Three-dimensional Voronoi volume and Selling determinant**:
  `ZLattice.sellingDet_pos_of_superbase`,
  `ZLattice.volume_voronoiCell_eq_sqrt_sellingDet`.
- **Barnes–Sloane rational second-moment formula**:
  `ZLattice.voronoiSecondMoment_eq_barnesSloaneEnergy`.
- **Barnes–Sloane global optimality and uniqueness**:
  `ZLattice.le_voronoiSecondMoment_of_obtuseSuperbase`,
  `ZLattice.voronoiSecondMoment_eq_iff_of_obtuseSuperbase`,
  `ZLattice.le_voronoiSecondMoment`,
  `ZLattice.voronoiSecondMoment_eq_iff_exists_obtuseSuperbase_const`,
  `ZLattice.voronoiSecondMoment_eq_iff_exists_bcc`.
-/

public section

open Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace ZLattice

section VoronoiVolume

private lemma gram_succ_eq_sellingGramMatrix {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) :
    Matrix.gram ℝ (fun a : Fin 3 ↦ v a.succ) = sellingGramMatrix (sellingParams v) := by
  have h := hv.gram_eq_sellingGramMatrix
  ext a b
  simpa only [Matrix.gram_apply, Matrix.of_apply] using congrFun (congrFun h a) b

private lemma covolume_sq_eq_sellingDet (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) :
    (covolume L volume) ^ 2 = sellingDet (sellingParams v) := by
  have hspan : Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) = L :=
    (isSuperbase_iff.mp hv).2.2
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range fun a : Fin 3 ↦ v a.succ) := by
    rw [← IsZLattice.span_top (K := ℝ) (L := L), Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) := hspan.symm ▸ hx
    exact Submodule.span_le_restrictScalars ℤ ℝ _ hx'
  let bv : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfTopLeSpanOfCardEqFinrank (fun a : Fin 3 ↦ v a.succ) htop (by simp)
  have hbv : (⇑bv : Fin 3 → EuclideanSpace ℝ (Fin 3)) = fun a : Fin 3 ↦ v a.succ :=
    coe_basisOfTopLeSpanOfCardEqFinrank (R := ℝ) (M := EuclideanSpace ℝ (Fin 3)) _ _ _
  have hcov := ZLattice.covolume_span_sq_eq_det_gram bv
  rw [hbv, hspan, gram_succ_eq_sellingGramMatrix hv, ← sellingDet_def] at hcov
  exact hcov

/-- The Selling spanning-tree determinant of any superbase of a full discrete lattice in `ℝ³` is
strictly positive. -/
theorem sellingDet_pos_of_superbase (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) :
    0 < sellingDet (sellingParams v) := by
  rw [← covolume_sq_eq_sellingDet L hv]
  exact sq_pos_of_pos (ZLattice.covolume_pos L volume)

/-- The Lebesgue volume of the Voronoi cell of a full discrete lattice `L ⊆ ℝ³` with superbase
`v` equals `√(sellingDet (sellingParams v))`. -/
theorem volume_voronoiCell_eq_sqrt_sellingDet (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) :
    (volume (voronoiCell L)).toReal = Real.sqrt (sellingDet (sellingParams v)) := by
  rw [← measureReal_def, volume_voronoiCell_eq_covolume L, ← covolume_sq_eq_sellingDet L hv,
    Real.sqrt_sq (ZLattice.covolume_pos L volume).le]

end VoronoiVolume

section ZonotopeDecomposition

private def bsEdge (e : Fin 6) : Fin 3 → ℝ :=
  match e with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![-1, 1, 0]
  | 4 => ![-1, 0, 1]
  | 5 => ![0, -1, 1]

private def bsHeight : Fin 6 → ℝ := ![0, 0, 0, 1, 2, 4]

private def bsTree (k : Fin 16) : Fin 3 → Fin 6 :=
  match k.1 with
  | 0 => ![0, 1, 2] | 1 => ![0, 1, 4] | 2 => ![0, 1, 5] | 3 => ![0, 2, 3]
  | 4 => ![0, 2, 5] | 5 => ![0, 3, 4] | 6 => ![0, 3, 5] | 7 => ![0, 4, 5]
  | 8 => ![1, 2, 3] | 9 => ![1, 2, 4] | 10 => ![1, 3, 4] | 11 => ![1, 3, 5]
  | 12 => ![1, 4, 5] | 13 => ![2, 3, 4] | 14 => ![2, 3, 5] | _ => ![2, 4, 5]

private def bsDualHeight (k : Fin 16) : Fin 3 → ℝ :=
  match k.1 with
  | 0 => ![0, 0, 0] | 1 => ![0, 0, 2] | 2 => ![0, 0, 4] | 3 => ![0, 1, 0]
  | 4 => ![0, -4, 0] | 5 => ![0, 1, 2] | 6 => ![0, 1, 5] | 7 => ![0, -2, 2]
  | 8 => ![-1, 0, 0] | 9 => ![-2, 0, 0] | 10 => ![-1, 0, 1] | 11 => ![-1, 0, 4]
  | 12 => ![2, 0, 4] | 13 => ![-2, -1, 0] | 14 => ![-5, -4, 0] | _ => ![-2, -4, 0]

private def bsSign (k : Fin 16) : Fin 6 → ℝ :=
  match k.1 with
  | 0 => ![0, 0, 0, -1, -1, -1] | 1 => ![0, 0, 1, -1, 0, -1]
  | 2 => ![0, 0, 1, -1, 1, 0] | 3 => ![0, 1, 0, 0, -1, -1]
  | 4 => ![0, -1, 0, -1, -1, 0] | 5 => ![0, 1, 1, 0, 0, -1]
  | 6 => ![0, 1, 1, 0, 1, 0] | 7 => ![0, -1, 1, -1, 0, 0]
  | 8 => ![-1, 0, 0, 0, -1, -1] | 9 => ![-1, 0, 0, 1, 0, -1]
  | 10 => ![-1, 0, 1, 0, 0, -1] | 11 => ![-1, 0, 1, 0, 1, 0]
  | 12 => ![1, 0, 1, -1, 0, 0] | 13 => ![-1, -1, 0, 0, 0, -1]
  | 14 => ![-1, -1, 0, 0, 1, 0] | _ => ![-1, -1, 0, -1, 0, 0]

private noncomputable def bsCenter (ρ : Fin 6 → ℝ) (k : Fin 16) : Fin 3 → ℝ :=
  ∑ e : Fin 6, (bsSign k e / 2 * ρ e) • bsEdge e

private def bsLinMat (ρ : Fin 6 → ℝ) (k : Fin 16) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i r ↦ ρ (bsTree k r) * bsEdge (bsTree k r) i

private def bsLinMap (ρ : Fin 6 → ℝ) (k : Fin 16) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin' (bsLinMat ρ k)

private noncomputable def bsTileMap (ρ : Fin 6 → ℝ) (k : Fin 16) (τ : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  bsCenter ρ k + bsLinMap ρ k τ

private noncomputable def bsCube3 : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun _ : Fin 3 ↦ Icc (-1 / 2 : ℝ) (1 / 2)

private noncomputable def bsTile (ρ : Fin 6 → ℝ) (k : Fin 16) : Set (Fin 3 → ℝ) :=
  bsTileMap ρ k '' bsCube3

private lemma bsLinMap_apply (ρ : Fin 6 → ℝ) (k : Fin 16) (τ : Fin 3 → ℝ) :
    bsLinMap ρ k τ = ∑ r : Fin 3, (τ r * ρ (bsTree k r)) • bsEdge (bsTree k r) := by
  ext i
  simp only [bsLinMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, bsLinMat, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma abs_det_bsLinMap {ρ : Fin 6 → ℝ} (hρ : ∀ e, 0 ≤ ρ e) (k : Fin 16) :
    |LinearMap.det (bsLinMap ρ k)| = ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) := by
  rw [bsLinMap, LinearMap.det_toLin']
  have hdet : (bsLinMat ρ k).det = ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) ∨
      (bsLinMat ρ k).det = -(ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2)) := by
    fin_cases k <;> simp only [bsLinMat, bsTree, bsEdge, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first | (left; ring1) | (right; ring1)
  have hnn : 0 ≤ ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) :=
    mul_nonneg (mul_nonneg (hρ _) (hρ _)) (hρ _)
  rcases hdet with h | h <;> rw [h]
  · exact abs_of_nonneg hnn
  · rw [abs_neg, abs_of_nonneg hnn]

private lemma sum_prod_bsTree_eq_det (ρ : Fin 6 → ℝ) :
    ∑ k : Fin 16, ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) = sellingDet ρ := by
  rw [sellingDet_eq_sum_trees, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_one]
  simp only [bsTree, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma bsCube3_volume : volume bsCube3 = 1 := by
  rw [bsCube3, volume_pi_pi]
  simp only [Real.volume_Icc]
  norm_num

private lemma bsCube3_volume_real : volume.real bsCube3 = 1 := by
  simp [measureReal_def, bsCube3_volume]

private lemma bsTile_isCompact (ρ : Fin 6 → ℝ) (k : Fin 16) : IsCompact (bsTile ρ k) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (continuous_const.add (bsLinMap ρ k).continuous_of_finiteDimensional)

private lemma bsTile_volume_real {ρ : Fin 6 → ℝ} (hρ : ∀ e, 0 ≤ ρ e) (k : Fin 16) :
    volume.real (bsTile ρ k) = ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) := by
  have himg : bsTile ρ k = (fun x ↦ bsCenter ρ k + x) '' (bsLinMap ρ k '' bsCube3) := by
    ext y
    simp only [bsTile, bsTileMap, Set.mem_image]
    exact ⟨fun ⟨τ, hτ, hy⟩ ↦ ⟨bsLinMap ρ k τ, ⟨τ, hτ, rfl⟩, hy⟩,
      fun ⟨_, ⟨τ, hτ, rfl⟩, hy⟩ ↦ ⟨τ, hτ, hy⟩⟩
  have hpre : (fun x ↦ bsCenter ρ k + x) '' (bsLinMap ρ k '' bsCube3) =
      (fun x ↦ (-bsCenter ρ k) + x) ⁻¹' (bsLinMap ρ k '' bsCube3) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ by rwa [← hy, neg_add_cancel_left],
      fun hy ↦ ⟨-bsCenter ρ k + y, hy, by abel⟩⟩
  rw [himg, hpre, measureReal_def, measure_preimage_add,
    Measure.addHaar_image_linearMap, bsCube3_volume, mul_one,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_det_bsLinMap hρ k]

private lemma bsTileMap_eq_zonotope (ρ : Fin 6 → ℝ) (k : Fin 16) (τ : Fin 3 → ℝ)
    (hτ : τ ∈ bsCube3) :
    ∃ t : Fin 6 → ℝ, (∀ e, t e ∈ Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ r : Fin 3, t (bsTree k r) = τ r) ∧
      (∀ e : Fin 6, (∀ r : Fin 3, e ≠ bsTree k r) → t e = bsSign k e / 2) ∧
      bsTileMap ρ k τ = ∑ e : Fin 6, (t e * ρ e) • bsEdge e := by
  let t : Fin 6 → ℝ := fun e ↦
    if e = bsTree k 0 then τ 0
    else if e = bsTree k 1 then τ 1
    else if e = bsTree k 2 then τ 2
    else bsSign k e / 2
  have hτ_mem : ∀ r : Fin 3, τ r ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun r ↦ hτ r trivial
  have hdistinct : bsTree k 0 ≠ bsTree k 1 ∧ bsTree k 0 ≠ bsTree k 2 ∧
      bsTree k 1 ≠ bsTree k 2 := by
    fin_cases k <;> decide
  have ht_tree : ∀ r : Fin 3, t (bsTree k r) = τ r := by
    intro r
    fin_cases r
    · simp [t]
    · simp [t, hdistinct.1.symm]
    · simp [t, hdistinct.2.1.symm, hdistinct.2.2.symm]
  have ht_other : ∀ e : Fin 6, (∀ r : Fin 3, e ≠ bsTree k r) → t e = bsSign k e / 2 := by
    intro e he
    simp [t, he 0, he 1, he 2]
  have hsgn_mem : ∀ e : Fin 6, bsSign k e / 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro e; fin_cases k <;> fin_cases e <;> simp [bsSign] <;> norm_num
  have ht_mem : ∀ e : Fin 6, t e ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro e; simp only [t]
    split_ifs
    · exact hτ_mem 0
    · exact hτ_mem 1
    · exact hτ_mem 2
    · exact hsgn_mem e
  refine ⟨t, ht_mem, ht_tree, ht_other, ?_⟩
  rw [bsTileMap, bsCenter, bsLinMap_apply]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six,
    Fin.sum_univ_three]
  fin_cases k <;>
    simp only [t, bsTree, bsSign, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ite_true, ite_false, show (0 : Fin 6) ≠ 1 by decide,
      show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 3 by decide,
      show (0 : Fin 6) ≠ 4 by decide, show (0 : Fin 6) ≠ 5 by decide,
      show (1 : Fin 6) ≠ 0 by decide, show (1 : Fin 6) ≠ 2 by decide,
      show (1 : Fin 6) ≠ 3 by decide, show (1 : Fin 6) ≠ 4 by decide,
      show (1 : Fin 6) ≠ 5 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
      show (2 : Fin 6) ≠ 4 by decide, show (2 : Fin 6) ≠ 5 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 1 by decide,
      show (3 : Fin 6) ≠ 2 by decide, show (3 : Fin 6) ≠ 4 by decide,
      show (3 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 2 by decide,
      show (4 : Fin 6) ≠ 3 by decide, show (4 : Fin 6) ≠ 5 by decide,
      show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 1 by decide,
      show (5 : Fin 6) ≠ 2 by decide, show (5 : Fin 6) ≠ 3 by decide,
      show (5 : Fin 6) ≠ 4 by decide] <;> ring

private lemma bsLift_diff_eq_zero (k : Fin 16) (r : Fin 3) :
    bsHeight (bsTree k r) - bsDualHeight k ⬝ᵥ bsEdge (bsTree k r) = 0 := by
  fin_cases k <;> fin_cases r <;>
    simp [bsHeight, bsTree, bsDualHeight, bsEdge, dotProduct, Fin.sum_univ_three] <;>
    norm_num

private lemma bsLift_diff_mul_nonneg (k : Fin 16) (e : Fin 6) {x : ℝ}
    (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 ≤ (x - bsSign k e / 2) * (bsHeight e - bsDualHeight k ⬝ᵥ bsEdge e) := by
  have h1 : -1 / 2 ≤ x := hx.1
  have h2 : x ≤ 1 / 2 := hx.2
  fin_cases k <;> fin_cases e <;>
    simp [bsSign, bsHeight, bsDualHeight, bsEdge, dotProduct, Fin.sum_univ_three] <;>
    nlinarith

private lemma bsLift_diff_ne_zero (k : Fin 16) (e : Fin 6) (he : ∀ r : Fin 3, e ≠ bsTree k r) :
    bsHeight e - bsDualHeight k ⬝ᵥ bsEdge e ≠ 0 := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  fin_cases k <;> fin_cases e <;>
    first
    | (exfalso; exact h0 (by decide))
    | (exfalso; exact h1 (by decide))
    | (exfalso; exact h2 (by decide))
    | norm_num [bsHeight, bsDualHeight, bsEdge, dotProduct, Fin.sum_univ_three]

private lemma bsTree_exists_not_mem {k l : Fin 16} (hkl : k ≠ l) :
    ∃ r : Fin 3, ∀ s : Fin 3, bsTree k r ≠ bsTree l s := by
  revert k l hkl; decide

private lemma bsLift_height_diff_eq (ρ : Fin 6 → ℝ) (m : Fin 16) (u w : Fin 6 → ℝ)
    (hY : (∑ e : Fin 6, (u e * ρ e) • bsEdge e) = (∑ e : Fin 6, (w e * ρ e) • bsEdge e)) :
    (∑ e : Fin 6, w e * ρ e * bsHeight e) - (∑ e : Fin 6, u e * ρ e * bsHeight e) =
      ∑ e : Fin 6, (w e - u e) * ρ e * (bsHeight e - bsDualHeight m ⬝ᵥ bsEdge e) := by
  have hexp : ∀ a : Fin 6 → ℝ,
      bsDualHeight m ⬝ᵥ (∑ e : Fin 6, (a e * ρ e) • bsEdge e) =
        ∑ e : Fin 6, a e * ρ e * (bsDualHeight m ⬝ᵥ bsEdge e) := by
    intro a
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot : ∑ e : Fin 6, u e * ρ e * (bsDualHeight m ⬝ᵥ bsEdge e) =
      ∑ e : Fin 6, w e * ρ e * (bsDualHeight m ⬝ᵥ bsEdge e) := by
    rw [← hexp u, ← hexp w, hY]
  rw [← Finset.sum_sub_distrib]
  calc ∑ e : Fin 6, (w e * ρ e * bsHeight e - u e * ρ e * bsHeight e)
      = ∑ e : Fin 6, (w e * ρ e * bsHeight e - u e * ρ e * bsHeight e) -
          (∑ e : Fin 6, w e * ρ e * (bsDualHeight m ⬝ᵥ bsEdge e) -
           ∑ e : Fin 6, u e * ρ e * (bsDualHeight m ⬝ᵥ bsEdge e)) := by linarith
    _ = ∑ e : Fin 6, (w e - u e) * ρ e * (bsHeight e - bsDualHeight m ⬝ᵥ bsEdge e) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring

private lemma bsLift_term_nonneg {ρ : Fin 6 → ℝ} (hρ : ∀ e, 0 ≤ ρ e) (m : Fin 16)
    {u w : Fin 6 → ℝ} (hw : ∀ e, w e ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hu : ∀ e, (∀ r : Fin 3, e ≠ bsTree m r) → u e = bsSign m e / 2) (e : Fin 6) :
    0 ≤ (w e - u e) * ρ e * (bsHeight e - bsDualHeight m ⬝ᵥ bsEdge e) := by
  by_cases hmem : ∃ r : Fin 3, e = bsTree m r
  · obtain ⟨r, rfl⟩ := hmem; rw [bsLift_diff_eq_zero m r, mul_zero]
  · push Not at hmem
    rw [hu e hmem, show (w e - bsSign m e / 2) * ρ e *
        (bsHeight e - bsDualHeight m ⬝ᵥ bsEdge e) =
        ρ e * ((w e - bsSign m e / 2) * (bsHeight e - bsDualHeight m ⬝ᵥ bsEdge e)) by ring]
    exact mul_nonneg (hρ e) (bsLift_diff_mul_nonneg m e (hw e))

private lemma bsTile_aeDisjoint {ρ : Fin 6 → ℝ} (hρ : ∀ e, 0 ≤ ρ e)
    {k l : Fin 16} (hkl : k ≠ l) :
    AEDisjoint volume (bsTile ρ k) (bsTile ρ l) := by
  rw [AEDisjoint]
  by_cases hdet : LinearMap.det (bsLinMap ρ k) = 0
  · refine measure_mono_null Set.inter_subset_left ?_
    have hvol : volume.real (bsTile ρ k) = 0 := by
      rw [bsTile_volume_real hρ k, ← abs_det_bsLinMap hρ k, hdet, abs_zero]
    exact (measureReal_eq_zero_iff (bsTile_isCompact ρ k).measure_lt_top.ne).mp hvol
  · have hρk : ∀ r : Fin 3, 0 < ρ (bsTree k r) := by
      have hpos : 0 < ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) := by
        rw [← abs_det_bsLinMap hρ k]; exact abs_pos.mpr hdet
      intro r; fin_cases r <;> by_contra! hle
      · have h0 : ρ (bsTree k 0) = 0 := le_antisymm hle (hρ _); simp [h0] at hpos
      · have h0 : ρ (bsTree k 1) = 0 := le_antisymm hle (hρ _); simp [h0] at hpos
      · have h0 : ρ (bsTree k 2) = 0 := le_antisymm hle (hρ _); simp [h0] at hpos
    obtain ⟨r₀, hr₀⟩ := bsTree_exists_not_mem hkl
    let c₀ : ℝ := bsSign l (bsTree k r₀) / 2
    let S : Set (Fin 3 → ℝ) := {τ : Fin 3 → ℝ | τ r₀ = c₀}
    have hsub : bsTile ρ k ∩ bsTile ρ l ⊆ bsTileMap ρ k '' S := by
      rintro y ⟨⟨τ, hτ, rfl⟩, ⟨σ, hσ, hy⟩⟩
      obtain ⟨t, ht_mem, ht_tree, ht_other, ht_eq⟩ := bsTileMap_eq_zonotope ρ k τ hτ
      obtain ⟨s, hs_mem, -, hs_other, hs_eq⟩ := bsTileMap_eq_zonotope ρ l σ hσ
      have hts_eq : (∑ e : Fin 6, (t e * ρ e) • bsEdge e) =
          (∑ e : Fin 6, (s e * ρ e) • bsEdge e) := by rw [← ht_eq, ← hs_eq, hy]
      have h1 : ∑ e : Fin 6, t e * ρ e * bsHeight e ≤
          ∑ e : Fin 6, s e * ρ e * bsHeight e := by
        have hdiff := bsLift_height_diff_eq ρ k t s hts_eq
        have hnn : 0 ≤ ∑ e : Fin 6, (s e - t e) * ρ e *
            (bsHeight e - bsDualHeight k ⬝ᵥ bsEdge e) :=
          Finset.sum_nonneg fun e _ ↦ bsLift_term_nonneg hρ k hs_mem ht_other e
        linarith
      have h2 : ∑ e : Fin 6, s e * ρ e * bsHeight e ≤
          ∑ e : Fin 6, t e * ρ e * bsHeight e := by
        have hdiff := bsLift_height_diff_eq ρ l s t hts_eq.symm
        have hnn : 0 ≤ ∑ e : Fin 6, (t e - s e) * ρ e *
            (bsHeight e - bsDualHeight l ⬝ᵥ bsEdge e) :=
          Finset.sum_nonneg fun e _ ↦ bsLift_term_nonneg hρ l ht_mem hs_other e
        linarith
      have hsum0 : ∑ e : Fin 6, (t e - s e) * ρ e *
          (bsHeight e - bsDualHeight l ⬝ᵥ bsEdge e) = 0 := by
        rw [← bsLift_height_diff_eq ρ l s t hts_eq.symm, le_antisymm h1 h2, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
        bsLift_term_nonneg hρ l ht_mem hs_other e).mp hsum0 (bsTree k r₀) (Finset.mem_univ _)
      rw [ht_tree r₀, hs_other (bsTree k r₀) hr₀] at h0
      have hτ0 : τ r₀ = c₀ := sub_eq_zero.mp (by
        rcases mul_eq_zero.mp h0 with h | h
        · exact (mul_eq_zero.mp h).resolve_right (hρk r₀).ne'
        · exact absurd h (bsLift_diff_ne_zero l (bsTree k r₀) hr₀))
      exact ⟨τ, hτ0, rfl⟩
    refine measure_mono_null hsub ?_
    let f : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
      AffineMap.const ℝ (Fin 3 → ℝ) (bsCenter ρ k) + (bsLinMap ρ k).toAffineMap
    let H : AffineSubspace ℝ (Fin 3 → ℝ) :=
      { carrier := S
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change c * (p₁ r₀ - p₂ r₀) + p₃ r₀ = c₀
          change p₁ r₀ = c₀ at hp₁
          change p₂ r₀ = c₀ at hp₂
          change p₃ r₀ = c₀ at hp₃
          rw [hp₁, hp₂, hp₃]; ring }
    have hf_inj : Function.Injective (bsLinMap ρ k) :=
      (LinearMap.equivOfDetNeZero (bsLinMap ρ k) hdet).injective
    have himg_eq : bsTileMap ρ k '' S = (H.map f : Set (Fin 3 → ℝ)) := by
      ext y
      simp only [AffineSubspace.coe_map, Set.mem_image]
      rfl
    have hmap_ne : H.map f ≠ ⊤ := by
      intro htop
      have hp : bsTileMap ρ k (fun _ ↦ c₀ + 1) ∈ (H.map f : Set (Fin 3 → ℝ)) := by
        rw [htop]; trivial
      rw [← himg_eq] at hp
      obtain ⟨τ, hτ, hτ_eq⟩ := hp
      have heq := hf_inj (add_left_cancel hτ_eq)
      have := congrFun heq r₀
      change τ r₀ = c₀ at hτ; linarith
    rw [himg_eq]
    exact Measure.addHaar_affineSubspace volume (H.map f) hmap_ne

private lemma setIntegral_biUnion_finset₀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    {s : Finset ι} {t : ι → Set α} {f : α → E}
    (hd : Set.Pairwise (↑s) (AEDisjoint μ on t))
    (hm : ∀ i ∈ s, NullMeasurableSet (t i) μ) (hf : ∀ i ∈ s, IntegrableOn f (t i) μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hd_s : Set.Pairwise (↑s) (AEDisjoint μ on t) :=
      hd.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hm_s : ∀ i ∈ s, NullMeasurableSet (t i) μ := fun i hi ↦
      hm i (Finset.mem_insert_of_mem hi)
    have hf_s : ∀ i ∈ s, IntegrableOn f (t i) μ := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hdisj : AEDisjoint μ (t a) (⋃ i ∈ s, t i) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff s.countable_toSet).mpr fun i hi ↦
        hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm
    have hm_u : NullMeasurableSet (⋃ i ∈ s, t i) μ :=
      NullMeasurableSet.biUnion s.countable_toSet hm_s
    have hf_u : IntegrableOn f (⋃ i ∈ s, t i) μ := integrableOn_finset_iUnion.mpr hf_s
    rw [setIntegral_union₀ hdisj hm_u (hf a (Finset.mem_insert_self a s)) hf_u, ih hd_s hm_s hf_s]

private lemma bsCube3_integral_coord (r : Fin 3) :
    ∫ τ in bsCube3, τ r = 0 := by
  have h1 : ∫ τ in bsCube3, τ r =
      ∫ τ, ∏ i : Fin 3, (if i = r then τ i else (1 : ℝ)) ∂
        Measure.pi (fun _ : Fin 3 ↦ volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rw [bsCube3, ← Measure.restrict_pi_pi]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun τ _ ↦ ?_
    simp [Finset.prod_ite_eq']
  rw [h1, integral_fintype_prod_eq_prod (f := fun i x ↦ if i = r then x else (1 : ℝ))]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp only [ite_true]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_id]
  norm_num

private lemma bsCube3_integral_coord_sq (r : Fin 3) :
    ∫ τ in bsCube3, (τ r) ^ 2 = 1 / 12 := by
  have h1 : ∫ τ in bsCube3, (τ r) ^ 2 =
      ∫ τ, ∏ i : Fin 3, (if i = r then (τ i) ^ 2 else (1 : ℝ)) ∂
        Measure.pi (fun _ : Fin 3 ↦ volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rw [bsCube3, ← Measure.restrict_pi_pi]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun τ _ ↦ ?_
    simp [Finset.prod_ite_eq']
  rw [h1, integral_fintype_prod_eq_prod (f := fun i x ↦ if i = r then x ^ 2 else (1 : ℝ))]
  have hterm : ∀ i : Fin 3,
      (∫ x in Icc (-1 / 2 : ℝ) (1 / 2), if i = r then x ^ 2 else (1 : ℝ)) =
        if i = r then 1 / 12 else 1 := by
    intro i; split_ifs
    · rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
      norm_num
    · simp only [setIntegral_const,
        Real.volume_real_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), smul_eq_mul]
      norm_num
  simp_rw [hterm]
  simp [Finset.prod_ite_eq']

private lemma bsCube3_integral_coord_mul {r s : Fin 3} (hrs : r ≠ s) :
    ∫ τ in bsCube3, τ r * τ s = 0 := by
  have h1 : ∫ τ in bsCube3, τ r * τ s =
      ∫ τ, ∏ i : Fin 3, (if i = r then τ i else if i = s then τ i else (1 : ℝ)) ∂
        Measure.pi (fun _ : Fin 3 ↦ volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rw [bsCube3, ← Measure.restrict_pi_pi]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun τ _ ↦ ?_
    fin_cases r <;> fin_cases s <;> simp_all [Fin.prod_univ_three] <;> ring
  rw [h1, integral_fintype_prod_eq_prod
    (f := fun i x ↦ if i = r then x else if i = s then x else (1 : ℝ))]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp only [ite_true]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_id]
  norm_num

private lemma bsCube3_integral_quad (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
    (w : Fin 3 → Fin 3 → ℝ) :
    ∫ τ in bsCube3,
        ((c + ∑ r : Fin 3, τ r • w r) ⬝ᵥ (A *ᵥ (c + ∑ r : Fin 3, τ r • w r))) =
      c ⬝ᵥ (A *ᵥ c) + (1 / 12) * ∑ r : Fin 3, (w r ⬝ᵥ (A *ᵥ w r)) := by
  have hkc : IsCompact bsCube3 := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_c : Continuous fun _ : Fin 3 → ℝ ↦ c ⬝ᵥ (A *ᵥ c) := continuous_const
  have hcont_l : ∀ r : Fin 3, Continuous fun τ : Fin 3 → ℝ ↦
      τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c)) := fun r ↦
    (continuous_apply r).mul continuous_const
  have hcont_q : ∀ r s : Fin 3, Continuous fun τ : Fin 3 → ℝ ↦
      (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s)) := fun r s ↦
    ((continuous_apply r).mul (continuous_apply s)).mul continuous_const
  have hexpand : ∀ τ : Fin 3 → ℝ,
      (c + ∑ r : Fin 3, τ r • w r) ⬝ᵥ (A *ᵥ (c + ∑ r : Fin 3, τ r • w r)) =
        c ⬝ᵥ (A *ᵥ c) +
        (∑ r : Fin 3, τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c))) +
        (∑ r : Fin 3, ∑ s : Fin 3, (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s))) := by
    intro τ
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_sum,
      Matrix.mulVec_smul, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    have hsplit : ∑ s : Fin 3, τ s *
          (c ⬝ᵥ (A *ᵥ w s) + ∑ r : Fin 3, τ r * (w r ⬝ᵥ (A *ᵥ w s))) =
        (∑ s : Fin 3, τ s * (c ⬝ᵥ (A *ᵥ w s))) +
        (∑ s : Fin 3, ∑ r : Fin 3, (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hlin : (∑ r : Fin 3, τ r * (w r ⬝ᵥ (A *ᵥ c))) +
        (∑ r : Fin 3, τ r * (c ⬝ᵥ (A *ᵥ w r))) =
        ∑ r : Fin 3, τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit, Finset.sum_comm (f := fun s r ↦ (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s)))]
    linarith
  simp_rw [hexpand]
  have hi_c : IntegrableOn (fun _ : Fin 3 → ℝ ↦ c ⬝ᵥ (A *ᵥ c)) bsCube3 :=
    hcont_c.continuousOn.integrableOn_compact hkc
  have hcont_lsum : Continuous fun τ : Fin 3 → ℝ ↦
      ∑ r : Fin 3, τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c)) := by fun_prop
  have hcont_qinner : ∀ r : Fin 3, Continuous fun τ : Fin 3 → ℝ ↦
      ∑ s : Fin 3, (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s)) := fun r ↦ by fun_prop
  have hcont_qsum : Continuous fun τ : Fin 3 → ℝ ↦
      ∑ r : Fin 3, ∑ s : Fin 3, (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s)) := by fun_prop
  have hi_l : IntegrableOn (fun τ : Fin 3 → ℝ ↦
      ∑ r : Fin 3, τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c))) bsCube3 :=
    hcont_lsum.continuousOn.integrableOn_compact hkc
  have hi_q : IntegrableOn (fun τ : Fin 3 → ℝ ↦
      ∑ r : Fin 3, ∑ s : Fin 3, (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s))) bsCube3 :=
    hcont_qsum.continuousOn.integrableOn_compact hkc
  rw [integral_add (f := fun τ : Fin 3 → ℝ ↦
        c ⬝ᵥ (A *ᵥ c) + ∑ r : Fin 3, τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c)))
      (g := fun τ : Fin 3 → ℝ ↦
        ∑ r : Fin 3, ∑ s : Fin 3, (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s)))
      (hi_c.add hi_l) hi_q,
    integral_add (f := fun _ : Fin 3 → ℝ ↦ c ⬝ᵥ (A *ᵥ c))
      (g := fun τ : Fin 3 → ℝ ↦
        ∑ r : Fin 3, τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c))) hi_c hi_l,
    setIntegral_const, bsCube3_volume_real, one_smul,
    integral_finsetSum _ fun r _ ↦ (hcont_l r).continuousOn.integrableOn_compact hkc,
    integral_finsetSum _ fun r _ ↦ (hcont_qinner r).continuousOn.integrableOn_compact hkc]
  have hl_zero : ∑ r : Fin 3,
      ∫ τ in bsCube3, τ r * (c ⬝ᵥ (A *ᵥ w r) + w r ⬝ᵥ (A *ᵥ c)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_mul_const, bsCube3_integral_coord r, zero_mul]
  have hq_val : ∑ r : Fin 3,
      ∫ τ in bsCube3, ∑ s : Fin 3, (τ r * τ s) * (w r ⬝ᵥ (A *ᵥ w s)) =
      (1 / 12) * ∑ r : Fin 3, (w r ⬝ᵥ (A *ᵥ w r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ (hcont_q r s).continuousOn.integrableOn_compact hkc]
    rw [Finset.sum_eq_single r]
    · rw [integral_mul_const]
      have hsq : (∫ τ in bsCube3, τ r * τ r) = 1 / 12 := by
        simpa only [sq] using bsCube3_integral_coord_sq r
      rw [hsq]
    · intro s _ hsr
      rw [integral_mul_const, bsCube3_integral_coord_mul hsr.symm, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hl_zero, add_zero, hq_val]

private lemma bsTile_integral_quad {ρ : Fin 6 → ℝ} (hρ : ∀ e, 0 ≤ ρ e)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 16) :
    ∫ y in bsTile ρ k, (y ⬝ᵥ (A *ᵥ y)) =
      (ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2)) *
        (bsCenter ρ k ⬝ᵥ (A *ᵥ bsCenter ρ k) +
          (1 / 12) * ∑ r : Fin 3,
            ((ρ (bsTree k r) • bsEdge (bsTree k r)) ⬝ᵥ
              (A *ᵥ (ρ (bsTree k r) • bsEdge (bsTree k r))))) := by
  by_cases hdet : LinearMap.det (bsLinMap ρ k) = 0
  · have hprod0 : ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) = 0 := by
      rw [← abs_det_bsLinMap hρ k, hdet, abs_zero]
    have hvol0 : volume (bsTile ρ k) = 0 :=
      (measureReal_eq_zero_iff (bsTile_isCompact ρ k).measure_lt_top.ne).mp
        (by rw [bsTile_volume_real hρ k, hprod0])
    rw [hprod0, zero_mul, Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]
  · have hmeas : MeasurableSet bsCube3 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    let Lclm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (bsLinMap ρ k).toContinuousLinearMap
    have hderiv : ∀ τ ∈ bsCube3, HasFDerivWithinAt (bsTileMap ρ k) Lclm bsCube3 τ := by
      intro τ _
      have h1 : HasFDerivWithinAt (fun x : Fin 3 → ℝ ↦ bsCenter ρ k + Lclm x) (0 + Lclm)
          bsCube3 τ :=
        (hasFDerivWithinAt_const (bsCenter ρ k) τ bsCube3).add Lclm.hasFDerivWithinAt
      rw [zero_add] at h1
      exact h1.congr (fun _ _ ↦ rfl) rfl
    have hinj : InjOn (bsTileMap ρ k) bsCube3 := by
      intro τ₁ _ τ₂ _ h
      exact (LinearMap.equivOfDetNeZero (bsLinMap ρ k) hdet).injective (add_left_cancel h)
    rw [bsTile, integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hderiv hinj]
    have hdet_eq : |Lclm.det| = ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2) := by
      change |LinearMap.det (bsLinMap ρ k)| = _
      exact abs_det_bsLinMap hρ k
    simp_rw [smul_eq_mul, hdet_eq]
    rw [integral_const_mul]
    congr 1
    have hmap : ∀ τ : Fin 3 → ℝ, bsTileMap ρ k τ =
        bsCenter ρ k + ∑ r : Fin 3, τ r • (ρ (bsTree k r) • bsEdge (bsTree k r)) := by
      intro τ; rw [bsTileMap, bsLinMap_apply]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]
    simp_rw [hmap]
    exact bsCube3_integral_quad A (bsCenter ρ k) fun r ↦ ρ (bsTree k r) • bsEdge (bsTree k r)

private lemma bsTile_quad_sum_identity (ρ : Fin 6 → ℝ) :
    ∑ k : Fin 16, (ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2)) *
        (12 * (bsCenter ρ k ⬝ᵥ ((sellingGramMatrix ρ).adjugate *ᵥ bsCenter ρ k)) +
          ∑ r : Fin 3,
            ((ρ (bsTree k r) • bsEdge (bsTree k r)) ⬝ᵥ
              ((sellingGramMatrix ρ).adjugate *ᵥ (ρ (bsTree k r) • bsEdge (bsTree k r))))) =
      sellingDet ρ * (barnesSloaneSum1 ρ * sellingDet ρ + barnesSloaneS4 ρ) := by
  let A := (sellingGramMatrix ρ).adjugate
  have hA : A = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (ρ 1 + ρ 3 + ρ 5) * (ρ 2 + ρ 4 + ρ 5) - ρ 5 * ρ 5
      | 0, 1 => ρ 3 * (ρ 2 + ρ 4 + ρ 5) + ρ 4 * ρ 5
      | 0, 2 => ρ 3 * ρ 5 + ρ 4 * (ρ 1 + ρ 3 + ρ 5)
      | 1, 0 => ρ 3 * (ρ 2 + ρ 4 + ρ 5) + ρ 4 * ρ 5
      | 1, 1 => (ρ 0 + ρ 3 + ρ 4) * (ρ 2 + ρ 4 + ρ 5) - ρ 4 * ρ 4
      | 1, 2 => (ρ 0 + ρ 3 + ρ 4) * ρ 5 + ρ 4 * ρ 3
      | 2, 0 => ρ 3 * ρ 5 + ρ 4 * (ρ 1 + ρ 3 + ρ 5)
      | 2, 1 => (ρ 0 + ρ 3 + ρ 4) * ρ 5 + ρ 4 * ρ 3
      | 2, 2 => (ρ 0 + ρ 3 + ρ 4) * (ρ 1 + ρ 3 + ρ 5) - ρ 3 * ρ 3 := by
    ext i j
    rw [show A = (sellingGramMatrix ρ).adjugate from rfl, Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;>
      simp [sellingGramMatrix_zero_zero, sellingGramMatrix_zero_one, sellingGramMatrix_zero_two,
        sellingGramMatrix_one_zero, sellingGramMatrix_one_one, sellingGramMatrix_one_two,
        sellingGramMatrix_two_zero, sellingGramMatrix_two_one, sellingGramMatrix_two_two,
        Matrix.of_apply] <;> ring
  change ∑ k : Fin 16, (ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2)) *
      (12 * (bsCenter ρ k ⬝ᵥ (A *ᵥ bsCenter ρ k)) +
        ∑ r : Fin 3,
          ((ρ (bsTree k r) • bsEdge (bsTree k r)) ⬝ᵥ
            (A *ᵥ (ρ (bsTree k r) • bsEdge (bsTree k r))))) = _
  rw [hA, sellingDet_eq_sum_trees, barnesSloaneSum1_apply, barnesSloaneS4_def]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  simp only [bsTree, bsCenter, bsSign, bsEdge, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Fin.sum_univ_six, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma int_sq_sub_two_mul_nonneg {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (n : ℤ) :
    0 ≤ (n : ℝ) ^ 2 - 2 * t * (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hle : 2 * t * (n : ℝ) ≤ |(n : ℝ)| := calc
      2 * t * (n : ℝ) ≤ |2 * t * (n : ℝ)| := le_abs_self _
      _ = 2 * |t| * |(n : ℝ)| := by rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * (1 / 2) * |(n : ℝ)| := by nlinarith [abs_nonneg (n : ℝ)]
      _ = |(n : ℝ)| := by ring
    nlinarith [sq_abs (n : ℝ)]

private lemma zonotope_mem_dualVoronoi {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsObtuseSuperbase L v) {t : Fin 6 → ℝ}
    (ht : ∀ e, t e ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (∑ e : Fin 6, (t e * sellingParams v e) • bsEdge e) ∈
      Matrix.toLin' (Matrix.of fun i a : Fin 3 ↦ (v a.succ).ofLp i)ᵀ ''
        (WithLp.ofLp '' voronoiCell L) := by
  have hv_sup : IsSuperbase L v := (isObtuseSuperbase_iff.mp hv).1
  have hspan : Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) = L :=
    (isSuperbase_iff.mp hv_sup).2.2
  let ρ := sellingParams v
  let M := sellingGramMatrix ρ
  let D := sellingDet ρ
  let A := M.adjugate
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i a ↦ (v a.succ).ofLp i
  have hρ := hv.sellingParams_nonneg
  have hD_pos : 0 < D := sellingDet_pos_of_superbase L hv_sup
  have hBTB : Bᵀ * B = M := by
    change Bᵀ * B = sellingGramMatrix (sellingParams v)
    rw [← gram_succ_eq_sellingGramMatrix hv_sup]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, Matrix.gram_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let y : Fin 3 → ℝ := ∑ e : Fin 6, (t e * ρ e) • bsEdge e
  let u : Fin 3 → ℝ := D⁻¹ • (B *ᵥ (A *ᵥ y))
  have hMA : M * A = D • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [show D = M.det from sellingDet_def ρ]
    exact Matrix.mul_adjugate M
  have hφu : Matrix.toLin' Bᵀ u = y := by
    change Bᵀ *ᵥ (D⁻¹ • (B *ᵥ (A *ᵥ y))) = y
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBTB, Matrix.mulVec_mulVec, hMA,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul]
  refine ⟨u, ⟨WithLp.toLp 2 u, ?_, rfl⟩, hφu⟩
  rw [mem_voronoiCell_iff]
  intro w hwL
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hwL
  obtain ⟨z, rfl⟩ := hwL
  have hinner_v : ∀ a : Fin 3, ⟪WithLp.toLp 2 u, v a.succ⟫ = y a := by
    intro a
    rw [← hφu]
    change ⟪WithLp.toLp 2 u, v a.succ⟫ = (Bᵀ *ᵥ u) a
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [B, Matrix.transpose_apply, Matrix.of_apply, star_trivial]
  have hinner_w : ⟪WithLp.toLp 2 u, ∑ a : Fin 3, z a • v a.succ⟫ =
      ∑ a : Fin 3, (z a : ℝ) * y a := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ (z a) (v a.succ), real_inner_smul_right, hinner_v a]
  have hnorm_w : ‖∑ a : Fin 3, z a • v a.succ‖ ^ 2 =
      (fun a ↦ (z a : ℝ)) ⬝ᵥ (M *ᵥ fun a ↦ (z a : ℝ)) := by
    have hcast : ∑ a : Fin 3, z a • v a.succ = ∑ a : Fin 3, (z a : ℝ) • v a.succ :=
      Finset.sum_congr rfl fun a _ ↦ (Int.cast_smul_eq_zsmul ℝ (z a) (v a.succ)).symm
    rw [hcast, hv_sup.norm_sq_sum_eq_dotProduct_sellingGramMatrix]
  have hy0 : y 0 = t 0 * ρ 0 - t 3 * ρ 3 - t 4 * ρ 4 := by
    simp only [y, Fin.sum_univ_six, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsEdge,
      Fin.isValue, Matrix.cons_val_zero]
    ring
  have hy1 : y 1 = t 1 * ρ 1 + t 3 * ρ 3 - t 5 * ρ 5 := by
    simp only [y, Fin.sum_univ_six, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsEdge,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hy2 : y 2 = t 2 * ρ 2 + t 4 * ρ 4 + t 5 * ρ 5 := by
    simp only [y, Fin.sum_univ_six, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsEdge,
      Fin.isValue, Matrix.cons_val]
    ring
  have hdiff_nn : 0 ≤ ‖∑ a : Fin 3, z a • v a.succ‖ ^ 2 -
      2 * ⟪WithLp.toLp 2 u, ∑ a : Fin 3, z a • v a.succ⟫ := by
    rw [hnorm_w, hinner_w]
    have hident : (fun a ↦ (z a : ℝ)) ⬝ᵥ (M *ᵥ fun a ↦ (z a : ℝ)) -
        2 * ∑ a : Fin 3, (z a : ℝ) * y a =
        ρ 0 * ((z 0 : ℝ) ^ 2 - 2 * t 0 * (z 0 : ℝ)) +
        ρ 1 * ((z 1 : ℝ) ^ 2 - 2 * t 1 * (z 1 : ℝ)) +
        ρ 2 * ((z 2 : ℝ) ^ 2 - 2 * t 2 * (z 2 : ℝ)) +
        ρ 3 * (((z 1 - z 0 : ℤ) : ℝ) ^ 2 - 2 * t 3 * ((z 1 - z 0 : ℤ) : ℝ)) +
        ρ 4 * (((z 2 - z 0 : ℤ) : ℝ) ^ 2 - 2 * t 4 * ((z 2 - z 0 : ℤ) : ℝ)) +
        ρ 5 * (((z 2 - z 1 : ℤ) : ℝ) ^ 2 - 2 * t 5 * ((z 2 - z 1 : ℤ) : ℝ)) := by
      simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_three, hy0, hy1, hy2,
        sellingGramMatrix_zero_zero, sellingGramMatrix_zero_one, sellingGramMatrix_zero_two,
        sellingGramMatrix_one_zero, sellingGramMatrix_one_one, sellingGramMatrix_one_two,
        sellingGramMatrix_two_zero, sellingGramMatrix_two_one, sellingGramMatrix_two_two,
        Int.cast_sub]
      ring
    rw [hident]
    have c0 := mul_nonneg (hρ 0) (int_sq_sub_two_mul_nonneg (ht 0) (z 0))
    have c1 := mul_nonneg (hρ 1) (int_sq_sub_two_mul_nonneg (ht 1) (z 1))
    have c2 := mul_nonneg (hρ 2) (int_sq_sub_two_mul_nonneg (ht 2) (z 2))
    have c3 := mul_nonneg (hρ 3) (int_sq_sub_two_mul_nonneg (ht 3) (z 1 - z 0))
    have c4 := mul_nonneg (hρ 4) (int_sq_sub_two_mul_nonneg (ht 4) (z 2 - z 0))
    have c5 := mul_nonneg (hρ 5) (int_sq_sub_two_mul_nonneg (ht 5) (z 2 - z 1))
    linarith
  have hsq_le : ‖WithLp.toLp 2 u‖ ^ 2 ≤
      ‖WithLp.toLp 2 u - ∑ a : Fin 3, z a • v a.succ‖ ^ 2 := by
    rw [norm_sub_sq_real]; linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 u),
    norm_nonneg (WithLp.toLp 2 u - ∑ a : Fin 3, z a • v a.succ)]

private lemma dualVoronoi_quad_integral (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i a ↦ (v a.succ).ofLp i
    let D := sellingDet (sellingParams v)
    let A := (sellingGramMatrix (sellingParams v)).adjugate
    let Vdual := Matrix.toLin' Bᵀ '' (WithLp.ofLp '' voronoiCell L)
    IsCompact Vdual ∧ volume.real Vdual = D ∧
      ∫ y in Vdual, (y ⬝ᵥ (A *ᵥ y)) =
        Real.sqrt D * D * ∫ x in voronoiCell L, ‖x‖ ^ 2 := by
  dsimp only
  let ρ := sellingParams v
  let M := sellingGramMatrix ρ
  let D := sellingDet ρ
  let A := M.adjugate
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i a ↦ (v a.succ).ofLp i
  have hD_pos : 0 < D := sellingDet_pos_of_superbase L hv
  have hvol_eq : volume.real (voronoiCell L) = Real.sqrt D := by
    rw [measureReal_def, volume_voronoiCell_eq_sqrt_sellingDet L hv]
  have hBTB : Bᵀ * B = M := by
    change Bᵀ * B = sellingGramMatrix (sellingParams v)
    rw [← gram_succ_eq_sellingGramMatrix hv]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, Matrix.gram_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hBdet_sq : B.det ^ 2 = D := by
    have h := congrArg Matrix.det hBTB
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, ← sellingDet_def] at h
    exact h
  have hBdet_ne : B.det ≠ 0 := by
    intro h0; rw [h0] at hBdet_sq; norm_num at hBdet_sq; exact hD_pos.ne' hBdet_sq.symm
  have hBdet_abs : |B.det| = Real.sqrt D := by rw [← hBdet_sq, Real.sqrt_sq_eq_abs]
  have hAM : A * M = D • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [show D = M.det from sellingDet_def ρ]
    exact Matrix.adjugate_mul M
  have hBMAB : B * A * Bᵀ = D • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hmul : (B * A * Bᵀ) * B = (D • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * B := by
      calc (B * A * Bᵀ) * B = B * A * (Bᵀ * B) := by simp [Matrix.mul_assoc]
        _ = B * (A * M) := by rw [hBTB, Matrix.mul_assoc]
        _ = B * (D • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [hAM]
        _ = (D • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * B := by simp
    have hmul2 : B.det • (B * A * Bᵀ) = B.det • (D • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      have h := congrArg (· * B.adjugate) hmul
      simpa only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] using h
    exact smul_right_injective _ hBdet_ne hmul2
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' Bᵀ
  let φc : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := φ.toContinuousLinearMap
  have hφ_det : LinearMap.det φ = B.det := by rw [LinearMap.det_toLin', Matrix.det_transpose]
  have hφ_inj : Function.Injective φ :=
    (LinearMap.equivOfDetNeZero φ (by rw [hφ_det]; exact hBdet_ne)).injective
  let Vlp : Set (Fin 3 → ℝ) := WithLp.ofLp '' voronoiCell L
  let Vdual : Set (Fin 3 → ℝ) := φ '' Vlp
  have hVlp_cpt : IsCompact Vlp :=
    (isCompact_voronoiCell L).image (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
  have hVdual_cpt : IsCompact Vdual := hVlp_cpt.image φ.continuous_of_finiteDimensional
  have hVlp_vol : volume.real Vlp = Real.sqrt D := by
    rw [measureReal_def, ← (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      hVlp_cpt.measurableSet.nullMeasurableSet]
    have hpre : WithLp.ofLp ⁻¹' Vlp = voronoiCell L :=
      Set.preimage_image_eq _ (WithLp.ofLp_injective 2)
    rw [hpre, ← measureReal_def, hvol_eq]
  have hVdual_vol : volume.real Vdual = D := by
    rw [measureReal_def, Measure.addHaar_image_linearMap, hφ_det, hBdet_abs,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg D), ← measureReal_def,
      hVlp_vol, Real.mul_self_sqrt hD_pos.le]
  have hquad_pull :
      ∀ u : Fin 3 → ℝ, (φ u) ⬝ᵥ (A *ᵥ (φ u)) = D * ‖WithLp.toLp 2 u‖ ^ 2 := by
    intro u
    have h1 : (Bᵀ *ᵥ u) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ u)) = u ⬝ᵥ ((B * A * Bᵀ) *ᵥ u) := by
      calc (Bᵀ *ᵥ u) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ u))
          = (u ᵥ* B) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ u)) := by rw [Matrix.mulVec_transpose]
        _ = u ⬝ᵥ (B *ᵥ (A *ᵥ (Bᵀ *ᵥ u))) := (Matrix.dotProduct_mulVec u B _).symm
        _ = u ⬝ᵥ ((B * A * Bᵀ) *ᵥ u) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hnorm : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖u i‖ ^ 2 = u i * u i
      rw [Real.norm_eq_abs, sq_abs, sq]
    change (Bᵀ *ᵥ u) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ u)) = _
    rw [h1, hBMAB, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm]
  refine ⟨hVdual_cpt, hVdual_vol, ?_⟩
  have hch := integral_image_eq_integral_abs_det_fderiv_smul volume hVlp_cpt.measurableSet
    (f := φc) (f' := fun _ ↦ φc) (fun u _ ↦ φc.hasFDerivWithinAt) hφ_inj.injOn
    (fun y ↦ y ⬝ᵥ (A *ᵥ y))
  change ∫ y in φc '' Vlp, (y ⬝ᵥ (A *ᵥ y)) = _
  rw [hch]
  have hdetc : |φc.det| = Real.sqrt D := by
    change |LinearMap.det φ| = _; rw [hφ_det, hBdet_abs]
  simp_rw [smul_eq_mul, hdetc, show ∀ u, φc u = φ u from fun _ ↦ rfl, hquad_pull,
    ← mul_assoc, integral_const_mul]
  congr 1
  have hmp := (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_image_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun u : Fin 3 → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 2) (voronoiCell L)
  simpa [Vlp] using hmp

end ZonotopeDecomposition

section VoronoiSecondMoment

/-- **Barnes–Sloane rational formula for the 3D Voronoi second moment**: for any full discrete
lattice `L ⊆ ℝ³` admitting an obtuse superbase `v : Fin 4 → EuclideanSpace ℝ (Fin 3)`, the
dimensionless Voronoi second moment equals `barnesSloaneEnergy (sellingParams v)`. -/
theorem voronoiSecondMoment_eq_barnesSloaneEnergy (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsObtuseSuperbase L v) :
    (volume (voronoiCell L)).toReal ^ (-(5 : ℝ) / 3) * ∫ x in voronoiCell L, ‖x‖ ^ 2 =
      barnesSloaneEnergy (sellingParams v) := by
  have hv_sup : IsSuperbase L v := (isObtuseSuperbase_iff.mp hv).1
  let ρ := sellingParams v
  let D := sellingDet ρ
  let A := (sellingGramMatrix ρ).adjugate
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i a ↦ (v a.succ).ofLp i
  let Vdual : Set (Fin 3 → ℝ) := Matrix.toLin' Bᵀ '' (WithLp.ofLp '' voronoiCell L)
  have hρ := hv.sellingParams_nonneg
  have hD_pos : 0 < D := sellingDet_pos_of_superbase L hv_sup
  have hvol_eq : (volume (voronoiCell L)).toReal = Real.sqrt D :=
    volume_voronoiCell_eq_sqrt_sellingDet L hv_sup
  obtain ⟨hVdual_cpt, hVdual_vol, hint_dual⟩ := dualVoronoi_quad_integral L hv_sup
  let U : Set (Fin 3 → ℝ) := ⋃ k ∈ (Finset.univ : Finset (Fin 16)), bsTile ρ k
  have hU_sub : U ⊆ Vdual := by
    intro y hy
    simp only [U, Set.mem_iUnion, Finset.mem_univ] at hy
    obtain ⟨k, -, τ, hτ, rfl⟩ := hy
    obtain ⟨t, ht_mem, -, -, ht_eq⟩ := bsTileMap_eq_zonotope ρ k τ hτ
    rw [ht_eq]
    exact zonotope_mem_dualVoronoi hv ht_mem
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k _ ↦ (bsTile_isCompact ρ k).measurableSet
  have hU_vol : volume.real U = D := by
    rw [measureReal_biUnion_finset₀ (fun k _ l _ hkl ↦ bsTile_aeDisjoint hρ hkl)
      (fun k _ ↦ (bsTile_isCompact ρ k).measurableSet.nullMeasurableSet)
      (fun k _ ↦ (bsTile_isCompact ρ k).measure_lt_top.ne)]
    simp_rw [bsTile_volume_real hρ]
    exact sum_prod_bsTree_eq_det ρ
  have hU_ae : U =ᵐ[volume] Vdual := by
    have hsdiff0 : volume (Vdual \ U) = 0 := by
      have hreal : volume.real (Vdual \ U) = 0 := by
        rw [measureReal_sdiff hU_sub hU_meas hVdual_cpt.measure_lt_top.ne,
          hVdual_vol, hU_vol, sub_self]
      exact (measureReal_eq_zero_iff
        ((measure_mono Set.sdiff_subset).trans_lt hVdual_cpt.measure_lt_top).ne).mp hreal
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty], hsdiff0⟩
  have hcont_quad : Continuous fun y : Fin 3 → ℝ ↦ y ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hVdual_int : ∫ y in Vdual, (y ⬝ᵥ (A *ᵥ y)) =
      D * (barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) / 12 := by
    rw [← setIntegral_congr_set hU_ae,
      setIntegral_biUnion_finset₀ (fun k _ l _ hkl ↦ bsTile_aeDisjoint hρ hkl)
        (fun k _ ↦ (bsTile_isCompact ρ k).measurableSet.nullMeasurableSet)
        (fun k _ ↦ hcont_quad.continuousOn.integrableOn_compact (bsTile_isCompact ρ k))]
    simp_rw [bsTile_integral_quad hρ A]
    have hmul12 : 12 * ∑ k : Fin 16,
        (ρ (bsTree k 0) * ρ (bsTree k 1) * ρ (bsTree k 2)) *
          (bsCenter ρ k ⬝ᵥ (A *ᵥ bsCenter ρ k) +
            1 / 12 * ∑ r : Fin 3,
              (ρ (bsTree k r) • bsEdge (bsTree k r)) ⬝ᵥ
                (A *ᵥ (ρ (bsTree k r) • bsEdge (bsTree k r)))) =
        D * (barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) := by
      rw [Finset.mul_sum, ← bsTile_quad_sum_identity ρ]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hI_eq : ∫ x in voronoiCell L, ‖x‖ ^ 2 =
      (barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) / (12 * Real.sqrt D) := by
    have hsq_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hmul : Real.sqrt D * D * ∫ x in voronoiCell L, ‖x‖ ^ 2 =
        D * (barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) / 12 := by
      rw [← hint_dual, hVdual_int]
    field_simp [hsq_pos.ne', hD_pos.ne'] at hmul ⊢
    linarith
  rw [hvol_eq, hI_eq, barnesSloaneEnergy_def]
  have hpow : (Real.sqrt D) ^ (-(5 : ℝ) / 3) * (Real.sqrt D)⁻¹ = (D ^ (4 / 3 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos, ← Real.rpow_neg hD_pos.le]
    congr 1; norm_num
  calc (Real.sqrt D) ^ (-(5 : ℝ) / 3) *
        ((barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) / (12 * Real.sqrt D))
      = (barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) / 12 *
          ((Real.sqrt D) ^ (-(5 : ℝ) / 3) * (Real.sqrt D)⁻¹) := by ring
    _ = (barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) / 12 * (D ^ (4 / 3 : ℝ))⁻¹ := by
        rw [hpow]
    _ = (barnesSloaneSum1 ρ * D + barnesSloaneS4 ρ) / (12 * D ^ (4 / 3 : ℝ)) := by ring

end VoronoiSecondMoment

section GlobalOptimality

/-- **Barnes–Sloane global optimality for 3D lattices with an obtuse superbase**: the
dimensionless Voronoi second moment of `L` is at least `19 / (64 * 2 ^ (1 / 3))`. -/
theorem le_voronoiSecondMoment_of_obtuseSuperbase (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsObtuseSuperbase L v) :
    19 / (64 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ≤
      (volume (voronoiCell L)).toReal ^ (-(5 : ℝ) / 3) * ∫ x in voronoiCell L, ‖x‖ ^ 2 := by
  have hv_sup : IsSuperbase L v := (isObtuseSuperbase_iff.mp hv).1
  rw [voronoiSecondMoment_eq_barnesSloaneEnergy L hv]
  exact le_barnesSloaneEnergy hv.sellingParams_nonneg (sellingDet_pos_of_superbase L hv_sup)

/-- **Barnes–Sloane equality characterization for 3D lattices with an obtuse superbase**: the
dimensionless Voronoi second moment attains `19 / (64 * 2 ^ (1 / 3))` if and only if all six
Selling parameters of the obtuse superbase equal a common positive constant `c > 0`. -/
theorem voronoiSecondMoment_eq_iff_of_obtuseSuperbase
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsObtuseSuperbase L v) :
    (volume (voronoiCell L)).toReal ^ (-(5 : ℝ) / 3) * ∫ x in voronoiCell L, ‖x‖ ^ 2 =
        19 / (64 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ↔
      ∃ c > 0, ∀ k : Fin 6, sellingParams v k = c := by
  have hv_sup : IsSuperbase L v := (isObtuseSuperbase_iff.mp hv).1
  rw [voronoiSecondMoment_eq_barnesSloaneEnergy L hv,
    barnesSloaneEnergy_eq_iff hv.sellingParams_nonneg (sellingDet_pos_of_superbase L hv_sup)]

/-- **Barnes–Sloane unconditional global optimality in 3D**: for every full discrete lattice
`L ⊆ ℝ³`, the dimensionless Voronoi second moment is at least `19 / (64 * 2 ^ (1 / 3))`. -/
theorem le_voronoiSecondMoment (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    19 / (64 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ≤
      (volume (voronoiCell L)).toReal ^ (-(5 : ℝ) / 3) * ∫ x in voronoiCell L, ‖x‖ ^ 2 := by
  obtain ⟨v, hv⟩ := exists_isObtuseSuperbase L (by simp)
  exact le_voronoiSecondMoment_of_obtuseSuperbase L hv

/-- **Barnes–Sloane unconditional equality characterization via Selling parameters**: for any full
discrete lattice `L ⊆ ℝ³`, the dimensionless Voronoi second moment equals `19 / (64 * 2 ^ (1 / 3))`
if and only if `L` admits an obtuse superbase with constant positive Selling parameters. -/
theorem voronoiSecondMoment_eq_iff_exists_obtuseSuperbase_const
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) [DiscreteTopology L] [IsZLattice ℝ L] :
    (volume (voronoiCell L)).toReal ^ (-(5 : ℝ) / 3) * ∫ x in voronoiCell L, ‖x‖ ^ 2 =
        19 / (64 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ↔
      ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 3)), IsObtuseSuperbase L v ∧
        ∃ c > 0, ∀ k : Fin 6, sellingParams v k = c := by
  constructor
  · intro heq
    obtain ⟨v, hv⟩ := exists_isObtuseSuperbase L (by simp)
    exact ⟨v, hv, (voronoiSecondMoment_eq_iff_of_obtuseSuperbase L hv).mp heq⟩
  · rintro ⟨v, hv, hc⟩
    exact (voronoiSecondMoment_eq_iff_of_obtuseSuperbase L hv).mpr hc

private lemma exists_linearIsometryEquiv_bcc_of_sellingParams_eq_const
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsObtuseSuperbase L v)
    {c : ℝ} (hc : 0 < c) (hvc : ∀ k : Fin 6, sellingParams v k = c) :
    ∃ (r : ℝ) (_ : 0 < r)
      (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      L = (Submodule.span ℤ (Set.range fun i : Fin 3 ↦ bccSuperbase i.succ)).map
        ((LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin 3)) r ∘ₗ
          U.toLinearMap).restrictScalars ℤ) := by
  have hv_sup : IsSuperbase L v := (isObtuseSuperbase_iff.mp hv).1
  have hspan : Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) = L :=
    (isSuperbase_iff.mp hv_sup).2.2
  let L_bcc : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℤ (Set.range fun i : Fin 3 ↦ bccSuperbase i.succ)
  have hbcc_sup : IsSuperbase L_bcc bccSuperbase :=
    (isObtuseSuperbase_iff.mp isObtuseSuperbase_bccSuperbase).1
  let r : ℝ := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hli : LinearIndependent ℝ (fun a : Fin 3 ↦ bccSuperbase a.succ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ‖∑ a : Fin 3, g a • bccSuperbase a.succ‖ ^ 2 = 0 := by
      rw [hg, norm_zero, sq, mul_zero]
    rw [hbcc_sup.norm_sq_sum_eq_dotProduct_sellingGramMatrix,
      dotProduct_mulVec_sellingGramMatrix] at h0
    have hc1 : (Fin.cons 0 g : Fin 4 → ℝ) 1 = g 0 := rfl
    have hc2 : (Fin.cons 0 g : Fin 4 → ℝ) 2 = g 1 := rfl
    have hc3 : (Fin.cons 0 g : Fin 4 → ℝ) 3 = g 2 := rfl
    simp only [sellingParams_bccSuperbase, Fin.cons_zero, hc1, hc2, hc3, one_mul] at h0
    have hg0 : g 0 = 0 := by
      nlinarith [sq_nonneg (0 - g 0), sq_nonneg (0 - g 1), sq_nonneg (0 - g 2),
        sq_nonneg (g 0 - g 1), sq_nonneg (g 0 - g 2), sq_nonneg (g 1 - g 2)]
    have hg1 : g 1 = 0 := by
      nlinarith [sq_nonneg (0 - g 0), sq_nonneg (0 - g 1), sq_nonneg (0 - g 2),
        sq_nonneg (g 0 - g 1), sq_nonneg (g 0 - g 2), sq_nonneg (g 1 - g 2)]
    have hg2 : g 2 = 0 := by
      nlinarith [sq_nonneg (0 - g 0), sq_nonneg (0 - g 1), sq_nonneg (0 - g 2),
        sq_nonneg (g 0 - g 1), sq_nonneg (g 0 - g 2), sq_nonneg (g 1 - g 2)]
    intro a
    fin_cases a
    · exact hg0
    · exact hg1
    · exact hg2
  let b_bcc : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_bcc : ∀ a : Fin 3, b_bcc a = bccSuperbase a.succ := fun a ↦ by
    simp [b_bcc]
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    b_bcc.constr ℝ (fun a : Fin 3 ↦ r⁻¹ • v a.succ)
  have hT_apply : ∀ a : Fin 3, T (bccSuperbase a.succ) = r⁻¹ • v a.succ := fun a ↦ by
    rw [← hb_bcc a, Basis.constr_basis]
  have hT_norm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖T x‖ = ‖x‖ := by
    intro x
    let g : Fin 3 → ℝ := fun a ↦ b_bcc.repr x a
    have hx : x = ∑ a : Fin 3, g a • bccSuperbase a.succ := by
      conv_lhs => rw [← b_bcc.sum_repr x]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hb_bcc a]
    have hTx : T x = r⁻¹ • ∑ a : Fin 3, g a • v a.succ := by
      conv_lhs => rw [hx]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, hT_apply a, smul_comm]
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hTx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow,
        hv_sup.norm_sq_sum_eq_dotProduct_sellingGramMatrix,
        dotProduct_mulVec_sellingGramMatrix]
      have hxbcc : ‖x‖ ^ 2 =
          (0 - g 0) ^ 2 + (0 - g 1) ^ 2 + (0 - g 2) ^ 2 +
          (g 0 - g 1) ^ 2 + (g 0 - g 2) ^ 2 + (g 1 - g 2) ^ 2 := by
        conv_lhs => rw [hx]
        rw [hbcc_sup.norm_sq_sum_eq_dotProduct_sellingGramMatrix,
          dotProduct_mulVec_sellingGramMatrix]
        have hc1 : (Fin.cons 0 g : Fin 4 → ℝ) 1 = g 0 := rfl
        have hc2 : (Fin.cons 0 g : Fin 4 → ℝ) 2 = g 1 := rfl
        have hc3 : (Fin.cons 0 g : Fin 4 → ℝ) 3 = g 2 := rfl
        simp only [sellingParams_bccSuperbase, Fin.cons_zero, hc1, hc2, hc3, one_mul]
      have hc1 : (Fin.cons 0 g : Fin 4 → ℝ) 1 = g 0 := rfl
      have hc2 : (Fin.cons 0 g : Fin 4 → ℝ) 2 = g 1 := rfl
      have hc3 : (Fin.cons 0 g : Fin 4 → ℝ) 3 = g 2 := rfl
      have hr2 : (r⁻¹) ^ 2 * c = 1 := by
        rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
      rw [hxbcc]
      simp only [hvc, Fin.cons_zero, hc1, hc2, hc3]
      calc (r⁻¹) ^ 2 * (c * (0 - g 0) ^ 2 + c * (0 - g 1) ^ 2 + c * (0 - g 2) ^ 2 +
            c * (g 0 - g 1) ^ 2 + c * (g 0 - g 2) ^ 2 + c * (g 1 - g 2) ^ 2)
          = ((r⁻¹) ^ 2 * c) * ((0 - g 0) ^ 2 + (0 - g 1) ^ 2 + (0 - g 2) ^ 2 +
            (g 0 - g 1) ^ 2 + (g 0 - g 2) ^ 2 + (g 1 - g 2) ^ 2) := by ring
        _ = (0 - g 0) ^ 2 + (0 - g 1) ^ 2 + (0 - g 2) ^ 2 +
            (g 0 - g 1) ^ 2 + (g 0 - g 2) ^ 2 + (g 1 - g 2) ^ 2 := by rw [hr2, one_mul]
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  let Ulin : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap := T, norm_map' := hT_norm }
  have hU_surj : Function.Surjective Ulin :=
    LinearMap.surjective_of_injective Ulin.injective
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.ofSurjective Ulin hU_surj
  refine ⟨r, hr, U, ?_⟩
  rw [← hspan, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image, LinearMap.restrictScalars_apply,
    LinearMap.comp_apply, LinearMap.lsmul_apply]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨bccSuperbase a.succ, ⟨a, rfl⟩, ?_⟩
    change r • T (bccSuperbase a.succ) = v a.succ
    rw [hT_apply a, smul_inv_smul₀ hr.ne']
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    change v a.succ = r • T (bccSuperbase a.succ)
    rw [hT_apply a, smul_inv_smul₀ hr.ne']

/-- **Barnes–Sloane uniqueness of the 3D BCC lattice quantizer**: for any full discrete lattice
`L ⊆ ℝ³`, the dimensionless Voronoi second moment equals `19 / (64 * 2 ^ (1 / 3))` if and only
if `L` is similar (up to positive scaling and linear isometry) to the body-centered cubic lattice
`Submodule.span ℤ (Set.range fun i : Fin 3 ↦ bccSuperbase i.succ)`. -/
theorem voronoiSecondMoment_eq_iff_exists_bcc (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (volume (voronoiCell L)).toReal ^ (-(5 : ℝ) / 3) * ∫ x in voronoiCell L, ‖x‖ ^ 2 =
        19 / (64 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ↔
      ∃ (r : ℝ) (_ : 0 < r)
        (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
        L = (Submodule.span ℤ (Set.range fun i : Fin 3 ↦ bccSuperbase i.succ)).map
          ((LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin 3)) r ∘ₗ
            U.toLinearMap).restrictScalars ℤ) := by
  constructor
  · intro heq
    obtain ⟨v, hv⟩ := exists_isObtuseSuperbase L (by simp)
    obtain ⟨c, hc, hvc⟩ := (voronoiSecondMoment_eq_iff_of_obtuseSuperbase L hv).mp heq
    exact exists_linearIsometryEquiv_bcc_of_sellingParams_eq_const hv hc hvc
  · rintro ⟨r, hr, U, hL⟩
    have hU : IsObtuseSuperbase
        ((Submodule.span ℤ (Set.range fun i : Fin 3 ↦ bccSuperbase i.succ)).map
          (U.toLinearMap.restrictScalars ℤ)) (U ∘ bccSuperbase) :=
      isObtuseSuperbase_bccSuperbase.map_linearIsometryEquiv U
    have hrU : IsObtuseSuperbase L (fun i ↦ r • U (bccSuperbase i)) := by
      have hmap : ((Submodule.span ℤ (Set.range fun i : Fin 3 ↦ bccSuperbase i.succ)).map
          (U.toLinearMap.restrictScalars ℤ)).map
          ((LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin 3)) r).restrictScalars ℤ) = L := by
        rw [hL]
        ext x
        simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
          LinearMap.lsmul_apply]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ ⟨y, hy, hxy⟩,
          fun ⟨y, hy, hxy⟩ ↦ ⟨U y, ⟨y, hy, rfl⟩, hxy⟩⟩
      simpa only [hmap, Function.comp_apply] using hU.smul_pos hr
    refine (voronoiSecondMoment_eq_iff_of_obtuseSuperbase L hrU).mpr
      ⟨r ^ 2, sq_pos_of_pos hr, ?_⟩
    have hstep : ∀ i j : Fin 4, -⟪bccSuperbase i, bccSuperbase j⟫ = 1 →
        -⟪r • U (bccSuperbase i), r • U (bccSuperbase j)⟫ = r ^ 2 := fun i j hij ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
      calc -(r * (r * ⟪bccSuperbase i, bccSuperbase j⟫))
          = r ^ 2 * (-⟪bccSuperbase i, bccSuperbase j⟫) := by ring
        _ = r ^ 2 := by rw [hij, mul_one]
    intro k
    fin_cases k
    · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, sellingParams_zero]
      exact hstep 0 1 (by simpa only [sellingParams_zero] using sellingParams_bccSuperbase 0)
    · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, sellingParams_one]
      exact hstep 0 2 (by simpa only [sellingParams_one] using sellingParams_bccSuperbase 1)
    · rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, sellingParams_two]
      exact hstep 0 3 (by simpa only [sellingParams_two] using sellingParams_bccSuperbase 2)
    · rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, sellingParams_three]
      exact hstep 1 2 (by simpa only [sellingParams_three] using sellingParams_bccSuperbase 3)
    · rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, sellingParams_four]
      exact hstep 1 3 (by simpa only [sellingParams_four] using sellingParams_bccSuperbase 4)
    · rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, sellingParams_five]
      exact hstep 2 3 (by simpa only [sellingParams_five] using sellingParams_bccSuperbase 5)

end GlobalOptimality

end ZLattice
