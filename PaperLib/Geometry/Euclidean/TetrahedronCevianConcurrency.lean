module

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.TriangleCevianRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tetrahedral Cevian Ratios and 3D Cevian Concurrency

This module establishes the face cevian-ratio identities and the 3D Ceva / cevian concurrency
theorem for arbitrary tetrahedra (`Affine.Simplex ℝ P 3`) in a Euclidean affine space:

* **Face cevian ratios from tetrahedral barycentric coordinates**: For any point
  `P₀ ∈ affineSpan ℝ (Set.range S.points)` with `∀ i, S.barycentricCoord P₀ i ≠ 1`, when
  `Triangle.IsNormalCevian (S.faceOpposite i) (S.cevianPoint P₀ i)`, the directed cevian ratio
  of `S.cevianPoint P₀ i` in face `S.faceOpposite i` equals the ratio
  `S.barycentricCoord P₀ (i.succAbove v) / S.barycentricCoord P₀ (i.succAbove u)`. In particular,
  the six shared-edge face cevian ratios agree across the two adjacent faces.
* **3D Ceva / cevian concurrency theorem**: For four normal face cevians `Q : Fin 4 → P` on the
  opposite faces of a tetrahedron `S`, concurrency of the four cevian lines
  `line[ℝ, S.points i, Q i]` at a unique point `P₀` with `S.cevianPoint P₀ i = Q i` is
  equivalent to:
  1. the four face Ceva products `= 1`, the six shared-edge cevian-ratio equalities, and
     non-parallelism of the four cevian lines;
  2. existence of nonzero projective weights `w : Fin 4 → ℝ` with `∑ j, w j ≠ 0` and
     `∀ i, ∑ r : Fin 3, w (i.succAbove r) ≠ 0` realizing the face barycentric coordinates of
     `Q i`;
  3. constant proportionality of the face (or tetrahedral) barycentric coordinates of `Q i` to
     those of `P₀` on `Finset.univ.erase i`.
* **Non-degenerate witnesses**: Concrete centroid and asymmetric weighted-cevian witnesses on
  `EuclideanGeometry.regularTetrahedron`.

## Main declarations

* `Affine.Simplex.barycentricCoord_faceOpposite_cevianPoint`,
  `Affine.Simplex.isNormalCevian_cevianPoint_iff`,
  `Affine.Simplex.isNormalCevian_cevianPoint_of_mem_interior`,
  `Affine.Simplex.faceOpposite_cevianRatio_cevianPoint`: face barycentric coordinates and cevian
  ratios of tetrahedral cevian points.
* `Affine.Simplex.SharedEdgeCevianRatios`,
  `Affine.Simplex.sharedEdgeCevianRatios_def`,
  `Affine.Simplex.sharedEdgeCevianRatios_cevianPoint`,
  `Affine.Simplex.sharedEdgeCevianRatios_iff_six_edges`: shared-edge cevian-ratio compatibility
  across adjacent tetrahedral faces.
* `Affine.Simplex.cevianPoint_eq_of_faceBarycentricCoord_ratio`,
  `Affine.Simplex.cevianPoint_eq_of_barycentricCoord_ratio`,
  `Affine.Simplex.cevianPoint_eq_of_weighted_barycentric`,
  `Affine.Simplex.cevianRatio_eq_weight_div`: barycentric-ratio and weighted projective
  characterizations of tetrahedral cevian points.
* `Affine.Simplex.eq_of_cevianPoint_eq`,
  `Affine.Simplex.cevianConcurrency_iff_exists_weights`,
  `Affine.Simplex.cevianConcurrency_iff_sharedEdgeCevianRatios`,
  `Affine.Simplex.cevianConcurrency_mem_iInter_line`,
  `Affine.Simplex.cevianConcurrency_unique_of_mem_iInter_line`: 3D Ceva / cevian concurrency
  theorems.
* `Affine.Simplex.regularTetrahedron_cevianConcurrency_witness_centroid`,
  `Affine.Simplex.regularTetrahedron_cevianConcurrency_witness_weighted`: concrete 3D witnesses.
-/

public section

namespace Affine.Simplex

open PaperLib.Affine.Simplex

section FaceCevianRatios

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

private lemma affineSpan_faceOpposite_subset (S : Simplex ℝ P 3) (i : Fin 4) :
    (affineSpan ℝ (Set.range (S.faceOpposite i).points) : Set P) ⊆
      affineSpan ℝ (Set.range S.points) := by
  refine affineSpan_mono ℝ ?_
  rintro x ⟨m, rfl⟩
  exact ⟨i.succAbove m, (S.faceOpposite_point_eq_point_succAbove i m).symm⟩

private lemma barycentricCoord_faceOpposite_self (S : Simplex ℝ P 3) (i : Fin 4) {q : P}
    (hq : q ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points)) :
    barycentricCoord S q i = 0 :=
  (S.mem_affineSpan_faceOpposite_iff_barycentricCoord_eq_zero
    (affineSpan_faceOpposite_subset S i hq) i).mp hq

private lemma barycentricCoord_faceOpposite_succAbove (S : Simplex ℝ P 3) (i : Fin 4) {q : P}
    (hq : q ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points)) (m : Fin 3) :
    barycentricCoord S q (i.succAbove m) = barycentricCoord (S.faceOpposite i) q m := by
  let w : Fin 4 → ℝ := i.insertNth 0 (barycentricCoord (S.faceOpposite i) q)
  have hqS : q ∈ affineSpan ℝ (Set.range S.points) := affineSpan_faceOpposite_subset S i hq
  have hwi : w i = 0 := Fin.insertNth_apply_same i 0 _
  have hw_succ : ∀ r : Fin 3, w (i.succAbove r) = barycentricCoord (S.faceOpposite i) q r :=
    fun r ↦ Fin.insertNth_apply_succAbove i 0 _ r
  have himg : Finset.univ.map i.succAboveEmb = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, Fin.coe_succAboveEmb, true_and,
      Finset.mem_erase, Fin.exists_succAbove_eq_iff, ne_eq, and_true]
  have hw_sum : ∑ j : Fin 4, w j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi, zero_add, ← himg, Finset.sum_map]
    simp only [Fin.coe_succAboveEmb, hw_succ]
    exact sum_barycentricCoord_eq_one (S.faceOpposite i) hq
  have hv : q -ᵥ S.points i = ∑ j : Fin 4, w j • (S.points j -ᵥ S.points i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi, zero_smul, zero_add,
      ← himg, Finset.sum_map]
    simp only [Fin.coe_succAboveEmb, hw_succ]
    rw [(S.faceOpposite i).vsub_eq_sum_barycentricCoord_smul hq (S.points i)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [S.faceOpposite_point_eq_point_succAbove i r]
    rfl
  have hbw := (S.barycentricCoord_eq_iff_sum_smul_vsub hqS hw_sum (S.points i)).mpr hv
  rw [congrFun hbw (i.succAbove m), hw_succ m]

private lemma sum_fin4_eq_add_sum_succAbove (f : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j : Fin 4, f j = f i + ∑ r : Fin 3, f (i.succAbove r) := by
  have himg : Finset.univ.map i.succAboveEmb = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, Fin.coe_succAboveEmb, true_and,
      Finset.mem_erase, Fin.exists_succAbove_eq_iff, ne_eq, and_true]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← himg, Finset.sum_map]
  rfl

omit [InnerProductSpace ℝ V] in
private lemma sum_fin4_vsub_eq_add_sum_succAbove (f : Fin 4 → V) (i : Fin 4) :
    ∑ j : Fin 4, f j = f i + ∑ r : Fin 3, f (i.succAbove r) := by
  have himg : Finset.univ.map i.succAboveEmb = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, Fin.coe_succAboveEmb, true_and,
      Finset.mem_erase, Fin.exists_succAbove_eq_iff, ne_eq, and_true]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← himg, Finset.sum_map]
  rfl

private lemma sum_barycentricCoord_succAbove_eq_one_sub {S : Simplex ℝ P 3} {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points)) (i : Fin 4) :
    ∑ r : Fin 3, barycentricCoord S P₀ (i.succAbove r) = 1 - barycentricCoord S P₀ i := by
  have hsum := sum_barycentricCoord_eq_one S hP₀
  rw [sum_fin4_eq_add_sum_succAbove (barycentricCoord S P₀) i] at hsum
  linarith

/-- Face barycentric coordinates of the `i`-th tetrahedral cevian point `cevianPoint S P₀ i` in
`S.faceOpposite i`. -/
theorem barycentricCoord_faceOpposite_cevianPoint (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points)) {i : Fin 4}
    (hi1 : barycentricCoord S P₀ i ≠ 1) (m : Fin 3) :
    barycentricCoord (S.faceOpposite i) (cevianPoint S P₀ i) m =
      barycentricCoord S P₀ (i.succAbove m) / (1 - barycentricCoord S P₀ i) := by
  have hmem := S.cevianPoint_mem_affineSpan_faceOpposite_of_ne hP₀ hi1
  rw [← barycentricCoord_faceOpposite_succAbove S i hmem m,
    S.barycentricCoord_cevianPoint_of_ne hP₀ hi1]
  dsimp only
  rw [ite_eq_right (Fin.succAbove_ne i m)]

/-- Characterization of when `cevianPoint S P₀ i` is a normal intersecting center of the opposite
face `S.faceOpposite i`. -/
theorem isNormalCevian_cevianPoint_iff (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points)) {i : Fin 4}
    (hi1 : barycentricCoord S P₀ i ≠ 1) :
    Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₀ i) ↔
      ∀ m : Fin 3,
        barycentricCoord S P₀ (i.succAbove m) ≠ 0 ∧
          barycentricCoord S P₀ i + barycentricCoord S P₀ (i.succAbove m) ≠ 1 := by
  have h1i : 1 - barycentricCoord S P₀ i ≠ 0 := sub_ne_zero.mpr hi1.symm
  rw [Triangle.isNormalCevian_def]
  refine ⟨fun ⟨_, hall⟩ m ↦ ?_, fun hall ↦
    ⟨S.cevianPoint_mem_affineSpan_faceOpposite_of_ne hP₀ hi1, fun m ↦ ?_⟩⟩
  · obtain ⟨h0, h1⟩ := hall m
    rw [S.barycentricCoord_faceOpposite_cevianPoint hP₀ hi1 m] at h0 h1
    refine ⟨fun hm0 ↦ h0 (by simp [hm0]), fun heq ↦ h1 ?_⟩
    rw [div_eq_one_iff_eq h1i]
    linarith
  · obtain ⟨h0, hsum⟩ := hall m
    rw [S.barycentricCoord_faceOpposite_cevianPoint hP₀ hi1 m]
    refine ⟨div_ne_zero h0 h1i, fun heq ↦ hsum ?_⟩
    rw [div_eq_one_iff_eq h1i] at heq
    linarith

/-- For any interior point `P₀ ∈ S.interior`, each face cevian point `cevianPoint S P₀ i` is a
normal intersecting center of `S.faceOpposite i`. -/
theorem isNormalCevian_cevianPoint_of_mem_interior (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ S.interior) (i : Fin 4) :
    Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₀ i) := by
  have hspan : P₀ ∈ affineSpan ℝ (Set.range S.points) :=
    S.closedInterior_subset_affineSpan (S.interior_subset_closedInterior hP₀)
  have hi1 : barycentricCoord S P₀ i ≠ 1 :=
    (barycentricCoord_lt_one_of_mem_interior S hP₀ i).ne
  rw [S.isNormalCevian_cevianPoint_iff hspan hi1]
  intro m
  refine ⟨(barycentricCoord_pos_of_mem_interior S hP₀ (i.succAbove m)).ne', ?_⟩
  have hsum3 := sum_barycentricCoord_succAbove_eq_one_sub hspan i
  have hrem : 0 < ∑ r ∈ Finset.univ.erase m, barycentricCoord S P₀ (i.succAbove r) :=
    Finset.sum_pos
      (fun r _ ↦ barycentricCoord_pos_of_mem_interior S hP₀ (i.succAbove r))
      ⟨-(m + (m + 1)), by fin_cases m <;> decide⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun r : Fin 3 ↦ barycentricCoord S P₀ (i.succAbove r)) (Finset.mem_univ m)
  linarith

/-- Face cevian ratio formula from tetrahedral barycentric coordinates: for `u ≠ v` in `Fin 3`,
`Triangle.cevianRatio (S.faceOpposite i) (cevianPoint S P₀ i) u v` equals
`barycentricCoord S P₀ (i.succAbove v) / barycentricCoord S P₀ (i.succAbove u)`. -/
theorem faceOpposite_cevianRatio_cevianPoint (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points))
    (hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1) {i : Fin 4}
    (hnorm : Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₀ i))
    {u v : Fin 3} (huv : u ≠ v) :
    Triangle.cevianRatio (S.faceOpposite i) (cevianPoint S P₀ i) u v =
      barycentricCoord S P₀ (i.succAbove v) / barycentricCoord S P₀ (i.succAbove u) := by
  have h1i : 1 - barycentricCoord S P₀ i ≠ 0 := sub_ne_zero.mpr (hi1 i).symm
  rw [Triangle.IsNormalCevian.cevianRatio_eq_div hnorm huv,
    S.barycentricCoord_faceOpposite_cevianPoint hP₀ (hi1 i) v,
    S.barycentricCoord_faceOpposite_cevianPoint hP₀ (hi1 i) u,
    div_div_div_cancel_right₀ h1i]

/-- Compatibility of directed face cevian ratios across all shared edges of a tetrahedron `S`:
whenever `i₁.succAbove u₁ = i₂.succAbove u₂` and `i₁.succAbove v₁ = i₂.succAbove v₂` (`u₁ ≠ v₁`,
`u₂ ≠ v₂`), the directed cevian ratios of `Q i₁` in `S.faceOpposite i₁` and of `Q i₂` in
`S.faceOpposite i₂` agree. -/
def SharedEdgeCevianRatios (S : Simplex ℝ P 3) (Q : Fin 4 → P) : Prop :=
  ∀ ⦃i₁ i₂ : Fin 4⦄ ⦃u₁ v₁ u₂ v₂ : Fin 3⦄,
    u₁ ≠ v₁ → u₂ ≠ v₂ →
    i₁.succAbove u₁ = i₂.succAbove u₂ →
    i₁.succAbove v₁ = i₂.succAbove v₂ →
    Triangle.cevianRatio (S.faceOpposite i₁) (Q i₁) u₁ v₁ =
      Triangle.cevianRatio (S.faceOpposite i₂) (Q i₂) u₂ v₂

/-- Definitional unfolding of `Affine.Simplex.SharedEdgeCevianRatios`. -/
theorem sharedEdgeCevianRatios_def (S : Simplex ℝ P 3) (Q : Fin 4 → P) :
    S.SharedEdgeCevianRatios Q ↔
      ∀ ⦃i₁ i₂ : Fin 4⦄ ⦃u₁ v₁ u₂ v₂ : Fin 3⦄,
        u₁ ≠ v₁ → u₂ ≠ v₂ →
        i₁.succAbove u₁ = i₂.succAbove u₂ →
        i₁.succAbove v₁ = i₂.succAbove v₂ →
        Triangle.cevianRatio (S.faceOpposite i₁) (Q i₁) u₁ v₁ =
          Triangle.cevianRatio (S.faceOpposite i₂) (Q i₂) u₂ v₂ :=
  Iff.rfl

/-- The four face cevian points `cevianPoint S P₀` satisfy `SharedEdgeCevianRatios` whenever each
is a normal intersecting center of its face. -/
theorem sharedEdgeCevianRatios_cevianPoint (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points))
    (hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1)
    (hnorm : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₀ i)) :
    S.SharedEdgeCevianRatios (cevianPoint S P₀) := by
  intro i₁ i₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hu hv
  rw [S.faceOpposite_cevianRatio_cevianPoint hP₀ hi1 (hnorm i₁) huv₁,
    S.faceOpposite_cevianRatio_cevianPoint hP₀ hi1 (hnorm i₂) huv₂, hu, hv]

private lemma cevianRatio_eq_of_rev {T₁ T₂ : Triangle ℝ P} {q₁ q₂ : P}
    (hq₁ : T₁.IsNormalCevian q₁) (hq₂ : T₂.IsNormalCevian q₂) {u₁ v₁ u₂ v₂ : Fin 3}
    (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (h : T₁.cevianRatio q₁ v₁ u₁ = T₂.cevianRatio q₂ v₂ u₂) :
    T₁.cevianRatio q₁ u₁ v₁ = T₂.cevianRatio q₂ u₂ v₂ := by
  have h1 := Triangle.cevianRatio_mul_symm hq₁ huv₁.symm
  have h2 := Triangle.cevianRatio_mul_symm hq₂ huv₂.symm
  calc
    T₁.cevianRatio q₁ u₁ v₁ = (T₁.cevianRatio q₁ v₁ u₁)⁻¹ := eq_inv_of_mul_eq_one_right h1
    _ = (T₂.cevianRatio q₂ v₂ u₂)⁻¹ := by rw [h]
    _ = T₂.cevianRatio q₂ u₂ v₂ := (eq_inv_of_mul_eq_one_right h2).symm

/-- Equivalence between `S.SharedEdgeCevianRatios Q` and the six explicit shared-edge equations
along edges `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
theorem sharedEdgeCevianRatios_iff_six_edges (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i)) :
    S.SharedEdgeCevianRatios Q ↔
      Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 1 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1 ∧
        Triangle.cevianRatio (S.faceOpposite 1) (Q 1) 0 1 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 2 ∧
        Triangle.cevianRatio (S.faceOpposite 1) (Q 1) 0 2 =
          Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 2 ∧
        Triangle.cevianRatio (S.faceOpposite 0) (Q 0) 0 1 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 1 2 ∧
        Triangle.cevianRatio (S.faceOpposite 0) (Q 0) 0 2 =
          Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 1 2 ∧
        Triangle.cevianRatio (S.faceOpposite 0) (Q 0) 1 2 =
          Triangle.cevianRatio (S.faceOpposite 1) (Q 1) 1 2 := by
  constructor
  · intro h
    rw [sharedEdgeCevianRatios_def] at h
    refine ⟨h (by decide) (by decide) rfl rfl, h (by decide) (by decide) rfl rfl,
      h (by decide) (by decide) rfl rfl, h (by decide) (by decide) rfl rfl,
      h (by decide) (by decide) rfl rfl, h (by decide) (by decide) rfl rfl⟩
  · rintro ⟨e01, e02, e03, e12, e13, e23⟩ i₁ i₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hu hv
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases u₁ <;> fin_cases v₁ <;>
      fin_cases u₂ <;> fin_cases v₂ <;>
      first
      | exact absurd rfl huv₁
      | exact absurd rfl huv₂
      | contradiction
      | rfl
      | exact e01
      | exact e01.symm
      | exact e02
      | exact e02.symm
      | exact e03
      | exact e03.symm
      | exact e12
      | exact e12.symm
      | exact e13
      | exact e13.symm
      | exact e23
      | exact e23.symm
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e01
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e01.symm
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e02
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e02.symm
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e03
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e03.symm
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e12
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e12.symm
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e13
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e13.symm
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e23
      | exact cevianRatio_eq_of_rev (hQ _) (hQ _) huv₁ huv₂ e23.symm

end FaceCevianRatios

section BarycentricForms

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

private lemma eq_of_faceBarycentricCoord_eq (S : Simplex ℝ P 3) (i : Fin 4) {q₁ q₂ : P}
    (hq₁ : q₁ ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points))
    (hq₂ : q₂ ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points))
    (hcoord : ∀ m : Fin 3,
      barycentricCoord (S.faceOpposite i) q₁ m = barycentricCoord (S.faceOpposite i) q₂ m) :
    q₁ = q₂ := by
  have hfun :
      barycentricCoord (S.faceOpposite i) q₁ = barycentricCoord (S.faceOpposite i) q₂ :=
    funext hcoord
  rw [← affineCombination_barycentricCoord (S.faceOpposite i) hq₁,
    ← affineCombination_barycentricCoord (S.faceOpposite i) hq₂, hfun]

/-- Face-barycentric ratio characterization of tetrahedral cevian points: for
`Q i ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points)`, `cevianPoint S P₀ i = Q i` for all `i`
iff `barycentricCoord (S.faceOpposite i) (Q i) m / barycentricCoord S P₀ (i.succAbove m)` is
constant across `m : Fin 3`. -/
theorem cevianPoint_eq_of_faceBarycentricCoord_ratio (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points))
    (hi0 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 0)
    (hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1)
    {Q : Fin 4 → P}
    (hQ_mem : ∀ i : Fin 4, Q i ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points)) :
    (∀ i : Fin 4, cevianPoint S P₀ i = Q i) ↔
      ∀ (i : Fin 4) (u v : Fin 3),
        barycentricCoord (S.faceOpposite i) (Q i) u / barycentricCoord S P₀ (i.succAbove u) =
          barycentricCoord (S.faceOpposite i) (Q i) v / barycentricCoord S P₀ (i.succAbove v) := by
  constructor
  · intro h i u v
    rw [← h i, S.barycentricCoord_faceOpposite_cevianPoint hP₀ (hi1 i) u,
      S.barycentricCoord_faceOpposite_cevianPoint hP₀ (hi1 i) v]
    have hu0 := hi0 (i.succAbove u)
    have hv0 := hi0 (i.succAbove v)
    have h1i : 1 - barycentricCoord S P₀ i ≠ 0 := sub_ne_zero.mpr (hi1 i).symm
    field_simp [hu0, hv0, h1i]
  · intro hratio i
    refine eq_of_faceBarycentricCoord_eq S i
      (S.cevianPoint_mem_affineSpan_faceOpposite_of_ne hP₀ (hi1 i)) (hQ_mem i) fun m ↦ ?_
    rw [S.barycentricCoord_faceOpposite_cevianPoint hP₀ (hi1 i) m]
    have hm0 := hi0 (i.succAbove m)
    have h1i : 1 - barycentricCoord S P₀ i ≠ 0 := sub_ne_zero.mpr (hi1 i).symm
    have hcross : ∀ r : Fin 3,
        barycentricCoord (S.faceOpposite i) (Q i) r * barycentricCoord S P₀ (i.succAbove m) =
          barycentricCoord (S.faceOpposite i) (Q i) m * barycentricCoord S P₀ (i.succAbove r) := by
      intro r
      have hr0 := hi0 (i.succAbove r)
      have hrm := hratio i r m
      field_simp [hr0, hm0] at hrm
      linarith
    have hsum_eq :
        (∑ r : Fin 3, barycentricCoord (S.faceOpposite i) (Q i) r) *
            barycentricCoord S P₀ (i.succAbove m) =
          barycentricCoord (S.faceOpposite i) (Q i) m *
            ∑ r : Fin 3, barycentricCoord S P₀ (i.succAbove r) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ hcross r
    rw [sum_barycentricCoord_eq_one (S.faceOpposite i) (hQ_mem i), one_mul,
      sum_barycentricCoord_succAbove_eq_one_sub hP₀ i] at hsum_eq
    exact (eq_div_of_mul_eq h1i hsum_eq.symm).symm

/-- Tetrahedral-barycentric ratio characterization of tetrahedral cevian points: for
`Q i ∈ affineSpan ℝ (Set.range S.points)`, `cevianPoint S P₀ i = Q i` for all `i` iff
`barycentricCoord S (Q i) i = 0` and
`barycentricCoord S (Q i) (i.succAbove m) / barycentricCoord S P₀ (i.succAbove m)` is constant
across `m : Fin 3`. -/
theorem cevianPoint_eq_of_barycentricCoord_ratio (S : Simplex ℝ P 3) {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points))
    (hi0 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 0)
    (hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1)
    {Q : Fin 4 → P} (hQ_span : ∀ i : Fin 4, Q i ∈ affineSpan ℝ (Set.range S.points)) :
    (∀ i : Fin 4, cevianPoint S P₀ i = Q i) ↔
      (∀ i : Fin 4, barycentricCoord S (Q i) i = 0) ∧
        ∀ (i : Fin 4) (u v : Fin 3),
          barycentricCoord S (Q i) (i.succAbove u) / barycentricCoord S P₀ (i.succAbove u) =
            barycentricCoord S (Q i) (i.succAbove v) / barycentricCoord S P₀ (i.succAbove v) := by
  constructor
  · intro h
    have hQ_mem : ∀ i : Fin 4, Q i ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points) := by
      intro i
      rw [← h i]
      exact S.cevianPoint_mem_affineSpan_faceOpposite_of_ne hP₀ (hi1 i)
    refine ⟨fun i ↦ barycentricCoord_faceOpposite_self S i (hQ_mem i), fun i u v ↦ ?_⟩
    rw [barycentricCoord_faceOpposite_succAbove S i (hQ_mem i) u,
      barycentricCoord_faceOpposite_succAbove S i (hQ_mem i) v]
    exact ((S.cevianPoint_eq_of_faceBarycentricCoord_ratio hP₀ hi0 hi1 hQ_mem).mp h) i u v
  · rintro ⟨hzero, hratio⟩
    have hQ_mem : ∀ i : Fin 4, Q i ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points) :=
      fun i ↦ (S.mem_affineSpan_faceOpposite_iff_barycentricCoord_eq_zero (hQ_span i) i).mpr
        (hzero i)
    refine (S.cevianPoint_eq_of_faceBarycentricCoord_ratio hP₀ hi0 hi1 hQ_mem).mpr fun i u v ↦ ?_
    rw [← barycentricCoord_faceOpposite_succAbove S i (hQ_mem i) u,
      ← barycentricCoord_faceOpposite_succAbove S i (hQ_mem i) v]
    exact hratio i u v

/-- Weighted projective construction of tetrahedral cevians: given weights `w : Fin 4 → ℝ` with
`∑ j, w j ≠ 0` and `∀ i, ∑ r : Fin 3, w (i.succAbove r) ≠ 0`, if
`P₀ = Finset.univ.affineCombination ℝ S.points (fun j ↦ w j / ∑ k, w k)` and each `Q i` has face
barycentric coordinates `w (i.succAbove m) / ∑ r, w (i.succAbove r)`, then
`Q i = cevianPoint S P₀ i` and `P₀ ∈ line[ℝ, S.points i, Q i]` for every `i : Fin 4`. -/
theorem cevianPoint_eq_of_weighted_barycentric (S : Simplex ℝ P 3) {w : Fin 4 → ℝ}
    (hw_tot : ∑ j : Fin 4, w j ≠ 0)
    (hw_face : ∀ i : Fin 4, ∑ r : Fin 3, w (i.succAbove r) ≠ 0)
    {Q : Fin 4 → P}
    (hQ_mem : ∀ i : Fin 4, Q i ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points))
    (hQ_coord : ∀ (i : Fin 4) (m : Fin 3),
      barycentricCoord (S.faceOpposite i) (Q i) m =
        w (i.succAbove m) / ∑ r : Fin 3, w (i.succAbove r)) :
    let P₀ := Finset.univ.affineCombination ℝ S.points (fun j ↦ w j / ∑ k : Fin 4, w k)
    P₀ ∈ affineSpan ℝ (Set.range S.points) ∧
      (∀ j : Fin 4, barycentricCoord S P₀ j = w j / ∑ k : Fin 4, w k) ∧
      (∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1) ∧
      (∀ i : Fin 4, Q i = cevianPoint S P₀ i) ∧
      (∀ i : Fin 4, P₀ ∈ line[ℝ, S.points i, Q i]) := by
  intro P₀
  have hw_sum : ∑ j : Fin 4, w j / ∑ k : Fin 4, w k = 1 := by
    rw [← Finset.sum_div, div_self hw_tot]
  have hP₀_span : P₀ ∈ affineSpan ℝ (Set.range S.points) :=
    affineCombination_mem_affineSpan hw_sum S.points
  have hP₀_coord : ∀ j : Fin 4, barycentricCoord S P₀ j = w j / ∑ k : Fin 4, w k :=
    fun j ↦ congrFun (barycentricCoord_affineCombination S hw_sum) j
  have hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1 := by
    intro i
    rw [hP₀_coord i]
    have hsplit := sum_fin4_eq_add_sum_succAbove w i
    intro heq
    have hwi : w i = ∑ k : Fin 4, w k := (div_eq_one_iff_eq hw_tot).mp heq
    apply hw_face i
    linarith
  have hQ_eq : ∀ i : Fin 4, Q i = cevianPoint S P₀ i := by
    intro i
    refine eq_of_faceBarycentricCoord_eq S i (hQ_mem i)
      (S.cevianPoint_mem_affineSpan_faceOpposite_of_ne hP₀_span (hi1 i)) fun m ↦ ?_
    rw [hQ_coord i m, S.barycentricCoord_faceOpposite_cevianPoint hP₀_span (hi1 i) m,
      hP₀_coord (i.succAbove m), hP₀_coord i]
    have hsplit := sum_fin4_eq_add_sum_succAbove w i
    have h1i : 1 - w i / ∑ k : Fin 4, w k =
        (∑ r : Fin 3, w (i.succAbove r)) / ∑ k : Fin 4, w k := by
      field_simp [hw_tot]
      linarith
    rw [h1i, div_div_div_cancel_right₀ hw_tot]
  refine ⟨hP₀_span, hP₀_coord, hi1, hQ_eq, fun i ↦ ?_⟩
  rw [hQ_eq i]
  exact S.mem_line_point_cevianPoint_of_ne hP₀_span (hi1 i)

/-- Under weighted face barycentric coordinates with nonzero weights `w`, the directed face cevian
ratio `Triangle.cevianRatio (S.faceOpposite i) (Q i) u v` equals
`w (i.succAbove v) / w (i.succAbove u)`. -/
theorem cevianRatio_eq_weight_div (S : Simplex ℝ P 3) {w : Fin 4 → ℝ}
    (hw_face : ∀ i : Fin 4, ∑ r : Fin 3, w (i.succAbove r) ≠ 0)
    {Q : Fin 4 → P} (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i))
    (hQ_coord : ∀ (i : Fin 4) (m : Fin 3),
      barycentricCoord (S.faceOpposite i) (Q i) m =
        w (i.succAbove m) / ∑ r : Fin 3, w (i.succAbove r))
    (i : Fin 4) {u v : Fin 3} (huv : u ≠ v) :
    Triangle.cevianRatio (S.faceOpposite i) (Q i) u v =
      w (i.succAbove v) / w (i.succAbove u) := by
  rw [Triangle.IsNormalCevian.cevianRatio_eq_div (hQ i) huv, hQ_coord i v, hQ_coord i u,
    div_div_div_cancel_right₀ (hw_face i)]

end BarycentricForms

section CevianConcurrency

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

private noncomputable def projectiveWeightsOfCevians (S : Simplex ℝ P 3) (Q : Fin 4 → P) :
    Fin 4 → ℝ :=
  ![1,
    Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1,
    Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 2,
    Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 2]

private lemma projectiveWeightsOfCevians_ne_zero (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i)) (j : Fin 4) :
    projectiveWeightsOfCevians S Q j ≠ 0 := by
  fin_cases j
  · exact one_ne_zero
  · exact Triangle.cevianRatio_ne_zero (hQ 3) (by decide)
  · exact Triangle.cevianRatio_ne_zero (hQ 3) (by decide)
  · exact Triangle.cevianRatio_ne_zero (hQ 2) (by decide)

private lemma cevianRatio_eq_projectiveWeights_div (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i))
    (hshared : S.SharedEdgeCevianRatios Q) (i : Fin 4) {u v : Fin 3} (huv : u ≠ v) :
    Triangle.cevianRatio (S.faceOpposite i) (Q i) u v =
      projectiveWeightsOfCevians S Q (i.succAbove v) /
        projectiveWeightsOfCevians S Q (i.succAbove u) := by
  obtain ⟨e01, e02, e03, e12, e13, _⟩ := (S.sharedEdgeCevianRatios_iff_six_edges hQ).mp hshared
  have htr3 := Triangle.cevianRatio_trans (hQ 3) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have htr2 := Triangle.cevianRatio_trans (hQ 2) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hn3_01 := Triangle.cevianRatio_ne_zero (hQ 3) (i := 0) (j := 1) (by decide)
  have h0m : ∀ m : Fin 3,
      barycentricCoord (S.faceOpposite i) (Q i) m /
          barycentricCoord (S.faceOpposite i) (Q i) 0 =
        projectiveWeightsOfCevians S Q (i.succAbove m) /
          projectiveWeightsOfCevians S Q (i.succAbove 0) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      rw [div_self ((hQ i).barycentricCoord_ne_zero 0),
        div_self (projectiveWeightsOfCevians_ne_zero S hQ (i.succAbove 0))]
    · rw [← Triangle.IsNormalCevian.cevianRatio_eq_div (hQ i) (Ne.symm hm)]
      match i, m with
      | 0, 0 => exact absurd rfl hm
      | 0, 1 =>
        change Triangle.cevianRatio (S.faceOpposite 0) (Q 0) 0 1 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 2 /
            Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1
        rw [e12, eq_div_iff hn3_01, mul_comm, htr3]
      | 0, 2 =>
        change Triangle.cevianRatio (S.faceOpposite 0) (Q 0) 0 2 =
          Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 2 /
            Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1
        rw [e13, eq_div_iff hn3_01, mul_comm, ← e01, htr2]
      | 1, 0 => exact absurd rfl hm
      | 1, 1 =>
        change Triangle.cevianRatio (S.faceOpposite 1) (Q 1) 0 1 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 2 / 1
        rw [div_one, e02]
      | 1, 2 =>
        change Triangle.cevianRatio (S.faceOpposite 1) (Q 1) 0 2 =
          Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 2 / 1
        rw [div_one, e03]
      | 2, 0 => exact absurd rfl hm
      | 2, 1 =>
        change Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 1 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1 / 1
        rw [div_one, e01]
      | 2, 2 =>
        change Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 2 =
          Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 2 / 1
        rw [div_one]
      | 3, 0 => exact absurd rfl hm
      | 3, 1 =>
        change Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1 / 1
        rw [div_one]
      | 3, 2 =>
        change Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 2 =
          Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 2 / 1
        rw [div_one]
  rw [Triangle.IsNormalCevian.cevianRatio_eq_div (hQ i) huv,
    ← div_div_div_cancel_right₀ ((hQ i).barycentricCoord_ne_zero 0),
    h0m v, h0m u,
    div_div_div_cancel_right₀ (projectiveWeightsOfCevians_ne_zero S hQ (i.succAbove 0))]

private lemma faceBarycentric_eq_weights_of_cevianRatio_eq_div (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i))
    {w : Fin 4 → ℝ} (hw0 : ∀ j : Fin 4, w j ≠ 0)
    (hratio : ∀ (i : Fin 4) {u v : Fin 3}, u ≠ v →
      Triangle.cevianRatio (S.faceOpposite i) (Q i) u v =
        w (i.succAbove v) / w (i.succAbove u)) :
    (∀ i : Fin 4, ∑ r : Fin 3, w (i.succAbove r) ≠ 0) ∧
      ∀ (i : Fin 4) (m : Fin 3),
        barycentricCoord (S.faceOpposite i) (Q i) m =
          w (i.succAbove m) / ∑ r : Fin 3, w (i.succAbove r) := by
  have hid : ∀ (i : Fin 4) (m : Fin 3),
      (barycentricCoord (S.faceOpposite i) (Q i) m / w (i.succAbove m)) *
        ∑ r : Fin 3, w (i.succAbove r) = 1 := by
    intro i m
    have hm0 : barycentricCoord (S.faceOpposite i) (Q i) m ≠ 0 :=
      (hQ i).barycentricCoord_ne_zero m
    have hwm : w (i.succAbove m) ≠ 0 := hw0 (i.succAbove m)
    have hterm : ∀ r : Fin 3,
        (barycentricCoord (S.faceOpposite i) (Q i) m / w (i.succAbove m)) * w (i.succAbove r) =
          barycentricCoord (S.faceOpposite i) (Q i) r := by
      intro r
      by_cases hmr : m = r
      · subst hmr
        exact div_mul_cancel₀ _ hwm
      · have hcr := hratio i hmr
        rw [Triangle.IsNormalCevian.cevianRatio_eq_div (hQ i) hmr] at hcr
        have hwr : w (i.succAbove r) ≠ 0 := hw0 (i.succAbove r)
        field_simp [hm0, hwm, hwr] at hcr ⊢
        linarith
    rw [Finset.mul_sum]
    calc
      ∑ r : Fin 3,
          (barycentricCoord (S.faceOpposite i) (Q i) m / w (i.succAbove m)) * w (i.succAbove r)
          = ∑ r : Fin 3, barycentricCoord (S.faceOpposite i) (Q i) r :=
            Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = 1 := sum_barycentricCoord_eq_one (S.faceOpposite i) (hQ i).mem_affineSpan
  refine ⟨fun i ↦ right_ne_zero_of_mul (by rw [hid i 0]; exact one_ne_zero), fun i m ↦ ?_⟩
  have hWi : ∑ r : Fin 3, w (i.succAbove r) ≠ 0 :=
    right_ne_zero_of_mul (by rw [hid i m]; exact one_ne_zero)
  have hwm : w (i.succAbove m) ≠ 0 := hw0 (i.succAbove m)
  have h1 := hid i m
  field_simp [hwm, hWi] at h1 ⊢
  linarith

private lemma faceSum_smul_vsub_eq (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i))
    {w : Fin 4 → ℝ}
    (hQ_coord : ∀ (i : Fin 4) (m : Fin 3),
      barycentricCoord (S.faceOpposite i) (Q i) m =
        w (i.succAbove m) / ∑ r : Fin 3, w (i.succAbove r))
    (i : Fin 4) (O : P) :
    (∑ r : Fin 3, w (i.succAbove r)) • (Q i -ᵥ S.points i) =
      (∑ j : Fin 4, w j • (S.points j -ᵥ O)) -
        (∑ j : Fin 4, w j) • (S.points i -ᵥ O) := by
  set Wi : ℝ := ∑ r : Fin 3, w (i.succAbove r)
  have hWi_ne : Wi ≠ 0 := by
    have h1 := sum_barycentricCoord_eq_one (S.faceOpposite i) (hQ i).mem_affineSpan
    intro hWi0
    simp [hQ_coord i, Wi, hWi0] at h1
  have hQi_span : Q i ∈ affineSpan ℝ (Set.range S.points) :=
    affineSpan_faceOpposite_subset S i (hQ i).mem_affineSpan
  have hQi_vsub : Q i -ᵥ O = ∑ j : Fin 4, barycentricCoord S (Q i) j • (S.points j -ᵥ O) :=
    S.vsub_eq_sum_barycentricCoord_smul hQi_span O
  have hWi_Qi : Wi • (Q i -ᵥ O) =
      ∑ r : Fin 3, w (i.succAbove r) • (S.points (i.succAbove r) -ᵥ O) := by
    rw [hQi_vsub, Finset.smul_sum,
      sum_fin4_vsub_eq_add_sum_succAbove
        (fun j ↦ Wi • (barycentricCoord S (Q i) j • (S.points j -ᵥ O))) i,
      barycentricCoord_faceOpposite_self S i (hQ i).mem_affineSpan,
      zero_smul, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [barycentricCoord_faceOpposite_succAbove S i (hQ i).mem_affineSpan r, hQ_coord i r,
      smul_smul, mul_div_cancel₀ _ hWi_ne]
  have hfull : ∑ j : Fin 4, w j • (S.points j -ᵥ O) =
      w i • (S.points i -ᵥ O) +
        ∑ r : Fin 3, w (i.succAbove r) • (S.points (i.succAbove r) -ᵥ O) :=
    sum_fin4_vsub_eq_add_sum_succAbove (fun j ↦ w j • (S.points j -ᵥ O)) i
  rw [← vsub_sub_vsub_cancel_right (Q i) (S.points i) O, smul_sub, hWi_Qi, hfull,
    sum_fin4_eq_add_sum_succAbove w i, add_smul]
  abel

private lemma not_all_parallel_iff_sum_weights_ne_zero (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i))
    {w : Fin 4 → ℝ} (hw0 : ∀ j : Fin 4, w j ≠ 0)
    (hw_face : ∀ i : Fin 4, ∑ r : Fin 3, w (i.succAbove r) ≠ 0)
    (hQ_coord : ∀ (i : Fin 4) (m : Fin 3),
      barycentricCoord (S.faceOpposite i) (Q i) m =
        w (i.succAbove m) / ∑ r : Fin 3, w (i.succAbove r)) :
    (¬ ∀ i j : Fin 4, line[ℝ, S.points i, Q i] ∥ line[ℝ, S.points j, Q j]) ↔
      ∑ j : Fin 4, w j ≠ 0 := by
  constructor
  · intro hnot hsum0
    apply hnot
    let U : V := ∑ j : Fin 4, w j • (S.points j -ᵥ S.points 0)
    have hdir : ∀ i : Fin 4,
        vectorSpan ℝ ({S.points i, Q i} : Set P) = Submodule.span ℝ ({U} : Set V) := by
      intro i
      have hid := faceSum_smul_vsub_eq S hQ hQ_coord i (S.points 0)
      rw [hsum0, zero_smul, sub_zero] at hid
      have hWi : ∑ r : Fin 3, w (i.succAbove r) ≠ 0 := hw_face i
      have hv : (-(∑ r : Fin 3, w (i.succAbove r))) • (S.points i -ᵥ Q i) = U := by
        dsimp [U]
        rw [neg_smul, ← smul_neg, neg_vsub_eq_vsub_rev, hid]
      rw [vectorSpan_pair, Submodule.span_singleton_eq_span_singleton]
      exact ⟨Units.mk0 _ (neg_ne_zero.mpr hWi), hv⟩
    intro i j
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, hdir i, hdir j]
  · intro hsum_ne hall
    have hpar01 := hall 0 1
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair,
      vectorSpan_pair] at hpar01
    have hmem : S.points 1 -ᵥ Q 1 ∈ Submodule.span ℝ ({S.points 0 -ᵥ Q 0} : Set V) := by
      rw [hpar01]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc' : Q 1 -ᵥ S.points 1 = c • (Q 0 -ᵥ S.points 0) := by
      have hneg := congrArg Neg.neg hc
      simpa only [← smul_neg, neg_vsub_eq_vsub_rev] using hneg.symm
    have hid0 := faceSum_smul_vsub_eq S hQ hQ_coord 0 (S.points 0)
    have hid1 := faceSum_smul_vsub_eq S hQ hQ_coord 1 (S.points 0)
    rw [vsub_self, smul_zero, sub_zero] at hid0
    set W0 : ℝ := ∑ r : Fin 3, w ((0 : Fin 4).succAbove r)
    set W1 : ℝ := ∑ r : Fin 3, w ((1 : Fin 4).succAbove r)
    set U : V := ∑ j : Fin 4, w j • (S.points j -ᵥ S.points 0)
    have hW0 : W0 ≠ 0 := hw_face 0
    have hU_rel : U - (∑ j : Fin 4, w j) • (S.points 1 -ᵥ S.points 0) =
        (c * W1 * W0⁻¹) • U := by
      calc
        U - (∑ j : Fin 4, w j) • (S.points 1 -ᵥ S.points 0)
            = W1 • (Q 1 -ᵥ S.points 1) := hid1.symm
        _ = W1 • (c • (Q 0 -ᵥ S.points 0)) := by rw [hc']
        _ = (c * W1 * W0⁻¹) • (W0 • (Q 0 -ᵥ S.points 0)) := by
              rw [smul_smul, smul_smul]
              congr 1
              field_simp [hW0]
        _ = (c * W1 * W0⁻¹) • U := by rw [hid0]
    let α : ℝ := c * W1 * W0⁻¹
    let d : Fin 4 → ℝ := fun j ↦
      (1 - α) * w j - (if j = 1 then ∑ k : Fin 4, w k else 0) +
        (if j = 0 then α * ∑ k : Fin 4, w k else 0)
    have hd_sum : ∑ j : Fin 4, d j = 0 := by
      simp only [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hd_vec : ∑ j : Fin 4, d j • (S.points j -ᵥ S.points 0) = 0 := by
      simp only [d, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vsub_self, smul_zero, add_zero]
      have hmul : ∑ j : Fin 4, ((1 - α) * w j) • (S.points j -ᵥ S.points 0) = (1 - α) • U := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      rw [hmul, sub_smul, one_smul]
      calc
        U - α • U - (∑ k : Fin 4, w k) • (S.points 1 -ᵥ S.points 0)
            = (U - (∑ k : Fin 4, w k) • (S.points 1 -ᵥ S.points 0)) - α • U :=
              sub_right_comm _ _ _
        _ = α • U - α • U := by rw [hU_rel]
        _ = 0 := sub_self _
    have hd2 := S.eq_zero_of_sum_smul_vsub_eq_zero hd_sum hd_vec 2
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    simp only [d, ite_eq_right h21, ite_eq_right h20, sub_zero, add_zero] at hd2
    have hα : α = 1 := by
      rcases mul_eq_zero.mp hd2 with h1α | hw2
      · linarith
      · exact absurd hw2 (hw0 2)
    have hd1 := S.eq_zero_of_sum_smul_vsub_eq_zero hd_sum hd_vec 1
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [d, hα, sub_self, zero_mul, ↓reduceIte, ite_eq_right h10, add_zero] at hd1
    apply hsum_ne
    linarith

/-- Uniqueness of a point `P₀` with nonzero barycentric coordinates realizing a given quadruple
of normal face cevians `cevianPoint S P₀ i`. -/
theorem eq_of_cevianPoint_eq (S : Simplex ℝ P 3) {P₁ P₂ : P}
    (hP₁ : P₁ ∈ affineSpan ℝ (Set.range S.points))
    (hP₂ : P₂ ∈ affineSpan ℝ (Set.range S.points))
    (h01₁ : ∀ i : Fin 4, barycentricCoord S P₁ i ≠ 0 ∧ barycentricCoord S P₁ i ≠ 1)
    (h01₂ : ∀ i : Fin 4, barycentricCoord S P₂ i ≠ 0 ∧ barycentricCoord S P₂ i ≠ 1)
    (hnorm₁ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₁ i))
    (hcev : ∀ i : Fin 4, cevianPoint S P₁ i = cevianPoint S P₂ i) :
    P₁ = P₂ := by
  have hnorm₂ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₂ i) := by
    intro i
    rw [← hcev i]
    exact hnorm₁ i
  have hratio_eq : ∀ j : Fin 4,
      barycentricCoord S P₁ j / barycentricCoord S P₁ 0 =
        barycentricCoord S P₂ j / barycentricCoord S P₂ 0 := by
    intro j
    fin_cases j
    · change barycentricCoord S P₁ 0 / barycentricCoord S P₁ 0 =
        barycentricCoord S P₂ 0 / barycentricCoord S P₂ 0
      rw [div_self (h01₁ 0).1, div_self (h01₂ 0).1]
    · have hr1 := S.faceOpposite_cevianRatio_cevianPoint hP₁ (fun i ↦ (h01₁ i).2)
        (hnorm₁ 3) (u := 0) (v := 1) (by decide)
      have hr2 := S.faceOpposite_cevianRatio_cevianPoint hP₂ (fun i ↦ (h01₂ i).2)
        (hnorm₂ 3) (u := 0) (v := 1) (by decide)
      rw [hcev 3] at hr1
      exact hr1.symm.trans hr2
    · have hr1 := S.faceOpposite_cevianRatio_cevianPoint hP₁ (fun i ↦ (h01₁ i).2)
        (hnorm₁ 3) (u := 0) (v := 2) (by decide)
      have hr2 := S.faceOpposite_cevianRatio_cevianPoint hP₂ (fun i ↦ (h01₂ i).2)
        (hnorm₂ 3) (u := 0) (v := 2) (by decide)
      rw [hcev 3] at hr1
      exact hr1.symm.trans hr2
    · have hr1 := S.faceOpposite_cevianRatio_cevianPoint hP₁ (fun i ↦ (h01₁ i).2)
        (hnorm₁ 2) (u := 0) (v := 2) (by decide)
      have hr2 := S.faceOpposite_cevianRatio_cevianPoint hP₂ (fun i ↦ (h01₂ i).2)
        (hnorm₂ 2) (u := 0) (v := 2) (by decide)
      rw [hcev 2] at hr1
      exact hr1.symm.trans hr2
  have h0_eq : barycentricCoord S P₁ 0 = barycentricCoord S P₂ 0 := by
    have hs1 := sum_barycentricCoord_eq_one S hP₁
    have hs2 := sum_barycentricCoord_eq_one S hP₂
    have hsum_div : ∑ j : Fin 4, barycentricCoord S P₁ j / barycentricCoord S P₁ 0 =
        ∑ j : Fin 4, barycentricCoord S P₂ j / barycentricCoord S P₂ 0 :=
      Finset.sum_congr rfl fun j _ ↦ hratio_eq j
    rw [← Finset.sum_div, ← Finset.sum_div, hs1, hs2, one_div, one_div, inv_inj] at hsum_div
    exact hsum_div
  have hcoord_eq : barycentricCoord S P₁ = barycentricCoord S P₂ := by
    ext j
    have hj := hratio_eq j
    rw [h0_eq] at hj
    exact (div_left_inj₀ (h01₂ 0).1).mp hj
  rw [← affineCombination_barycentricCoord S hP₁,
    ← affineCombination_barycentricCoord S hP₂, hcoord_eq]

/-- Weighted projective 3D Ceva / cevian concurrency theorem: for normal face cevians
`Q : Fin 4 → P`, there exists a unique point `P₀` with `cevianPoint S P₀ i = Q i` for all `i` iff
there exist nonzero projective weights `w : Fin 4 → ℝ` with `∑ j, w j ≠ 0` and
`∀ i, ∑ r : Fin 3, w (i.succAbove r) ≠ 0` realizing the face barycentric coordinates of `Q i`. -/
theorem cevianConcurrency_iff_exists_weights (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i)) :
    (∃! P₀ : P,
      P₀ ∈ affineSpan ℝ (Set.range S.points) ∧
        (∀ i : Fin 4, barycentricCoord S P₀ i ≠ 0 ∧ barycentricCoord S P₀ i ≠ 1) ∧
        (∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₀ i)) ∧
        (∀ i : Fin 4, cevianPoint S P₀ i = Q i)) ↔
      ∃ w : Fin 4 → ℝ,
        (∀ j : Fin 4, w j ≠ 0) ∧
        (∑ j : Fin 4, w j ≠ 0) ∧
        (∀ i : Fin 4, ∑ r : Fin 3, w (i.succAbove r) ≠ 0) ∧
        (∀ (i : Fin 4) (m : Fin 3),
          barycentricCoord (S.faceOpposite i) (Q i) m =
            w (i.succAbove m) / ∑ r : Fin 3, w (i.succAbove r)) := by
  constructor
  · rintro ⟨P₀, ⟨hP₀, h01, hnorm, hcev⟩, _⟩
    have hshared : S.SharedEdgeCevianRatios Q := by
      have hs := S.sharedEdgeCevianRatios_cevianPoint hP₀ (fun i ↦ (h01 i).2) hnorm
      rwa [show cevianPoint S P₀ = Q from funext hcev] at hs
    let w := projectiveWeightsOfCevians S Q
    have hw0 := projectiveWeightsOfCevians_ne_zero S hQ
    obtain ⟨hw_face, hQ_coord⟩ :=
      faceBarycentric_eq_weights_of_cevianRatio_eq_div S hQ hw0
        (fun i {u v} huv ↦ cevianRatio_eq_projectiveWeights_div S hQ hshared i huv)
    have hnot_par : ¬ ∀ i j : Fin 4, line[ℝ, S.points i, Q i] ∥ line[ℝ, S.points j, Q j] := by
      intro hall
      have hmemP₀ : ∀ i : Fin 4, P₀ ∈ line[ℝ, S.points i, Q i] := by
        intro i
        rw [← hcev i]
        exact S.mem_line_point_cevianPoint_of_ne hP₀ (h01 i).2
      have hline_eq : ∀ i : Fin 4, line[ℝ, S.points i, Q i] = line[ℝ, S.points 0, Q 0] := by
        intro i
        ext x
        have hmem_iff : ∀ y, y ∈ line[ℝ, S.points 0, Q 0] ↔
          y -ᵥ P₀ ∈ (line[ℝ, S.points 0, Q 0]).direction :=
          fun y ↦ (AffineSubspace.vsub_right_mem_direction_iff_mem (hmemP₀ 0) y).symm
        have hmem_iff_i : ∀ y, y ∈ line[ℝ, S.points i, Q i] ↔
            y -ᵥ P₀ ∈ (line[ℝ, S.points i, Q i]).direction :=
          fun y ↦ (AffineSubspace.vsub_right_mem_direction_iff_mem (hmemP₀ i) y).symm
        rw [hmem_iff, hmem_iff_i, (hall i 0).direction_eq]
      have hv_mem : ∀ i : Fin 4, S.points i ∈ line[ℝ, S.points 0, Q 0] := by
        intro i
        rw [← hline_eq i]
        exact left_mem_affineSpan_pair ℝ (S.points i) (Q i)
      have hv0 : S.points 0 ∈ line[ℝ, S.points 0, Q 0] := hv_mem 0
      have hv1 : S.points 1 ∈ line[ℝ, S.points 0, Q 0] := hv_mem 1
      have hv2 : S.points 2 ∈ line[ℝ, S.points 0, Q 0] := hv_mem 2
      have hne01 : S.points 0 ≠ S.points 1 := S.independent.injective.ne (by decide)
      have hsub12 : S.points 2 -ᵥ S.points 0 ∈
          Submodule.span ℝ ({S.points 1 -ᵥ S.points 0} : Set V) := by
        have hline01 : line[ℝ, S.points 0, S.points 1] = line[ℝ, S.points 0, Q 0] := by
          refine le_antisymm (affineSpan_pair_le_of_mem_of_mem hv0 hv1) ?_
          have hcol : Collinear ℝ ({S.points 0, Q 0, S.points 1} : Set P) :=
            (collinear_insert_of_mem_affineSpan_pair hv1).subset (by grind)
          have hQ0_mem : Q 0 ∈ line[ℝ, S.points 0, S.points 1] :=
            hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne01
          exact affineSpan_pair_le_of_mem_of_mem
            (left_mem_affineSpan_pair ℝ (S.points 0) (S.points 1)) hQ0_mem
        have hv2' : S.points 2 ∈ line[ℝ, S.points 0, S.points 1] := by rwa [hline01]
        obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hv2'
        refine Submodule.mem_span_singleton.mpr ⟨t, ?_⟩
        rw [← ht, AffineMap.lineMap_vsub_left]
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub12
      let c : Fin 4 → ℝ := ![-1 + t, -t, 1, 0]
      have hc_sum : ∑ j : Fin 4, c j = 0 := by
        rw [Fin.sum_univ_four]
        simp [c]
      have hc_vec : ∑ j : Fin 4, c j • (S.points j -ᵥ S.points 0) = 0 := by
        rw [Fin.sum_univ_four]
        change (-1 + t) • (S.points 0 -ᵥ S.points 0) +
            (-t) • (S.points 1 -ᵥ S.points 0) +
            (1 : ℝ) • (S.points 2 -ᵥ S.points 0) +
            (0 : ℝ) • (S.points 3 -ᵥ S.points 0) = 0
        rw [vsub_self, smul_zero, zero_add, zero_smul, add_zero, one_smul, ← ht, neg_smul,
          neg_add_cancel]
      have hc2 := S.eq_zero_of_sum_smul_vsub_eq_zero hc_sum hc_vec 2
      simp [c] at hc2
    have hw_tot := (not_all_parallel_iff_sum_weights_ne_zero S hQ hw0 hw_face hQ_coord).mp hnot_par
    exact ⟨w, hw0, hw_tot, hw_face, hQ_coord⟩
  · rintro ⟨w, hw0, hw_tot, hw_face, hQ_coord⟩
    obtain ⟨hP₀_span, hP₀_coord, hi1, hQ_eq, _⟩ :=
      S.cevianPoint_eq_of_weighted_barycentric hw_tot hw_face
        (fun i ↦ (hQ i).mem_affineSpan) hQ_coord
    set P₀ := Finset.univ.affineCombination ℝ S.points (fun j ↦ w j / ∑ k : Fin 4, w k)
    have hi0 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 0 := by
      intro i
      rw [hP₀_coord i]
      exact div_ne_zero (hw0 i) hw_tot
    have hnorm : ∀ i : Fin 4,
        Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₀ i) := by
      intro i
      rw [← hQ_eq i]
      exact hQ i
    refine ⟨P₀, ⟨hP₀_span, fun i ↦ ⟨hi0 i, hi1 i⟩, hnorm, fun i ↦ (hQ_eq i).symm⟩, ?_⟩
    rintro P' ⟨hP'_span, hP'_01, hP'_norm, hP'_cev⟩
    exact S.eq_of_cevianPoint_eq hP'_span hP₀_span hP'_01 (fun i ↦ ⟨hi0 i, hi1 i⟩) hP'_norm
      (fun i ↦ (hP'_cev i).trans (hQ_eq i))

/-- 3D Ceva / cevian concurrency theorem in cevian-ratio form: for normal face cevians
`Q : Fin 4 → P` on the opposite faces of a tetrahedron `S`, there exists a unique point `P₀` with
`cevianPoint S P₀ i = Q i` for all `i` iff all four face Ceva products equal `1`, the six
shared-edge cevian ratios agree across adjacent faces, and the four vertex-to-face lines
`line[ℝ, S.points i, Q i]` are not all mutually parallel. -/
theorem cevianConcurrency_iff_sharedEdgeCevianRatios (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i)) :
    (∃! P₀ : P,
      P₀ ∈ affineSpan ℝ (Set.range S.points) ∧
        (∀ i : Fin 4, barycentricCoord S P₀ i ≠ 0 ∧ barycentricCoord S P₀ i ≠ 1) ∧
        (∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (cevianPoint S P₀ i)) ∧
        (∀ i : Fin 4, cevianPoint S P₀ i = Q i)) ↔
      (∀ i : Fin 4,
        Triangle.cevianRatio (S.faceOpposite i) (Q i) 0 1 *
          Triangle.cevianRatio (S.faceOpposite i) (Q i) 1 2 *
          Triangle.cevianRatio (S.faceOpposite i) (Q i) 2 0 = 1) ∧
      S.SharedEdgeCevianRatios Q ∧
      ¬ ∀ i j : Fin 4, line[ℝ, S.points i, Q i] ∥ line[ℝ, S.points j, Q j] := by
  rw [S.cevianConcurrency_iff_exists_weights hQ]
  constructor
  · rintro ⟨w, hw0, hw_tot, hw_face, hQ_coord⟩
    refine ⟨fun i ↦ Triangle.cevianRatio_mul_cyc (hQ i), ?_,
      (not_all_parallel_iff_sum_weights_ne_zero S hQ hw0 hw_face hQ_coord).mpr hw_tot⟩
    intro i₁ i₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hu hv
    rw [S.cevianRatio_eq_weight_div hw_face hQ hQ_coord i₁ huv₁,
      S.cevianRatio_eq_weight_div hw_face hQ hQ_coord i₂ huv₂, hu, hv]
  · rintro ⟨_, hshared, hnot_par⟩
    let w := projectiveWeightsOfCevians S Q
    have hw0 := projectiveWeightsOfCevians_ne_zero S hQ
    obtain ⟨hw_face, hQ_coord⟩ :=
      faceBarycentric_eq_weights_of_cevianRatio_eq_div S hQ hw0
        (fun i {u v} huv ↦ cevianRatio_eq_projectiveWeights_div S hQ hshared i huv)
    have hw_tot := (not_all_parallel_iff_sum_weights_ne_zero S hQ hw0 hw_face hQ_coord).mp hnot_par
    exact ⟨w, hw0, hw_tot, hw_face, hQ_coord⟩

/-- Any cevian concurrency center `P₀` lies in the intersection of all four cevian lines
`line[ℝ, S.points i, Q i]`. -/
theorem cevianConcurrency_mem_iInter_line (S : Simplex ℝ P 3) {Q : Fin 4 → P} {P₀ : P}
    (hP₀ : P₀ ∈ affineSpan ℝ (Set.range S.points))
    (hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1)
    (hcev : ∀ i : Fin 4, cevianPoint S P₀ i = Q i) :
    P₀ ∈ ⋂ i : Fin 4, (line[ℝ, S.points i, Q i] : Set P) := by
  rw [Set.mem_iInter]
  intro i
  rw [SetLike.mem_coe, ← hcev i]
  exact S.mem_line_point_cevianPoint_of_ne hP₀ (hi1 i)

/-- Uniqueness of a concurrency point on the four cevian lines `line[ℝ, S.points i, Q i]` among
points in `affineSpan ℝ (Set.range S.points)` with `barycentricCoord S P' i ≠ 1`. -/
theorem cevianConcurrency_unique_of_mem_iInter_line (S : Simplex ℝ P 3) {Q : Fin 4 → P}
    (hQ_mem : ∀ i : Fin 4, Q i ∈ affineSpan ℝ (Set.range (S.faceOpposite i).points))
    {P' : P} (hP' : P' ∈ affineSpan ℝ (Set.range S.points))
    (hi1 : ∀ i : Fin 4, barycentricCoord S P' i ≠ 1)
    (hline : P' ∈ ⋂ i : Fin 4, (line[ℝ, S.points i, Q i] : Set P)) :
    ∀ i : Fin 4, cevianPoint S P' i = Q i := by
  intro i
  have hmem : P' ∈ line[ℝ, S.points i, Q i] := Set.mem_iInter.mp hline i
  have hcol : Collinear ℝ ({S.points i, Q i, P'} : Set P) :=
    (collinear_insert_of_mem_affineSpan_pair hmem).subset (by grind)
  have hQ_line : Q i ∈ line[ℝ, S.points i, P'] := by
    have hne' : S.points i ≠ P' := (S.ne_point_of_barycentricCoord_ne_one (hi1 i)).symm
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne'
  exact (S.cevianPoint_unique_of_ne hP' (hi1 i) (hQ_mem i) hQ_line).symm

end CevianConcurrency

section Witnesses

/-- Concrete centroid witness on `EuclideanGeometry.regularTetrahedron` (`w = (1, 1, 1, 1)`):
all six shared-edge cevian ratios equal `1`, all four face Ceva products equal `1`, and the four
median lines concur uniquely at `regularTetrahedron.centroid`. -/
theorem regularTetrahedron_cevianConcurrency_witness_centroid :
    let S := EuclideanGeometry.regularTetrahedron
    let P₀ := S.centroid
    let Q := fun i : Fin 4 ↦ cevianPoint S P₀ i
    P₀ ∈ S.interior ∧
      (∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i)) ∧
      S.SharedEdgeCevianRatios Q ∧
      (∀ i : Fin 4,
        Triangle.cevianRatio (S.faceOpposite i) (Q i) 0 1 *
          Triangle.cevianRatio (S.faceOpposite i) (Q i) 1 2 *
          Triangle.cevianRatio (S.faceOpposite i) (Q i) 2 0 = 1) ∧
      (¬ ∀ i j : Fin 4, line[ℝ, S.points i, Q i] ∥ line[ℝ, S.points j, Q j]) ∧
      P₀ ∈ ⋂ i : Fin 4, (line[ℝ, S.points i, Q i] : Set _) := by
  intro S P₀ Q
  have hcent_eq : P₀ = Finset.univ.affineCombination ℝ S.points (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) := by
    rw [show P₀ = S.centroid from rfl, S.centroid_eq_affineCombination]
    congr 1
    ext j
    simp [Finset.centroidWeights]
  have hsum4 : ∑ _ : Fin 4, (1 / 4 : ℝ) = 1 := by
    rw [Fin.sum_univ_four]
    norm_num
  have hcent : P₀ ∈ S.interior := by
    rw [hcent_eq, S.affineCombination_mem_interior_iff hsum4]
    intro _
    exact ⟨by norm_num, by norm_num⟩
  have hspan : P₀ ∈ affineSpan ℝ (Set.range S.points) :=
    S.closedInterior_subset_affineSpan (S.interior_subset_closedInterior hcent)
  have hi0 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 0 :=
    fun i ↦ (barycentricCoord_pos_of_mem_interior S hcent i).ne'
  have hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1 :=
    fun i ↦ (barycentricCoord_lt_one_of_mem_interior S hcent i).ne
  have hnorm : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i) :=
    fun i ↦ S.isNormalCevian_cevianPoint_of_mem_interior hcent i
  have hshared : S.SharedEdgeCevianRatios Q :=
    S.sharedEdgeCevianRatios_cevianPoint hspan hi1 hnorm
  have hconc := (S.cevianConcurrency_iff_sharedEdgeCevianRatios hnorm).mp
    ⟨P₀, ⟨hspan, fun i ↦ ⟨hi0 i, hi1 i⟩, hnorm, fun _ ↦ rfl⟩,
      fun P' ⟨hP', h01', hnorm', hcev⟩ ↦
        S.eq_of_cevianPoint_eq hP' hspan h01' (fun i ↦ ⟨hi0 i, hi1 i⟩) hnorm' hcev⟩
  refine ⟨hcent, hnorm, hshared, hconc.1, hconc.2.2,
    S.cevianConcurrency_mem_iInter_line hspan hi1 fun _ ↦ rfl⟩

/-- Concrete asymmetric weighted-cevian witness on `EuclideanGeometry.regularTetrahedron` with
weights `w = (1, 2, 3, 4)`: the six shared-edge cevian ratios match across adjacent faces,
the four face Ceva products equal `1`, and the four cevian lines concur uniquely at `P₀`. -/
theorem regularTetrahedron_cevianConcurrency_witness_weighted :
    let S := EuclideanGeometry.regularTetrahedron
    let w : Fin 4 → ℝ := ![1, 2, 3, 4]
    let P₀ := Finset.univ.affineCombination ℝ S.points (fun j ↦ w j / ∑ k : Fin 4, w k)
    let Q := fun i : Fin 4 ↦ cevianPoint S P₀ i
    P₀ ∈ S.interior ∧
      (∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i)) ∧
      S.SharedEdgeCevianRatios Q ∧
      Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 1 = 2 ∧
      Triangle.cevianRatio (S.faceOpposite 3) (Q 3) 0 2 = 3 ∧
      Triangle.cevianRatio (S.faceOpposite 2) (Q 2) 0 2 = 4 ∧
      (¬ ∀ i j : Fin 4, line[ℝ, S.points i, Q i] ∥ line[ℝ, S.points j, Q j]) ∧
      P₀ ∈ ⋂ i : Fin 4, (line[ℝ, S.points i, Q i] : Set _) := by
  intro S w P₀ Q
  have hw_tot : ∑ k : Fin 4, w k = 10 := by
    rw [Fin.sum_univ_four]
    norm_num [w]
  have hw_sum : ∑ j : Fin 4, w j / ∑ k : Fin 4, w k = 1 := by
    rw [← Finset.sum_div, hw_tot]
    norm_num
  have hspan : P₀ ∈ affineSpan ℝ (Set.range S.points) :=
    affineCombination_mem_affineSpan hw_sum S.points
  have hcoord : ∀ j : Fin 4, barycentricCoord S P₀ j = w j / 10 := by
    intro j
    exact (congrFun (barycentricCoord_affineCombination S hw_sum) j).trans (by rw [hw_tot])
  have hint : P₀ ∈ S.interior := by
    rw [show P₀ = Finset.univ.affineCombination ℝ S.points (fun j ↦ w j / ∑ k : Fin 4,
      w k) from rfl,
      S.affineCombination_mem_interior_iff hw_sum]
    intro j
    rw [hw_tot]
    fin_cases j <;> norm_num [w]
  have hi0 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 0 :=
    fun i ↦ (barycentricCoord_pos_of_mem_interior S hint i).ne'
  have hi1 : ∀ i : Fin 4, barycentricCoord S P₀ i ≠ 1 :=
    fun i ↦ (barycentricCoord_lt_one_of_mem_interior S hint i).ne
  have hnorm : ∀ i : Fin 4, Triangle.IsNormalCevian (S.faceOpposite i) (Q i) :=
    fun i ↦ S.isNormalCevian_cevianPoint_of_mem_interior hint i
  have hshared : S.SharedEdgeCevianRatios Q :=
    S.sharedEdgeCevianRatios_cevianPoint hspan hi1 hnorm
  have hconc := (S.cevianConcurrency_iff_sharedEdgeCevianRatios hnorm).mp
    ⟨P₀, ⟨hspan, fun i ↦ ⟨hi0 i, hi1 i⟩, hnorm, fun _ ↦ rfl⟩,
      fun P' ⟨hP', h01', hnorm', hcev⟩ ↦
        S.eq_of_cevianPoint_eq hP' hspan h01' (fun i ↦ ⟨hi0 i, hi1 i⟩) hnorm' hcev⟩
  refine ⟨hint, hnorm, hshared, ?_, ?_, ?_, hconc.2.2,
    S.cevianConcurrency_mem_iInter_line hspan hi1 fun _ ↦ rfl⟩
  · rw [S.faceOpposite_cevianRatio_cevianPoint hspan hi1 (hnorm 3) (u := 0) (v := 1) (by decide),
      hcoord, hcoord]
    have hs1 : ((3 : Fin 4).succAbove 1) = 1 := by decide
    have hs0 : ((3 : Fin 4).succAbove 0) = 0 := by decide
    rw [hs1, hs0]
    norm_num [w]
  · rw [S.faceOpposite_cevianRatio_cevianPoint hspan hi1 (hnorm 3) (u := 0) (v := 2) (by decide),
      hcoord, hcoord]
    have hs2 : ((3 : Fin 4).succAbove 2) = 2 := by decide
    have hs0 : ((3 : Fin 4).succAbove 0) = 0 := by decide
    rw [hs2, hs0]
    norm_num [w]
  · rw [S.faceOpposite_cevianRatio_cevianPoint hspan hi1 (hnorm 2) (u := 0) (v := 2) (by decide),
      hcoord, hcoord]
    have hs2 : ((2 : Fin 4).succAbove 2) = 3 := by decide
    have hs0 : ((2 : Fin 4).succAbove 0) = 0 := by decide
    rw [hs2, hs0]
    norm_num [w]

end Witnesses

end Affine.Simplex
