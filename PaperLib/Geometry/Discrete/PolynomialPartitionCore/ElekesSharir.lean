module

public import PaperLib.Geometry.Euclidean.DistanceSet.Energy
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Elekes–Sharir Center-of-Rotation Correspondence and Distance-Energy Reduction

Develops the Elekes–Sharir correspondence between planar distance quadruples in
`EuclideanSpace ℝ (Fin 2)` and line–line incidences in `Fin 3 → ℝ`, proves exact incidence bounds
for `elekesSharirLines P` (through a point, inside a plane, meeting three skew lines, and inside a
doubly ruled surface), and derives the Cauchy–Schwarz distinct-distance reduction under standard
Lean axioms.

## Main declarations

- `PaperLib.PlanarIncidence.PolynomialPartitionCore.elekesSharirLine` and
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.elekesSharirLines`: the Elekes–Sharir line
  family in `Fin 3 → ℝ`, with `elekesSharirLine_def`, `mem_elekesSharirLine_iff`,
  `elekesSharirLine_nonempty`, `finrank_direction_elekesSharirLine`, `elekesSharirLine_injective`,
  `elekesSharirLines_def`, `elekesSharirLines_empty`, `elekesSharirLines_singleton`,
  `mem_elekesSharirLines_iff`, and `card_elekesSharirLines`.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.inter_elekesSharirLine_nonempty_iff` and
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.unique_inter_elekesSharirLine`:
  exact equivalence between distance quadruples and `3D` line intersections.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.card_elekesSharirLines_through_point_le`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.card_elekesSharirLines_subset_plane_le`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.card_elekesSharirLines_meet_three_skew_le`, and
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.card_elekesSharirLines_subset_doublyRuled_le`:
  richness and geometric incidence upper bounds on `elekesSharirLines P`.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.lineDegree`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.intersectionPoints`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.richPointCount`, and
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.exactRichPointCount`: point-degree and
  rich-point counters with `_def`, `_empty`, `_singleton`, `_zero`, `_one`,
  `mem_intersectionPoints_iff`, and `richPointCount_eq_ncard`.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.distanceEnergy_le_cube_add_richPoints`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.card_distinctDistances_ge_of_energy_bound`, and
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.card_offDiag_distImage_ge_of_energy_bound`.
-/
public section
namespace PaperLib.PlanarIncidence.PolynomialPartitionCore
open Finset
/-! ### 1. Elekes–Sharir Center-of-Rotation Line Correspondence -/
section LineDefinitions
/-- The Elekes–Sharir line in `Fin 3 → ℝ` associated to two planar points
`p q : EuclideanSpace ℝ (Fin 2)`, whose point `(c₀, c₁, z)` encodes the planar rigid motion
sending `p` to `q` with Cayley parameter `z = cot (θ / 2)`. -/
def elekesSharirLine (p q : EuclideanSpace ℝ (Fin 2)) : AffineSubspace ℝ (Fin 3 → ℝ) where
  carrier := {x : Fin 3 → ℝ | x 0 = (p 0 + q 0) / 2 - (x 2 / 2) * (q 1 - p 1) ∧
    x 1 = (p 1 + q 1) / 2 + (x 2 / 2) * (q 0 - p 0)}
  smul_vsub_vadd_mem' t x y w hx hy hw := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul] at hx hy hw ⊢
    constructor <;> [rw [hx.1, hy.1, hw.1]; rw [hx.2, hy.2, hw.2]] <;> ring

/-- Definitional expansion of `elekesSharirLine`. -/
theorem elekesSharirLine_def (p q : EuclideanSpace ℝ (Fin 2)) :
    (elekesSharirLine p q : Set (Fin 3 → ℝ)) =
      {x : Fin 3 → ℝ | x 0 = (p 0 + q 0) / 2 - (x 2 / 2) * (q 1 - p 1) ∧
        x 1 = (p 1 + q 1) / 2 + (x 2 / 2) * (q 0 - p 0)} := by unfold elekesSharirLine; rfl

/-- Membership characterization for `elekesSharirLine p q`. -/
theorem mem_elekesSharirLine_iff {p q : EuclideanSpace ℝ (Fin 2)} {x : Fin 3 → ℝ} :
    x ∈ elekesSharirLine p q ↔
      x 0 = (p 0 + q 0) / 2 - (x 2 / 2) * (q 1 - p 1) ∧
        x 1 = (p 1 + q 1) / 2 + (x 2 / 2) * (q 0 - p 0) := by
  unfold elekesSharirLine; exact Iff.rfl

private noncomputable def elekesSharirMidPt (p q : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![(p 0 + q 0) / 2, (p 1 + q 1) / 2, 0]

private lemma elekesSharirMidPt_mem (p q : EuclideanSpace ℝ (Fin 2)) :
    elekesSharirMidPt p q ∈ elekesSharirLine p q := by
  simp [elekesSharirMidPt, mem_elekesSharirLine_iff]

private lemma elekesSharirTwoPt_mem (p q : EuclideanSpace ℝ (Fin 2)) :
    (![(p 0 + q 0) / 2 - (q 1 - p 1), (p 1 + q 1) / 2 + (q 0 - p 0), 2] : Fin 3 → ℝ) ∈
      elekesSharirLine p q := by
  rw [mem_elekesSharirLine_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; constructor <;> ring

private lemma r2_ext_eq {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := PiLp.ext fun i ↦ by fin_cases i <;> assumption

/-- Every Elekes–Sharir line `elekesSharirLine p q` is nonempty as a subset of `Fin 3 → ℝ`. -/
@[simp]
theorem elekesSharirLine_nonempty (p q : EuclideanSpace ℝ (Fin 2)) :
    (elekesSharirLine p q : Set (Fin 3 → ℝ)).Nonempty :=
  ⟨elekesSharirMidPt p q, elekesSharirMidPt_mem p q⟩

/-- Every `elekesSharirLine p q` has one-dimensional direction in `Fin 3 → ℝ`. -/
theorem finrank_direction_elekesSharirLine (p q : EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (elekesSharirLine p q).direction = 1 := by
  let dir : Fin 3 → ℝ := ![-(q 1 - p 1) / 2, (q 0 - p 0) / 2, 1]
  have hdir : (elekesSharirLine p q).direction = Submodule.span ℝ {dir} := by
    ext v; rw [← vadd_vsub v (elekesSharirMidPt p q),
      AffineSubspace.vsub_right_mem_direction_iff_mem (elekesSharirMidPt_mem p q)]
    simp only [vadd_eq_add, mem_elekesSharirLine_iff, Pi.add_apply, elekesSharirMidPt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Submodule.mem_span_singleton,
      vsub_eq_sub, add_sub_cancel_right]
    refine ⟨fun ⟨hv0, hv1⟩ ↦ ⟨v 2, funext fun i ↦ ?_⟩, fun ⟨t, hvt⟩ ↦ ?_⟩
    · fin_cases i <;>
        [change v 2 * (-(q 1 - p 1) / 2) = v 0;
          change v 2 * ((q 0 - p 0) / 2) = v 1; change v 2 * (1 : ℝ) = v 2] <;> linarith
    · have h0 := congrFun hvt 0; have h1 := congrFun hvt 1; have h2 := congrFun hvt 2
      simp only [Pi.smul_apply, smul_eq_mul, dir, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one] at h0 h1 h2
      rw [← h0, ← h1, ← h2]; constructor <;> ring
  rw [hdir, finrank_span_singleton (fun h ↦ by have h2 := congrFun h 2; simp [dir] at h2)]

/-- The assignment `(p, q) ↦ elekesSharirLine p q` is injective on `ℝ² × ℝ²`. -/
theorem elekesSharirLine_injective :
    Function.Injective (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      elekesSharirLine pq.1 pq.2) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h; dsimp only at h
  have hmid : elekesSharirMidPt p₁ q₁ ∈ elekesSharirLine p₂ q₂ := h ▸ elekesSharirMidPt_mem p₁ q₁
  have hpt1 : (![(p₁ 0 + q₁ 0) / 2 - (q₁ 1 - p₁ 1),
      (p₁ 1 + q₁ 1) / 2 + (q₁ 0 - p₁ 0), 2] : Fin 3 → ℝ) ∈ elekesSharirLine p₂ q₂ :=
    h ▸ elekesSharirTwoPt_mem p₁ q₁
  rw [mem_elekesSharirLine_iff] at hmid hpt1
  simp only [elekesSharirMidPt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hmid hpt1
  exact Prod.ext (r2_ext_eq (by linarith [hmid.1, hpt1.1]) (by linarith [hmid.2, hpt1.2]))
    (r2_ext_eq (by linarith [hmid.2, hpt1.2]) (by linarith [hmid.1, hpt1.1]))

/-- The finite set of all `|P|^2` Elekes–Sharir lines determined by ordered pairs
`(p, q) ∈ P ×ˢ P`. -/
noncomputable def elekesSharirLines (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := by
  classical exact (P ×ˢ P).image fun pq ↦ elekesSharirLine pq.1 pq.2

/-- Definitional expansion of `elekesSharirLines`. -/
theorem elekesSharirLines_def (P : Finset (EuclideanSpace ℝ (Fin 2)))
    [DecidableEq (AffineSubspace ℝ (Fin 3 → ℝ))] :
    elekesSharirLines P = (P ×ˢ P).image fun pq ↦ elekesSharirLine pq.1 pq.2 := by
  unfold elekesSharirLines; ext ℓ; simp

/-- The empty planar point set determines no Elekes–Sharir lines. -/
@[simp, grind =]
theorem elekesSharirLines_empty :
    elekesSharirLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  classical simp [elekesSharirLines_def]

/-- A singleton planar point set `{p}` determines the singleton family `{elekesSharirLine p p}`. -/
@[simp, grind =]
theorem elekesSharirLines_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    elekesSharirLines ({p} : Finset (EuclideanSpace ℝ (Fin 2))) = {elekesSharirLine p p} := by
  classical simp [elekesSharirLines_def]

/-- Membership characterization for `elekesSharirLines P`. -/
theorem mem_elekesSharirLines_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} :
    ℓ ∈ elekesSharirLines P ↔ ∃ p ∈ P, ∃ q ∈ P, elekesSharirLine p q = ℓ := by
  classical simp only [elekesSharirLines_def, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨p, q, ⟨hp, hq⟩, hℓ⟩ ↦ ⟨p, hp, q, hq, hℓ⟩,
    fun ⟨p, hp, q, hq, hℓ⟩ ↦ ⟨p, q, ⟨hp, hq⟩, hℓ⟩⟩

/-- Every `P` of cardinality `|P|` generates exactly `|P|^2` distinct Elekes–Sharir lines. -/
theorem card_elekesSharirLines (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (elekesSharirLines P).card = P.card ^ 2 := by
  classical
  rw [elekesSharirLines_def, card_image_of_injective _ elekesSharirLine_injective, card_product, sq]
end LineDefinitions
/-! ### 2. Exact Equivalence Between Distance Quadruples and 3D Line Intersections -/
section QuadrupleCorrespondence
private lemma dist_sq_r2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]

private lemma mem_inter_elekesSharirLine_iff (p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2))
    (x : Fin 3 → ℝ) :
    (x ∈ elekesSharirLine p₁ q₁ ∧ x ∈ elekesSharirLine p₂ q₂) ↔
      (x 0 = (p₁ 0 + q₁ 0) / 2 - (x 2 / 2) * (q₁ 1 - p₁ 1) ∧
        x 1 = (p₁ 1 + q₁ 1) / 2 + (x 2 / 2) * (q₁ 0 - p₁ 0)) ∧
      ((p₂ 0 - p₁ 0) - (q₂ 0 - q₁ 0)) * x 2 = (p₂ 1 - p₁ 1) + (q₂ 1 - q₁ 1) ∧
      ((p₂ 1 - p₁ 1) - (q₂ 1 - q₁ 1)) * x 2 = -((p₂ 0 - p₁ 0) + (q₂ 0 - q₁ 0)) := by
  simp only [mem_elekesSharirLine_iff]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨a, b⟩, by linear_combination -2 * (b - d),
    by linear_combination 2 * (a - c)⟩, fun ⟨⟨a, b⟩, e1, e0⟩ ↦
      ⟨⟨a, b⟩, by linear_combination a - e0 / 2, by linear_combination b + e1 / 2⟩⟩

private lemma elekesSharir_inter_implies_dist_eq {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    {x : Fin 3 → ℝ} (hx₁ : x ∈ elekesSharirLine p₁ q₁) (hx₂ : x ∈ elekesSharirLine p₂ q₂) :
    dist p₁ p₂ = dist q₁ q₂ ∧ (p₂ - p₁ ≠ q₂ - q₁ ∨ (p₁ = p₂ ∧ q₁ = q₂)) := by
  rcases (mem_inter_elekesSharirLine_iff p₁ q₁ p₂ q₂ x).mp ⟨hx₁, hx₂⟩ with ⟨_, heq1, heq0⟩
  set u₀ := p₂ 0 - p₁ 0; set u₁ := p₂ 1 - p₁ 1; set v₀ := q₂ 0 - q₁ 0; set v₁ := q₂ 1 - q₁ 1
  refine ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp <| by
    rw [dist_sq_r2, dist_sq_r2]; linear_combination -(u₁ - v₁) * heq1 + (u₀ - v₀) * heq0, ?_⟩
  by_cases huv : p₂ - p₁ = q₂ - q₁
  · right
    have hu0 : u₀ = v₀ := by simpa [u₀, v₀] using congrArg (fun w : _ ↦ w 0) huv
    have hu1 : u₁ = v₁ := by simpa [u₁, v₁] using congrArg (fun w : _ ↦ w 1) huv
    have hz0 : (u₁ - v₁) * x 2 = 0 := by rw [sub_eq_zero.mpr hu1, zero_mul]
    have hz1 : (u₀ - v₀) * x 2 = 0 := by rw [sub_eq_zero.mpr hu0, zero_mul]
    exact ⟨r2_ext_eq (by linarith [hu0, heq0, hz0]) (by linarith [hu1, heq1, hz1]),
      r2_ext_eq (by linarith [hu0, heq0, hz0]) (by linarith [hu1, heq1, hz1])⟩
  · exact Or.inl huv

/-- **Exact equivalence between planar distance quadruples and 3D line intersections**:
`elekesSharirLine p₁ q₁` and `elekesSharirLine p₂ q₂` intersect in `Fin 3 → ℝ` if and only if
`dist p₁ p₂ = dist q₁ q₂` and `(p₁, q₁) → (p₂, q₂)` is not a non-trivial translation
(`p₂ - p₁ ≠ q₂ - q₁` or `p₁ = p₂ ∧ q₁ = q₂`). -/
theorem inter_elekesSharirLine_nonempty_iff (p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)) :
    ((elekesSharirLine p₁ q₁ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₂ q₂).Nonempty ↔
      dist p₁ p₂ = dist q₁ q₂ ∧ (p₂ - p₁ ≠ q₂ - q₁ ∨ (p₁ = p₂ ∧ q₁ = q₂)) := by
  refine ⟨fun ⟨x, hx₁, hx₂⟩ ↦ elekesSharir_inter_implies_dist_eq hx₁ hx₂, ?_⟩
  rintro ⟨hdist, huv | ⟨rfl, rfl⟩⟩
  · set u₀ := p₂ 0 - p₁ 0; set u₁ := p₂ 1 - p₁ 1; set v₀ := q₂ 0 - q₁ 0; set v₁ := q₂ 1 - q₁ 1
    have hdist_sq : u₀ ^ 2 + u₁ ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
      have hsq : dist p₁ p₂ ^ 2 = dist q₁ q₂ ^ 2 := by rw [hdist]
      rw [dist_sq_r2, dist_sq_r2] at hsq; linear_combination hsq
    have hden : (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 ≠ 0 := fun hz ↦ huv <| r2_ext_eq
      (by change p₂ 0 - p₁ 0 = q₂ 0 - q₁ 0; nlinarith [sq_nonneg (u₀ - v₀), sq_nonneg (u₁ - v₁)])
      (by change p₂ 1 - p₁ 1 = q₂ 1 - q₁ 1; nlinarith [sq_nonneg (u₀ - v₀), sq_nonneg (u₁ - v₁)])
    let z := ((u₀ - v₀) * (u₁ + v₁) - (u₁ - v₁) * (u₀ + v₀)) / ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2)
    refine ⟨![(p₁ 0 + q₁ 0) / 2 - (z / 2) * (q₁ 1 - p₁ 1),
      (p₁ 1 + q₁ 1) / 2 + (z / 2) * (q₁ 0 - p₁ 0), z], ?_⟩
    rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, mem_inter_elekesSharirLine_iff]
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · change (u₀ - v₀) * z = u₁ + v₁
      dsimp [z]; rw [mul_div_assoc', div_eq_iff hden]; linear_combination -(u₁ - v₁) * hdist_sq
    · change (u₁ - v₁) * z = -(u₀ + v₀)
      dsimp [z]; rw [mul_div_assoc', div_eq_iff hden]; linear_combination (u₀ - v₀) * hdist_sq
  · exact ⟨elekesSharirMidPt p₁ q₁, elekesSharirMidPt_mem p₁ q₁, elekesSharirMidPt_mem p₁ q₁⟩

/-- **Unique 3D intersection of non-translation Elekes–Sharir pairs**: whenever
`dist p₁ p₂ = dist q₁ q₂` and `p₂ - p₁ ≠ q₂ - q₁`, the lines `elekesSharirLine p₁ q₁` and
`elekesSharirLine p₂ q₂` intersect in a unique point of `Fin 3 → ℝ`. -/
theorem unique_inter_elekesSharirLine {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hdist : dist p₁ p₂ = dist q₁ q₂) (huv : p₂ - p₁ ≠ q₂ - q₁) :
    ∃! x : Fin 3 → ℝ, x ∈ elekesSharirLine p₁ q₁ ∧ x ∈ elekesSharirLine p₂ q₂ := by
  obtain ⟨x₀, hx₀⟩ := (inter_elekesSharirLine_nonempty_iff p₁ q₁ p₂ q₂).mpr ⟨hdist, Or.inl huv⟩
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  have h1 := (mem_inter_elekesSharirLine_iff p₁ q₁ p₂ q₂ x).mp hx
  have h0 := (mem_inter_elekesSharirLine_iff p₁ q₁ p₂ q₂ x₀).mp hx₀
  have hz : x 2 = x₀ 2 := by
    by_contra hne; have hdz := sub_ne_zero.mpr hne
    have h0' : (p₂ 0 - p₁ 0) - (q₂ 0 - q₁ 0) = 0 :=
      (mul_eq_zero.mp (by linear_combination h1.2.1 - h0.2.1)).resolve_right hdz
    have h1' : (p₂ 1 - p₁ 1) - (q₂ 1 - q₁ 1) = 0 :=
      (mul_eq_zero.mp (by linear_combination h1.2.2 - h0.2.2)).resolve_right hdz
    exact huv <| r2_ext_eq (by change p₂ 0 - p₁ 0 = q₂ 0 - q₁ 0; linarith)
      (by change p₂ 1 - p₁ 1 = q₂ 1 - q₁ 1; linarith)
  funext i; fin_cases i <;> [exact (h1.1.1.trans (hz ▸ h0.1.1.symm));
    exact (h1.1.2.trans (hz ▸ h0.1.2.symm)); exact hz]
end QuadrupleCorrespondence
/-! ### 3. Point-Richness, Plane, Skew-Lines, and Doubly-Ruled Incidence Bounds -/
section IncidenceBounds
private lemma cramer_r2_unique {a₀₀ a₀₁ a₁₀ a₁₁ b₀ b₁ : ℝ} (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu0 : a₀₀ * u 0 + a₀₁ * u 1 = b₀) (hu1 : a₁₀ * u 0 + a₁₁ * u 1 = b₁)
    (hv0 : a₀₀ * v 0 + a₀₁ * v 1 = b₀) (hv1 : a₁₀ * v 0 + a₁₁ * v 1 = b₁) : u = v := by
  have h0 : (a₀₀ * a₁₁ - a₀₁ * a₁₀) * (u 0 - v 0) = 0 := by
    linear_combination a₁₁ * (hu0 - hv0) - a₀₁ * (hu1 - hv1)
  have h1 : (a₀₀ * a₁₁ - a₀₁ * a₁₀) * (u 1 - v 1) = 0 := by
    linear_combination a₀₀ * (hu1 - hv1) - a₁₀ * (hu0 - hv0)
  exact r2_ext_eq (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet))

private lemma card_elekesSharir_le_mul {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hLP : L ⊆ elekesSharirLines P) (m : ℕ)
    (swap : Bool) (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (hmem : ∀ p q, elekesSharirLine p q ∈ L → R (if swap then q else p) (if swap then p else q))
    (hle : ∀ a ∈ P, ∀ [DecidablePred (R a)], (P.filter (R a)).card ≤ m) : L.card ≤ m * P.card := by
  classical
  let mk : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → AffineSubspace ℝ (Fin 3 → ℝ) :=
    fun a b ↦ if swap then elekesSharirLine b a else elekesSharirLine a b
  calc L.card ≤ (P.biUnion fun a ↦ (P.filter (R a)).image (mk a)).card :=
        card_le_card fun ℓ hℓ ↦ by
          obtain ⟨p, hpP, q, hqP, rfl⟩ := mem_elekesSharirLines_iff.mp (hLP hℓ)
          cases swap
          · exact mem_biUnion.mpr ⟨p, hpP, mem_image.mpr ⟨q, mem_filter.mpr ⟨hqP, hmem p q hℓ⟩,
            rfl⟩⟩
          · exact mem_biUnion.mpr ⟨q, hqP, mem_image.mpr ⟨p, mem_filter.mpr ⟨hpP, hmem p q hℓ⟩,
            rfl⟩⟩
    _ ≤ ∑ a ∈ P, ((P.filter (R a)).image (mk a)).card := card_biUnion_le
    _ ≤ ∑ _a ∈ P, m := sum_le_sum fun a ha ↦ card_image_le.trans (hle a ha)
    _ = m * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_elekesSharir_le_of_inj_left {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hLP : L ⊆ elekesSharirLines P)
    (huniq : ∀ p q₁ q₂, elekesSharirLine p q₁ ∈ L → elekesSharirLine p q₂ ∈ L → q₁ = q₂) :
    L.card ≤ P.card :=
  (card_elekesSharir_le_mul hLP 1 false (fun p q ↦ elekesSharirLine p q ∈ L) (fun _ _ h ↦ h)
    fun p _ _ ↦ card_le_one.mpr fun q₁ h₁ q₂ h₂ ↦
      huniq p q₁ q₂ (mem_filter.mp h₁).2 (mem_filter.mp h₂).2).trans_eq (one_mul _)

private lemma card_elekesSharir_le_of_inj_right {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hLP : L ⊆ elekesSharirLines P)
    (huniq : ∀ p₁ p₂ q, elekesSharirLine p₁ q ∈ L → elekesSharirLine p₂ q ∈ L → p₁ = p₂) :
    L.card ≤ P.card :=
  (card_elekesSharir_le_mul hLP 1 true (fun q p ↦ elekesSharirLine p q ∈ L) (fun _ _ h ↦ h)
    fun q _ _ ↦ card_le_one.mpr fun p₁ h₁ p₂ h₂ ↦
      huniq p₁ p₂ q (mem_filter.mp h₁).2 (mem_filter.mp h₂).2).trans_eq (one_mul _)

/-- For every point `x : Fin 3 → ℝ`, at most `|P|` lines of `elekesSharirLines P` pass through
`x`. -/
theorem card_elekesSharirLines_through_point_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : Fin 3 → ℝ) [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ x ∈ ℓ] :
    ((elekesSharirLines P).filter fun ℓ ↦ x ∈ ℓ).card ≤ P.card := by
  refine card_elekesSharir_le_of_inj_left (filter_subset _ _) fun p q₁ q₂ h₁ h₂ ↦ ?_
  have hx₁ := (mem_elekesSharirLine_iff).mp (mem_filter.mp h₁).2
  have hx₂ := (mem_elekesSharirLine_iff).mp (mem_filter.mp h₂).2
  exact cramer_r2_unique (by nlinarith [sq_nonneg (x 2)] : 1 * 1 - (-x 2) * (x 2) ≠ 0)
    (b₀ := 2 * x 0 - p 0 - x 2 * p 1) (b₁ := 2 * x 1 - p 1 + x 2 * p 0)
    (by linear_combination -2 * hx₁.1) (by linear_combination -2 * hx₁.2)
    (by linear_combination -2 * hx₂.1) (by linear_combination -2 * hx₂.2)

/-- Every affine plane `H : AffineSubspace ℝ (Fin 3 → ℝ)` with `Module.finrank ℝ H.direction = 2`
contains at most `|P|` lines of `elekesSharirLines P`. -/
theorem card_elekesSharirLines_subset_plane_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (H : AffineSubspace ℝ (Fin 3 → ℝ)) (hH : Module.finrank ℝ H.direction = 2)
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H] :
    ((elekesSharirLines P).filter fun ℓ ↦ ℓ ≤ H).card ≤ P.card := by
  classical
  obtain ⟨x₀, hx₀⟩ := (AffineSubspace.nonempty_iff_ne_bot H).mpr fun h ↦ by
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hH; omega
  obtain ⟨f, hf_ne, hHf⟩ := H.direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr fun h ↦ by
    have : Module.finrank ℝ H.direction = 3 := by rw [h, finrank_top, Module.finrank_fin_fun]
    omega)
  have hker_lt : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
    hf_ne (LinearMap.ext fun v ↦
      show f v = 0 by rw [← LinearMap.mem_ker, h]; exact Submodule.mem_top)
  have hker_dim : Module.finrank ℝ (LinearMap.ker f) ≤ 2 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hker_lt
    rw [finrank_top, Module.finrank_fin_fun] at hlt; omega
  let a := f ![1, 0, 0]; let b := f ![0, 1, 0]; let c := f ![0, 0, 1]
  have hf_eq : ∀ v : Fin 3 → ℝ, f v = a * v 0 + b * v 1 + c * v 2 := fun v ↦ by
    conv_lhs => rw [show v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] from
      funext fun i ↦ by fin_cases i <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, a, b, c]; ring
  have hmem_H : ∀ x, x ∈ H ↔ a * (x 0 - x₀ 0) + b * (x 1 - x₀ 1) + c * (x 2 - x₀ 2) = 0 :=
    fun x ↦ by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x,
      Submodule.eq_of_le_of_finrank_le hHf (by omega), LinearMap.mem_ker, hf_eq (x -ᵥ x₀)]; rfl
  let LH := (elekesSharirLines P).filter fun ℓ ↦ ℓ ≤ H
  by_cases hL_empty : LH = ∅
  · change LH.card ≤ P.card; rw [hL_empty, card_empty]; exact Nat.zero_le _
  · have hcoeff : ∀ p q, elekesSharirLine p q ≤ H →
        b * q 0 + (-a) * q 1 = b * p 0 - a * p 1 - 2 * c ∧
          a * q 0 + b * q 1 = 2 * (a * x₀ 0 + b * x₀ 1 + c * x₀ 2) - a * p 0 - b * p 1 :=
      fun p q hsub ↦ by
        have hmid := (hmem_H _).mp (hsub (elekesSharirMidPt_mem p q))
        have hpt1 := (hmem_H _).mp (hsub (elekesSharirTwoPt_mem p q))
        simp only [elekesSharirMidPt, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hmid hpt1
        exact ⟨by linarith, by linarith⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨ℓ₀, hℓ₀⟩ := nonempty_iff_ne_empty.mpr hL_empty
      obtain ⟨p₀, _, q₀, _, rfl⟩ := mem_elekesSharirLines_iff.mp (mem_filter.mp hℓ₀).1
      have hc0 := (hcoeff p₀ q₀ (mem_filter.mp hℓ₀).2).1; rw [h0.1, h0.2] at hc0
      exact hf_ne (LinearMap.ext fun v ↦ by rw [hf_eq v, h0.1, h0.2, show c = 0 by linarith]; simp)
    exact card_elekesSharir_le_of_inj_left (filter_subset _ _) fun p q₁ q₂ h₁ h₂ ↦
      cramer_r2_unique (by have : 0 < a ^ 2 + b ^ 2 := by rcases hab with h | h <;> positivity
                           linarith : b * b - (-a) * a ≠ 0)
        (hcoeff p q₁ (mem_filter.mp h₁).2).1 (hcoeff p q₁ (mem_filter.mp h₁).2).2
        (hcoeff p q₂ (mem_filter.mp h₂).2).1 (hcoeff p q₂ (mem_filter.mp h₂).2).2

private lemma line_inter_circle_at_most_two {u₀ u₁ γ : ℝ} (hu : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, u₀ * x 0 + u₁ * x 1 = γ ∧ dist x c = r) : S.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨x₃, hx₃'⟩ := card_pos.mp (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hx₂⟩), card_erase_of_mem hx₁]; omega :
      0 < ((S.erase x₁).erase x₂).card)
  rw [mem_erase, mem_erase] at hx₃'; rcases hx₃' with ⟨h23, h13, hx₃⟩
  have hu2_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := by rcases hu with h0 | h1 <;> positivity
  let tOf := fun x : EuclideanSpace ℝ (Fin 2) ↦
    (u₀ * (x 1 - x₁ 1) - u₁ * (x 0 - x₁ 0)) / (u₀ ^ 2 + u₁ ^ 2)
  have hparam : ∀ x ∈ S, x 0 = x₁ 0 + tOf x * (-u₁) ∧ x 1 = x₁ 1 + tOf x * u₀ := fun x hx ↦ by
    have hlin : u₀ * (x 0 - x₁ 0) + u₁ * (x 1 - x₁ 1) = 0 := by
      linear_combination (hS x hx).1 - (hS x₁ hx₁).1
    have hd : (u₀ ^ 2 + u₁ ^ 2) * (x 0 - x₁ 0) = (u₀ ^ 2 + u₁ ^ 2) * (tOf x * (-u₁)) ∧
        (u₀ ^ 2 + u₁ ^ 2) * (x 1 - x₁ 1) = (u₀ ^ 2 + u₁ ^ 2) * (tOf x * u₀) := by
      constructor <;> [skip; skip] <;>
        (dsimp [tOf]; rw [← mul_assoc, mul_div_cancel₀ _ hu2_pos.ne'])
      · linear_combination u₀ * hlin
      · linear_combination u₁ * hlin
    exact ⟨by linarith [mul_left_cancel₀ hu2_pos.ne' hd.1],
      by linarith [mul_left_cancel₀ hu2_pos.ne' hd.2]⟩
  have hinj_t : ∀ x ∈ S, ∀ y ∈ S, tOf x = tOf y → x = y := fun x hx y hy hxy ↦
    r2_ext_eq ((hparam x hx).1.trans (hxy ▸ (hparam y hy).1.symm))
      ((hparam x hx).2.trans (hxy ▸ (hparam y hy).2.symm))
  have ht1 : tOf x₁ = 0 := by dsimp [tOf]; simp
  have hlin_t : ∀ x ∈ S, tOf x ≠ 0 →
      (u₀ ^ 2 + u₁ ^ 2) * tOf x + 2 * (-u₁ * (x₁ 0 - c 0) + u₀ * (x₁ 1 - c 1)) = 0 := by
    intro x hx htx; obtain ⟨hx0, hx1⟩ := hparam x hx
    have hsqx : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_r2, (hS x hx).2]
    have hsq1 : (x₁ 0 - c 0) ^ 2 + (x₁ 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_r2, (hS x₁ hx₁).2]
    rw [show x 0 - c 0 = (x₁ 0 - c 0) + tOf x * (-u₁) by linarith,
      show x 1 - c 1 = (x₁ 1 - c 1) + tOf x * u₀ by linarith] at hsqx
    exact (mul_eq_zero.mp (by linear_combination hsqx - hsq1 : tOf x * ((u₀ ^ 2 + u₁ ^ 2) * tOf x +
      2 * (-u₁ * (x₁ 0 - c 0) + u₀ * (x₁ 1 - c 1))) = 0)).resolve_left htx
  exact h23.symm (hinj_t x₂ hx₂ x₃ hx₃ (sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination hlin_t x₂ hx₂ (fun h0 ↦ h12 (hinj_t x₁ hx₁ x₂ hx₂ (ht1.trans h0.symm))) -
      hlin_t x₃ hx₃ (fun h0 ↦ h13.symm (hinj_t x₁ hx₁ x₃ hx₃ (ht1.trans h0.symm))) :
      (u₀ ^ 2 + u₁ ^ 2) * (tOf x₂ - tOf x₃) = 0)).resolve_left hu2_pos.ne')))

private lemma two_circles_at_most_two {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂)
    (r₁ r₂ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, dist x c₁ = r₁ ∧ dist x c₂ = r₂) : S.card ≤ 2 := by
  have hu : c₂ 0 - c₁ 0 ≠ 0 ∨ c₂ 1 - c₁ 1 ≠ 0 := by
    by_contra h0; push Not at h0; exact hc (r2_ext_eq (by linarith [h0.1]) (by linarith [h0.2]))
  refine line_inter_circle_at_most_two hu c₁ r₁ S
    (γ := (r₁ ^ 2 - r₂ ^ 2 + c₂ 0 ^ 2 + c₂ 1 ^ 2 - c₁ 0 ^ 2 - c₁ 1 ^ 2) / 2)
    fun x hx ↦ ⟨?_, (hS x hx).1⟩
  have e1 : (x 0 - c₁ 0) ^ 2 + (x 1 - c₁ 1) ^ 2 = r₁ ^ 2 := by rw [← dist_sq_r2, (hS x hx).1]
  have e2 : (x 0 - c₂ 0) ^ 2 + (x 1 - c₂ 1) ^ 2 = r₂ ^ 2 := by rw [← dist_sq_r2, (hS x hx).2]
  linear_combination (e1 - e2) / 2

private lemma affineLine_classify (ℓ : AffineSubspace ℝ (Fin 3 → ℝ))
    (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    (∃ p q : EuclideanSpace ℝ (Fin 2), ℓ = elekesSharirLine p q) ∨
      (∃ z₀ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ x : Fin 3 → ℝ, x ∈ ℓ ↔ x 2 = z₀ ∧ α * x 0 + β * x 1 = γ) := by
  obtain ⟨x₀, hx₀⟩ := (AffineSubspace.nonempty_iff_ne_bot ℓ).mpr fun h ↦ by
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hℓ; omega
  obtain ⟨d, hd0, hspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := ℓ.direction)).mp hℓ
  have hd_ne : (d : Fin 3 → ℝ) ≠ 0 := fun h ↦ hd0 (Subtype.ext h)
  have hmem_iff : ∀ x : Fin 3 → ℝ, x ∈ ℓ ↔ ∃ t : ℝ, x = x₀ + t • (d : Fin 3 → ℝ) := fun x ↦ by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x]
    refine ⟨fun hx ↦ ?_, fun ⟨t, ht⟩ ↦ by
      rw [ht]; simpa [vsub_eq_sub] using Submodule.smul_mem _ t d.2⟩
    obtain ⟨t, ht⟩ := hspan ⟨x -ᵥ x₀, hx⟩
    have hsub : x - x₀ = t • (d : Fin 3 → ℝ) := by
      simpa [vsub_eq_sub] using (congrArg Subtype.val ht).symm
    exact ⟨t, funext fun i ↦ by have := congrFun hsub i; dsimp at this ⊢; linarith⟩
  by_cases hd2 : (d : Fin 3 → ℝ) 2 = 0
  · right
    have hd01 : -(d : Fin 3 → ℝ) 1 ≠ 0 ∨ (d : Fin 3 → ℝ) 0 ≠ 0 := by
      by_contra h0; push Not at h0; exact hd_ne <| funext fun i ↦ by
        fin_cases i <;> [exact h0.2; (change (d : Fin 3 → ℝ) 1 = 0; linarith [h0.1]); exact hd2]
    refine ⟨x₀ 2, -(d : Fin 3 → ℝ) 1, (d : Fin 3 → ℝ) 0,
      -(d : Fin 3 → ℝ) 1 * x₀ 0 + (d : Fin 3 → ℝ) 0 * x₀ 1, hd01, fun x ↦ ?_⟩
    rw [hmem_iff]; refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨hx2, hlin⟩ ↦ ?_⟩
    · rw [ht]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd2, mul_zero, add_zero]
      exact ⟨trivial, by ring⟩
    · have hden : 0 < (d : Fin 3 → ℝ) 0 ^ 2 + (d : Fin 3 → ℝ) 1 ^ 2 := by
        rcases hd01 with hα | hβ
        · have : (d : Fin 3 → ℝ) 1 ≠ 0 := fun h ↦ hα (by linarith)
          positivity
        · positivity
      let t := ((d : Fin 3 → ℝ) 0 * (x 0 - x₀ 0) + (d : Fin 3 → ℝ) 1 * (x 1 - x₀ 1)) /
        ((d : Fin 3 → ℝ) 0 ^ 2 + (d : Fin 3 → ℝ) 1 ^ 2)
      have h0 : -(d : Fin 3 → ℝ) 1 * (x 0 - x₀ 0) + (d : Fin 3 → ℝ) 0 * (x 1 - x₀ 1) = 0 := by
        linarith
      refine ⟨t, funext fun i ↦ ?_⟩; fin_cases i
      · change x 0 = x₀ 0 + t * (d : Fin 3 → ℝ) 0; apply mul_left_cancel₀ hden.ne'
        dsimp [t]; rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden.ne']
        linear_combination -(d : Fin 3 → ℝ) 1 * h0
      · change x 1 = x₀ 1 + t * (d : Fin 3 → ℝ) 1; apply mul_left_cancel₀ hden.ne'
        dsimp [t]; rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden.ne']
        linear_combination (d : Fin 3 → ℝ) 0 * h0
      · change x 2 = x₀ 2 + t * (d : Fin 3 → ℝ) 2; rw [hd2, mul_zero, add_zero]; exact hx2
  · left
    let b₀ := (d : Fin 3 → ℝ) 0 / (d : Fin 3 → ℝ) 2; let b₁ := (d : Fin 3 → ℝ) 1 / (d : Fin 3 → ℝ) 2
    let a₀ := x₀ 0 - x₀ 2 * b₀; let a₁ := x₀ 1 - x₀ 2 * b₁
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a₀ - b₁, a₁ + b₀]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a₀ + b₁, a₁ - b₀]
    refine ⟨p, q, AffineSubspace.ext fun x ↦ ?_⟩; rw [hmem_iff, mem_elekesSharirLine_iff]
    have hd0 : (d : Fin 3 → ℝ) 0 = b₀ * (d : Fin 3 → ℝ) 2 := (div_mul_cancel₀ _ hd2).symm
    have hd1 : (d : Fin 3 → ℝ) 1 = b₁ * (d : Fin 3 → ℝ) 2 := (div_mul_cancel₀ _ hd2).symm
    have hp0 : p 0 = a₀ - b₁ := rfl; have hp1 : p 1 = a₁ + b₀ := rfl
    have hq0 : q 0 = a₀ + b₁ := rfl; have hq1 : q 1 = a₁ - b₀ := rfl
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    · rw [ht]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp0, hp1, hq0, hq1, hd0, hd1]; dsimp [a₀, a₁]; constructor <;> ring
    · rw [hp0, hp1, hq0, hq1] at hx0 hx1
      refine ⟨(x 2 - x₀ 2) / (d : Fin 3 → ℝ) 2, funext fun i ↦ ?_⟩; fin_cases i
      · change x 0 = x₀ 0 + (x 2 - x₀ 2) / (d : Fin 3 → ℝ) 2 * (d : Fin 3 → ℝ) 0
        rw [hd0]; field_simp [hd2]; dsimp [a₀] at hx0; linarith
      · change x 1 = x₀ 1 + (x 2 - x₀ 2) / (d : Fin 3 → ℝ) 2 * (d : Fin 3 → ℝ) 1
        rw [hd1]; field_simp [hd2]; dsimp [a₁] at hx1; linarith
      · change x 2 = x₀ 2 + (x 2 - x₀ 2) / (d : Fin 3 → ℝ) 2 * (d : Fin 3 → ℝ) 2
        rw [div_mul_cancel₀ _ hd2]; ring

private lemma elekesSharir_inter_horiz_eq {p q : EuclideanSpace ℝ (Fin 2)} {z α β γ : ℝ}
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ : ∀ x : Fin 3 → ℝ, x ∈ ℓ ↔ x 2 = z ∧ α * x 0 + β * x 1 = γ)
    (hne : ((elekesSharirLine p q : Set (Fin 3 → ℝ)) ∩ ℓ).Nonempty) :
    (α + β * z) * q 0 + (-α * z + β) * q 1 = 2 * γ - (α - β * z) * p 0 - (α * z + β) * p 1 := by
  obtain ⟨y, hyp, hyℓ⟩ := hne; obtain ⟨hyz, hylin⟩ := (hℓ y).mp hyℓ
  rw [SetLike.mem_coe, mem_elekesSharirLine_iff] at hyp
  rw [hyp.1, hyp.2, hyz] at hylin; linear_combination 2 * hylin

private lemma elekesSharir_meet_two_nonhoriz_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (h12 : Disjoint (elekesSharirLine p₁ q₁ : Set (Fin 3 → ℝ)) (elekesSharirLine p₂ q₂))
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₁ q₁).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₂ q₂).Nonempty] :
    ((elekesSharirLines P).filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₁ q₁).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₂ q₂).Nonempty).card ≤ 2 * P.card := by
  classical
  have hne : p₁ ≠ p₂ ∨ q₁ ≠ q₂ := by
    by_contra h; push Not at h
    exact Set.disjoint_left.mp h12 (elekesSharirMidPt_mem p₁ q₁)
      (h.1 ▸ h.2 ▸ elekesSharirMidPt_mem p₁ q₁)
  have hL_sub : ∀ p q, elekesSharirLine p q ∈ (elekesSharirLines P).filter
      (fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₁ q₁).Nonempty ∧
          ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₂ q₂).Nonempty) →
      dist q q₁ = dist p p₁ ∧ dist q q₂ = dist p p₂ := fun p q hℓ ↦ by
    obtain ⟨_, ⟨_, hxp, hx1⟩, ⟨_, hyp, hy2⟩⟩ := mem_filter.mp hℓ
    exact ⟨(elekesSharir_inter_implies_dist_eq hxp hx1).1.symm,
      (elekesSharir_inter_implies_dist_eq hyp hy2).1.symm⟩
  rcases hne with hp_ne | hq_ne
  · exact card_elekesSharir_le_mul (filter_subset _ _) 2 true
      (fun q p ↦ dist p p₁ = dist q q₁ ∧ dist p p₂ = dist q q₂)
      (fun p q hℓ ↦ ⟨(hL_sub p q hℓ).1.symm, (hL_sub p q hℓ).2.symm⟩)
      fun q _ _ ↦ two_circles_at_most_two hp_ne (dist q q₁) (dist q q₂) _ fun p hp ↦
        (mem_filter.mp hp).2
  · exact card_elekesSharir_le_mul (filter_subset _ _) 2 false
      (fun p q ↦ dist q q₁ = dist p p₁ ∧ dist q q₂ = dist p p₂) hL_sub
      fun p _ _ ↦ two_circles_at_most_two hq_ne (dist p p₁) (dist p p₂) _ fun q hq ↦
        (mem_filter.mp hq).2

private lemma elekesSharir_meet_nonhoriz_horiz_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {p₁ q₁ : EuclideanSpace ℝ (Fin 2)} {z₂ α₂ β₂ γ₂ : ℝ} (hαβ : α₂ ≠ 0 ∨ β₂ ≠ 0)
    {ℓ₂ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ₂ : ∀ x : Fin 3 → ℝ, x ∈ ℓ₂ ↔ x 2 = z₂ ∧ α₂ * x 0 + β₂ * x 1 = γ₂)
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₁ q₁).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty] :
    ((elekesSharirLines P).filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ elekesSharirLine p₁ q₁).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty).card ≤ 2 * P.card := by
  classical
  let u₀ := α₂ + β₂ * z₂; let u₁ := -α₂ * z₂ + β₂
  have hu : u₀ ≠ 0 ∨ u₁ ≠ 0 := by
    by_contra h0; push Not at h0
    have hsum : (α₂ ^ 2 + β₂ ^ 2) * (1 + z₂ ^ 2) = u₀ ^ 2 + u₁ ^ 2 := by dsimp [u₀, u₁]; ring
    have : 0 < α₂ ^ 2 + β₂ ^ 2 := by rcases hαβ with h | h <;> positivity
    rw [h0.1, h0.2] at hsum; nlinarith [sq_nonneg z₂]
  refine card_elekesSharir_le_mul (filter_subset _ _) 2 false
    (fun p q ↦ u₀ * q 0 + u₁ * q 1 = 2 * γ₂ - (α₂ - β₂ * z₂) * p 0 - (α₂ * z₂ + β₂) * p 1 ∧
      dist q q₁ = dist p p₁)
    (fun p q hℓ ↦ by
      obtain ⟨_, ⟨_, hxp, hx1⟩, hy⟩ := mem_filter.mp hℓ
      exact ⟨elekesSharir_inter_horiz_eq hℓ₂ hy,
        (elekesSharir_inter_implies_dist_eq hxp hx1).1.symm⟩)
    fun p _ _ ↦ line_inter_circle_at_most_two hu q₁ (dist p p₁) _ fun q hq ↦ (mem_filter.mp hq).2

private lemma horiz_det_ne_zero {u₁₀ u₁₁ α₁ β₁ z₁ α₂ β₂ z₂ α₃ β₃ z₃ m₂ m₃ : ℝ}
    (hu10 : u₁₀ = α₁ + β₁ * z₁) (hu11 : u₁₁ = -α₁ * z₁ + β₁)
    (h1 : α₁ ≠ 0 ∨ β₁ ≠ 0) (h2 : α₂ ≠ 0 ∨ β₂ ≠ 0) (h3 : α₃ ≠ 0 ∨ β₃ ≠ 0)
    (hz12 : z₁ ≠ z₂) (hz13 : z₁ ≠ z₃) (hz23 : z₂ ≠ z₃)
    (hm2 : α₂ + β₂ * z₂ = m₂ * u₁₀ ∧ -α₂ * z₂ + β₂ = m₂ * u₁₁)
    (hm3 : α₃ + β₃ * z₃ = m₃ * u₁₀ ∧ -α₃ * z₃ + β₃ = m₃ * u₁₁) :
    (m₂ * (α₁ - β₁ * z₁) - (α₂ - β₂ * z₂)) * (m₃ * (α₁ * z₁ + β₁) - (α₃ * z₃ + β₃)) -
      (m₂ * (α₁ * z₁ + β₁) - (α₂ * z₂ + β₂)) * (m₃ * (α₁ - β₁ * z₁) - (α₃ - β₃ * z₃)) ≠ 0 := by
  have hαβ1 : 0 < α₁ ^ 2 + β₁ ^ 2 := by rcases h1 with h | h <;> positivity
  have hm_ne : ∀ {α β z m : ℝ}, (α ≠ 0 ∨ β ≠ 0) →
      α + β * z = m * u₁₀ → -α * z + β = m * u₁₁ → m ≠ 0 := fun {α β z m} hαβ hA hB h0 ↦ by
    have hsq : (α + β * z) ^ 2 + (-α * z + β) ^ 2 = (α ^ 2 + β ^ 2) * (1 + z ^ 2) := by ring
    have : 0 < α ^ 2 + β ^ 2 := by rcases hαβ with h | h <;> positivity
    rw [hA, hB, h0] at hsq; nlinarith [sq_nonneg z]
  have hstep : ∀ {α β z m a₀ a₁ : ℝ}, α + β * z = m * u₁₀ → -α * z + β = m * u₁₁ →
      a₀ = m * (α₁ - β₁ * z₁) - (α - β * z) → a₁ = m * (α₁ * z₁ + β₁) - (α * z + β) →
      (1 + z ^ 2) * a₀ = 2 * m * (z - z₁) * (α₁ * z + β₁) ∧
        (1 + z ^ 2) * a₁ = 2 * m * (z - z₁) * (-α₁ + β₁ * z) := by
    intro α β z m a₀ a₁ hA hB ha₀ ha₁
    have hα : (1 + z ^ 2) * α = m * (u₁₀ - z * u₁₁) := by linear_combination hA - z * hB
    have hβ : (1 + z ^ 2) * β = m * (z * u₁₀ + u₁₁) := by linear_combination z * hA + hB
    rw [hu10, hu11] at hα hβ
    exact ⟨by rw [ha₀]; linear_combination -hα + z * hβ,
      by rw [ha₁]; linear_combination -z * hα - hβ⟩
  obtain ⟨ha20, ha21⟩ := hstep hm2.1 hm2.2 rfl rfl
  obtain ⟨ha30, ha31⟩ := hstep hm3.1 hm3.2 rfl rfl
  intro hdet
  have hcomb : ((1 + z₂ ^ 2) * (m₂ * (α₁ - β₁ * z₁) - (α₂ - β₂ * z₂))) *
      ((1 + z₃ ^ 2) * (m₃ * (α₁ * z₁ + β₁) - (α₃ * z₃ + β₃))) -
      ((1 + z₂ ^ 2) * (m₂ * (α₁ * z₁ + β₁) - (α₂ * z₂ + β₂))) *
        ((1 + z₃ ^ 2) * (m₃ * (α₁ - β₁ * z₁) - (α₃ - β₃ * z₃))) = 0 := by
    linear_combination (1 + z₂ ^ 2) * (1 + z₃ ^ 2) * hdet
  rw [ha20, ha21, ha30, ha31] at hcomb
  have hprod : 4 * m₂ * m₃ * (α₁ ^ 2 + β₁ ^ 2) * (z₂ - z₁) * (z₃ - z₁) * (z₃ - z₂) = 0 := by
    linear_combination hcomb
  simp [hm_ne h2 hm2.1 hm2.2, hm_ne h3 hm3.1 hm3.2, hαβ1.ne', sub_ne_zero.mpr hz12.symm,
    sub_ne_zero.mpr hz13.symm, sub_ne_zero.mpr hz23.symm] at hprod

private lemma elekesSharir_meet_three_horiz_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {z₁ α₁ β₁ γ₁ z₂ α₂ β₂ γ₂ z₃ α₃ β₃ γ₃ : ℝ}
    (h1 : α₁ ≠ 0 ∨ β₁ ≠ 0) (h2 : α₂ ≠ 0 ∨ β₂ ≠ 0) (h3 : α₃ ≠ 0 ∨ β₃ ≠ 0)
    {ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ₁ : ∀ x : Fin 3 → ℝ, x ∈ ℓ₁ ↔ x 2 = z₁ ∧ α₁ * x 0 + β₁ * x 1 = γ₁)
    (hℓ₂ : ∀ x : Fin 3 → ℝ, x ∈ ℓ₂ ↔ x 2 = z₂ ∧ α₂ * x 0 + β₂ * x 1 = γ₂)
    (hℓ₃ : ∀ x : Fin 3 → ℝ, x ∈ ℓ₃ ↔ x 2 = z₃ ∧ α₃ * x 0 + β₃ * x 1 = γ₃)
    (h12 : Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) (h13 : Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₃)
    (h23 : Disjoint (ℓ₂ : Set (Fin 3 → ℝ)) ℓ₃)
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₁).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty ∧ ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₃).Nonempty] :
    ((elekesSharirLines P).filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₁).Nonempty ∧ ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₃).Nonempty).card ≤ 2 * P.card := by
  classical
  let L := (elekesSharirLines P).filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₁).Nonempty ∧ ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty ∧
      ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₃).Nonempty
  have huniq_z : ∀ p q : EuclideanSpace ℝ (Fin 2), ∀ x y : Fin 3 → ℝ,
      x ∈ elekesSharirLine p q → y ∈ elekesSharirLine p q → x 2 = y 2 → x = y :=
        fun p q x y hx hy hz ↦ by
    rw [mem_elekesSharirLine_iff] at hx hy; funext i; fin_cases i <;>
      [exact hx.1.trans (hz ▸ hy.1.symm); exact hx.2.trans (hz ▸ hy.2.symm); exact hz]
  by_cases hz : z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃
  · have hempty : L = ∅ := eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ by
      obtain ⟨hL, ⟨x₁, hx₁p, hx₁⟩, ⟨x₂, hx₂p, hx₂⟩, ⟨x₃, hx₃p, hx₃⟩⟩ := mem_filter.mp hℓ
      obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hL
      rcases hz with hz12 | hz13 | hz23
      · exact Set.disjoint_left.mp h12 hx₁ (huniq_z p q x₁ x₂ hx₁p hx₂p
          (((hℓ₁ x₁).mp hx₁).1.trans (hz12.trans ((hℓ₂ x₂).mp hx₂).1.symm)) ▸ hx₂)
      · exact Set.disjoint_left.mp h13 hx₁ (huniq_z p q x₁ x₃ hx₁p hx₃p
          (((hℓ₁ x₁).mp hx₁).1.trans (hz13.trans ((hℓ₃ x₃).mp hx₃).1.symm)) ▸ hx₃)
      · exact Set.disjoint_left.mp h23 hx₂ (huniq_z p q x₂ x₃ hx₂p hx₃p
          (((hℓ₂ x₂).mp hx₂).1.trans (hz23.trans ((hℓ₃ x₃).mp hx₃).1.symm)) ▸ hx₃)
    change L.card ≤ 2 * P.card; rw [hempty, card_empty]; exact Nat.zero_le _
  · push Not at hz; rcases hz with ⟨hz12, hz13, hz23⟩
    set u₁₀ := α₁ + β₁ * z₁; set u₁₁ := -α₁ * z₁ + β₁
    set u₂₀ := α₂ + β₂ * z₂; set u₂₁ := -α₂ * z₂ + β₂
    set u₃₀ := α₃ + β₃ * z₃; set u₃₁ := -α₃ * z₃ + β₃
    have hL_eqns : ∀ p q, elekesSharirLine p q ∈ L →
        u₁₀ * q 0 + u₁₁ * q 1 = 2 * γ₁ - (α₁ - β₁ * z₁) * p 0 - (α₁ * z₁ + β₁) * p 1 ∧
        u₂₀ * q 0 + u₂₁ * q 1 = 2 * γ₂ - (α₂ - β₂ * z₂) * p 0 - (α₂ * z₂ + β₂) * p 1 ∧
        u₃₀ * q 0 + u₃₁ * q 1 = 2 * γ₃ - (α₃ - β₃ * z₃) * p 0 - (α₃ * z₃ + β₃) * p 1 := fun p q hℓ ↦
      let ⟨_, h1m, h2m, h3m⟩ := mem_filter.mp hℓ
      ⟨elekesSharir_inter_horiz_eq hℓ₁ h1m, elekesSharir_inter_horiz_eq hℓ₂ h2m,
        elekesSharir_inter_horiz_eq hℓ₃ h3m⟩
    by_cases hd12 : u₁₀ * u₂₁ - u₁₁ * u₂₀ ≠ 0
    · exact (card_elekesSharir_le_of_inj_left (filter_subset _ _) fun p q₁ q₂ h₁ h₂ ↦
        cramer_r2_unique hd12 (hL_eqns p q₁ h₁).1 (hL_eqns p q₁ h₁).2.1
          (hL_eqns p q₂ h₂).1 (hL_eqns p q₂ h₂).2.1).trans (Nat.le_mul_of_pos_left _ (by decide))
    · by_cases hd13 : u₁₀ * u₃₁ - u₁₁ * u₃₀ ≠ 0
      · exact (card_elekesSharir_le_of_inj_left (filter_subset _ _) fun p q₁ q₂ h₁ h₂ ↦
          cramer_r2_unique hd13 (hL_eqns p q₁ h₁).1 (hL_eqns p q₁ h₁).2.2
            (hL_eqns p q₂ h₂).1 (hL_eqns p q₂ h₂).2.2).trans (Nat.le_mul_of_pos_left _ (by decide))
      · push Not at hd12 hd13
        have hu1_pos : 0 < u₁₀ ^ 2 + u₁₁ ^ 2 := by
          have : u₁₀ ^ 2 + u₁₁ ^ 2 = (α₁ ^ 2 + β₁ ^ 2) * (1 + z₁ ^ 2) := by ring
          have : 0 < α₁ ^ 2 + β₁ ^ 2 := by rcases h1 with h | h <;> positivity
          rw [‹u₁₀ ^ 2 + u₁₁ ^ 2 = _›]; positivity
        have scale : ∀ {v₀ v₁ : ℝ}, u₁₀ * v₁ - u₁₁ * v₀ = 0 →
            ∃ m : ℝ, v₀ = m * u₁₀ ∧ v₁ = m * u₁₁ := fun {v₀ v₁} hd ↦
          ⟨(u₁₀ * v₀ + u₁₁ * v₁) / (u₁₀ ^ 2 + u₁₁ ^ 2),
            by rw [div_mul_eq_mul_div, eq_div_iff hu1_pos.ne']; linear_combination -u₁₁ * hd,
            by rw [div_mul_eq_mul_div, eq_div_iff hu1_pos.ne']; linear_combination u₁₀ * hd⟩
        obtain ⟨m₂, hm20, hm21⟩ := scale hd12; obtain ⟨m₃, hm30, hm31⟩ := scale hd13
        refine (card_elekesSharir_le_of_inj_right (filter_subset _ _)
          fun p₁ p₂ q h₁ h₂ ↦ ?_).trans (Nat.le_mul_of_pos_left _ (by decide))
        obtain ⟨e1₁, e2₁, e3₁⟩ := hL_eqns p₁ q h₁; obtain ⟨e1₂, e2₂, e3₂⟩ := hL_eqns p₂ q h₂
        exact cramer_r2_unique
          (horiz_det_ne_zero rfl rfl h1 h2 h3 hz12 hz13 hz23 ⟨hm20, hm21⟩ ⟨hm30, hm31⟩)
          (b₀ := 2 * (m₂ * γ₁ - γ₂)) (b₁ := 2 * (m₃ * γ₁ - γ₃))
          (by linear_combination m₂ * e1₁ - e2₁ + q 0 * hm20 + q 1 * hm21)
          (by linear_combination m₃ * e1₁ - e3₁ + q 0 * hm30 + q 1 * hm31)
          (by linear_combination m₂ * e1₂ - e2₂ + q 0 * hm20 + q 1 * hm21)
          (by linear_combination m₃ * e1₂ - e3₂ + q 0 * hm30 + q 1 * hm31)

/-- Any three pairwise disjoint affine lines `ℓ₁, ℓ₂, ℓ₃ : AffineSubspace ℝ (Fin 3 → ℝ)`
are intersected simultaneously by at most `2 * |P|` lines of `elekesSharirLines P`. -/
theorem card_elekesSharirLines_meet_three_skew_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ₁ : Module.finrank ℝ ℓ₁.direction = 1) (hℓ₂ : Module.finrank ℝ ℓ₂.direction = 1)
    (hℓ₃ : Module.finrank ℝ ℓ₃.direction = 1)
    (h12 : Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) (h13 : Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₃)
    (h23 : Disjoint (ℓ₂ : Set (Fin 3 → ℝ)) ℓ₃)
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₁).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty ∧ ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₃).Nonempty] :
    ((elekesSharirLines P).filter (fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₁).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty ∧
        ((ℓ : Set (Fin 3 → ℝ)) ∩ ℓ₃).Nonempty)).card ≤ 2 * P.card := by
  classical
  rcases affineLine_classify ℓ₁ hℓ₁ with ⟨p₁, q₁, rfl⟩ | ⟨z₁, α₁, β₁, γ₁, h1, hℓ₁'⟩
  · rcases affineLine_classify ℓ₂ hℓ₂ with ⟨p₂, q₂, rfl⟩ | ⟨z₂, α₂, β₂, γ₂, h2, hℓ₂'⟩
    · exact (card_le_card fun ℓ hℓ ↦ by
        obtain ⟨hL, ha, hb, _⟩ := mem_filter.mp hℓ; exact mem_filter.mpr ⟨hL, ha, hb⟩).trans
        (elekesSharir_meet_two_nonhoriz_le P h12)
    · exact (card_le_card fun ℓ hℓ ↦ by
        obtain ⟨hL, ha, hb, _⟩ := mem_filter.mp hℓ; exact mem_filter.mpr ⟨hL, ha, hb⟩).trans
        (elekesSharir_meet_nonhoriz_horiz_le P (p₁ := p₁) (q₁ := q₁) h2 hℓ₂')
  · rcases affineLine_classify ℓ₂ hℓ₂ with ⟨p₂, q₂, rfl⟩ | ⟨z₂, α₂, β₂, γ₂, h2, hℓ₂'⟩
    · exact (card_le_card fun ℓ hℓ ↦ by
        obtain ⟨hL, ha, hb, _⟩ := mem_filter.mp hℓ; exact mem_filter.mpr ⟨hL, hb, ha⟩).trans
        (elekesSharir_meet_nonhoriz_horiz_le P (p₁ := p₂) (q₁ := q₂) h1 hℓ₁')
    · rcases affineLine_classify ℓ₃ hℓ₃ with ⟨p₃, q₃, rfl⟩ | ⟨z₃, α₃, β₃, γ₃, h3, hℓ₃'⟩
      · exact (card_le_card fun ℓ hℓ ↦ by
          obtain ⟨hL, ha, _, hc⟩ := mem_filter.mp hℓ; exact mem_filter.mpr ⟨hL, hc, ha⟩).trans
          (elekesSharir_meet_nonhoriz_horiz_le P (p₁ := p₃) (q₁ := q₃) h1 hℓ₁')
      · exact elekesSharir_meet_three_horiz_le P h1 h2 h3 hℓ₁' hℓ₂' hℓ₃' h12 h13 h23

/-- Any doubly ruled surface `S : Set (Fin 3 → ℝ)` covered on `elekesSharirLines P` by two
families `ℱ₁, ℱ₂` of pairwise disjoint affine lines (each having at least `3` lines) such that
every `ℓ₁ ∈ ℱ₁` meets every `ℓ₂ ∈ ℱ₂` contains at most `4 * |P|` lines of `elekesSharirLines P`. -/
theorem card_elekesSharirLines_subset_doublyRuled_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (S : Set (Fin 3 → ℝ)) (ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hcover : ∀ ℓ ∈ elekesSharirLines P, (ℓ : Set (Fin 3 → ℝ)) ⊆ S → ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂)
    (hdim₁ : ∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1)
    (hdim₂ : ∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1)
    (hdisj₁ : ℱ₁.PairwiseDisjoint fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ)))
    (hdisj₂ : ℱ₂.PairwiseDisjoint fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ)))
    (hcross : ∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₂, ((ℓ₁ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty)
    (h3₁ : ∃ ℓ₁ ∈ ℱ₁, ∃ ℓ₂ ∈ ℱ₁, ∃ ℓ₃ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃)
    (h3₂ : ∃ ℓ₁ ∈ ℱ₂, ∃ ℓ₂ ∈ ℱ₂, ∃ ℓ₃ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃)
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ (ℓ : Set (Fin 3 → ℝ)) ⊆ S] :
    ((elekesSharirLines P).filter (fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ S)).card ≤ 4 * P.card := by
  classical
  let LS := (elekesSharirLines P).filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    (ℓ : Set (Fin 3 → ℝ)) ⊆ S
  let L₁ := LS.filter fun ℓ ↦ ℓ ∈ ℱ₁; let L₂ := LS.filter fun ℓ ↦ ℓ ∈ ℱ₂
  have hbound : ∀ (ℱ 𝒢 : Set (AffineSubspace ℝ (Fin 3 → ℝ))),
      (∀ ℓ ∈ 𝒢, Module.finrank ℝ ℓ.direction = 1) →
      𝒢.PairwiseDisjoint (fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ))) →
      (∀ ℓ ∈ ℱ, ∀ m ∈ 𝒢, ((ℓ : Set (Fin 3 → ℝ)) ∩ m).Nonempty) →
      (∃ m₁ ∈ 𝒢, ∃ m₂ ∈ 𝒢, ∃ m₃ ∈ 𝒢, m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃) →
      (LS.filter fun ℓ ↦ ℓ ∈ ℱ).card ≤ 2 * P.card := by
    rintro ℱ 𝒢 hdim hdisj hm ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, h12, h13, h23⟩
    exact (card_le_card fun ℓ hℓ ↦ by
      obtain ⟨hLS, hF⟩ := mem_filter.mp hℓ
      exact mem_filter.mpr ⟨(mem_filter.mp hLS).1,
        hm ℓ hF m₁ hm₁, hm ℓ hF m₂ hm₂, hm ℓ hF m₃ hm₃⟩).trans <|
      card_elekesSharirLines_meet_three_skew_le P (hdim m₁ hm₁) (hdim m₂ hm₂) (hdim m₃ hm₃)
        (hdisj hm₁ hm₂ h12) (hdisj hm₁ hm₃ h13) (hdisj hm₂ hm₃ h23)
  have hLS : LS ⊆ L₁ ∪ L₂ := fun ℓ hℓ ↦ by
    obtain ⟨hL, hS⟩ := mem_filter.mp hℓ
    exact (hcover ℓ hL hS).elim (fun h1 ↦ mem_union_left _ (mem_filter.mpr ⟨hℓ, h1⟩))
      (fun h2 ↦ mem_union_right _ (mem_filter.mpr ⟨hℓ, h2⟩))
  have h1 := hbound ℱ₁ ℱ₂ hdim₂ hdisj₂ hcross h3₂
  have h2 := hbound ℱ₂ ℱ₁ hdim₁ hdisj₁ (fun ℓ hℓ m hm ↦ by
    obtain ⟨x, hx1, hx2⟩ := hcross m hm ℓ hℓ; exact ⟨x, hx2, hx1⟩) h3₁
  calc LS.card ≤ (L₁ ∪ L₂).card := card_le_card hLS
    _ ≤ L₁.card + L₂.card := card_union_le L₁ L₂
    _ ≤ 2 * P.card + 2 * P.card := Nat.add_le_add h1 h2
    _ = 4 * P.card := by ring
end IncidenceBounds
/-! ### 4. Point-Richness Counts and Cauchy–Schwarz Distance Energy Reduction -/
section EnergyReduction
/-- Number of lines in a finite line family `L` passing through a point `x : Fin 3 → ℝ`. -/
noncomputable def lineDegree (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (x : Fin 3 → ℝ) : ℕ := by
  classical exact (L.filter fun ℓ ↦ x ∈ ℓ).card

/-- Definitional expansion of `lineDegree`. -/
theorem lineDegree_def (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (x : Fin 3 → ℝ)
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ x ∈ ℓ] :
    lineDegree L x = (L.filter fun ℓ ↦ x ∈ ℓ).card := by
  unfold lineDegree; congr 1; ext ℓ; simp

/-- An empty line family has line degree `0` at every point. -/
@[simp, grind =]
theorem lineDegree_empty (x : Fin 3 → ℝ) :
    lineDegree (∅ : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) x = 0 := by
  classical simp [lineDegree_def]

/-- A singleton line family `{ℓ}` has line degree `1` at every point `x ∈ ℓ`. -/
@[simp]
theorem lineDegree_singleton_of_mem {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hx : x ∈ ℓ) :
    lineDegree ({ℓ} : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) x = 1 := by
  classical
  rw [lineDegree_def, Finset.filter_eq_self.mpr (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hx),
    Finset.card_singleton]

/-- A singleton line family `{ℓ}` has line degree `0` at every point `x ∉ ℓ`. -/
@[simp]
theorem lineDegree_singleton_of_notMem {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hx : x ∉ ℓ) :
    lineDegree ({ℓ} : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) x = 0 := by
  classical
  rw [lineDegree_def, Finset.filter_eq_empty_iff.mpr (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hx),
    Finset.card_empty]

private noncomputable def linePairInterPoint (ℓ₁ ℓ₂ : AffineSubspace ℝ (Fin 3 → ℝ)) :
    Finset (Fin 3 → ℝ) := by
  classical
  exact if h : ℓ₁ ≠ ℓ₂ ∧ ((ℓ₁ : Set (Fin 3 → ℝ)) ∩ ℓ₂).Nonempty then {h.2.choose} else ∅

private lemma mem_linePairInterPoint_iff {ℓ₁ ℓ₂ : AffineSubspace ℝ (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hdim₁ : Module.finrank ℝ ℓ₁.direction = 1)
    (hdim₂ : Module.finrank ℝ ℓ₂.direction = 1) :
    x ∈ linePairInterPoint ℓ₁ ℓ₂ ↔ ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂ := by
  classical unfold linePairInterPoint; split_ifs with h
  · rw [mem_singleton]; refine ⟨by rintro rfl; exact ⟨h.1, h.2.choose_spec⟩, fun ⟨_, hx1, hx2⟩ ↦ ?_⟩
    by_contra hne
    have hdir_span : Module.finrank ℝ (line[ℝ, x, h.2.choose] :
        AffineSubspace ℝ (Fin 3 → ℝ)).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair_rev,
        finrank_span_singleton (vsub_ne_zero.mpr (Ne.symm hne))]
    have eq_of_le : ∀ ℓ : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ ℓ.direction = 1 →
        x ∈ ℓ → h.2.choose ∈ ℓ →
        (line[ℝ, x, h.2.choose] : AffineSubspace ℝ (Fin 3 → ℝ)) = ℓ := fun ℓ hdim hx hy ↦
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le
          (affineSpan_pair_le_of_mem_of_mem hx hy)) (by rw [hdim, hdir_span]))
        ⟨x, left_mem_affineSpan_pair ℝ x h.2.choose⟩ (affineSpan_pair_le_of_mem_of_mem hx hy)
    exact h.1 ((eq_of_le ℓ₁ hdim₁ hx1 ((Set.mem_inter_iff _ _ _).mp h.2.choose_spec).1).symm.trans
      (eq_of_le ℓ₂ hdim₂ hx2 ((Set.mem_inter_iff _ _ _).mp h.2.choose_spec).2))
  · simp only [notMem_empty, false_iff, not_and]; exact fun hne hx1 hx2 ↦ h ⟨hne, ⟨x, hx1, hx2⟩⟩

/-- Finite set of all points in `Fin 3 → ℝ` lying on at least two distinct lines of `L`. -/
noncomputable def intersectionPoints
    (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) : Finset (Fin 3 → ℝ) := by
  classical exact L.offDiag.biUnion fun ℓp ↦ linePairInterPoint ℓp.1 ℓp.2

/-- An empty line family has no intersection points. -/
@[simp, grind =]
theorem intersectionPoints_empty :
    intersectionPoints (∅ : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) = ∅ := by
  classical simp [intersectionPoints]

/-- A singleton line family `{ℓ}` has no intersection points. -/
@[simp, grind =]
theorem intersectionPoints_singleton (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) :
    intersectionPoints ({ℓ} : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) = ∅ := by
  classical simp [intersectionPoints]

/-- Membership characterization for `intersectionPoints L` when all members of `L` are affine
lines. -/
theorem mem_intersectionPoints_iff {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) {x : Fin 3 → ℝ} :
    x ∈ intersectionPoints L ↔ 2 ≤ lineDegree L x := by
  classical
  unfold intersectionPoints; rw [mem_biUnion, lineDegree_def]; constructor
  · rintro ⟨⟨ℓ₁, ℓ₂⟩, hmem, hx⟩; rw [mem_offDiag] at hmem
    rw [mem_linePairInterPoint_iff (hL ℓ₁ hmem.1) (hL ℓ₂ hmem.2.1)] at hx
    have hsub : ({ℓ₁, ℓ₂} : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) ⊆
        L.filter fun ℓ ↦ x ∈ ℓ := fun ℓ hℓ ↦
      (mem_insert.mp hℓ).elim (fun e ↦ mem_filter.mpr ⟨e ▸ hmem.1, e ▸ hx.2.1⟩)
        (fun e ↦ mem_filter.mpr ⟨(mem_singleton.mp e) ▸ hmem.2.1, (mem_singleton.mp e) ▸ hx.2.2⟩)
    exact (card_pair hx.1).symm.trans_le (card_le_card hsub)
  · intro h2
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne⟩ := one_lt_card.mp (by omega : 1 < (L.filter fun ℓ ↦ x ∈ ℓ).card)
    rw [mem_filter] at hℓ₁ hℓ₂
    exact ⟨(ℓ₁, ℓ₂), mem_offDiag.mpr ⟨hℓ₁.1, hℓ₂.1, hne⟩,
      (mem_linePairInterPoint_iff (hL ℓ₁ hℓ₁.1) (hL ℓ₂ hℓ₂.1)).mpr ⟨hne, hℓ₁.2, hℓ₂.2⟩⟩

/-- Number of points in `Fin 3 → ℝ` lying on at least `k` lines of `L` (`k ≥ 2`). -/
noncomputable def richPointCount (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (k : ℕ) : ℕ := by
  classical
  exact if 2 ≤ k then ((intersectionPoints L).filter fun x ↦ k ≤ lineDegree L x).card else 0

/-- Definitional expansion of `richPointCount`. -/
theorem richPointCount_def (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (k : ℕ) :
    richPointCount L k =
      ((intersectionPoints L).filter fun x ↦ 2 ≤ k ∧ k ≤ lineDegree L x).card := by
  classical unfold richPointCount; split_ifs with hk <;> simp [hk]

/-- An empty line family has zero `k`-rich points. -/
@[simp, grind =]
theorem richPointCount_empty (k : ℕ) :
    richPointCount (∅ : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) k = 0 := by
  simp [richPointCount_def]

/-- A singleton line family `{ℓ}` has zero `k`-rich points. -/
@[simp, grind =]
theorem richPointCount_singleton (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) (k : ℕ) :
    richPointCount ({ℓ} : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) k = 0 := by
  simp [richPointCount_def]

/-- Rich-point count at threshold `0` is `0`. -/
@[simp, grind =]
theorem richPointCount_zero (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) :
    richPointCount L 0 = 0 := by
  simp [richPointCount_def]

/-- Rich-point count at threshold `1` is `0`. -/
@[simp, grind =]
theorem richPointCount_one (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) :
    richPointCount L 1 = 0 := by
  simp [richPointCount_def]

/-- Number of points in `Fin 3 → ℝ` lying on exactly `k` lines of `L` (`k ≥ 2`). -/
noncomputable def exactRichPointCount
    (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (k : ℕ) : ℕ := by
  classical
  exact if 2 ≤ k then ((intersectionPoints L).filter fun x ↦ lineDegree L x = k).card else 0

/-- Definitional expansion of `exactRichPointCount`. -/
theorem exactRichPointCount_def (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (k : ℕ) :
    exactRichPointCount L k =
      ((intersectionPoints L).filter fun x ↦ 2 ≤ k ∧ lineDegree L x = k).card := by
  classical unfold exactRichPointCount; split_ifs with hk <;> simp [hk]

/-- An empty line family has zero exact `k`-rich points. -/
@[simp, grind =]
theorem exactRichPointCount_empty (k : ℕ) :
    exactRichPointCount (∅ : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) k = 0 := by
  simp [exactRichPointCount_def]

/-- A singleton line family `{ℓ}` has zero exact `k`-rich points. -/
@[simp, grind =]
theorem exactRichPointCount_singleton (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) (k : ℕ) :
    exactRichPointCount ({ℓ} : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) k = 0 := by
  simp [exactRichPointCount_def]

/-- Exact rich-point count at multiplicity `0` is `0`. -/
@[simp, grind =]
theorem exactRichPointCount_zero (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) :
    exactRichPointCount L 0 = 0 := by
  simp [exactRichPointCount_def]

/-- Exact rich-point count at multiplicity `1` is `0`. -/
@[simp, grind =]
theorem exactRichPointCount_one (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) :
    exactRichPointCount L 1 = 0 := by
  simp [exactRichPointCount_def]

/-- Membership characterization for points counted by `richPointCount L k` (`2 ≤ k`). -/
theorem richPointCount_eq_ncard {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) {k : ℕ} (hk : 2 ≤ k) :
    richPointCount L k = {x : Fin 3 → ℝ | k ≤ lineDegree L x}.ncard := by
  classical
  have hset : (((intersectionPoints L).filter fun x ↦ 2 ≤ k ∧ k ≤ lineDegree L x :
      Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) = {x : Fin 3 → ℝ | k ≤ lineDegree L x} := by
    ext x; simp only [mem_coe, mem_filter, Set.mem_ofPred_eq, mem_intersectionPoints_iff hL]
    exact ⟨fun ⟨_, _, hkx⟩ ↦ hkx, fun hkx ↦ ⟨hk.trans hkx, hk, hkx⟩⟩
  rw [richPointCount_def, ← hset, Set.ncard_coe_finset]

private lemma card_distanceEnergy_two_eq_filter (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P.distanceEnergy 2 = (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun q ↦
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ dist q.1.1 q.1.2 = dist q.2.1 q.2.2).card := by
  classical
  rw [Finset.distanceEnergy_eq_ncard_tuples (by omega : 1 ≤ 2)]
  let e : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
      Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun q i ↦
    if i = 0 then q.1 else q.2
  have he_inj : Function.Injective e := fun q₁ q₂ h ↦
    Prod.ext (by simpa [e] using congrFun h 0) (by simpa [e] using congrFun h 1)
  have himg : ((((((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun q ↦ q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      dist q.1.1 q.1.2 = dist q.2.1 q.2.2).image e) : Finset _) : Set _) =
      {f : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        (∀ i, (f i).1 ∈ P ∧ (f i).2 ∈ P ∧ (f i).1 ≠ (f i).2) ∧
          ∀ i j, dist (f i).1 (f i).2 = dist (f j).1 (f j).2} := by
    ext f; simp only [mem_coe, mem_image, Set.mem_ofPred_eq]; refine ⟨?_, fun ⟨hf, hd⟩ ↦ ?_⟩
    · rintro ⟨q, hq, rfl⟩; obtain ⟨hp, h1, h2, hd⟩ := mem_filter.mp hq
      rw [mem_product, mem_product, mem_product] at hp
      exact ⟨fun i ↦ by fin_cases i <;> [exact ⟨hp.1.1, hp.1.2, h1⟩; exact ⟨hp.2.1, hp.2.2, h2⟩],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [e] <;> [exact hd; exact hd.symm]⟩
    · refine ⟨(f 0, f 1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(hf 0).1, (hf 0).2.1⟩,
        mem_product.mpr ⟨(hf 1).1, (hf 1).2.1⟩⟩, (hf 0).2.2, (hf 1).2.2, hd 0 1⟩,
        funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← himg, Set.ncard_coe_finset, card_image_of_injective _ he_inj]

/-- **Distance-energy reduction to 3D line-incidence richness**:
`P.distanceEnergy 2 ≤ |P|^3 + ∑_{x ∈ intersectionPoints(L)} d_L(x)(d_L(x) - 1)` where
`L = elekesSharirLines P`. -/
theorem distanceEnergy_le_cube_add_richPoints (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P.distanceEnergy 2 ≤ P.card ^ 3 +
      ∑ x ∈ intersectionPoints (elekesSharirLines P),
        lineDegree (elekesSharirLines P) x * (lineDegree (elekesSharirLines P) x - 1) := by
  classical
  let Q := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun q ↦
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ dist q.1.1 q.1.2 = dist q.2.1 q.2.2
  let Qtrans := Q.filter fun q ↦ q.2.1 - q.1.1 = q.2.2 - q.1.2
  let Qrot := Q.filter fun q ↦ q.2.1 - q.1.1 ≠ q.2.2 - q.1.2
  have hQ_part : Q.card ≤ Qtrans.card + Qrot.card := (card_le_card fun q hq ↦
    (em (q.2.1 - q.1.1 = q.2.2 - q.1.2)).elim (fun ht ↦ mem_union_left _ (mem_filter.mpr ⟨hq, ht⟩))
      (fun ht ↦ mem_union_right _ (mem_filter.mpr ⟨hq, ht⟩))).trans (card_union_le _ _)
  have htrans_le : Qtrans.card ≤ P.card ^ 3 := by
    let f := fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ (q.1.1, q.1.2, q.2.1)
    have hinj : Set.InjOn f (Qtrans : Set _) := by
      rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ h₁ ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ h₂ heq
      obtain ⟨_, ht₁⟩ := mem_filter.mp (mem_coe.mp h₁)
      obtain ⟨_, ht₂⟩ := mem_filter.mp (mem_coe.mp h₂)
      simp only [f, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      rw [(PiLp.ext fun i ↦ by
        have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) ht₁
        have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) ht₂
        simp only [PiLp.sub_apply] at e1 e2; linarith : q₂ = b₂)]
    calc Qtrans.card = (Qtrans.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ (P ×ˢ P ×ˢ P).card := card_le_card (image_subset_iff.mpr fun q hq ↦ by
          have hp := (mem_filter.mp (mem_filter.mp hq).1).1
          rw [mem_product, mem_product, mem_product] at hp
          exact mem_product.mpr ⟨hp.1.1, mem_product.mpr ⟨hp.1.2, hp.2.1⟩⟩)
      _ = P.card ^ 3 := by rw [card_product, card_product]; ring
  let L := elekesSharirLines P
  let g := fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
    (elekesSharirLine q.1.1 q.2.1, elekesSharirLine q.1.2 q.2.2)
  let Pairs : Finset (AffineSubspace ℝ (Fin 3 → ℝ) × AffineSubspace ℝ (Fin 3 → ℝ)) :=
    (intersectionPoints L).biUnion fun x ↦ (L.filter fun ℓ ↦ x ∈ ℓ).offDiag
  have hrot_inj : Set.InjOn g (Qrot : Set _) := fun q₁ _ q₂ _ heq ↦
    let h1 := elekesSharirLine_injective (a₁ := (q₁.1.1, q₁.2.1)) (a₂ := (q₂.1.1, q₂.2.1))
      (congrArg Prod.fst heq)
    let h2 := elekesSharirLine_injective (a₁ := (q₁.1.2, q₁.2.2)) (a₂ := (q₂.1.2, q₂.2.2))
      (congrArg Prod.snd heq)
    Prod.ext (Prod.ext (congrArg (fun z ↦ z.1) h1) (congrArg (fun z ↦ z.1) h2))
      (Prod.ext (congrArg (fun z ↦ z.2) h1) (congrArg (fun z ↦ z.2) h2))
  have hrot_maps : ∀ q ∈ Qrot, g q ∈ Pairs := fun q hq ↦ by
    obtain ⟨hq_Q, hnt⟩ := mem_filter.mp hq; obtain ⟨hq_prod, hpne, _, hdist⟩ := mem_filter.mp hq_Q
    rw [mem_product, mem_product, mem_product] at hq_prod
    have hℓ₁ : elekesSharirLine q.1.1 q.2.1 ∈ L :=
      mem_elekesSharirLines_iff.mpr ⟨q.1.1, hq_prod.1.1, q.2.1, hq_prod.2.1, rfl⟩
    have hℓ₂ : elekesSharirLine q.1.2 q.2.2 ∈ L :=
      mem_elekesSharirLines_iff.mpr ⟨q.1.2, hq_prod.1.2, q.2.2, hq_prod.2.2, rfl⟩
    have hℓ_ne : elekesSharirLine q.1.1 q.2.1 ≠ elekesSharirLine q.1.2 q.2.2 := fun h ↦ hpne <|
      congrArg (fun z ↦ z.1) <| elekesSharirLine_injective (a₁ := (q.1.1, q.2.1))
        (a₂ := (q.1.2, q.2.2)) h
    have hnt' : q.1.2 - q.1.1 ≠ q.2.2 - q.2.1 := fun heq ↦ hnt <| r2_ext_eq
      (by have := congrArg (fun w : _ ↦ w 0) heq; simp only [PiLp.sub_apply] at this ⊢; linarith)
      (by have := congrArg (fun w : _ ↦ w 1) heq; simp only [PiLp.sub_apply] at this ⊢; linarith)
    obtain ⟨x, hx1, hx2⟩ :=
      (inter_elekesSharirLine_nonempty_iff q.1.1 q.2.1 q.1.2 q.2.2).mpr ⟨hdist, Or.inl hnt'⟩
    have hx_int : x ∈ intersectionPoints L := by
      rw [mem_intersectionPoints_iff (fun ℓ hℓ ↦ by
        obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hℓ
        exact finrank_direction_elekesSharirLine p q), lineDegree_def]
      exact (card_pair hℓ_ne).symm.trans_le (card_le_card (fun ℓ hℓ ↦
        (mem_insert.mp hℓ).elim (fun e ↦ mem_filter.mpr ⟨e ▸ hℓ₁, e ▸ hx1⟩) fun e ↦
          mem_filter.mpr ⟨(mem_singleton.mp e) ▸ hℓ₂, (mem_singleton.mp e) ▸ hx2⟩ :
        ({elekesSharirLine q.1.1 q.2.1, elekesSharirLine q.1.2 q.2.2} :
          Finset (AffineSubspace ℝ (Fin 3 → ℝ))) ⊆ L.filter fun ℓ ↦ x ∈ ℓ))
    exact mem_biUnion.mpr ⟨x, hx_int, mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hℓ₁, hx1⟩, mem_filter.mpr ⟨hℓ₂, hx2⟩, hℓ_ne⟩⟩
  have hrot_le : Qrot.card ≤
      ∑ x ∈ intersectionPoints L, lineDegree L x * (lineDegree L x - 1) := by
    calc Qrot.card = (Qrot.image g).card := (card_image_of_injOn hrot_inj).symm
      _ ≤ Pairs.card := card_le_card (image_subset_iff.mpr hrot_maps)
      _ ≤ ∑ x ∈ intersectionPoints L, (L.filter fun ℓ ↦ x ∈ ℓ).offDiag.card := card_biUnion_le
      _ = ∑ x ∈ intersectionPoints L, lineDegree L x * (lineDegree L x - 1) :=
          sum_congr rfl fun x _ ↦ by
            rw [offDiag_card, lineDegree_def]
            rcases (L.filter fun ℓ ↦ x ∈ ℓ).card with _ | n <;> simp [Nat.mul_succ, Nat.succ_mul]
  exact (card_distanceEnergy_two_eq_filter P).trans_le
    (hQ_part.trans (Nat.add_le_add htrans_le hrot_le))

/-- **Cauchy–Schwarz distinct-distance reduction**: if `2 ≤ |P|`, `0 < C₀`, and
`E₂(P) ≤ C₀ |P|³ log |P|`, then `1 / (4 C₀) · |P| / log |P| ≤ |P.distinctDistances|`. -/
theorem card_distinctDistances_ge_of_energy_bound
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : 2 ≤ P.card) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hE : (P.distanceEnergy 2 : ℝ) ≤ C₀ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ)) :
    (1 / (4 * C₀)) * (P.card : ℝ) / Real.log (P.card : ℝ) ≤
      (P.distinctDistances.card : ℝ) := by
  let N : ℝ := (P.card : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hP
  have hlogN_pos : 0 < Real.log N :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log (by positivity) hN2)
  have hE_pos : (0 : ℝ) < (P.distanceEnergy 2 : ℝ) := by
    exact_mod_cast Finset.distanceEnergy_pos_of_two_le_card (k := 2) hP
  have hstep : (1 / (4 * C₀)) * N / Real.log N ≤ (N ^ 2 - N) ^ 2 / (P.distanceEnergy 2 : ℝ) := by
    rw [le_div_iff₀ hE_pos]
    calc ((1 / (4 * C₀)) * N / Real.log N) * (P.distanceEnergy 2 : ℝ)
        ≤ ((1 / (4 * C₀)) * N / Real.log N) * (C₀ * N ^ 3 * Real.log N) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (1 / 4 : ℝ) * N ^ 4 := by field_simp [hC₀.ne', hlogN_pos.ne']
      _ ≤ (N ^ 2 - N) ^ 2 := by
          have : (1 / 2 : ℝ) * N ^ 2 ≤ N ^ 2 - N := by nlinarith
          nlinarith [sq_nonneg N]
  exact hstep.trans (Finset.sq_sub_card_div_distanceEnergy_two_le P)

/-- Off-diagonal image form of `card_distinctDistances_ge_of_energy_bound`, matching
`Finset.offDiag.image (fun pq ↦ dist pq.1 pq.2)` directly. -/
theorem card_offDiag_distImage_ge_of_energy_bound [DecidableEq ℝ]
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : 2 ≤ P.card) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hE : (P.distanceEnergy 2 : ℝ) ≤ C₀ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ)) :
    (1 / (4 * C₀)) * (P.card : ℝ) / Real.log (P.card : ℝ) ≤
      ((P.offDiag.image fun pq ↦ dist pq.1 pq.2).card : ℝ) := by
  rw [← Finset.distinctDistances_eq_image_offDiag]
  exact card_distinctDistances_ge_of_energy_bound hP hC₀ hE
end EnergyReduction
/-! ### 5. Non-Degenerate Elekes–Sharir Witness -/
section Witness
example :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = 4 ∧ (elekesSharirLines P).card = 16 ∧
      ∃ p₁ ∈ P, ∃ q₁ ∈ P, ∃ p₂ ∈ P, ∃ q₂ ∈ P,
        p₁ ≠ p₂ ∧ dist p₁ p₂ = dist q₁ q₂ ∧ p₂ - p₁ ≠ q₂ - q₁ ∧
        ∃! x : Fin 3 → ℝ, x ∈ elekesSharirLine p₁ q₁ ∧ x ∈ elekesSharirLine p₂ q₂ := by
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
  have hinj : Function.Injective pts := fun i j h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    fin_cases i <;> fin_cases j <;> simp [pts] at h0 h1 <;> rfl
  let P := Finset.univ.image pts; have hcard : P.card = 4 := by
    rw [card_image_of_injective _ hinj, card_fin]
  have hne01 : pts 0 ≠ pts 1 :=
    fun h ↦ by simpa [pts] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hdist : dist (pts 0) (pts 1) = dist (pts 0) (pts 2) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [dist_sq_r2, dist_sq_r2]; simp [pts])
  have huv : pts 1 - pts 0 ≠ pts 2 - pts 0 := fun h ↦ by
    simpa [pts] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  exact ⟨P, hcard, by rw [card_elekesSharirLines, hcard]; norm_num,
    pts 0, mem_image_of_mem _ (mem_univ _), pts 0, mem_image_of_mem _ (mem_univ _),
    pts 1, mem_image_of_mem _ (mem_univ _), pts 2, mem_image_of_mem _ (mem_univ _),
    hne01, hdist, huv, unique_inter_elekesSharirLine hdist huv⟩
end Witness
end PaperLib.PlanarIncidence.PolynomialPartitionCore
