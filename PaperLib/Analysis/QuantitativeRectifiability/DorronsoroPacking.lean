module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import PaperLib.Analysis.QuantitativeRectifiability.DorronsoroFourier
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dyadic Cubes and Dorronsoro Carleson Packing for Lipschitz Maps

This module develops standard Euclidean dyadic cubes in `EuclideanSpace ℝ (Fin n)`, normalized
affine approximation error on concentric triples $3 Q$, and Dorronsoro's Carleson packing theorem
for cubes where a Lipschitz map $g : \mathbb{R}^n \to \mathbb{R}^m$ fails to be well approximated
by an affine map.

## Main declarations
* `MeasureTheory.DyadicCube`, `MeasureTheory.DyadicCube.side`, `MeasureTheory.DyadicCube.toSet`,
  `MeasureTheory.DyadicCube.center`, `MeasureTheory.DyadicCube.dilate`,
  `MeasureTheory.DyadicCube.unitCube`, `MeasureTheory.DyadicCube.parent`,
  `MeasureTheory.DyadicCube.child`, `MeasureTheory.DyadicCube.children`,
  `MeasureTheory.DyadicCube.cubeAt`, `MeasureTheory.DyadicCube.subcubesAtDepth`
* `MeasureTheory.DyadicCube.volume_toSet`, `MeasureTheory.DyadicCube.volume_dilate`,
  `MeasureTheory.DyadicCube.nesting_or_disjoint`,
  `MeasureTheory.DyadicCube.toSet_eq_biUnion_children`
* `MeasureTheory.affineApproxErr`, `MeasureTheory.affineApproxErr_nonneg`,
  `MeasureTheory.affineApproxErr_le`, `MeasureTheory.exists_affine_of_affineApproxErr_lt`
* `MeasureTheory.dorronsoro_bad_cube_packing`, `MeasureTheory.dorronsoro_bad_cube_packing_tsum`
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Standard Euclidean dyadic cubes -/

/-- A standard Euclidean dyadic cube in $\mathbb{R}^n$, specified by its dyadic scale `level`
(side length $2^{\mathrm{level}}$) and integer grid coordinate `coord`. -/
@[ext]
structure DyadicCube (n : ℕ) where
  /-- Integer scale exponent; the cube has side length $2^{\mathrm{level}}$. -/
  level : ℤ
  /-- Integer grid coordinate of the lower corner in units of $2^{\mathrm{level}}$. -/
  coord : Fin n → ℤ
  deriving DecidableEq

namespace DyadicCube

section Basic
variable {n : ℕ}

instance : Countable (DyadicCube n) :=
  Function.Injective.countable (f := fun Q : DyadicCube n ↦ (Q.level, Q.coord)) fun Q₁ Q₂ h ↦ by
    cases Q₁; cases Q₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

/-- Side length $2^{\mathrm{level}}$ of a dyadic cube. -/
noncomputable def side (Q : DyadicCube n) : ℝ := (2 : ℝ) ^ Q.level

/-- Definitional expansion of `DyadicCube.side`. -/
@[simp] theorem side_def (Q : DyadicCube n) : Q.side = (2 : ℝ) ^ Q.level := rfl

/-- Every dyadic cube has strictly positive side length. -/
theorem side_pos (Q : DyadicCube n) : 0 < Q.side := zpow_pos two_pos Q.level

/-- Every dyadic cube has nonnegative side length. -/
theorem side_nonneg (Q : DyadicCube n) : 0 ≤ Q.side := Q.side_pos.le

/-- Half-open Euclidean cube $\prod_{i=1}^n [k_i 2^j, (k_i + 1) 2^j)$ associated to `Q`. -/
def toSet (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ i, (Q.coord i : ℝ) * Q.side ≤ u i ∧ u i < ((Q.coord i : ℝ) + 1) * Q.side}

/-- Membership criterion for `DyadicCube.toSet`. -/
@[simp] theorem mem_toSet_iff {Q : DyadicCube n} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ Q.toSet ↔ ∀ i, (Q.coord i : ℝ) * Q.side ≤ u i ∧ u i < ((Q.coord i : ℝ) + 1) * Q.side :=
  Iff.rfl

/-- Center of a dyadic cube, with $i$-th coordinate $(k_i + 1/2) \cdot \mathrm{side}(Q)$. -/
noncomputable def center (Q : DyadicCube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((Q.coord i : ℝ) + 1 / 2) * Q.side

/-- Coordinate formula for `DyadicCube.center`. -/
@[simp] theorem center_apply (Q : DyadicCube n) (i : Fin n) :
    Q.center i = ((Q.coord i : ℝ) + 1 / 2) * Q.side := rfl

/-- Concentric closed $c$-dilate $\{u \mid \forall i, |u_i - c_Q(i)| \le (c/2)\mathrm{side}(Q)\}$
of a dyadic cube. -/
def dilate (c : ℝ) (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ i, |u i - Q.center i| ≤ (c / 2) * Q.side}

/-- Membership criterion for `DyadicCube.dilate`. -/
@[simp] theorem mem_dilate_iff {c : ℝ} {Q : DyadicCube n} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ Q.dilate c ↔ ∀ i, |u i - Q.center i| ≤ (c / 2) * Q.side := Iff.rfl

/-- The standard unit dyadic cube $[0, 1)^n$ at level $0$ and coordinate $0$. -/
def unitCube (n : ℕ) : DyadicCube n := ⟨0, 0⟩

/-- The unit dyadic cube has level $0$. -/
@[simp] theorem unitCube_level (n : ℕ) : (unitCube n).level = 0 := rfl

/-- The unit dyadic cube has coordinate $0$. -/
@[simp] theorem unitCube_coord (n : ℕ) : (unitCube n).coord = 0 := rfl

/-- The unit dyadic cube has side length $1$. -/
theorem unitCube_side (n : ℕ) : (unitCube n).side = 1 := by simp [side_def]

/-- The parent dyadic cube at scale `Q.level + 1`. -/
def parent (Q : DyadicCube n) : DyadicCube n := ⟨Q.level + 1, fun i ↦ Q.coord i / 2⟩

/-- Level of `DyadicCube.parent`. -/
@[simp] theorem parent_level (Q : DyadicCube n) : Q.parent.level = Q.level + 1 := rfl

/-- Coordinates of `DyadicCube.parent`. -/
@[simp] theorem parent_coord (Q : DyadicCube n) (i : Fin n) :
    Q.parent.coord i = Q.coord i / 2 := rfl

/-- Side length of `DyadicCube.parent` is $2 \cdot \mathrm{side}(Q)$. -/
theorem parent_side (Q : DyadicCube n) : Q.parent.side = 2 * Q.side := by
  simp only [side_def, parent_level, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_comm]

/-- Child dyadic cube of `Q` at scale `Q.level - 1` indexed by `ε : Fin n → Fin 2`. -/
def child (Q : DyadicCube n) (ε : Fin n → Fin 2) : DyadicCube n :=
  ⟨Q.level - 1, fun i ↦ 2 * Q.coord i + (ε i : ℤ)⟩

/-- Level of `DyadicCube.child`. -/
@[simp] theorem child_level (Q : DyadicCube n) (ε : Fin n → Fin 2) :
    (Q.child ε).level = Q.level - 1 := rfl

/-- Coordinates of `DyadicCube.child`. -/
@[simp] theorem child_coord (Q : DyadicCube n) (ε : Fin n → Fin 2) (i : Fin n) :
    (Q.child ε).coord i = 2 * Q.coord i + (ε i : ℤ) := rfl

/-- Side length of `DyadicCube.child` is $\mathrm{side}(Q) / 2$. -/
theorem child_side (Q : DyadicCube n) (ε : Fin n → Fin 2) :
    (Q.child ε).side = Q.side / 2 := by
  simp only [side_def, child_level, zpow_sub_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), div_eq_mul_inv]

/-- The finite set of all $2^n$ dyadic children of `Q`. -/
def children (Q : DyadicCube n) : Finset (DyadicCube n) := Finset.univ.image Q.child

/-- Unique dyadic cube at scale `k` containing `u`. -/
noncomputable def cubeAt (k : ℤ) (u : EuclideanSpace ℝ (Fin n)) : DyadicCube n :=
  ⟨k, fun i ↦ ⌊u i / (2 : ℝ) ^ k⌋⟩

/-- Level of `DyadicCube.cubeAt`. -/
@[simp] theorem cubeAt_level (k : ℤ) (u : EuclideanSpace ℝ (Fin n)) :
    (cubeAt k u).level = k := rfl

/-- Coordinates of `DyadicCube.cubeAt`. -/
@[simp] theorem cubeAt_coord (k : ℤ) (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (cubeAt k u).coord i = ⌊u i / (2 : ℝ) ^ k⌋ := rfl

/-- Every point lies in `DyadicCube.cubeAt k u`. -/
theorem mem_cubeAt (k : ℤ) (u : EuclideanSpace ℝ (Fin n)) : u ∈ (cubeAt k u).toSet := by
  intro i
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  simp only [cubeAt_coord, side_def, cubeAt_level]
  exact ⟨(le_div_iff₀ hpos).mp (Int.floor_le _), (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)⟩

/-- A dyadic cube at level `k` containing `u` equals `cubeAt k u`. -/
theorem eq_cubeAt_of_mem {Q : DyadicCube n} {k : ℤ} {u : EuclideanSpace ℝ (Fin n)}
    (hk : Q.level = k) (hu : u ∈ Q.toSet) : Q = cubeAt k u := by
  subst hk; ext i
  · rfl
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ Q.level := zpow_pos two_pos Q.level
    have h1 := (hu i).1; have h2 := (hu i).2
    simp only [side_def] at h1 h2; simp only [cubeAt_coord]
    exact (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hpos).mpr h1, (div_lt_iff₀ hpos).mpr h2⟩).symm

/-- Existence and uniqueness of the dyadic cube at level `k` containing `u`. -/
theorem existsUnique_cube_at_level (k : ℤ) (u : EuclideanSpace ℝ (Fin n)) :
    ∃! Q : DyadicCube n, Q.level = k ∧ u ∈ Q.toSet :=
  ⟨cubeAt k u, ⟨rfl, mem_cubeAt k u⟩, fun _ ⟨h1, h2⟩ ↦ eq_cubeAt_of_mem h1 h2⟩

/-- Two dyadic cubes of the same level with intersecting sets are equal. -/
theorem eq_of_level_eq_of_inter_nonempty {Q R : DyadicCube n} (hlev : Q.level = R.level)
    (hne : (Q.toSet ∩ R.toSet).Nonempty) : Q = R := by
  obtain ⟨u, huQ, huR⟩ := hne
  exact (eq_cubeAt_of_mem hlev huQ).trans (eq_cubeAt_of_mem rfl huR).symm

/-- The center of `Q` belongs to `Q.toSet`. -/
theorem center_mem_toSet (Q : DyadicCube n) : Q.center ∈ Q.toSet := fun i ↦ by
  have hs := Q.side_pos; simp only [center_apply]; constructor <;> nlinarith

/-- Every dyadic cube has nonempty set `Q.toSet`. -/
theorem toSet_nonempty (Q : DyadicCube n) : Q.toSet.Nonempty := ⟨Q.center, Q.center_mem_toSet⟩

/-- Characterization of the closed $1$-dilate `Q.dilate 1`. -/
theorem mem_dilate_one_iff {Q : DyadicCube n} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ Q.dilate 1 ↔
      ∀ i, (Q.coord i : ℝ) * Q.side ≤ u i ∧ u i ≤ ((Q.coord i : ℝ) + 1) * Q.side := by
  simp only [mem_dilate_iff, center_apply, abs_le]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The half-open cube `Q.toSet` is contained in its closed $1$-dilate `Q.dilate 1`. -/
theorem toSet_subset_dilate_one (Q : DyadicCube n) : Q.toSet ⊆ Q.dilate 1 := fun _ hu ↦
  mem_dilate_one_iff.mpr fun i ↦ ⟨(hu i).1, (hu i).2.le⟩

/-- Monotonicity of `DyadicCube.dilate` in the dilation factor. -/
theorem dilate_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (Q : DyadicCube n) :
    Q.dilate c₁ ⊆ Q.dilate c₂ := fun _ hu i ↦
  (hu i).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc zero_le_two) Q.side_nonneg)

/-- Norm bound from `Q.center` for points in `Q.dilate c`. -/
theorem norm_sub_center_le_of_mem_dilate {c : ℝ} (hc : 0 ≤ c) {Q : DyadicCube n}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Q.dilate c) :
    ‖u - Q.center‖ ≤ (c / 2) * Real.sqrt n * Q.side := by
  have hs := Q.side_nonneg
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, (u i - Q.center i) ^ 2
      ≤ ∑ _i : Fin n, ((c / 2) * Q.side) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
    _ = (n : ℝ) * ((c / 2) * Q.side) ^ 2 := by simp
    _ = ((c / 2) * Real.sqrt n * Q.side) ^ 2 := by
        conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring

/-- Every dyadic dilate `Q.dilate c` is closed. -/
theorem isClosed_dilate (c : ℝ) (Q : DyadicCube n) : IsClosed (Q.dilate c) := by
  have heq : Q.dilate c = ⋂ i : Fin n, {u : EuclideanSpace ℝ (Fin n) |
      |u i - Q.center i| ≤ (c / 2) * Q.side} := by ext u; simp [mem_dilate_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le
    ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const

/-- Every dyadic dilate `Q.dilate c` is compact. -/
theorem isCompact_dilate (c : ℝ) (Q : DyadicCube n) : IsCompact (Q.dilate c) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_dilate c Q) ?_
  rw [Metric.isBounded_iff_subset_closedBall Q.center]
  refine ⟨max 0 c / 2 * Real.sqrt n * Q.side, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_center_le_of_mem_dilate (le_max_left 0 c)
    (dilate_mono (le_max_right 0 c) Q hu)

/-- The closure of `Q.toSet` is `Q.dilate 1`. -/
theorem closure_toSet (Q : DyadicCube n) : closure Q.toSet = Q.dilate 1 := by
  refine Subset.antisymm (closure_minimal (toSet_subset_dilate_one Q) (isClosed_dilate 1 Q)) ?_
  intro u hu; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨h1, h2⟩ := forall_and.mp (mem_dilate_one_iff.mp hu)
  have hs := Q.side_pos
  have hden_pos : 0 < Real.sqrt n * Q.side + 1 := by positivity
  let δ : ℝ := min (1 / 2) (ε / (2 * (Real.sqrt n * Q.side + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let v : EuclideanSpace ℝ (Fin n) := (1 - δ) • u + δ • Q.center
  refine ⟨v, fun i ↦ ?_, ?_⟩
  · have hvi : v i = (1 - δ) * u i + δ * (((Q.coord i : ℝ) + 1 / 2) * Q.side) := by simp [v]
    rw [hvi]; exact ⟨by nlinarith [h1 i], by nlinarith [h2 i]⟩
  · have hsub : u - v = δ • (u - Q.center) := by simp only [v]; ext i; simp; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hnorm : ‖u - Q.center‖ ≤ Real.sqrt n * Q.side := by
      have hnc := norm_sub_center_le_of_mem_dilate zero_le_one hu
      nlinarith [Real.sqrt_nonneg n, hs]
    have hfrac_pos : 0 < ε / (2 * (Real.sqrt n * Q.side + 1)) := div_pos hε (by positivity)
    calc δ * ‖u - Q.center‖
        ≤ (ε / (2 * (Real.sqrt n * Q.side + 1))) * (Real.sqrt n * Q.side) :=
          mul_le_mul (min_le_right _ _) hnorm (norm_nonneg _) hfrac_pos.le
      _ < (ε / (2 * (Real.sqrt n * Q.side + 1))) * (2 * (Real.sqrt n * Q.side + 1)) :=
          mul_lt_mul_of_pos_left (by nlinarith [Real.sqrt_nonneg n, hs]) hfrac_pos
      _ = ε := div_mul_cancel₀ ε (by positivity)

/-- `Q.toSet` is measurable. -/
theorem measurableSet_toSet (Q : DyadicCube n) : MeasurableSet Q.toSet := by
  have heq : Q.toSet = ⋂ i : Fin n, (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) ⁻¹'
      Ico ((Q.coord i : ℝ) * Q.side) (((Q.coord i : ℝ) + 1) * Q.side) := by ext u; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- `Q.dilate c` is measurable. -/
theorem measurableSet_dilate (c : ℝ) (Q : DyadicCube n) : MeasurableSet (Q.dilate c) :=
  (isClosed_dilate c Q).measurableSet

private lemma volume_box_pi (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    volume {u : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ u i ∧ u i ≤ b i} =
      ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
  have hpre : {u : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ u i ∧ u i ≤ b i} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.univ.pi (fun i ↦ Icc (a i) (b i)) := by
    ext u; simp [Pi.le_def, forall_and]
  rw [hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv,
    volume_pi_pi]
  simp_rw [Real.volume_Icc]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)]

private lemma volume_box_Ico_pi (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    volume {u : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ u i ∧ u i < b i} =
      ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
  have hpre : {u : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ u i ∧ u i < b i} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.univ.pi (fun i ↦ Ico (a i) (b i)) := by
    ext u; simp
  rw [hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv,
    volume_pi_pi]
  simp_rw [Real.volume_Ico]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)]

/-- Lebesgue volume of a dyadic cube `Q.toSet` is $\mathrm{side}(Q)^n$. -/
theorem volume_toSet (Q : DyadicCube n) : volume Q.toSet = ENNReal.ofReal (Q.side ^ n) := by
  rw [toSet, volume_box_Ico_pi _ _ fun _ ↦ by nlinarith [Q.side_nonneg]]
  congr 1; simp [add_mul]

/-- Lebesgue volume of the closed $c$-dilate `Q.dilate c` ($c \ge 0$) is
$(c \cdot \mathrm{side}(Q))^n$. -/
theorem volume_dilate {c : ℝ} (hc : 0 ≤ c) (Q : DyadicCube n) :
    volume (Q.dilate c) = ENNReal.ofReal ((c * Q.side) ^ n) := by
  have heq : Q.dilate c = {u : EuclideanSpace ℝ (Fin n) |
      ∀ i, Q.center i - (c / 2) * Q.side ≤ u i ∧ u i ≤ Q.center i + (c / 2) * Q.side} := by
    ext u; simp only [mem_dilate_iff, mem_ofPred_eq, abs_le]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq, volume_box_pi _ _ fun _ ↦ by nlinarith [Q.side_nonneg]]
  congr 1
  have hsub : ∀ i : Fin n,
      (Q.center i + (c / 2) * Q.side) - (Q.center i - (c / 2) * Q.side) = c * Q.side := fun _ ↦ by
    ring
  simp_rw [hsub]; simp

/-- Every dyadic cube is contained in its parent. -/
theorem subset_parent (Q : DyadicCube n) : Q.toSet ⊆ Q.parent.toSet := fun u hu i ↦ by
  have h1 := (hu i).1; have h2 := (hu i).2
  have hdivR : 2 * ((Q.coord i / 2 : ℤ) : ℝ) ≤ (Q.coord i : ℝ) := by
    exact_mod_cast (by omega : 2 * (Q.coord i / 2) ≤ Q.coord i)
  have hltR : (Q.coord i : ℝ) + 1 ≤ 2 * (((Q.coord i / 2 : ℤ) : ℝ) + 1) := by
    exact_mod_cast (by omega : Q.coord i + 1 ≤ 2 * (Q.coord i / 2 + 1))
  rw [parent_coord, parent_side]; have hs := Q.side_nonneg
  exact ⟨by nlinarith, by nlinarith⟩

/-- The closed $1$-dilate of `Q` is contained in the closed $1$-dilate of `Q.parent`. -/
theorem dilate_one_subset_parent (Q : DyadicCube n) : Q.dilate 1 ⊆ Q.parent.dilate 1 := by
  rw [← closure_toSet, ← closure_toSet]; exact closure_mono (subset_parent Q)

/-- Iterated parent of `Q` at height `d` above `Q`. -/
def ancestor (Q : DyadicCube n) : ℕ → DyadicCube n
  | 0 => Q
  | d + 1 => (Q.ancestor d).parent

/-- Level of `DyadicCube.ancestor`. -/
@[simp] theorem ancestor_level (Q : DyadicCube n) (d : ℕ) :
    (Q.ancestor d).level = Q.level + d := by
  induction d with
  | zero => simp [ancestor]
  | succ d ih => simp [ancestor, ih]; omega

/-- Every dyadic cube is contained in all of its ancestors. -/
theorem subset_ancestor (Q : DyadicCube n) (d : ℕ) : Q.toSet ⊆ (Q.ancestor d).toSet := by
  induction d with
  | zero => exact Subset.rfl
  | succ d ih => exact ih.trans (subset_parent _)

/-- Nesting/disjointness property of standard dyadic cubes: if `Q.level ≤ R.level`, then either
`Q.toSet ⊆ R.toSet` or `Q.toSet` and `R.toSet` are disjoint. -/
theorem nesting_or_disjoint {Q R : DyadicCube n} (hlev : Q.level ≤ R.level) :
    Q.toSet ⊆ R.toSet ∨ Disjoint Q.toSet R.toSet := by
  by_cases hne : (Q.toSet ∩ R.toSet).Nonempty
  · left; obtain ⟨u, huQ, huR⟩ := hne
    let d : ℕ := (R.level - Q.level).toNat
    have hanc_eq : Q.ancestor d = R :=
      eq_of_level_eq_of_inter_nonempty (by rw [ancestor_level]; omega)
        ⟨u, subset_ancestor Q d huQ, huR⟩
    exact hanc_eq ▸ subset_ancestor Q d
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

/-- If `Q.level ≤ R.level` and `Q.toSet` and `R.toSet` share a point, then `Q.toSet ⊆ R.toSet`. -/
theorem subset_of_level_le_of_mem {Q R : DyadicCube n} (hlev : Q.level ≤ R.level)
    {u : EuclideanSpace ℝ (Fin n)} (huQ : u ∈ Q.toSet) (huR : u ∈ R.toSet) :
    Q.toSet ⊆ R.toSet :=
  (nesting_or_disjoint hlev).resolve_right fun hd ↦ Set.disjoint_left.mp hd huQ huR

/-- The parent of a child `Q.child ε` is `Q`. -/
@[simp] theorem parent_child (Q : DyadicCube n) (ε : Fin n → Fin 2) : (Q.child ε).parent = Q := by
  ext i
  · simp [parent_level, child_level]
  · simp only [parent_coord, child_coord]
    have hε : 0 ≤ (ε i : ℤ) ∧ (ε i : ℤ) < 2 := ⟨Int.natCast_nonneg _, by exact_mod_cast (ε i).2⟩
    omega

/-- The child map `ε ↦ Q.child ε` is injective. -/
theorem child_injective (Q : DyadicCube n) : Function.Injective Q.child := fun ε₁ ε₂ h ↦ by
  funext i
  have hi : (Q.child ε₁).coord i = (Q.child ε₂).coord i := congrArg (fun C ↦ C.coord i) h
  simp only [child_coord] at hi; exact Fin.ext (by omega)

/-- Membership in `Q.children` is equivalent to having `R.parent = Q`. -/
theorem mem_children_iff {Q R : DyadicCube n} : R ∈ Q.children ↔ R.parent = Q := by
  simp only [children, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨ε, rfl⟩; exact parent_child Q ε, fun h ↦ ?_⟩
  refine ⟨fun i ↦ ⟨(R.coord i % 2).toNat, ?_⟩, ?_⟩
  · have h1 := Int.emod_nonneg (R.coord i) two_ne_zero
    have h2 := Int.emod_lt_of_pos (R.coord i) two_pos; omega
  · ext i
    · have hlev : R.parent.level = Q.level := congrArg level h
      simp only [parent_level] at hlev; simp only [child_level]; omega
    · have hc : R.parent.coord i = Q.coord i := congrArg (fun C ↦ C.coord i) h
      simp only [parent_coord] at hc; simp only [child_coord]; omega

/-- Every dyadic cube has exactly $2^n$ children. -/
theorem card_children (Q : DyadicCube n) : Q.children.card = 2 ^ n := by
  rw [children, Finset.card_image_of_injective _ (child_injective Q), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Distinct children of `Q` have disjoint sets. -/
theorem pairwiseDisjoint_children (Q : DyadicCube n) :
    (Q.children : Set (DyadicCube n)).PairwiseDisjoint toSet := fun R₁ hR₁ R₂ hR₂ hne ↦ by
  have h1 : R₁.level = Q.level - 1 := by
    obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp hR₁; rfl
  have h2 : R₂.level = Q.level - 1 := by
    obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp hR₂; rfl
  exact (nesting_or_disjoint (h1.trans h2.symm).le).resolve_left fun hsub ↦
    hne (eq_of_level_eq_of_inter_nonempty (h1.trans h2.symm)
      ⟨R₁.center, R₁.center_mem_toSet, hsub R₁.center_mem_toSet⟩)

/-- `Q.toSet` is the union of `R.toSet` over all children `R ∈ Q.children`. -/
theorem toSet_eq_biUnion_children (Q : DyadicCube n) : Q.toSet = ⋃ R ∈ Q.children, R.toSet := by
  refine Subset.antisymm (fun u hu ↦ ?_) (Set.iUnion₂_subset fun R hR ↦
    mem_children_iff.mp hR ▸ subset_parent R)
  let R := cubeAt (Q.level - 1) u
  have hpar : R.parent = Q :=
    eq_of_level_eq_of_inter_nonempty (by simp [R]) ⟨u, subset_parent R (mem_cubeAt _ u), hu⟩
  exact Set.mem_biUnion (mem_children_iff.mpr hpar) (mem_cubeAt _ u)

/-- `Q.dilate 1` is the union of `R.dilate 1` over all children `R ∈ Q.children`. -/
theorem dilate_one_eq_biUnion_children (Q : DyadicCube n) :
    Q.dilate 1 = ⋃ R ∈ Q.children, R.dilate 1 := by
  rw [← closure_toSet, toSet_eq_biUnion_children]
  simp_rw [← Finset.mem_coe]
  rw [(Finset.finite_toSet Q.children).closure_biUnion]
  exact Set.iUnion₂_congr fun R _ ↦ closure_toSet R

/-- If `Q.level ≤ R.level` and `Q.toSet ⊆ R.toSet`, then `Q.dilate 3 ⊆ R.dilate 5`. -/
theorem dilate_three_subset_of_subset {Q R : DyadicCube n} (hlev : Q.level ≤ R.level)
    (hsub : Q.toSet ⊆ R.toSet) : Q.dilate 3 ⊆ R.dilate 5 := fun u hu i ↦ by
  have hQ_le_R : Q.side ≤ R.side := zpow_le_zpow_right₀ one_le_two hlev
  have h1 : |u i - Q.center i| ≤ (3 / 2) * Q.side := hu i
  have h2 : |Q.center i - R.center i| ≤ (1 / 2) * R.side :=
    toSet_subset_dilate_one R (hsub Q.center_mem_toSet) i
  have htri : |u i - R.center i| ≤ |u i - Q.center i| + |Q.center i - R.center i| := by
    simpa [sub_add_sub_cancel] using abs_add_le (u i - Q.center i) (Q.center i - R.center i)
  change |u i - R.center i| ≤ (5 / 2) * R.side
  linarith [R.side_nonneg]

/-- Finite collection of all dyadic subcubes of `Q₀` at depth `d` below `Q₀`. -/
def subcubesAtDepth (Q₀ : DyadicCube n) : ℕ → Finset (DyadicCube n)
  | 0 => {Q₀}
  | d + 1 => (Q₀.subcubesAtDepth d).biUnion children

/-- Characterization of `DyadicCube.subcubesAtDepth`. -/
theorem mem_subcubesAtDepth_iff {Q₀ Q : DyadicCube n} {d : ℕ} :
    Q ∈ Q₀.subcubesAtDepth d ↔ Q.level = Q₀.level - d ∧ Q.toSet ⊆ Q₀.toSet := by
  induction d generalizing Q with
  | zero =>
    simp only [subcubesAtDepth, Finset.mem_singleton, Nat.cast_zero, sub_zero]
    exact ⟨fun h ↦ h ▸ ⟨rfl, Subset.rfl⟩, fun ⟨hlev, hsub⟩ ↦
      eq_of_level_eq_of_inter_nonempty hlev ⟨Q.center, Q.center_mem_toSet, hsub Q.center_mem_toSet⟩⟩
  | succ d ih =>
    simp only [subcubesAtDepth, Finset.mem_biUnion, mem_children_iff]
    refine ⟨?_, fun ⟨hlev, hsub⟩ ↦ ?_⟩
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨hPlev, hPsub⟩ := ih.mp hP
      exact ⟨by have hPl : Q.level + 1 = Q₀.level - d := hPlev; push_cast; omega,
        (subset_parent Q).trans hPsub⟩
    · refine ⟨Q.parent, ih.mpr ⟨by simp only [parent_level]; push_cast at hlev; omega, ?_⟩, rfl⟩
      exact subset_of_level_le_of_mem (by simp only [parent_level]; push_cast at hlev; omega)
        (subset_parent Q Q.center_mem_toSet) (hsub Q.center_mem_toSet)

/-- Subcubes at a fixed depth `d` have pairwise disjoint sets. -/
theorem pairwiseDisjoint_subcubesAtDepth (Q₀ : DyadicCube n) (d : ℕ) :
    (Q₀.subcubesAtDepth d : Set (DyadicCube n)).PairwiseDisjoint toSet := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ by
  have h1 := (mem_subcubesAtDepth_iff.mp hQ₁).1
  have h2 := (mem_subcubesAtDepth_iff.mp hQ₂).1
  exact (nesting_or_disjoint (h1.trans h2.symm).le).resolve_left fun hsub ↦
    hne (eq_of_level_eq_of_inter_nonempty (h1.trans h2.symm)
      ⟨Q₁.center, Q₁.center_mem_toSet, hsub Q₁.center_mem_toSet⟩)

/-- `Q₀.toSet` is the union of `Q.toSet` over `Q ∈ Q₀.subcubesAtDepth d`. -/
theorem toSet_eq_biUnion_subcubesAtDepth (Q₀ : DyadicCube n) (d : ℕ) :
    Q₀.toSet = ⋃ Q ∈ Q₀.subcubesAtDepth d, Q.toSet := by
  induction d with
  | zero => simp [subcubesAtDepth]
  | succ d ih =>
    rw [ih]; ext u; simp only [subcubesAtDepth, Set.mem_iUnion, Finset.mem_biUnion]
    refine ⟨?_, fun ⟨Q, ⟨P, hP, hQ⟩, huQ⟩ ↦
      ⟨P, hP, mem_children_iff.mp hQ ▸ subset_parent Q huQ⟩⟩
    rintro ⟨P, hP, huP⟩
    rw [toSet_eq_biUnion_children P] at huP
    obtain ⟨Q, hQ, huQ⟩ := Set.mem_iUnion₂.mp huP
    exact ⟨Q, ⟨P, hP, hQ⟩, huQ⟩

end Basic
end DyadicCube

/-! ### Normalized affine approximation error on $3 Q$ -/

/-- Normalized $L^\infty$ affine approximation error of $g : \mathbb{R}^n \to \mathbb{R}^m$ on the
concentric triple `Q.dilate 3`. -/
noncomputable def affineApproxErr {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : DyadicCube n) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧
    ∃ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (b : EuclideanSpace ℝ (Fin m)),
      ∀ u ∈ Q.dilate 3, ‖g u - (A u + b)‖ ≤ ε * Q.side}

/-- Definitional expansion of `MeasureTheory.affineApproxErr`. -/
theorem affineApproxErr_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : DyadicCube n) :
    affineApproxErr g Q = sInf {ε : ℝ | 0 ≤ ε ∧
      ∃ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
        (b : EuclideanSpace ℝ (Fin m)),
        ∀ u ∈ Q.dilate 3, ‖g u - (A u + b)‖ ≤ ε * Q.side} := rfl

/-- The affine approximation error is always nonnegative. -/
theorem affineApproxErr_nonneg {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : DyadicCube n) :
    0 ≤ affineApproxErr g Q := Real.sInf_nonneg fun _ h ↦ h.1

/-- Upper bound for `MeasureTheory.affineApproxErr` from an explicit affine approximant. -/
theorem affineApproxErr_le {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Q : DyadicCube n}
    {ε : ℝ} (hε : 0 ≤ ε)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (h : ∀ u ∈ Q.dilate 3, ‖g u - (A u + b)‖ ≤ ε * Q.side) :
    affineApproxErr g Q ≤ ε := csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hε, A, b, h⟩

/-- Existence of an affine approximant realizing any bound strictly above `affineApproxErr g Q`,
assuming `g` is continuous on `Q.dilate 3`. -/
theorem exists_affine_of_affineApproxErr_lt {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Q : DyadicCube n}
    (hg : ContinuousOn g (Q.dilate 3)) {ε : ℝ} (hε : affineApproxErr g Q < ε) :
    ∃ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (b : EuclideanSpace ℝ (Fin m)),
      ∀ u ∈ Q.dilate 3, ‖g u - (A u + b)‖ ≤ ε * Q.side := by
  let S : Set ℝ := {δ : ℝ | 0 ≤ δ ∧
    ∃ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (b : EuclideanSpace ℝ (Fin m)),
      ∀ u ∈ Q.dilate 3, ‖g u - (A u + b)‖ ≤ δ * Q.side}
  obtain ⟨B, hB⟩ :=
    ((Q.isCompact_dilate 3).image_of_continuousOn hg).isBounded.subset_closedBall 0
  have hne : S.Nonempty := by
    refine ⟨max 0 B / Q.side, div_nonneg (le_max_left _ _) Q.side_nonneg, 0, 0, fun u hu ↦ ?_⟩
    simp only [zero_apply, add_zero, sub_zero, div_mul_cancel₀ _ Q.side_pos.ne']
    have hmem := Metric.mem_closedBall.mp (hB ⟨u, hu, rfl⟩)
    rw [dist_zero_right] at hmem; exact hmem.trans (le_max_right _ _)
  obtain ⟨δ, ⟨_, A, b, hδ⟩, hδ_lt⟩ :=
    (csInf_lt_iff ⟨0, fun _ (h : _ ∈ S) ↦ h.1⟩ hne).mp hε
  exact ⟨A, b, fun u hu ↦ (hδ u hu).trans (mul_le_mul_of_nonneg_right hδ_lt.le Q.side_nonneg)⟩

/-- If two maps agree up to an additive constant on `Q.dilate 3`, they have the same affine
approximation error on `Q`. -/
theorem affineApproxErr_congr_add_const {n m : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Q : DyadicCube n}
    (c : EuclideanSpace ℝ (Fin m)) (h : ∀ u ∈ Q.dilate 3, g₁ u = g₂ u + c) :
    affineApproxErr g₁ Q = affineApproxErr g₂ Q := by
  simp only [affineApproxErr_def]; congr 1; ext δ
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨A, b, hA⟩; refine ⟨A, b - c, fun u hu ↦ ?_⟩
    have h1 := hA u hu; rw [h u hu] at h1; convert h1 using 2; abel
  · rintro ⟨A, b, hA⟩; refine ⟨A, b + c, fun u hu ↦ ?_⟩
    rw [h u hu]; convert hA u hu using 2; abel

/-! ### Section 4: Local $L^2$ lower bound, finite overlap, and unit-cube packing -/

section DorronsoroProof

private lemma lintegral_sub_affine_sq_ge_of_lipschitz {n m : ℕ} (hn : 0 < n) {L₁ : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hg : LipschitzWith L₁ g)
    {Q : DyadicCube n} {ε : ℝ} (hε : 0 < ε) (hbad : ε ≤ affineApproxErr g Q)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    let ρ : ℝ := min (3 / 2 : ℝ) (ε / (4 * Real.sqrt n * (2 * (L₁ : ℝ) + 3)))
    let c_low : ℝ := min ((ε / 4) ^ 2 * ρ ^ n) ((2 : ℝ) ^ n / 4)
    ENNReal.ofReal (c_low * Q.side ^ n) ≤
      ∫⁻ u in Q.dilate 3, ‖g u - (A u + b)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) := by
  intro ρ c_low
  have hs : 0 < Q.side := Q.side_pos
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le1 : ρ ≤ 3 / 2 := min_le_left _ _
  have hρ_le2 : ρ ≤ ε / (4 * Real.sqrt n * (2 * (L₁ : ℝ) + 3)) := min_le_right _ _
  by_cases hA : ‖A‖ ≤ (L₁ : ℝ) + 2
  · have hex : ∃ u₀ ∈ Q.dilate 3, (ε / 2) * Q.side < ‖g u₀ - (A u₀ + b)‖ := by
      by_contra hnot; push Not at hnot
      have hle := affineApproxErr_le (by positivity) A b hnot
      linarith
    obtain ⟨u₀, hu₀, hbig⟩ := hex
    let a : Fin n → ℝ := fun i ↦ if u₀ i ≤ Q.center i then u₀ i else u₀ i - ρ * Q.side
    let d : Fin n → ℝ := fun i ↦ if u₀ i ≤ Q.center i then u₀ i + ρ * Q.side else u₀ i
    let S : Set (EuclideanSpace ℝ (Fin n)) := {u | ∀ i, a i ≤ u i ∧ u i ≤ d i}
    have hda : ∀ i, d i - a i = ρ * Q.side := fun i ↦ by
      simp only [a, d]; split_ifs <;> ring
    have had : ∀ i, a i ≤ d i := fun i ↦ by linarith [hda i, mul_pos hρ_pos hs]
    have hvolS : volume S = ENNReal.ofReal ((ρ * Q.side) ^ n) := by
      rw [DyadicCube.volume_box_pi a d had]
      simp [hda]
    have hS_sub : S ⊆ Q.dilate 3 := fun u hu i ↦ by
      have hu₀i := abs_le.mp (hu₀ i)
      have hui := hu i
      simp only [a, d] at hui
      rw [abs_le]
      split_ifs at hui with hle
      · constructor <;> nlinarith
      · constructor <;> nlinarith
    have hS_meas : MeasurableSet S := by
      have hcl : IsClosed S := by
        have : S = ⋂ i : Fin n, ({u : EuclideanSpace ℝ (Fin n) | a i ≤ u i} ∩
            {u : EuclideanSpace ℝ (Fin n) | u i ≤ d i}) := by
          ext u; simp [S]
        rw [this]
        exact isClosed_iInter fun i ↦
          (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
            (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
      exact hcl.measurableSet
    have hpt : ∀ u ∈ S,
        ENNReal.ofReal ((ε / 4) ^ 2) ≤
          ‖g u - (A u + b)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) := fun u hu ↦ by
      have hbox : u - u₀ ∈ closedBox (ρ * Q.side) := fun i ↦ by
        have hui := hu i
        simp only [a, d] at hui
        rw [PiLp.sub_apply, abs_le]
        split_ifs at hui <;> constructor <;> linarith
      have hdist : ‖u - u₀‖ ≤ Real.sqrt n * (ρ * Q.side) :=
        norm_le_of_mem_closedBox (by positivity) hbox
      have hstep : ‖(g u - (A u + b)) - (g u₀ - (A u₀ + b))‖ ≤ (ε / 4) * Q.side := by
        have hrew : (g u - (A u + b)) - (g u₀ - (A u₀ + b)) = (g u - g u₀) - A (u - u₀) := by
          rw [map_sub]; abel
        rw [hrew]
        have h1 : ‖g u - g u₀‖ ≤ (L₁ : ℝ) * ‖u - u₀‖ := by
          simpa [dist_eq_norm] using hg.dist_le_mul u u₀
        have h2 : ‖A (u - u₀)‖ ≤ ((L₁ : ℝ) + 2) * ‖u - u₀‖ :=
          (A.le_opNorm (u - u₀)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        have h3 : (2 * (L₁ : ℝ) + 2) * ‖u - u₀‖ ≤
            (2 * (L₁ : ℝ) + 3) * (Real.sqrt n * (ρ * Q.side)) := by
          have hL0 : 0 ≤ (L₁ : ℝ) := NNReal.coe_nonneg L₁
          nlinarith [norm_nonneg (u - u₀), mul_pos hsqrt (mul_pos hρ_pos hs)]
        have h4 : (2 * (L₁ : ℝ) + 3) * (Real.sqrt n * (ρ * Q.side)) ≤ (ε / 4) * Q.side := by
          have h5 : ρ * (4 * Real.sqrt n * (2 * (L₁ : ℝ) + 3)) ≤ ε :=
            (le_div_iff₀ (by positivity)).mp hρ_le2
          nlinarith
        calc ‖(g u - g u₀) - A (u - u₀)‖ ≤ ‖g u - g u₀‖ + ‖A (u - u₀)‖ := norm_sub_le _ _
          _ ≤ (2 * (L₁ : ℝ) + 2) * ‖u - u₀‖ := by linarith
          _ ≤ (ε / 4) * Q.side := h3.trans h4
      have hnorm : (ε / 4) * Q.side ≤ ‖g u - (A u + b)‖ := by
        have hrev := norm_sub_norm_le (g u₀ - (A u₀ + b)) (g u - (A u + b))
        rw [norm_sub_rev (g u₀ - (A u₀ + b)) (g u - (A u + b))] at hrev
        linarith
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity),
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
      rwa [mul_pow] at hsq
    calc ENNReal.ofReal (c_low * Q.side ^ n)
        ≤ ENNReal.ofReal (((ε / 4) ^ 2 * ρ ^ n) * Q.side ^ n) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      _ = ENNReal.ofReal ((ε / 4) ^ 2) * volume S := by
          rw [hvolS, ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]
      _ = ∫⁻ _u in S, ENNReal.ofReal ((ε / 4) ^ 2) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in S, ‖g u - (A u + b)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) :=
          setLIntegral_mono' hS_meas hpt
      _ ≤ ∫⁻ u in Q.dilate 3, ‖g u - (A u + b)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) :=
          lintegral_mono_set hS_sub
  · have hAgt : (L₁ : ℝ) + 2 < ‖A‖ := lt_of_not_ge hA
    have hexv : ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ (L₁ : ℝ) + 2 < ‖A v‖ := by
      have hexw : ∃ w : EuclideanSpace ℝ (Fin n), ((L₁ : ℝ) + 2) * ‖w‖ < ‖A w‖ := by
        by_contra hnot; push Not at hnot
        have hle := ContinuousLinearMap.opNorm_le_bound A (by positivity) hnot
        linarith
      obtain ⟨w, hw⟩ := hexw
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
      · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn),
          lt_inv_mul_iff₀ hwn]; linarith
    obtain ⟨v, hv1, hvA⟩ := hexv
    let h : EuclideanSpace ℝ (Fin n) := (Q.side / 2) • v
    have hh_norm : ‖h‖ = Q.side / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hv1, mul_one]
    have hshift_mem : ∀ u ∈ Q.dilate 2, u + h ∈ Q.dilate 3 := fun u hu i ↦ by
      have hhi : |h i| ≤ Q.side / 2 := by
        simpa [hh_norm] using PiLp.norm_apply_le h i
      have hui : |u i - Q.center i| ≤ Q.side := by simpa using hu i
      have hrew : (u + h) i - Q.center i = (u i - Q.center i) + h i := by
        simp [PiLp.add_apply]; ring
      rw [hrew]
      calc |(u i - Q.center i) + h i| ≤ |u i - Q.center i| + |h i| := abs_add_le _ _
        _ ≤ Q.side + Q.side / 2 := add_le_add hui hhi
        _ = 3 / 2 * Q.side := by ring
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun u ↦ g u - (A u + b)
    have hF_cont : Continuous F := hg.continuous.sub (A.continuous.add continuous_const)
    have hF_meas : Measurable (fun u ↦ ‖F u‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) :=
      (hF_cont.eNorm.measurable.pow_const 2).div_const _
    have hpt : ∀ u : EuclideanSpace ℝ (Fin n),
        (1 : ℝ≥0∞) ≤ 2 * (‖F (u + h)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) +
          2 * (‖F u‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) := fun u ↦ by
      have hdiff_eq : F (u + h) - F u = (g (u + h) - g u) - A h := by
        simp only [F, map_add]; abel
      have hAh : ‖A h‖ = (Q.side / 2) * ‖A v‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hglip : ‖g (u + h) - g u‖ ≤ (L₁ : ℝ) * (Q.side / 2) := by
        have hd := hg.dist_le_mul (u + h) u
        simpa [dist_eq_norm, add_sub_cancel_left, hh_norm] using hd
      have hdiff_ge : Q.side ≤ ‖F (u + h) - F u‖ := by
        have hrev := norm_sub_norm_le (A h) (g (u + h) - g u)
        rw [norm_sub_rev (A h) (g (u + h) - g u), ← hdiff_eq, hAh] at hrev
        nlinarith
      have hsq_real : Q.side ^ 2 ≤ 2 * ‖F (u + h)‖ ^ 2 + 2 * ‖F u‖ ^ 2 := by
        have htri : ‖F (u + h) - F u‖ ≤ ‖F (u + h)‖ + ‖F u‖ := norm_sub_le _ _
        have h2 : Q.side ^ 2 ≤ (‖F (u + h)‖ + ‖F u‖) ^ 2 :=
          pow_le_pow_left₀ hs.le (hdiff_ge.trans htri) 2
        nlinarith [sq_nonneg (‖F (u + h)‖ - ‖F u‖)]
      have hdiv_real : (1 : ℝ) ≤ 2 * (‖F (u + h)‖ ^ 2 / Q.side ^ 2) +
          2 * (‖F u‖ ^ 2 / Q.side ^ 2) := by
        rw [← mul_add, ← add_div, ← mul_div_assoc, one_le_div (sq_pos_of_pos hs)]
        linarith
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
        _ ≤ ENNReal.ofReal (2 * (‖F (u + h)‖ ^ 2 / Q.side ^ 2) +
              2 * (‖F u‖ ^ 2 / Q.side ^ 2)) := ENNReal.ofReal_le_ofReal hdiv_real
        _ = 2 * (‖F (u + h)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) +
              2 * (‖F u‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
              ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hs),
              ENNReal.ofReal_div_of_pos (sq_pos_of_pos hs),
              ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm, ofReal_norm]
    have hT1 : ∫⁻ u in Q.dilate 2, 2 * (‖F (u + h)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) ≤
        2 * ∫⁻ w in Q.dilate 3, ‖F w‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← lintegral_indicator (Q.measurableSet_dilate 2),
        ← lintegral_indicator (Q.measurableSet_dilate 3), ← lintegral_sub_right_eq_self _ h]
      refine lintegral_mono fun w ↦ ?_
      by_cases hw : w - h ∈ Q.dilate 2
      · rw [Set.indicator_of_mem hw, sub_add_cancel]
        have hw3 : w ∈ Q.dilate 3 := by simpa [sub_add_cancel] using hshift_mem (w - h) hw
        rw [Set.indicator_of_mem hw3]
      · rw [Set.indicator_of_notMem hw]; exact zero_le
    have hT2 : ∫⁻ u in Q.dilate 2, 2 * (‖F u‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) ≤
        2 * ∫⁻ w in Q.dilate 3, ‖F w‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact mul_le_mul_of_nonneg_left (lintegral_mono_set (Q.dilate_mono (by norm_num))) zero_le
    have h4 : volume (Q.dilate 2) ≤
        4 * ∫⁻ w in Q.dilate 3, ‖F w‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) := by
      calc volume (Q.dilate 2) = ∫⁻ _u in Q.dilate 2, (1 : ℝ≥0∞) := by simp
        _ ≤ ∫⁻ u in Q.dilate 2,
              (2 * (‖F (u + h)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) +
                2 * (‖F u‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2))) :=
            setLIntegral_mono' (Q.measurableSet_dilate 2) fun u _ ↦ hpt u
        _ = (∫⁻ u in Q.dilate 2, 2 * (‖F (u + h)‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2))) +
            (∫⁻ u in Q.dilate 2, 2 * (‖F u‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2))) :=
            lintegral_add_left ((hF_meas.comp (measurable_id.add measurable_const)).const_mul 2) _
        _ ≤ (2 * ∫⁻ w in Q.dilate 3, ‖F w‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) +
            (2 * ∫⁻ w in Q.dilate 3, ‖F w‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2)) :=
            add_le_add hT1 hT2
        _ = 4 * ∫⁻ w in Q.dilate 3, ‖F w‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) := by ring
    have hvol2 : ENNReal.ofReal (((2 : ℝ) ^ n / 4) * Q.side ^ n) * 4 = volume (Q.dilate 2) := by
      rw [Q.volume_dilate (by norm_num), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_pow]; ring
    calc ENNReal.ofReal (c_low * Q.side ^ n)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ n / 4) * Q.side ^ n) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      _ ≤ ∫⁻ w in Q.dilate 3, ‖F w‖ₑ ^ 2 / ENNReal.ofReal (Q.side ^ 2) := by
          rw [← ENNReal.mul_le_mul_iff_left (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
            hvol2, mul_comm _ (4 : ℝ≥0∞)]
          exact h4

private lemma sum_setLIntegral_dilate_three_le {n : ℕ} (k : ℤ) (𝓕 : Finset (DyadicCube n))
    (hlev : ∀ Q ∈ 𝓕, Q.level = k) {E : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hE : Measurable E) :
    ∑ Q ∈ 𝓕, ∫⁻ w in Q.dilate 3, E w ≤ (4 : ℝ≥0∞) ^ n * ∫⁻ w, E w := by
  have hsum : ∑ Q ∈ 𝓕, ∫⁻ w in Q.dilate 3, E w =
      ∫⁻ w, ∑ Q ∈ 𝓕, (Q.dilate 3).indicator E w := by
    rw [lintegral_finsetSum _ fun Q _ ↦ hE.indicator (Q.measurableSet_dilate 3)]
    exact Finset.sum_congr rfl fun Q _ ↦ (lintegral_indicator (Q.measurableSet_dilate 3) E).symm
  rw [hsum, ← lintegral_const_mul _ hE]
  refine lintegral_mono fun w ↦ ?_
  let t : ℝ := (2 : ℝ) ^ k
  have ht : 0 < t := zpow_pos two_pos k
  let near : Finset (DyadicCube n) :=
    (Fintype.piFinset fun i : Fin n ↦
      Finset.Icc (⌊w i / t⌋ - 2) (⌊w i / t⌋ + 1)).image (DyadicCube.mk k)
  have hcard_near : near.card ≤ 4 ^ n := by
    calc near.card ≤ (Fintype.piFinset fun i : Fin n ↦
            Finset.Icc (⌊w i / t⌋ - 2) (⌊w i / t⌋ + 1)).card := Finset.card_image_le
      _ = ∏ i : Fin n, (Finset.Icc (⌊w i / t⌋ - 2) (⌊w i / t⌋ + 1)).card :=
          Fintype.card_piFinset _
      _ = ∏ _i : Fin n, 4 := Finset.prod_congr rfl fun i _ ↦ by
          rw [Int.card_Icc]; omega
      _ = 4 ^ n := by simp
  have hmem_near : ∀ Q ∈ 𝓕, w ∈ Q.dilate 3 → Q ∈ near := fun Q hQF hwQ ↦ by
    have hQk : Q.level = k := hlev Q hQF
    have hQs : Q.side = t := by simp [DyadicCube.side, hQk, t]
    refine Finset.mem_image.mpr ⟨Q.coord, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · have hi := abs_le.mp (hwQ i)
      simp only [DyadicCube.center, hQs] at hi
      have hdiv : ((Q.coord i : ℝ) + 1 / 2) - 3 / 2 ≤ w i / t ∧
          w i / t ≤ ((Q.coord i : ℝ) + 1 / 2) + 3 / 2 := by
        constructor
        · rw [le_div_iff₀ ht]; nlinarith
        · rw [div_le_iff₀ ht]; nlinarith
      have hfl1 : (⌊w i / t⌋ : ℝ) ≤ w i / t := Int.floor_le _
      have hfl2 : w i / t < (⌊w i / t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : (⌊w i / t⌋ - 2 : ℤ) ≤ Q.coord i := by
        have hlt : ((⌊w i / t⌋ - 2 : ℤ) : ℝ) < (Q.coord i : ℝ) + 1 := by push_cast; linarith
        exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
      have hhi : Q.coord i ≤ ⌊w i / t⌋ + 1 := by
        have hlt : (Q.coord i : ℝ) < ((⌊w i / t⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
        have hltz : Q.coord i < ⌊w i / t⌋ + 2 := by exact_mod_cast hlt
        omega
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    · cases Q; simp only at hQk; subst hQk; rfl
  calc ∑ Q ∈ 𝓕, (Q.dilate 3).indicator E w
      = ∑ Q ∈ 𝓕.filter (· ∈ near), (Q.dilate 3).indicator E w +
        ∑ Q ∈ 𝓕.filter (· ∉ near), (Q.dilate 3).indicator E w :=
        (Finset.sum_filter_add_sum_filter_not 𝓕 (· ∈ near) _).symm
    _ = ∑ Q ∈ 𝓕.filter (· ∈ near), (Q.dilate 3).indicator E w := by
        have h0 : ∑ Q ∈ 𝓕.filter (· ∉ near), (Q.dilate 3).indicator E w = 0 :=
          Finset.sum_eq_zero fun Q hQ ↦ by
            rcases Finset.mem_filter.mp hQ with ⟨hQF, hnot⟩
            exact Set.indicator_of_notMem (fun hwQ ↦ hnot (hmem_near Q hQF hwQ)) _
        rw [h0, add_zero]
    _ ≤ ∑ _Q ∈ 𝓕.filter (· ∈ near), E w :=
        Finset.sum_le_sum fun Q _ ↦ Set.indicator_le_self _ _ _
    _ = ((𝓕.filter (· ∈ near)).card : ℝ≥0∞) * E w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ≥0∞) ^ n * E w := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hsub : 𝓕.filter (· ∈ near) ⊆ near := fun Q hQ ↦ (Finset.mem_filter.mp hQ).2
        exact_mod_cast (Finset.card_le_card hsub).trans hcard_near

private lemma dorronsoro_unit_cube_packing (n m : ℕ) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
        LipschitzWith L g → g 0 = 0 →
        ∀ (𝓕 : Finset (DyadicCube n)),
          (∀ Q ∈ 𝓕, Q.level ≤ 0 ∧ Q.toSet ⊆ (DyadicCube.unitCube n).toSet ∧
            ε ≤ affineApproxErr g Q) →
          ∑ Q ∈ 𝓕, Q.side ^ n ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, le_rfl, fun g _ _ 𝓕 h𝓕 ↦ ?_⟩
    have hemp : 𝓕 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
      have hbad := (h𝓕 Q hQ).2.2
      have herr0 : affineApproxErr g Q ≤ 0 := affineApproxErr_le le_rfl 0 (g Q.center) fun u _ ↦ by
        have hu : u = Q.center := Subsingleton.elim u Q.center
        simp [hu]
      linarith
    simp [hemp]
  · let L₁ : ℝ≥0 := ⟨(6 * Real.sqrt n + 1) * (L : ℝ), by positivity⟩
    let ρ : ℝ := min (3 / 2 : ℝ) (ε / (4 * Real.sqrt n * (2 * (L₁ : ℝ) + 3)))
    let c_low : ℝ := min ((ε / 4) ^ 2 * ρ ^ n) ((2 : ℝ) ^ n / 4)
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
    have hc_low_pos : 0 < c_low := lt_min (by positivity) (by positivity)
    let C_F : ℝ := (8 / 3 : ℝ) * (1 + (18 * Real.pi ^ 2 * (n : ℝ)) ^ 2) *
      ((n : ℝ) * (L₁ : ℝ) ^ 2 * 14 ^ n / (4 * Real.pi ^ 2))
    let C : ℝ := 2 * (1 + (2 : ℝ) ^ n) * (4 : ℝ) ^ n * (m : ℝ) * C_F / c_low
    refine ⟨C, by positivity, fun g hg hg0 𝓕 h𝓕 ↦ ?_⟩
    let rInfNN : EuclideanSpace ℝ (Fin n) → ℝ≥0 :=
      fun x ↦ Finset.univ.sup fun i : Fin n ↦ ‖x i‖₊
    let rInf : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (rInfNN x : ℝ)
    have hrInf_le_iff : ∀ x {t : ℝ}, 0 ≤ t → (rInf x ≤ t ↔ x ∈ closedBox t) := fun x t ht ↦ by
      simp only [rInf, mem_closedBox_iff]
      constructor
      · intro h i
        have hi : (‖x i‖₊ : ℝ) ≤ (rInfNN x : ℝ) :=
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : Fin n ↦ ‖x i‖₊) (Finset.mem_univ i))
        simpa [coe_nnNorm] using hi.trans h
      · intro h
        let tNN : ℝ≥0 := ⟨t, ht⟩
        have hsup : rInfNN x ≤ tNN :=
          Finset.sup_le fun i _ ↦ by
            rw [← NNReal.coe_le_coe, show (tNN : ℝ) = t from rfl]; simpa [coe_nnNorm] using h i
        exact NNReal.coe_le_coe.mpr hsup
    have hrInf_lip : ∀ x y, |rInf x - rInf y| ≤ ‖x - y‖ := fun x y ↦ by
      have h1 : ∀ a b : EuclideanSpace ℝ (Fin n), rInf a ≤ rInf b + ‖a - b‖ := fun a b ↦ by
        have hsup : rInfNN a ≤ rInfNN b + ‖a - b‖₊ :=
          Finset.sup_le fun i _ ↦ by
            have hbi : ‖b i‖₊ ≤ rInfNN b :=
              Finset.le_sup (f := fun i : Fin n ↦ ‖b i‖₊) (Finset.mem_univ i)
            have hab : ‖(a - b) i‖₊ ≤ ‖a - b‖₊ := by
              rw [← NNReal.coe_le_coe]; exact PiLp.norm_apply_le (a - b) i
            calc ‖a i‖₊ = ‖b i + (a - b) i‖₊ := by simp [PiLp.sub_apply]
              _ ≤ ‖b i‖₊ + ‖(a - b) i‖₊ := nnNorm_add_le _ _
              _ ≤ _ := add_le_add hbi hab
        exact_mod_cast hsup
      rw [abs_le]; constructor
      · linarith [h1 y x, norm_sub_rev x y]
      · linarith [h1 x y]
    let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max 0 (min 1 (6 - rInf x))
    have hχ_nonneg : ∀ x, 0 ≤ χ x := fun x ↦ le_max_left _ _
    have hχ_le_one : ∀ x, χ x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
    have hχ_one : ∀ x ∈ closedBox 5, χ x = 1 := fun x hx ↦ by
      have hr : rInf x ≤ 5 := (hrInf_le_iff x (by norm_num)).mpr hx
      simp only [χ, min_eq_left (by linarith : (1 : ℝ) ≤ 6 - rInf x), max_eq_right zero_le_one]
    have hχ_zero : ∀ x, x ∉ closedBox 6 → χ x = 0 := fun x hx ↦ by
      have hr : 6 < rInf x := lt_of_not_ge fun h ↦ hx ((hrInf_le_iff x (by norm_num)).mp h)
      have hmin : min 1 (6 - rInf x) ≤ 0 := (min_le_right _ _).trans (by linarith)
      exact max_eq_left hmin
    have hχ_lip : ∀ x y, |χ x - χ y| ≤ ‖x - y‖ := fun x y ↦ by
      have h1 : |min (1 : ℝ) (6 - rInf x) - min 1 (6 - rInf y)| ≤ |rInf x - rInf y| := by
        calc |min (1 : ℝ) (6 - rInf x) - min 1 (6 - rInf y)|
            ≤ |(6 - rInf x) - (6 - rInf y)| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
          _ = |rInf x - rInf y| := by rw [show (6 - rInf x) - (6 - rInf y) = -(rInf x - rInf y)
              by ring, abs_neg]
      have h2 : |χ x - χ y| ≤ |min (1 : ℝ) (6 - rInf x) - min 1 (6 - rInf y)| := by
        simpa [χ] using abs_max_sub_max_le_max (0 : ℝ) (min 1 (6 - rInf x)) 0 (min 1 (6 - rInf y))
      exact (h2.trans h1).trans (hrInf_lip x y)
    let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x ↦ χ x • g x
    have hg₀_eq : ∀ x ∈ closedBox 5, g₀ x = g x := fun x hx ↦ by simp [g₀, hχ_one x hx]
    have hg₀_supp : ∀ x, x ∉ closedBox 6 → g₀ x = 0 := fun x hx ↦ by simp [g₀, hχ_zero x hx]
    have hg₀_lip : LipschitzWith L₁ g₀ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hbound : ∀ a b, a ∈ closedBox 6 → ‖g₀ a - g₀ b‖ ≤ (L₁ : ℝ) * ‖a - b‖ := fun a b ha ↦ by
        have han : ‖a‖ ≤ Real.sqrt n * 6 := norm_le_of_mem_closedBox (by norm_num) ha
        have hga : ‖g a‖ ≤ (L : ℝ) * (Real.sqrt n * 6) := by
          have hd := hg.dist_le_mul a 0
          rw [dist_eq_norm, dist_eq_norm, hg0, sub_zero, sub_zero] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left han (NNReal.coe_nonneg L))
        have hrew : g₀ a - g₀ b = (χ a - χ b) • g a + χ b • (g a - g b) := by
          simp only [g₀, sub_smul, smul_sub]; abel
        rw [hrew]
        have h1 : ‖(χ a - χ b) • g a‖ ≤ 6 * Real.sqrt n * (L : ℝ) * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |χ a - χ b| * ‖g a‖ ≤ ‖a - b‖ * ((L : ℝ) * (Real.sqrt n * 6)) :=
                mul_le_mul (hχ_lip a b) hga (norm_nonneg _) (norm_nonneg _)
            _ = 6 * Real.sqrt n * (L : ℝ) * ‖a - b‖ := by ring
        have h2 : ‖χ b • (g a - g b)‖ ≤ (L : ℝ) * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg b)]
          have hd := hg.dist_le_mul a b
          rw [dist_eq_norm, dist_eq_norm] at hd
          calc χ b * ‖g a - g b‖ ≤ 1 * ((L : ℝ) * ‖a - b‖) :=
                mul_le_mul (hχ_le_one b) hd (norm_nonneg _) zero_le_one
            _ = (L : ℝ) * ‖a - b‖ := one_mul _
        calc ‖(χ a - χ b) • g a + χ b • (g a - g b)‖
            ≤ ‖(χ a - χ b) • g a‖ + ‖χ b • (g a - g b)‖ := norm_add_le _ _
          _ ≤ 6 * Real.sqrt n * (L : ℝ) * ‖a - b‖ + (L : ℝ) * ‖a - b‖ := add_le_add h1 h2
          _ = (L₁ : ℝ) * ‖a - b‖ := by
              rw [show (L₁ : ℝ) = (6 * Real.sqrt n + 1) * (L : ℝ) from rfl]; ring
      by_cases hx : x ∈ closedBox 6
      · exact hbound x y hx
      · by_cases hy : y ∈ closedBox 6
        · rw [norm_sub_rev, norm_sub_rev x y]; exact hbound y x hy
        · rw [hg₀_supp x hx, hg₀_supp y hy, sub_self, norm_zero]; positivity
    have hcoord_lip : ∀ j : Fin m, LipschitzWith L₁ (fun x ↦ g₀ x j) := fun j ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        have h1 : |g₀ x j - g₀ y j| ≤ ‖g₀ x - g₀ y‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (g₀ x - g₀ y) j
        have h2 := hg₀_lip.dist_le_mul x y
        rw [dist_eq_norm, dist_eq_norm] at h2
        exact h1.trans h2
    have hcoord_supp : ∀ (j : Fin m) x, x ∉ closedBox 6 → g₀ x j = 0 := fun j x hx ↦ by
      simp [hg₀_supp x hx]
    have hcube_bound : ∀ Q ∈ 𝓕,
        ENNReal.ofReal (c_low * Q.side ^ n) ≤
          ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) *
            ∑ j : Fin m, ∫⁻ w in Q.dilate 3, fourierApproxEnergy (fun u ↦ g₀ u j) Q.side w := by
      intro Q hQ
      rcases h𝓕 Q hQ with ⟨hlev0, hsub0, hbad⟩
      have hQ3_sub5 : Q.dilate 3 ⊆ closedBox 5 := fun u hu i ↦ by
        have hcen := hsub0 Q.center_mem_toSet i
        simp only [DyadicCube.unitCube, DyadicCube.side, zpow_zero, Pi.zero_apply, Int.cast_zero,
          zero_mul, zero_add, one_mul] at hcen
        have hside_le : Q.side ≤ 1 := by
          rw [DyadicCube.side, ← zpow_zero (2 : ℝ)]
          exact zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hlev0
        have hui := abs_le.mp (hu i)
        rw [abs_le]; constructor <;> linarith
      have hbad0 : ε ≤ affineApproxErr g₀ Q := by
        have hcongr : affineApproxErr g₀ Q = affineApproxErr g Q :=
          affineApproxErr_congr_add_const 0 fun u hu ↦ by simp [hg₀_eq u (hQ3_sub5 hu)]
        rwa [hcongr]
      let D := Q.dilate 3
      let t := Q.side
      have ht : 0 < t := Q.side_pos
      have hD_meas : MeasurableSet D := Q.measurableSet_dilate 3
      have hdiam : ∀ x₀ ∈ D, ∀ u ∈ D, u - x₀ ∈ closedBox (3 * t) := fun x₀ hx₀ u hu i ↦ by
        have h1 := hu i; have h2 := hx₀ i
        rw [PiLp.sub_apply]
        have hrew : u i - x₀ i = (u i - Q.center i) - (x₀ i - Q.center i) := by ring
        rw [hrew]
        calc |(u i - Q.center i) - (x₀ i - Q.center i)|
            ≤ |u i - Q.center i| + |x₀ i - Q.center i| := abs_sub _ _
          _ ≤ 3 / 2 * t + 3 / 2 * t := add_le_add h1 h2
          _ = 3 * t := by ring
      have hpt_x₀ : ∀ x₀ ∈ D,
          ENNReal.ofReal (c_low * t ^ n) ≤
            ∑ j : Fin m, ∫⁻ u in D,
              ‖g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                  ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) := fun x₀ _ ↦ by
        let Alin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
          { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin m ↦
              (∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i * (v i : ℂ)).re
            map_add' := fun v₁ v₂ ↦ by
              ext j; simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r v ↦ by
              ext j
              simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.re_sum,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring }
        let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
          Alin.toContinuousLinearMap
        let b : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦
          (fourierLowPass (fun w ↦ g₀ w j) t x₀ -
            ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i * (x₀ i : ℂ)).re
        have hlow := lintegral_sub_affine_sq_ge_of_lipschitz hn hg₀_lip hε hbad0 A b
        have heq_norm : ∀ u : EuclideanSpace ℝ (Fin n),
            ‖g₀ u - (A u + b)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) =
              ∑ j : Fin m, ‖g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                  ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) := fun u ↦ by
          have hcoord_eq : ∀ j : Fin m, (g₀ u - (A u + b)) j =
              g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                  ((u i - x₀ i : ℝ) : ℂ)).re := fun j ↦ by
            simp only [PiLp.sub_apply, PiLp.add_apply, A, LinearMap.coe_toContinuousLinearMap',
              Alin, LinearMap.coe_mk, AddHom.coe_mk, b]
            have hsum_sub : ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                  ((u i - x₀ i : ℝ) : ℂ) =
                (∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i * (u i : ℂ)) -
                (∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i * (x₀ i : ℂ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
            rw [hsum_sub]; simp; ring
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            EuclideanSpace.real_norm_sq_eq]
          simp_rw [hcoord_eq]
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
            ENNReal.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        calc ENNReal.ofReal (c_low * t ^ n)
            ≤ ∫⁻ u in D, ‖g₀ u - (A u + b)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) := hlow
          _ = ∫⁻ u in D, ∑ j : Fin m,
                ‖g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                  ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                    ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) :=
              lintegral_congr heq_norm
          _ = ∑ j : Fin m, ∫⁻ u in D,
                ‖g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                  ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                    ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) := by
              refine lintegral_finsetSum _ fun j _ ↦ ?_
              have hcont : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦
                  g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                    ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                      ((u i - x₀ i : ℝ) : ℂ)).re :=
                (hcoord_lip j).continuous.sub (Complex.continuous_re.comp (continuous_const.add
                  (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
                    (Complex.continuous_ofReal.comp
                      ((PiLp.continuous_apply 2 _ i).sub continuous_const)))))
              exact (hcont.eNorm.measurable.pow_const 2).div_const _
      have hvolD_eq : volume D = ENNReal.ofReal ((3 * t) ^ n) := Q.volume_dilate (by norm_num)
      have hvolD_pos : volume D ≠ 0 := by
        rw [hvolD_eq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hvolD_top : volume D ≠ ⊤ := by rw [hvolD_eq]; exact ENNReal.ofReal_ne_top
      have hvol_fac : 2 * (volume D + volume (closedBox (n := n) (3 * t))) =
          volume D * ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) := by
        rw [hvolD_eq, volume_closedBox (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h6 : (2 * (3 * t)) ^ n = (2 : ℝ) ^ n * (3 * t) ^ n := by rw [mul_pow]
        rw [h6]; ring
      have hmeas_inner : ∀ j : Fin m, Measurable fun x₀ ↦ ∫⁻ u in D,
          ‖g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
            ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
              ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) := fun j ↦ by
        have hcont : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            g₀ p.2 j - (fourierLowPass (fun w ↦ g₀ w j) t p.1 +
              ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t p.1 i *
                ((p.2 i - p.1 i : ℝ) : ℂ)).re :=
          ((hcoord_lip j).continuous.comp continuous_snd).sub
            (Complex.continuous_re.comp
              (((continuous_fourierLowPass (hcoord_lip j).continuous (hcoord_supp j) t).comp
                  continuous_fst).add
                (continuous_finsetSum _ fun i _ ↦
                  ((continuous_fourierLowGrad (hcoord_lip j).continuous (hcoord_supp j) t i).comp
                      continuous_fst).mul
                    (Complex.continuous_ofReal.comp
                      (((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
                        ((PiLp.continuous_apply 2 _ i).comp continuous_fst))))))
        exact ((hcont.eNorm.measurable.pow_const 2).div_const _).lintegral_prod_right'
      have hdouble : volume D * ENNReal.ofReal (c_low * t ^ n) ≤
          volume D * (ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) *
            ∑ j : Fin m, ∫⁻ w in D, fourierApproxEnergy (fun u ↦ g₀ u j) t w) := by
        calc volume D * ENNReal.ofReal (c_low * t ^ n)
            = ∫⁻ _x₀ in D, ENNReal.ofReal (c_low * t ^ n) := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ x₀ in D, ∑ j : Fin m, ∫⁻ u in D,
                ‖g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                  ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                    ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) :=
              setLIntegral_mono' hD_meas hpt_x₀
          _ = ∑ j : Fin m, ∫⁻ x₀ in D, ∫⁻ u in D,
                ‖g₀ u j - (fourierLowPass (fun w ↦ g₀ w j) t x₀ +
                  ∑ i : Fin n, fourierLowGrad (fun w ↦ g₀ w j) t x₀ i *
                    ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) :=
              lintegral_finsetSum _ fun j _ ↦ hmeas_inner j
          _ ≤ ∑ j : Fin m, 2 * (volume D + volume (closedBox (n := n) (3 * t))) *
                ∫⁻ w in D, fourierApproxEnergy (fun u ↦ g₀ u j) t w :=
              Finset.sum_le_sum fun j _ ↦
                lintegral_fourierAffine_sq_le_energy (hcoord_lip j).continuous (hcoord_supp j)
                  ht hD_meas hdiam
          _ = volume D * (ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) *
                ∑ j : Fin m, ∫⁻ w in D, fourierApproxEnergy (fun u ↦ g₀ u j) t w) := by
              rw [← Finset.mul_sum, hvol_fac, mul_assoc]
      exact (ENNReal.mul_le_mul_iff_right hvolD_pos hvolD_top).mp hdouble
    let K : Finset ℤ := 𝓕.image DyadicCube.level
    have hpack_enn : ENNReal.ofReal (c_low * ∑ Q ∈ 𝓕, Q.side ^ n) ≤
        ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n) * (4 : ℝ) ^ n * (m : ℝ) * C_F) := by
      calc ENNReal.ofReal (c_low * ∑ Q ∈ 𝓕, Q.side ^ n)
          = ∑ Q ∈ 𝓕, ENNReal.ofReal (c_low * Q.side ^ n) := by
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ by
              exact mul_nonneg hc_low_pos.le (pow_nonneg Q.side_nonneg n)]
        _ ≤ ∑ Q ∈ 𝓕, ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) *
              ∑ j : Fin m, ∫⁻ w in Q.dilate 3, fourierApproxEnergy (fun u ↦ g₀ u j) Q.side w :=
            Finset.sum_le_sum hcube_bound
        _ = ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) *
              ∑ j : Fin m, ∑ Q ∈ 𝓕,
                ∫⁻ w in Q.dilate 3, fourierApproxEnergy (fun u ↦ g₀ u j) Q.side w := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) *
              ∑ j : Fin m, ∑ k ∈ K, ∑ Q ∈ 𝓕.filter (fun Q ↦ Q.level = k),
                ∫⁻ w in Q.dilate 3, fourierApproxEnergy (fun u ↦ g₀ u j) ((2 : ℝ) ^ k) w := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_fiberwise_of_maps_to (g := DyadicCube.level)
              (fun Q hQ ↦ Finset.mem_image_of_mem _ hQ)]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun Q hQ ↦ ?_
            rw [DyadicCube.side, (Finset.mem_filter.mp hQ).2]
        _ ≤ ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) *
              ∑ j : Fin m, ∑ k ∈ K,
                (4 : ℝ≥0∞) ^ n * ∫⁻ w, fourierApproxEnergy (fun u ↦ g₀ u j) ((2 : ℝ) ^ k) w := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun k _ ↦ sum_setLIntegral_dilate_three_le k _
                (fun Q hQ ↦ (Finset.mem_filter.mp hQ).2)
                (measurable_fourierApproxEnergy (hcoord_lip j).continuous (hcoord_supp j) _))
              zero_le
        _ = ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) * (4 : ℝ≥0∞) ^ n *
              ∑ j : Fin m, ∑ k ∈ K, ∫⁻ w, fourierApproxEnergy (fun u ↦ g₀ u j) ((2 : ℝ) ^ k) w := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n)) * (4 : ℝ≥0∞) ^ n *
              ∑ _j : Fin m, ENNReal.ofReal C_F := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              sum_lintegral_fourierApproxEnergy_le (hcoord_lip j) (hcoord_supp j) K) zero_le
        _ = ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ n) * (4 : ℝ) ^ n * (m : ℝ) * C_F) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_pow (by norm_num),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hpack_real : c_low * ∑ Q ∈ 𝓕, Q.side ^ n ≤
        2 * (1 + (2 : ℝ) ^ n) * (4 : ℝ) ^ n * (m : ℝ) * C_F :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpack_enn
    exact (le_div_iff₀ hc_low_pos).mpr (by linarith)

end DorronsoroProof

/-! ### Section 5: Dorronsoro Carleson packing theorem -/

/-- **Dorronsoro Carleson packing theorem** for Lipschitz maps $g : \mathbb{R}^n \to \mathbb{R}^m$:
for any $L \ge 0$ and $\varepsilon > 0$, there exists a constant $C = C(n, m, L, \varepsilon) \ge 0$
such that for every $L$-Lipschitz map $g$, every reference dyadic cube $Q_0$, and every finite
family $\mathcal{F}$ of dyadic subcubes $Q \subseteq Q_0$ with $\mathrm{affineApproxErr}(g, Q)
\ge \varepsilon$, the Carleson packing sum satisfies
$$\sum_{Q \in \mathcal{F}} \ell(Q)^n \le C \, \ell(Q_0)^n.$$ -/
theorem dorronsoro_bad_cube_packing (n m : ℕ) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
        LipschitzWith L g →
        ∀ (Q₀ : DyadicCube n) (𝓕 : Finset (DyadicCube n)),
          (∀ Q ∈ 𝓕, Q.level ≤ Q₀.level ∧ Q.toSet ⊆ Q₀.toSet ∧ ε ≤ affineApproxErr g Q) →
          ∑ Q ∈ 𝓕, Q.side ^ n ≤ C * Q₀.side ^ n := by
  obtain ⟨C, hC0, hC⟩ := dorronsoro_unit_cube_packing n m L hε
  refine ⟨C, hC0, fun g hg Q₀ 𝓕 h𝓕 ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (Q₀.coord i : ℝ) * Q₀.side
  let s₀ : ℝ := Q₀.side
  have hs₀ : 0 < s₀ := Q₀.side_pos
  let gScaled : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ s₀⁻¹ • (g (x₀ + s₀ • u) - g x₀)
  have hgScaled_lip : LipschitzWith L gScaled :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hrew : gScaled u - gScaled v = s₀⁻¹ • (g (x₀ + s₀ • u) - g (x₀ + s₀ • v)) := by
        simp only [gScaled, ← smul_sub, sub_sub_sub_cancel_right]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₀)]
      have hd := hg.dist_le_mul (x₀ + s₀ • u) (x₀ + s₀ • v)
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs₀] at hd
      calc s₀⁻¹ * ‖g (x₀ + s₀ • u) - g (x₀ + s₀ • v)‖
          ≤ s₀⁻¹ * ((L : ℝ) * (s₀ * ‖u - v‖)) :=
            mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hs₀.le)
        _ = (L : ℝ) * ‖u - v‖ := by field_simp [hs₀.ne']
  have hgScaled0 : gScaled 0 = 0 := by simp [gScaled]
  let rescale : DyadicCube n → DyadicCube n := fun Q ↦
    ⟨Q.level - Q₀.level, fun i ↦ Q.coord i - Q₀.coord i * (2 : ℤ) ^ (Q₀.level - Q.level).toNat⟩
  have hrescale_side : ∀ Q : DyadicCube n, (rescale Q).side = Q.side / s₀ := fun Q ↦ by
    simp only [rescale, DyadicCube.side, s₀, zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hrescale_mem : ∀ {Q : DyadicCube n}, Q.level ≤ Q₀.level →
      ∀ u : EuclideanSpace ℝ (Fin n), x₀ + s₀ • u ∈ Q.toSet ↔ u ∈ (rescale Q).toSet :=
    fun {Q} hlev u ↦ by
      have hd : (Q₀.level - Q.level).toNat = Q₀.level - Q.level := Int.toNat_of_nonneg (by omega)
      have h2d : ((2 : ℝ) ^ (Q₀.level - Q.level).toNat) * Q.side = s₀ := by
        rw [← zpow_natCast, hd]; simp only [DyadicCube.side, s₀]
        rw [← zpow_add₀ two_ne_zero]; congr 1; omega
      have hcoord_eq : ∀ i : Fin n, ((rescale Q).coord i : ℝ) * (rescale Q).side =
          ((Q.coord i : ℝ) * Q.side - x₀ i) / s₀ := fun i ↦ by
        simp only [rescale, x₀, hrescale_side Q]
        push_cast
        rw [show Q₀.side = s₀ from rfl]
        field_simp [hs₀.ne']
        rw [← h2d]; ring
      refine forall_congr' fun i ↦ ?_
      have hxi : (x₀ + s₀ • u) i = x₀ i + s₀ * u i := by simp [PiLp.add_apply, PiLp.smul_apply]
      simp_rw [add_mul, one_mul]
      rw [hxi, hcoord_eq i, hrescale_side Q]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor
      · rw [div_le_iff₀ hs₀]; linarith
      · rw [← add_div, lt_div_iff₀ hs₀]; linarith
      · rw [div_le_iff₀ hs₀] at h1; linarith
      · rw [← add_div, lt_div_iff₀ hs₀] at h2; linarith
  have hrescale_dil : ∀ {Q : DyadicCube n}, Q.level ≤ Q₀.level →
      ∀ u : EuclideanSpace ℝ (Fin n), x₀ + s₀ • u ∈ Q.dilate 3 ↔ u ∈ (rescale Q).dilate 3 :=
    fun {Q} hlev u ↦ by
      have hd : (Q₀.level - Q.level).toNat = Q₀.level - Q.level := Int.toNat_of_nonneg (by omega)
      have h2d : ((2 : ℝ) ^ (Q₀.level - Q.level).toNat) * Q.side = s₀ := by
        rw [← zpow_natCast, hd]; simp only [DyadicCube.side, s₀]
        rw [← zpow_add₀ two_ne_zero]; congr 1; omega
      refine forall_congr' fun i ↦ ?_
      have hcen : Q.center i = x₀ i + s₀ * (rescale Q).center i := by
        simp only [DyadicCube.center, rescale, x₀, hrescale_side Q]
        push_cast
        rw [show Q₀.side = s₀ from rfl]
        field_simp [hs₀.ne']
        rw [← h2d]; ring
      have hxi : (x₀ + s₀ • u) i - Q.center i = s₀ * (u i - (rescale Q).center i) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcen]; ring
      rw [hxi, abs_mul, abs_of_pos hs₀, hrescale_side Q,
        show (3 : ℝ) / 2 * (Q.side / s₀) = (3 / 2 * Q.side) / s₀ by ring,
        le_div_iff₀ hs₀, mul_comm (|u i - (rescale Q).center i|) s₀]
  have hrescale_err : ∀ {Q : DyadicCube n}, Q.level ≤ Q₀.level →
      affineApproxErr gScaled (rescale Q) = affineApproxErr g Q := fun {Q} hlev ↦ by
    simp only [affineApproxErr_def]; congr 1; ext δ
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨A, b, hA⟩
      refine ⟨A, s₀ • b + g x₀ - A x₀, fun v hv ↦ ?_⟩
      let u : EuclideanSpace ℝ (Fin n) := s₀⁻¹ • (v - x₀)
      have hv_eq : x₀ + s₀ • u = v := by simp [u, smul_smul, mul_inv_cancel₀ hs₀.ne']
      have hu : u ∈ (rescale Q).dilate 3 := (hrescale_dil hlev u).mp (by rwa [hv_eq])
      have h1 := hA u hu
      rw [hrescale_side Q] at h1
      have hnorm : ‖g v - (A v + (s₀ • b + g x₀ - A x₀))‖ =
          s₀ * ‖gScaled u - (A u + b)‖ := by
        have hrew : g v - (A v + (s₀ • b + g x₀ - A x₀)) = s₀ • (gScaled u - (A u + b)) := by
          have hAv : A v - A x₀ = s₀ • A u := by
            rw [← map_sub, ← map_smul]; congr 1; simp [u, smul_smul, mul_inv_cancel₀ hs₀.ne']
          simp only [gScaled, hv_eq, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hs₀.ne',
            one_smul]
          rw [show g v - (A v + (s₀ • b + g x₀ - A x₀)) = (g v - g x₀) - ((A v - A x₀) + s₀ • b)
            by abel, hAv]
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀]
      rw [hnorm]
      calc s₀ * ‖gScaled u - (A u + b)‖ ≤ s₀ * (δ * (Q.side / s₀)) :=
            mul_le_mul_of_nonneg_left h1 hs₀.le
        _ = δ * Q.side := by field_simp [hs₀.ne']
    · rintro ⟨A, b, hA⟩
      refine ⟨A, s₀⁻¹ • (A x₀ + b - g x₀), fun u hu ↦ ?_⟩
      have hv := hA (x₀ + s₀ • u) ((hrescale_dil hlev u).mpr hu)
      have hrew : gScaled u - (A u + s₀⁻¹ • (A x₀ + b - g x₀)) =
          s₀⁻¹ • (g (x₀ + s₀ • u) - (A (x₀ + s₀ • u) + b)) := by
        simp only [gScaled, map_add, map_smul, smul_sub, smul_add, smul_smul,
          inv_mul_cancel₀ hs₀.ne', one_smul]; abel
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₀), hrescale_side Q]
      calc s₀⁻¹ * ‖g (x₀ + s₀ • u) - (A (x₀ + s₀ • u) + b)‖
          ≤ s₀⁻¹ * (δ * Q.side) := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hs₀.le)
        _ = δ * (Q.side / s₀) := by ring
  have hinj : Set.InjOn rescale (𝓕 : Set (DyadicCube n)) := fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ by
    have h1 := (h𝓕 Q₁ hQ₁).1; have h2 := (h𝓕 Q₂ hQ₂).1
    have hlev_eq : Q₁.level = Q₂.level := by
      have := congrArg DyadicCube.level heq; simp only [rescale] at this; omega
    have hcoord_eq : Q₁.coord = Q₂.coord := by
      funext i
      have := congrFun (congrArg DyadicCube.coord heq) i
      simp only [rescale, hlev_eq] at this; omega
    cases Q₁; cases Q₂; simp only at hlev_eq hcoord_eq; subst hlev_eq; subst hcoord_eq; rfl
  have himg_good : ∀ Q' ∈ 𝓕.image rescale,
      Q'.level ≤ 0 ∧ Q'.toSet ⊆ (DyadicCube.unitCube n).toSet ∧
        ε ≤ affineApproxErr gScaled Q' := by
    intro Q' hQ'
    obtain ⟨Q, hQF, rfl⟩ := Finset.mem_image.mp hQ'
    rcases h𝓕 Q hQF with ⟨hlev, hsub, hbad⟩
    refine ⟨by simp [rescale]; omega, fun u hu ↦ ?_, by rwa [hrescale_err hlev]⟩
    have hmemQ : x₀ + s₀ • u ∈ Q.toSet := (hrescale_mem hlev u).mpr hu
    have hmemQ₀ : x₀ + s₀ • u ∈ Q₀.toSet := hsub hmemQ
    intro i
    have hi := hmemQ₀ i
    simp only [x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s₀,
      DyadicCube.unitCube, DyadicCube.side, zpow_zero, Pi.zero_apply, Int.cast_zero, zero_mul,
      zero_add, one_mul] at hi ⊢
    constructor <;> nlinarith [hs₀]
  have hpack := hC gScaled hgScaled_lip hgScaled0 (𝓕.image rescale) himg_good
  have hsum_eq : ∑ Q ∈ 𝓕, Q.side ^ n = (∑ Q' ∈ 𝓕.image rescale, Q'.side ^ n) * s₀ ^ n := by
    rw [Finset.sum_image hinj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [hrescale_side Q, div_pow, div_mul_cancel₀ _ (pow_pos hs₀ n).ne']
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_right hpack (pow_nonneg hs₀.le n)

/-- Countable `ENNReal` (`tsum`) formulation of Dorronsoro's Carleson packing theorem over all
dyadic subcubes $Q \subseteq Q_0$ with `affineApproxErr g Q ≥ ε`. -/
theorem dorronsoro_bad_cube_packing_tsum (n m : ℕ) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
        LipschitzWith L g →
        ∀ (Q₀ : DyadicCube n),
          ∑' (Q : {Q : DyadicCube n // Q.level ≤ Q₀.level ∧ Q.toSet ⊆ Q₀.toSet ∧
              ε ≤ affineApproxErr g Q}), ENNReal.ofReal (Q.1.side ^ n) ≤
            ENNReal.ofReal (C * Q₀.side ^ n) := by
  obtain ⟨C, hC0, hC⟩ := dorronsoro_bad_cube_packing n m L hε
  refine ⟨C, hC0, fun g hg Q₀ ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let 𝓕 : Finset (DyadicCube n) := s.image Subtype.val
  have hsum : ∑ Q ∈ s, ENNReal.ofReal (Q.1.side ^ n) =
      ENNReal.ofReal (∑ Q ∈ 𝓕, Q.side ^ n) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
      ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ pow_nonneg Q.1.side_nonneg n]
  rw [hsum]
  refine ENNReal.ofReal_le_ofReal (hC g hg Q₀ 𝓕 fun Q hQ ↦ ?_)
  obtain ⟨⟨Q, hgood⟩, _, rfl⟩ := Finset.mem_image.mp hQ
  exact hgood

end MeasureTheory

