module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gauss–Dirichlet Lattice-Point Counting and Null-Frontier Polyhedral Utilities

This module develops the general Gauss–Dirichlet / Davenport lattice-point counting theorem in
Euclidean space `Fin d → ℝ` equipped with Lebesgue product measure `MeasureTheory.volume`,
together with unit-cube tilings, measure-zero frontier closure rules, affine hyperplane nullity,
and nontrivial positive and sharpness witnesses.

Given a bounded set `P : Set (Fin d → ℝ)` whose topological frontier has Lebesgue measure zero
(`volume (frontier P) = 0`), the normalized lattice-point count
`(scaledLatticeSet P q).ncard / (q : ℝ) ^ d` converges to `volume.real P` as `q → ∞`. The proof
proceeds by Lebesgue dominated convergence on the indicator functions of the half-open scaled
unit-cube tiling `⋃ u ∈ scaledLatticeSet P q, scaledCube q u`.

## Main declarations

- **Scaled lattice sets**: `PaperLib.MeasureTheory.scaledLatticeSet`,
  `PaperLib.MeasureTheory.scaledLatticeSet_def`,
  `PaperLib.MeasureTheory.mem_scaledLatticeSet_iff`,
  `PaperLib.MeasureTheory.scaledLatticeSet_mono`,
  `PaperLib.MeasureTheory.scaledLatticeSet_empty`,
  `PaperLib.MeasureTheory.scaledLatticeSet_inter`,
  `PaperLib.MeasureTheory.scaledLatticeSet_union`,
  `PaperLib.MeasureTheory.scaledLatticeSet_sdiff`,
  `PaperLib.MeasureTheory.finite_scaledLatticeSet_of_isBounded`.
- **Scaled unit-cube tiling**: `PaperLib.MeasureTheory.scaledCube`,
  `PaperLib.MeasureTheory.scaledCube_def`, `PaperLib.MeasureTheory.mem_scaledCube_iff`,
  `PaperLib.MeasureTheory.left_mem_scaledCube`,
  `PaperLib.MeasureTheory.measurableSet_scaledCube`, `PaperLib.MeasureTheory.volume_scaledCube`,
  `PaperLib.MeasureTheory.volume_real_scaledCube`,
  `PaperLib.MeasureTheory.pairwiseDisjoint_scaledCube`,
  `PaperLib.MeasureTheory.eq_floor_of_mem_scaledCube`,
  `PaperLib.MeasureTheory.mem_scaledCube_floor`,
  `PaperLib.MeasureTheory.dist_le_of_mem_scaledCube`,
  `PaperLib.MeasureTheory.dist_floor_div_le`,
  `PaperLib.MeasureTheory.mem_biUnion_scaledCube_iff`,
  `PaperLib.MeasureTheory.volume_biUnion_scaledCube`,
  `PaperLib.MeasureTheory.volume_real_biUnion_scaledCube`.
- **Lattice-point counting**:
  `PaperLib.MeasureTheory.nullMeasurableSet_of_volume_frontier_eq_zero`,
  `PaperLib.MeasureTheory.volume_interior_eq_of_frontier_zero`,
  `PaperLib.MeasureTheory.volume_closure_eq_of_frontier_zero`,
  `PaperLib.MeasureTheory.volume_real_interior_eq_of_frontier_zero`,
  `PaperLib.MeasureTheory.volume_real_closure_eq_of_frontier_zero`,
  `PaperLib.MeasureTheory.tendsto_ncard_scaledLatticeSet_div_pow`,
  `PaperLib.MeasureTheory.tendsto_ncard_scaledLatticeSet_pow_div_pow`.
- **Frontier & hyperplane utilities**:
  `PaperLib.MeasureTheory.volume_frontier_inter_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_union_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_compl_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_sdiff_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_biUnion_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_biInter_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_translate_eq_zero`,
  `PaperLib.MeasureTheory.volume_linear_hyperplane_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_halfspace_ge_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_halfspace_le_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_halfspace_gt_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_halfspace_lt_eq_zero`,
  `PaperLib.MeasureTheory.volume_coord_eq_zero`,
  `PaperLib.MeasureTheory.volume_coord_linear_eq_zero`,
  `PaperLib.MeasureTheory.volume_eq_of_subset_union_null`,
  `PaperLib.MeasureTheory.volume_real_eq_of_subset_union_null`.
- **Witnesses**: `PaperLib.MeasureTheory.isBounded_unitCube`,
  `PaperLib.MeasureTheory.volume_frontier_unitCube`,
  `PaperLib.MeasureTheory.volume_real_pi_Ico_zero_one`,
  `PaperLib.MeasureTheory.scaledLatticeSet_unitCube`,
  `PaperLib.MeasureTheory.ncard_scaledLatticeSet_unitCube`,
  `PaperLib.MeasureTheory.tendsto_ncard_scaledLatticeSet_unitCube`,
  `PaperLib.MeasureTheory.infinite_scaledLatticeSet_singleton_zero_at_zero`,
  `PaperLib.MeasureTheory.isBounded_rationalSliceUnitSquare`,
  `PaperLib.MeasureTheory.volume_rationalSliceUnitSquare_eq_zero`,
  `PaperLib.MeasureTheory.volume_real_rationalSliceUnitSquare_eq_zero`,
  `PaperLib.MeasureTheory.scaledLatticeSet_rationalSliceUnitSquare`,
  `PaperLib.MeasureTheory.ncard_scaledLatticeSet_rationalSliceUnitSquare`,
  `PaperLib.MeasureTheory.not_tendsto_ncard_scaledLatticeSet_rationalSliceUnitSquare`,
  `PaperLib.MeasureTheory.volume_frontier_rationalSliceUnitSquare_ne_zero`.
-/

public section

noncomputable section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open scoped ENNReal Topology Function

/-! ### Scaled lattice sets -/

section ScaledLatticeSet

/-- The integer lattice points `u : Fin d → ℤ` whose rescaling `q⁻¹ • u` lies in `P`.
For meaningful rescaling, pass `0 < q`; when `q = 0`, Lean's totalized division sends every
coordinate to `0`. -/
@[expose]
def scaledLatticeSet {d : ℕ} (P : Set (Fin d → ℝ)) (q : ℕ) : Set (Fin d → ℤ) :=
  {u : Fin d → ℤ | (fun i ↦ (u i : ℝ) / (q : ℝ)) ∈ P}

/-- Unfolding lemma for `scaledLatticeSet`. -/
lemma scaledLatticeSet_def {d : ℕ} (P : Set (Fin d → ℝ)) (q : ℕ) :
    scaledLatticeSet P q = {u : Fin d → ℤ | (fun i ↦ (u i : ℝ) / (q : ℝ)) ∈ P} :=
  rfl

/-- Membership characterization for `scaledLatticeSet`. -/
@[simp, grind =]
lemma mem_scaledLatticeSet_iff {d : ℕ} {P : Set (Fin d → ℝ)} {q : ℕ} {u : Fin d → ℤ} :
    u ∈ scaledLatticeSet P q ↔ (fun i ↦ (u i : ℝ) / (q : ℝ)) ∈ P :=
  Iff.rfl

/-- `scaledLatticeSet` is monotone in the target region `P`. -/
theorem scaledLatticeSet_mono {d : ℕ} {P Q : Set (Fin d → ℝ)} (h : P ⊆ Q) (q : ℕ) :
    scaledLatticeSet P q ⊆ scaledLatticeSet Q q :=
  fun _ hu ↦ h hu

/-- The scaled lattice set of the empty set is empty. -/
@[simp]
lemma scaledLatticeSet_empty {d : ℕ} (q : ℕ) :
    scaledLatticeSet (∅ : Set (Fin d → ℝ)) q = ∅ := by
  ext u; simp

/-- `scaledLatticeSet` commutes with binary intersection. -/
lemma scaledLatticeSet_inter {d : ℕ} (P Q : Set (Fin d → ℝ)) (q : ℕ) :
    scaledLatticeSet (P ∩ Q) q = scaledLatticeSet P q ∩ scaledLatticeSet Q q := by
  ext u; simp

/-- `scaledLatticeSet` commutes with binary union. -/
lemma scaledLatticeSet_union {d : ℕ} (P Q : Set (Fin d → ℝ)) (q : ℕ) :
    scaledLatticeSet (P ∪ Q) q = scaledLatticeSet P q ∪ scaledLatticeSet Q q := by
  ext u; simp

/-- `scaledLatticeSet` commutes with set difference. -/
lemma scaledLatticeSet_sdiff {d : ℕ} (P Q : Set (Fin d → ℝ)) (q : ℕ) :
    scaledLatticeSet (P \ Q) q = scaledLatticeSet P q \ scaledLatticeSet Q q := by
  ext u; simp

/-- A bounded subset `P` of `Fin d → ℝ` contains only finitely many `q⁻¹`-rescaled integer lattice
points whenever `0 < q`. -/
theorem finite_scaledLatticeSet_of_isBounded {d : ℕ} {P : Set (Fin d → ℝ)}
    (hB : Bornology.IsBounded P) {q : ℕ} (hq : 0 < q) :
    (scaledLatticeSet P q).Finite := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : Fin d → ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let M : ℤ := ⌈max R 0 * (q : ℝ)⌉
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-M) M).subset fun u hu i _ ↦ ?_
  have hmem : (fun j ↦ (u j : ℝ) / (q : ℝ)) ∈ Metric.closedBall (0 : Fin d → ℝ) R := hR hu
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hi : |(u i : ℝ) / (q : ℝ)| ≤ R :=
    (Real.norm_eq_abs _).symm.trans_le <|
      (norm_le_pi_norm (fun j ↦ (u j : ℝ) / (q : ℝ)) i).trans hmem
  rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos] at hi
  have hi' : |(u i : ℝ)| ≤ (M : ℝ) :=
    hi.trans ((mul_le_mul_of_nonneg_right (le_max_left R 0) hqpos.le).trans (Int.le_ceil _))
  rw [abs_le] at hi'
  exact ⟨by exact_mod_cast hi'.1, by exact_mod_cast hi'.2⟩

end ScaledLatticeSet

/-! ### Scaled half-open unit-cube tiling -/

section ScaledCube

/-- The half-open cube of side length `q⁻¹` anchored at `q⁻¹ • u` in `Fin d → ℝ`:
`∏ i, [u i / q, (u i + 1) / q)`. -/
@[expose]
def scaledCube {d : ℕ} (q : ℕ) (u : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico ((u i : ℝ) / (q : ℝ)) (((u i : ℝ) + 1) / (q : ℝ))

/-- Unfolding lemma for `scaledCube`. -/
lemma scaledCube_def {d : ℕ} (q : ℕ) (u : Fin d → ℤ) :
    scaledCube q u =
      Set.univ.pi fun i ↦ Set.Ico ((u i : ℝ) / (q : ℝ)) (((u i : ℝ) + 1) / (q : ℝ)) :=
  rfl

/-- Coordinatewise membership characterization for `scaledCube`. -/
@[grind =]
lemma mem_scaledCube_iff {d : ℕ} {q : ℕ} {u : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ scaledCube q u ↔
      ∀ i : Fin d, (u i : ℝ) / (q : ℝ) ≤ x i ∧ x i < ((u i : ℝ) + 1) / (q : ℝ) := by
  simp [scaledCube_def]

/-- When `0 < q`, the corner point `q⁻¹ • u` belongs to `scaledCube q u`. -/
lemma left_mem_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) (u : Fin d → ℤ) :
    (fun i ↦ (u i : ℝ) / (q : ℝ)) ∈ scaledCube q u := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [mem_scaledCube_iff]
  exact fun i ↦ ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one _) hqpos⟩

/-- Every `scaledCube q u` is Borel measurable. -/
theorem measurableSet_scaledCube {d : ℕ} (q : ℕ) (u : Fin d → ℤ) :
    MeasurableSet (scaledCube q u) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- When `0 < q`, each `scaledCube q u` has Lebesgue measure
`ENNReal.ofReal ((1 / (q : ℝ)) ^ d)`. -/
theorem volume_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) (u : Fin d → ℤ) :
    volume (scaledCube q u) = ENNReal.ofReal ((1 / (q : ℝ)) ^ d) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [scaledCube_def, volume_pi_pi]
  simp only [Real.volume_Ico]
  have hdiff : ∀ i : Fin d,
      ((u i : ℝ) + 1) / (q : ℝ) - (u i : ℝ) / (q : ℝ) = 1 / (q : ℝ) := fun i ↦ by
    rw [← sub_div, add_sub_cancel_left]
  simp_rw [hdiff]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))]

/-- When `0 < q`, each `scaledCube q u` has real Lebesgue volume `1 / (q : ℝ) ^ d`. -/
theorem volume_real_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) (u : Fin d → ℤ) :
    volume.real (scaledCube q u) = 1 / (q : ℝ) ^ d := by
  rw [Measure.real, volume_scaledCube hq u,
    ENNReal.toReal_ofReal (by positivity), one_div_pow]

/-- When `0 < q`, the cubes `scaledCube q u` for distinct `u : Fin d → ℤ` are pairwise disjoint. -/
theorem pairwiseDisjoint_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) :
    Pairwise (Disjoint on scaledCube (d := d) q) := by
  intro u v huv
  rw [Function.onFun, Set.disjoint_left]
  intro x hxu hxv
  apply huv
  ext i
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [mem_scaledCube_iff] at hxu hxv
  have hu₁ : (u i : ℝ) ≤ x i * (q : ℝ) := (div_le_iff₀ hqpos).mp (hxu i).1
  have hu₂ : x i * (q : ℝ) < (u i : ℝ) + 1 := (lt_div_iff₀ hqpos).mp (hxu i).2
  have hv₁ : (v i : ℝ) ≤ x i * (q : ℝ) := (div_le_iff₀ hqpos).mp (hxv i).1
  have hv₂ : x i * (q : ℝ) < (v i : ℝ) + 1 := (lt_div_iff₀ hqpos).mp (hxv i).2
  have huv₁ : (u i : ℤ) < v i + 1 := by exact_mod_cast hu₁.trans_lt hv₂
  have hvu₁ : (v i : ℤ) < u i + 1 := by exact_mod_cast hv₁.trans_lt hu₂
  omega

/-- If `0 < q` and `x ∈ scaledCube q u`, then `u` is uniquely determined as the coordinatewise
floor `i ↦ ⌊(q : ℝ) * x i⌋`. -/
theorem eq_floor_of_mem_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) {u : Fin d → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ scaledCube q u) :
    u = fun i ↦ ⌊(q : ℝ) * x i⌋ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [mem_scaledCube_iff] at hx
  ext i
  symm
  rw [Int.floor_eq_iff]
  exact ⟨by linarith [(div_le_iff₀ hqpos).mp (hx i).1],
    by linarith [(lt_div_iff₀ hqpos).mp (hx i).2]⟩

/-- For every `0 < q` and every `x : Fin d → ℝ`, `x` belongs to the scaled cube anchored at the
coordinatewise floor `i ↦ ⌊(q : ℝ) * x i⌋`. -/
theorem mem_scaledCube_floor {d : ℕ} {q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    x ∈ scaledCube q (fun i ↦ ⌊(q : ℝ) * x i⌋) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [mem_scaledCube_iff]
  intro i
  constructor
  · rw [div_le_iff₀ hqpos, mul_comm (x i) (q : ℝ)]
    exact Int.floor_le ((q : ℝ) * x i)
  · rw [lt_div_iff₀ hqpos, mul_comm (x i) (q : ℝ)]
    exact Int.lt_floor_add_one ((q : ℝ) * x i)

/-- Every point `x ∈ scaledCube q u` is within `L∞`-distance `1 / (q : ℝ)` of the corner
`q⁻¹ • u` whenever `0 < q`. -/
theorem dist_le_of_mem_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) {u : Fin d → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ scaledCube q u) :
    dist x (fun i ↦ (u i : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))]
  intro i
  rw [mem_scaledCube_iff] at hx
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
  have hlt : x i - (u i : ℝ) / (q : ℝ) < 1 / (q : ℝ) := by
    calc x i - (u i : ℝ) / (q : ℝ)
      _ < ((u i : ℝ) + 1) / (q : ℝ) - (u i : ℝ) / (q : ℝ) := sub_lt_sub_right (hx i).2 _
      _ = 1 / (q : ℝ) := by rw [← sub_div, add_sub_cancel_left]
  exact hlt.le

/-- Every `x : Fin d → ℝ` lies within `L∞`-distance `1 / (q : ℝ)` of its floor-grid approximation
`i ↦ (⌊(q : ℝ) * x i⌋ : ℝ) / q` whenever `0 < q`. -/
theorem dist_floor_div_le {d : ℕ} {q : ℕ} (hq : 0 < q) (x : Fin d → ℝ) :
    dist x (fun i ↦ (⌊(q : ℝ) * x i⌋ : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) :=
  dist_le_of_mem_scaledCube hq (mem_scaledCube_floor hq x)

/-- Membership in a union of scaled cubes `⋃ u ∈ S, scaledCube q u` is equivalent to the
coordinatewise floor `i ↦ ⌊(q : ℝ) * x i⌋` belonging to `S` (for `0 < q`). -/
theorem mem_biUnion_scaledCube_iff {d : ℕ} {q : ℕ} (hq : 0 < q) (S : Set (Fin d → ℤ))
    (x : Fin d → ℝ) :
    x ∈ (⋃ u ∈ S, scaledCube q u) ↔ (fun i ↦ ⌊(q : ℝ) * x i⌋) ∈ S := by
  constructor
  · intro hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨u, huS, hxu⟩ := hx
    rwa [← eq_floor_of_mem_scaledCube hq hxu]
  · intro hmem
    exact Set.mem_biUnion hmem (mem_scaledCube_floor hq x)

/-- For `0 < q` and any finite `S : Set (Fin d → ℤ)`, the Lebesgue measure of the disjoint union
`⋃ u ∈ S, scaledCube q u` equals `(S.ncard : ℝ≥0∞) * ENNReal.ofReal ((1 / (q : ℝ)) ^ d)`. -/
theorem volume_biUnion_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) {S : Set (Fin d → ℤ)}
    (hS : S.Finite) :
    volume (⋃ u ∈ S, scaledCube q u) =
      (S.ncard : ℝ≥0∞) * ENNReal.ofReal ((1 / (q : ℝ)) ^ d) := by
  have hunion : (⋃ u ∈ S, scaledCube q u) = ⋃ u ∈ hS.toFinset, scaledCube q u := by
    ext x; simp
  rw [hunion, measure_biUnion_finset]
  · simp_rw [volume_scaledCube hq]
    rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]
  · exact (pairwiseDisjoint_scaledCube hq).set_pairwise _
  · exact fun u _ ↦ measurableSet_scaledCube q u

/-- For `0 < q` and any finite `S : Set (Fin d → ℤ)`, the real Lebesgue volume of the union
`⋃ u ∈ S, scaledCube q u` equals `(S.ncard : ℝ) / (q : ℝ) ^ d`. -/
theorem volume_real_biUnion_scaledCube {d : ℕ} {q : ℕ} (hq : 0 < q) {S : Set (Fin d → ℤ)}
    (hS : S.Finite) :
    volume.real (⋃ u ∈ S, scaledCube q u) = (S.ncard : ℝ) / (q : ℝ) ^ d := by
  rw [Measure.real, volume_biUnion_scaledCube hq hS, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), one_div_pow, mul_one_div]

end ScaledCube

/-! ### Null-frontier measurability and Gauss–Dirichlet lattice-point counting -/

section NullFrontierMeasure

variable {E : Type*} [TopologicalSpace E] [MeasureSpace E]

/-- Any set whose topological frontier has `volume` zero is `NullMeasurableSet` for `volume`. -/
theorem nullMeasurableSet_of_volume_frontier_eq_zero [OpensMeasurableSpace E] {P : Set E}
    (hF : volume (frontier P) = 0) : NullMeasurableSet P volume :=
  nullMeasurableSet_of_null_frontier hF

/-- If `volume (frontier P) = 0`, then `interior P` has the same `volume` as `P`. -/
theorem volume_interior_eq_of_frontier_zero {P : Set E} (hF : volume (frontier P) = 0) :
    volume (interior P) = volume P :=
  measure_interior_of_null_frontier hF

/-- If `volume (frontier P) = 0`, then `closure P` has the same `volume` as `P`. -/
theorem volume_closure_eq_of_frontier_zero {P : Set E} (hF : volume (frontier P) = 0) :
    volume (closure P) = volume P :=
  measure_closure_of_null_frontier hF

/-- Real-valued version of `volume_interior_eq_of_frontier_zero`. -/
theorem volume_real_interior_eq_of_frontier_zero {P : Set E} (hF : volume (frontier P) = 0) :
    volume.real (interior P) = volume.real P := by
  simp only [Measure.real, volume_interior_eq_of_frontier_zero hF]

/-- Real-valued version of `volume_closure_eq_of_frontier_zero`. -/
theorem volume_real_closure_eq_of_frontier_zero {P : Set E} (hF : volume (frontier P) = 0) :
    volume.real (closure P) = volume.real P := by
  simp only [Measure.real, volume_closure_eq_of_frontier_zero hF]

end NullFrontierMeasure

section LatticeCounting

private lemma eventually_floor_mem_ball {d : ℕ} (x : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in Filter.atTop,
      (fun i ↦ (⌊(q : ℝ) * x i⌋ : ℝ) / (q : ℝ)) ∈ Metric.ball x ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun q hq ↦ ?_⟩
  have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hq)
  have hqN : (N : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hq)
  have hqRpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  rw [Metric.mem_ball, dist_comm]
  refine (dist_floor_div_le hqpos x).trans_lt ?_
  rw [div_lt_iff₀ hqRpos]
  have h1 : 1 < (N : ℝ) * ε := by
    calc (1 : ℝ)
      _ = (1 / ε) * ε := by field_simp
      _ < (N : ℝ) * ε := mul_lt_mul_of_pos_right hN hε
  calc (1 : ℝ)
    _ < (N : ℝ) * ε := h1
    _ ≤ (q : ℝ) * ε := mul_le_mul_of_nonneg_right hqN hε.le
    _ = ε * (q : ℝ) := mul_comm _ _

/-- **Gauss–Dirichlet / Davenport lattice-point counting theorem**: for any bounded set
`P : Set (Fin d → ℝ)` with `volume (frontier P) = 0`, the normalized lattice-point counts
`((scaledLatticeSet P q).ncard : ℝ) / (q : ℝ) ^ d` converge to `volume.real P` as `q → ∞`. -/
theorem tendsto_ncard_scaledLatticeSet_div_pow {d : ℕ} {P : Set (Fin d → ℝ)}
    (hB : Bornology.IsBounded P) (hF : volume (frontier P) = 0) :
    Filter.Tendsto (fun q : ℕ ↦ ((scaledLatticeSet P q).ncard : ℝ) / (q : ℝ) ^ d)
      Filter.atTop (nhds (volume.real P)) := by
  let U : ℕ → Set (Fin d → ℝ) := fun q ↦ ⋃ u ∈ scaledLatticeSet P q, scaledCube q u
  let F : ℕ → (Fin d → ℝ) → ℝ := fun q ↦ (U q).indicator (1 : (Fin d → ℝ) → ℝ)
  let f : (Fin d → ℝ) → ℝ := (interior P).indicator (1 : (Fin d → ℝ) → ℝ)
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : Fin d → ℝ)
  let K : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) (max R 0 + 1)
  let bound : (Fin d → ℝ) → ℝ := K.indicator (1 : (Fin d → ℝ) → ℝ)
  have hU_meas : ∀ q : ℕ, 0 < q → MeasurableSet (U q) := fun q hq ↦
    MeasurableSet.biUnion (finite_scaledLatticeSet_of_isBounded hB hq).countable
      fun u _ ↦ measurableSet_scaledCube q u
  have hF_meas : ∀ᶠ q : ℕ in Filter.atTop, AEStronglyMeasurable (F q) volume :=
    Filter.eventually_atTop.mpr ⟨1, fun q hq ↦
      aestronglyMeasurable_const.indicator (hU_meas q (lt_of_lt_of_le Nat.zero_lt_one hq))⟩
  have hU_sub : ∀ q : ℕ, 0 < q → U q ⊆ K := by
    intro q hq x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨u, huP, hxu⟩ := hx
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hd1 : dist x (fun i ↦ (u i : ℝ) / (q : ℝ)) ≤ 1 :=
      (dist_le_of_mem_scaledCube hq hxu).trans (div_le_one_of_le₀ hq1 (by positivity))
    have hd2 : dist (fun i ↦ (u i : ℝ) / (q : ℝ)) 0 ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR huP)).trans (le_max_left R 0)
    rw [Metric.mem_closedBall]
    calc dist x 0
      _ ≤ dist x (fun i ↦ (u i : ℝ) / (q : ℝ)) + dist (fun i ↦ (u i : ℝ) / (q : ℝ)) 0 :=
          dist_triangle _ _ _
      _ ≤ 1 + max R 0 := add_le_add hd1 hd2
      _ = max R 0 + 1 := add_comm _ _
  have h_bound : ∀ᶠ q : ℕ in Filter.atTop, ∀ᵐ x ∂volume, ‖F q x‖ ≤ bound x := by
    refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ Filter.Eventually.of_forall fun x ↦ ?_⟩
    have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one hq
    by_cases hx : x ∈ U q
    · have hxK : x ∈ K := hU_sub q hqpos hx
      simp [F, bound, hx, hxK]
    · simp only [F, bound, Set.indicator_of_notMem hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h_int_bound : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (by simp [Metric.isBounded_closedBall.measure_lt_top.ne])
  have h_lim : ∀ᵐ x ∂volume, Filter.Tendsto (fun q : ℕ ↦ F q x) Filter.atTop (nhds (f x)) := by
    have hae : ∀ᵐ x ∂volume, x ∉ frontier P := by
      rw [ae_iff]
      simpa using hF
    filter_upwards [hae] with x hx
    have hmem : x ∈ interior P ∪ interior Pᶜ := by
      rw [← compl_frontier_eq_union_interior]
      exact hx
    rcases hmem with hxint | hxext
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, eventually_floor_mem_ball x hε] with q hq hbq
      have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one hq
      have hxU : x ∈ U q :=
        (mem_biUnion_scaledCube_iff hqpos (scaledLatticeSet P q) x).mpr
          (mem_scaledLatticeSet_iff.mpr (interior_subset (hball hbq)))
      simp [F, f, hxU, hxint]
    · have hxnot : x ∉ interior P := fun h ↦ interior_subset hxext (interior_subset h)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxext
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, eventually_floor_mem_ball x hε] with q hq hbq
      have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one hq
      have hxU : x ∉ U q := by
        rw [mem_biUnion_scaledCube_iff hqpos]
        exact interior_subset (hball hbq)
      simp [F, f, hxU, hxnot]
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound h_int_bound h_lim
  have hf_int : ∫ x, f x ∂volume = volume.real P := by
    dsimp only [f]
    rw [integral_indicator_one isOpen_interior.measurableSet,
      volume_real_interior_eq_of_frontier_zero hF]
  rw [hf_int] at hdct
  refine hdct.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with q hq
  have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one hq
  dsimp only [F]
  rw [integral_indicator_one (hU_meas q hqpos)]
  exact volume_real_biUnion_scaledCube hqpos (finite_scaledLatticeSet_of_isBounded hB hqpos)

/-- Prime-power (or any integer-base `1 < p`) subsequence corollary of the Gauss–Dirichlet
lattice-point counting theorem. -/
theorem tendsto_ncard_scaledLatticeSet_pow_div_pow {d : ℕ} {P : Set (Fin d → ℝ)}
    (hB : Bornology.IsBounded P) (hF : volume (frontier P) = 0) {p : ℕ} (hp : 1 < p) :
    Filter.Tendsto
      (fun e : ℕ ↦ ((scaledLatticeSet P (p ^ e)).ncard : ℝ) / ((p ^ e : ℕ) : ℝ) ^ d)
      Filter.atTop (nhds (volume.real P)) :=
  (tendsto_ncard_scaledLatticeSet_div_pow hB hF).comp <|
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ (hn.trans_lt (Nat.lt_pow_self hp)).le⟩

end LatticeCounting

/-! ### Measure-zero frontier closure rules and affine hyperplanes -/

section FrontierClosure

variable {E : Type*} [TopologicalSpace E] [MeasureSpace E]

/-- If two sets have `volume`-zero frontiers, so does their intersection. -/
theorem volume_frontier_inter_eq_zero {P Q : Set E}
    (hP : volume (frontier P) = 0) (hQ : volume (frontier Q) = 0) :
    volume (frontier (P ∩ Q)) = 0 :=
  null_frontier_inter hP hQ

/-- If two sets have `volume`-zero frontiers, so does their union. -/
theorem volume_frontier_union_eq_zero {P Q : Set E}
    (hP : volume (frontier P) = 0) (hQ : volume (frontier Q) = 0) :
    volume (frontier (P ∪ Q)) = 0 :=
  measure_mono_null
    ((frontier_union_subset P Q).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
    (measure_union_null hP hQ)

/-- If `P` has `volume`-zero frontier, so does its complement `Pᶜ`. -/
theorem volume_frontier_compl_eq_zero {P : Set E} (hP : volume (frontier P) = 0) :
    volume (frontier Pᶜ) = 0 := by
  rwa [frontier_compl]

/-- If two sets have `volume`-zero frontiers, so does their set difference `P \ Q`. -/
theorem volume_frontier_sdiff_eq_zero {P Q : Set E}
    (hP : volume (frontier P) = 0) (hQ : volume (frontier Q) = 0) :
    volume (frontier (P \ Q)) = 0 :=
  volume_frontier_inter_eq_zero hP (volume_frontier_compl_eq_zero hQ)

/-- A finite union of sets with `volume`-zero frontiers has `volume`-zero frontier. -/
theorem volume_frontier_biUnion_eq_zero {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set E} (hf : ∀ i ∈ s, volume (frontier (f i)) = 0) :
    volume (frontier (⋃ i ∈ s, f i)) = 0 := by
  classical
  have h : (⋃ i ∈ s, f i) = ⋃ i ∈ hs.toFinset, f i := by ext x; simp
  rw [h]
  suffices ∀ (t : Finset ι), (∀ i ∈ t, volume (frontier (f i)) = 0) →
      volume (frontier (⋃ i ∈ t, f i)) = 0 from
    this hs.toFinset fun i hi ↦ hf i (hs.mem_toFinset.mp hi)
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t _ ih =>
    intro ht
    rw [Finset.set_biUnion_insert]
    exact volume_frontier_union_eq_zero (ht a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))

/-- A finite intersection of sets with `volume`-zero frontiers has `volume`-zero frontier. -/
theorem volume_frontier_biInter_eq_zero {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set E} (hf : ∀ i ∈ s, volume (frontier (f i)) = 0) :
    volume (frontier (⋂ i ∈ s, f i)) = 0 := by
  classical
  have h : (⋂ i ∈ s, f i) = ⋂ i ∈ hs.toFinset, f i := by ext x; simp
  rw [h]
  suffices ∀ (t : Finset ι), (∀ i ∈ t, volume (frontier (f i)) = 0) →
      volume (frontier (⋂ i ∈ t, f i)) = 0 from
    this hs.toFinset fun i hi ↦ hf i (hs.mem_toFinset.mp hi)
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t _ ih =>
    intro ht
    have hins : (⋂ i ∈ insert a t, f i) = f a ∩ ⋂ i ∈ t, f i := by
      ext x
      simp [Finset.mem_insert]
    rw [hins]
    exact volume_frontier_inter_eq_zero (ht a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))

end FrontierClosure

section FrontierTranslate

/-- A left translate of a set with `volume`-zero frontier also has `volume`-zero frontier, for any
left-invariant measure on a topological additive group. -/
theorem volume_frontier_translate_eq_zero {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] [MeasureSpace E] [MeasurableAdd E]
    [Measure.IsAddLeftInvariant (volume : Measure E)]
    (a : E) {P : Set E} (hP : volume (frontier P) = 0) :
    volume (frontier ((fun x ↦ a + x) '' P)) = 0 := by
  have hfr : frontier ((fun x ↦ a + x) '' P) = (fun x ↦ a + x) '' frontier P :=
    ((Homeomorph.addLeft a).image_frontier P).symm
  rw [hfr, Set.image_add_left, measure_preimage_add volume (-a) (frontier P)]
  exact hP

end FrontierTranslate

section Hyperplanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Every affine hyperplane `{x : E | ℓ x = c}` defined by a nonzero real linear functional `ℓ`
in a finite-dimensional real normed space with an additive Haar `volume` has measure zero. -/
theorem volume_linear_hyperplane_eq_zero (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) :
    volume {x : E | ℓ x = c} = 0 := by
  rcases Set.eq_empty_or_nonempty {x : E | ℓ x = c} with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, measure_empty]
  have hker : LinearMap.ker ℓ ≠ ⊤ := by
    intro htop
    apply hℓ
    ext x
    exact LinearMap.mem_ker.mp (by rw [htop]; trivial)
  have hset : {x : E | ℓ x = c} = (fun x ↦ x + (-x₀)) ⁻¹' (LinearMap.ker ℓ : Set E) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      map_add, map_neg]
    have hx0' : ℓ x₀ = c := hx₀
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right volume (-x₀) (LinearMap.ker ℓ : Set E)]
  exact Measure.addHaar_submodule volume (LinearMap.ker ℓ) hker

/-- The closed half-space `{x : E | c ≤ ℓ x}` defined by a nonzero real linear functional has
`volume`-zero frontier. -/
theorem volume_frontier_halfspace_ge_eq_zero (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) :
    volume (frontier {x : E | c ≤ ℓ x}) = 0 :=
  measure_mono_null
    ((frontier_le_subset_eq continuous_const ℓ.continuous_of_finiteDimensional).trans
      fun _ hx ↦ Eq.symm hx)
    (volume_linear_hyperplane_eq_zero ℓ hℓ c)

/-- The closed half-space `{x : E | ℓ x ≤ c}` defined by a nonzero real linear functional has
`volume`-zero frontier. -/
theorem volume_frontier_halfspace_le_eq_zero (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) :
    volume (frontier {x : E | ℓ x ≤ c}) = 0 :=
  measure_mono_null
    (frontier_le_subset_eq ℓ.continuous_of_finiteDimensional continuous_const)
    (volume_linear_hyperplane_eq_zero ℓ hℓ c)

/-- The open half-space `{x : E | c < ℓ x}` defined by a nonzero real linear functional has
`volume`-zero frontier. -/
theorem volume_frontier_halfspace_gt_eq_zero (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) :
    volume (frontier {x : E | c < ℓ x}) = 0 :=
  measure_mono_null
    ((frontier_lt_subset_eq continuous_const ℓ.continuous_of_finiteDimensional).trans
      fun _ hx ↦ Eq.symm hx)
    (volume_linear_hyperplane_eq_zero ℓ hℓ c)

/-- The open half-space `{x : E | ℓ x < c}` defined by a nonzero real linear functional has
`volume`-zero frontier. -/
theorem volume_frontier_halfspace_lt_eq_zero (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) :
    volume (frontier {x : E | ℓ x < c}) = 0 :=
  measure_mono_null
    (frontier_lt_subset_eq ℓ.continuous_of_finiteDimensional continuous_const)
    (volume_linear_hyperplane_eq_zero ℓ hℓ c)

end Hyperplanes

section CoordHyperplanes

/-- Every coordinate hyperplane `{x : Fin d → ℝ | x k = r}` has Lebesgue measure zero. -/
theorem volume_coord_eq_zero {d : ℕ} (k : Fin d) (r : ℝ) :
    volume {x : Fin d → ℝ | x k = r} = 0 := by
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k
  have hℓ : ℓ ≠ 0 := by
    intro h
    have hv := DFunLike.congr_fun h (Pi.single k (1 : ℝ))
    simp [ℓ] at hv
  exact volume_linear_hyperplane_eq_zero ℓ hℓ r

/-- Every affine hyperplane `{x : Fin d → ℝ | x j = a * x k + r}` with distinct coordinates `j ≠ k`
has Lebesgue measure zero. -/
theorem volume_coord_linear_eq_zero {d : ℕ} {j k : Fin d} (hjk : j ≠ k) (a r : ℝ) :
    volume {x : Fin d → ℝ | x j = a * x k + r} = 0 := by
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j -
      a • LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k
  have hℓ : ℓ ≠ 0 := by
    intro h
    have hv := DFunLike.congr_fun h (Pi.single j (1 : ℝ))
    simp [ℓ, Pi.single_eq_of_ne hjk.symm] at hv
  have hset : {x : Fin d → ℝ | x j = a * x k + r} = {x : Fin d → ℝ | ℓ x = r} := by
    ext x
    simp only [Set.mem_ofPred_eq, ℓ, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact volume_linear_hyperplane_eq_zero ℓ hℓ r

end CoordHyperplanes

section NullDiff

variable {E : Type*} [MeasureSpace E]

/-- If `A ⊆ B ⊆ A ∪ N` with `volume N = 0`, then `volume A = volume B`. -/
theorem volume_eq_of_subset_union_null {A B N : Set E}
    (hAB : A ⊆ B) (hBN : B ⊆ A ∪ N) (hN : volume N = 0) :
    volume A = volume B := by
  refine le_antisymm (measure_mono hAB) ?_
  calc volume B
    _ ≤ volume (A ∪ N) := measure_mono hBN
    _ ≤ volume A + volume N := measure_union_le A N
    _ = volume A := by rw [hN, add_zero]

/-- Real-valued version of `volume_eq_of_subset_union_null`, useful for comparing half-open and
closed polytopes differing on a finite union of facet hyperplanes. -/
theorem volume_real_eq_of_subset_union_null {A B N : Set E}
    (hAB : A ⊆ B) (hBN : B ⊆ A ∪ N) (hN : volume N = 0) :
    volume.real A = volume.real B := by
  simp only [Measure.real, volume_eq_of_subset_union_null hAB hBN hN]

end NullDiff

/-! ### Nontrivial witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- The half-open unit cube `[0, 1)^d` in `Fin d → ℝ` is bounded. -/
theorem isBounded_unitCube (d : ℕ) :
    Bornology.IsBounded (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  refine Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  have hi := hx i (Set.mem_univ i)
  rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg hi.1]
  exact hi.2.le

/-- The half-open unit cube `[0, 1)^d` is convex, hence its frontier has Lebesgue measure zero. -/
theorem volume_frontier_unitCube (d : ℕ) :
    volume (frontier (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) = 0 :=
  (convex_pi fun _ _ ↦ convex_Ico (0 : ℝ) 1).addHaar_frontier volume

/-- The real Lebesgue volume of the half-open unit cube `[0, 1)^d` is `1`. -/
theorem volume_real_pi_Ico_zero_one (d : ℕ) :
    volume.real (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) = 1 := by
  rw [Measure.real, volume_pi_pi]
  simp [Real.volume_Ico]

/-- Explicit lattice-point set of the half-open unit cube `[0, 1)^d` at scale `q > 0`. -/
theorem scaledLatticeSet_unitCube (d : ℕ) {q : ℕ} (hq : 0 < q) :
    scaledLatticeSet (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) q =
      Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℤ) (q : ℤ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  ext u
  simp only [mem_scaledLatticeSet_iff, Set.mem_univ_pi, Set.mem_Ico]
  refine forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h1' : (0 : ℝ) ≤ (u i : ℝ) := by simpa using (le_div_iff₀ hqpos).mp h1
    have h2' : (u i : ℝ) < (q : ℝ) := by simpa using (div_lt_iff₀ hqpos).mp h2
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  · exact ⟨div_nonneg (by exact_mod_cast h1) hqpos.le,
      (div_lt_one hqpos).mpr (by exact_mod_cast h2)⟩

/-- The half-open unit cube `[0, 1)^d` contains exactly `q ^ d` scaled lattice points at every
scale `q > 0`. -/
theorem ncard_scaledLatticeSet_unitCube (d : ℕ) {q : ℕ} (hq : 0 < q) :
    (scaledLatticeSet (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) q).ncard = q ^ d := by
  rw [scaledLatticeSet_unitCube d hq]
  have hcoe : (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℤ) (q : ℤ)) =
      ((Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (q : ℤ) :
        Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
    ext u; simp
  rw [hcoe, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp

/-- Active positive witness instantiating `tendsto_ncard_scaledLatticeSet_div_pow` on the half-open
unit cube `[0, 1)^d`. -/
theorem tendsto_ncard_scaledLatticeSet_unitCube (d : ℕ) :
    Filter.Tendsto
      (fun q : ℕ ↦
        ((scaledLatticeSet (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) q).ncard : ℝ) /
          (q : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
  simpa [volume_real_pi_Ico_zero_one d] using
    tendsto_ncard_scaledLatticeSet_div_pow (isBounded_unitCube d) (volume_frontier_unitCube d)

/-- Sharpness witness showing the hypothesis `0 < q` cannot be dropped from
`finite_scaledLatticeSet_of_isBounded`: on `Fin 1 → ℝ`, the bounded singleton `{0}` has infinite
`scaledLatticeSet {0} 0 = Set.univ`. -/
theorem infinite_scaledLatticeSet_singleton_zero_at_zero :
    (scaledLatticeSet ({0} : Set (Fin 1 → ℝ)) 0).Infinite := by
  have huniv : scaledLatticeSet ({0} : Set (Fin 1 → ℝ)) 0 = Set.univ := by
    ext u
    simp only [mem_scaledLatticeSet_iff, Nat.cast_zero, div_zero, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    rfl
  rw [huniv]
  exact Set.infinite_univ

/-- Boundedness of the rational-slice unit square
`{x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico 0 1) ∧ ∃ r : ℚ, x 0 = r}`. -/
theorem isBounded_rationalSliceUnitSquare :
    Bornology.IsBounded
      {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} :=
  (isBounded_unitCube 2).subset fun _ hx i _ ↦ hx.1 i

/-- The rational-slice unit square has Lebesgue measure zero (as a countable union of vertical
lines). -/
theorem volume_rationalSliceUnitSquare_eq_zero :
    volume {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} = 0 :=
  measure_mono_null (t := ⋃ r : ℚ, {x : Fin 2 → ℝ | x 0 = (r : ℝ)})
    (fun _ ⟨_, r, hr⟩ ↦ Set.mem_iUnion.mpr ⟨r, hr⟩)
    (measure_iUnion_null fun r ↦ volume_coord_eq_zero (0 : Fin 2) (r : ℝ))

/-- The rational-slice unit square has real Lebesgue volume `0`. -/
theorem volume_real_rationalSliceUnitSquare_eq_zero :
    volume.real {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} = 0 := by
  rw [Measure.real, volume_rationalSliceUnitSquare_eq_zero, ENNReal.toReal_zero]

/-- At every scale `q : ℕ`, the rational-slice unit square captures every scaled lattice point of
the full unit square `[0, 1)^2`. -/
theorem scaledLatticeSet_rationalSliceUnitSquare (q : ℕ) :
    scaledLatticeSet
        {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} q =
      scaledLatticeSet (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) q := by
  ext u
  simp only [mem_scaledLatticeSet_iff, Set.mem_ofPred_eq, Set.mem_univ_pi]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (u 0 : ℚ) / (q : ℚ), by simp⟩⟩

/-- At every scale `q > 0`, the rational-slice unit square contains `q ^ 2` scaled lattice
points. -/
theorem ncard_scaledLatticeSet_rationalSliceUnitSquare {q : ℕ} (hq : 0 < q) :
    (scaledLatticeSet
      {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} q).ncard =
      q ^ 2 := by
  rw [scaledLatticeSet_rationalSliceUnitSquare q, ncard_scaledLatticeSet_unitCube 2 hq]

/-- Sharpness witness on `Fin 2 → ℝ` refuting `tendsto_ncard_scaledLatticeSet_div_pow` when the
null-frontier hypothesis `volume (frontier P) = 0` is omitted: the rational-slice unit square is
bounded with `volume.real P = 0`, yet its normalized lattice-point count is identically `1` for
all `q > 0`, hence does not converge to `0`. -/
theorem not_tendsto_ncard_scaledLatticeSet_rationalSliceUnitSquare :
    ¬ Filter.Tendsto
        (fun q : ℕ ↦
          ((scaledLatticeSet
            {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)}
            q).ncard : ℝ) / (q : ℝ) ^ 2)
        Filter.atTop
        (nhds (volume.real
          {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)})) := by
  intro h
  have h1 : Filter.Tendsto
      (fun q : ℕ ↦
        ((scaledLatticeSet
          {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)}
          q).ncard : ℝ) / (q : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one hq
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
    rw [ncard_scaledLatticeSet_rationalSliceUnitSquare hqpos]
    simp [div_self (pow_ne_zero 2 hqne)]
  rw [volume_real_rationalSliceUnitSquare_eq_zero] at h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h h1
  norm_num at h01

/-- Consequently, the frontier of the rational-slice unit square does not have Lebesgue measure
zero. -/
theorem volume_frontier_rationalSliceUnitSquare_ne_zero :
    volume (frontier
      {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)}) ≠ 0 :=
  fun hF ↦ not_tendsto_ncard_scaledLatticeSet_rationalSliceUnitSquare
    (tendsto_ncard_scaledLatticeSet_div_pow isBounded_rationalSliceUnitSquare hF)

end Witnesses

end PaperLib.MeasureTheory
