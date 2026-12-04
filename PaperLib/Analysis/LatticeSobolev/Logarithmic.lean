/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.CubePoincare
public import PaperLib.Analysis.LatticeSobolev.Inequalities
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Translated Cube Poincaré, 2D Logarithmic Discrete Sobolev Inequality, and Sharpness Witnesses

This module develops shifted discrete cube Poincaré inequalities, arithmetic cube-mean comparisons,
the two-dimensional logarithmic discrete Sobolev inequality on $\mathbb{Z}^2$, and
dimension-optimality and unboundedness witnesses in dimensions $d = 1$ and $d = 2$.

## Main declarations

* **Translated cubes and arithmetic means**:
  `DiscreteBox.translatedBox`, `DiscreteBox.translatedBoxEdges`, `DiscreteBox.boxMean`,
  `DiscreteBox.translatedBox_poincare_mean`, `DiscreteBox.abs_boxMean_sub_le_of_subset`.
* **Two-dimensional logarithmic Sobolev inequality**:
  `DiscreteBox.lattice_logarithmic_ineq_two`,
  `DiscreteBox.lattice_logarithmic_ineq_two_origin`,
  `DiscreteBox.lattice_logarithmic_ineq_two_euclidean`,
  `DiscreteBox.lattice_logarithmic_ineq_two_fin`.
* **Sharpness and unboundedness witnesses (`d = 1, 2`)**:
  `DiscreteBox.rampWitness1D`, `DiscreteBox.witness_logarithmic_dim_one`,
  `DiscreteBox.not_exists_logarithmic_ineq_dim_one`,
  `DiscreteBox.logBump2D`, `DiscreteBox.witness_logarithmic_dim_two_unbounded`,
  `DiscreteBox.not_exists_uniform_sobolev_dim_two`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace DiscreteBox

open PaperLib.DiscreteBox

/-! ### Translated discrete cubes, means, and cube-mean comparisons -/

section TranslatedBoxAndMean

/-- Translated discrete cube `∏ i, [c i, c i + N]` of side `N` with base corner `c` in `ℤ^d`. -/
def translatedBox (d : ℕ) (c : Fin d → ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (c i) (c i + (N : ℤ))

/-- Definitional unfolding of `DiscreteBox.translatedBox`. -/
lemma translatedBox_def (d : ℕ) (c : Fin d → ℤ) (N : ℕ) :
    translatedBox d c N = Fintype.piFinset fun i : Fin d ↦ Finset.Icc (c i) (c i + (N : ℤ)) :=
  rfl

/-- Oriented nearest-neighbor edges inside `translatedBox d c N`. -/
def translatedBoxEdges (d : ℕ) (c : Fin d → ℤ) (N : ℕ) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (translatedBox d c N ×ˢ translatedBox d c N).filter fun e ↦ IsLatticeEdge e.1 e.2

/-- Definitional unfolding of `DiscreteBox.translatedBoxEdges`. -/
lemma translatedBoxEdges_def (d : ℕ) (c : Fin d → ℤ) (N : ℕ) :
    translatedBoxEdges d c N =
      (translatedBox d c N ×ˢ translatedBox d c N).filter fun e ↦ IsLatticeEdge e.1 e.2 :=
  rfl

@[simp, grind =]
lemma mem_translatedBox {d : ℕ} {c : Fin d → ℤ} {N : ℕ} {x : Fin d → ℤ} :
    x ∈ translatedBox d c N ↔ ∀ i : Fin d, c i ≤ x i ∧ x i ≤ c i + (N : ℤ) := by
  simp [translatedBox_def]

@[simp, grind =]
lemma mem_translatedBoxEdges {d : ℕ} {c : Fin d → ℤ} {N : ℕ}
    {e : (Fin d → ℤ) × (Fin d → ℤ)} :
    e ∈ translatedBoxEdges d c N ↔
      e.1 ∈ translatedBox d c N ∧ e.2 ∈ translatedBox d c N ∧ IsLatticeEdge e.1 e.2 := by
  simp [translatedBoxEdges_def, and_assoc]

@[simp, grind =]
lemma card_translatedBox (d : ℕ) (c : Fin d → ℤ) (N : ℕ) :
    (translatedBox d c N).card = (N + 1) ^ d := by
  rw [translatedBox_def, Fintype.card_piFinset]
  have h : ∀ i : Fin d, (Finset.Icc (c i) (c i + (N : ℤ))).card = N + 1 := fun i ↦ by
    rw [Int.card_Icc]; omega
  simp [h]

lemma translatedBox_nonempty (d : ℕ) (c : Fin d → ℤ) (N : ℕ) :
    (translatedBox d c N).Nonempty :=
  ⟨c, mem_translatedBox.mpr fun _ ↦ ⟨le_rfl, by omega⟩⟩

lemma translatedBox_zero_side (d : ℕ) (c : Fin d → ℤ) : translatedBox d c 0 = {c} := by
  ext x
  simp only [mem_translatedBox, Nat.cast_zero, add_zero, Finset.mem_singleton, funext_iff]
  exact ⟨fun h i ↦ le_antisymm (h i).2 (h i).1, fun h i ↦ by rw [h i]; exact ⟨le_rfl, le_rfl⟩⟩

lemma translatedBox_eq_image_boxVerts (d : ℕ) (c : Fin d → ℤ) (N : ℕ) :
    translatedBox d c N = (boxVerts d N).image (fun x ↦ c + x) := by
  ext y
  simp only [mem_translatedBox, Finset.mem_image, mem_boxVerts]
  constructor
  · intro hy
    refine ⟨y - c, fun i ↦ ?_, add_sub_cancel c y⟩
    have := hy i; simp only [Pi.sub_apply]; omega
  · rintro ⟨x, hx, rfl⟩ i
    have := hx i; simp only [Pi.add_apply]; omega

lemma translatedBoxEdges_eq_image_boxEdges (d : ℕ) (c : Fin d → ℤ) (N : ℕ) :
    translatedBoxEdges d c N = (boxEdges d N).image (fun e ↦ (c + e.1, c + e.2)) := by
  ext ⟨x, y⟩
  simp only [mem_translatedBoxEdges, Finset.mem_image, mem_boxEdges, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hx, hy, he⟩
    refine ⟨x - c, y - c, ⟨?_, ?_, ?_⟩, add_sub_cancel c x, add_sub_cancel c y⟩
    · rw [mem_boxVerts]; intro i; have := mem_translatedBox.mp hx i
      simp only [Pi.sub_apply]; omega
    · rw [mem_boxVerts]; intro i; have := mem_translatedBox.mp hy i
      simp only [Pi.sub_apply]; omega
    · simpa [isLatticeEdge_def, Pi.sub_apply, sub_sub_sub_cancel_right] using he
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_translatedBox]; intro i; have := mem_boxVerts.mp ha i
      simp only [Pi.add_apply]; omega
    · rw [mem_translatedBox]; intro i; have := mem_boxVerts.mp hb i
      simp only [Pi.add_apply]; omega
    · simpa [isLatticeEdge_def, Pi.add_apply, add_sub_add_left_eq_sub] using hab

lemma intLInfBall_zero_eq_translatedBox (d R : ℕ) :
    Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R =
      translatedBox d (fun _ ↦ -(R : ℤ)) (2 * R) := by
  ext x
  simp only [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_zero_left,
    Combinatorics.Grid.intLInfNorm_le_iff, mem_translatedBox]
  exact forall_congr' fun _ ↦ by omega

/-- Arithmetic mean of `u : α → ℝ` over a finite set `S : Finset α`. -/
noncomputable def boxMean {α : Type*} (S : Finset α) (u : α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, u x

lemma boxMean_def {α : Type*} (S : Finset α) (u : α → ℝ) :
    boxMean S u = (S.card : ℝ)⁻¹ * ∑ x ∈ S, u x := rfl

@[simp, grind =]
lemma boxMean_singleton {α : Type*} (x : α) (u : α → ℝ) :
    boxMean ({x} : Finset α) u = u x := by
  simp [boxMean_def]

lemma boxMean_translatedBox (d : ℕ) (c : Fin d → ℤ) (N : ℕ) (u : (Fin d → ℤ) → ℝ) :
    boxMean (translatedBox d c N) u = boxMean (boxVerts d N) (fun x ↦ u (c + x)) := by
  rw [boxMean_def, boxMean_def, translatedBox_eq_image_boxVerts,
    Finset.card_image_of_injective _ (add_right_injective c)]
  congr 1
  exact Finset.sum_image fun _ _ _ _ h ↦ add_right_injective c h

/-- Explicit-mean $L^p$ Poincaré inequality on any translated discrete cube
`translatedBox d c N` (`1 ≤ N`, `1 ≤ p`), inherited directly from `boxVerts_poincare_mean`. -/
theorem translatedBox_poincare_mean {d N : ℕ} (hN : 1 ≤ N) (c : Fin d → ℤ)
    {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    let μ : ℝ := boxMean (translatedBox d c N) u
    (1 / (N : ℝ)) * finLpNorm (translatedBox d c N) p (fun x ↦ u x - μ) ≤
      (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) *
        finLpNorm (translatedBoxEdges d c N) p (edgeDiff u) := by
  intro μ
  have hmean : μ = ((boxVerts d N).card : ℝ)⁻¹ * ∑ x ∈ boxVerts d N, u (c + x) := by
    simpa [μ, boxMean_def] using boxMean_translatedBox d c N u
  have hpoinc := boxVerts_poincare_mean (m := d) hN hp (fun x ↦ u (c + x))
  dsimp only at hpoinc
  have hnorm_v : finLpNorm (translatedBox d c N) p (fun x ↦ u x - μ) =
      finLpNorm (boxVerts d N) p (fun x ↦ u (c + x) - μ) := by
    rw [finLpNorm_def, finLpNorm_def, translatedBox_eq_image_boxVerts,
      Finset.sum_image fun _ _ _ _ h ↦ add_right_injective c h]
  have hinj_e : Function.Injective (fun e : (Fin d → ℤ) × (Fin d → ℤ) ↦ (c + e.1, c + e.2)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_injective c h1) (add_right_injective c h2)
  have hnorm_e : finLpNorm (translatedBoxEdges d c N) p (edgeDiff u) =
      finLpNorm (boxEdges d N) p (edgeDiff (fun x ↦ u (c + x))) := by
    rw [finLpNorm_def, finLpNorm_def, translatedBoxEdges_eq_image_boxEdges,
      Finset.sum_image fun _ _ _ _ h ↦ hinj_e h]
    exact congrArg (· ^ (1 / p)) (Finset.sum_congr rfl fun e _ ↦ by
      rw [edgeDiff_pair, edgeDiff_pair])
  rw [hnorm_v, hnorm_e, hmean]
  exact hpoinc

/-- Comparison of arithmetic means on nested finite sets `S ⊆ T` (`S.Nonempty`, `1 ≤ p`). -/
theorem abs_boxMean_sub_le_of_subset {α : Type*} {S T : Finset α} (hST : S ⊆ T)
    (hS : S.Nonempty) {p : ℝ} (hp : 1 ≤ p) (u : α → ℝ) :
    |boxMean S u - boxMean T u| ≤
      (S.card : ℝ) ^ (-1 / p) * finLpNorm T p (fun x ↦ u x - boxMean T u) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hdiff : boxMean S u - boxMean T u = (S.card : ℝ)⁻¹ * ∑ x ∈ S, (u x - boxMean T u) := by
    rw [boxMean_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
  have habs : |boxMean S u - boxMean T u| ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, |u x - boxMean T u| := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcpos.le)
  have hpow := rpow_sum_le_card_mul_sum_rpow S (f := fun x ↦ |u x - boxMean T u|)
    (fun _ _ ↦ abs_nonneg _) hp
  have hsum_nn : 0 ≤ ∑ x ∈ S, |u x - boxMean T u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn p) hpow (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hcpos.le _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hcpos.le] at hrpow
  have hS_norm : ∑ x ∈ S, |u x - boxMean T u| ≤
      (S.card : ℝ) ^ ((p - 1) * (1 / p)) * finLpNorm S p (fun x ↦ u x - boxMean T u) := by
    simpa [finLpNorm_def, Real.norm_eq_abs] using hrpow
  have hS_mono := finLpNorm_mono hST hp0 (fun x ↦ u x - boxMean T u)
  have hexp : (-1 : ℝ) + (p - 1) * (1 / p) = -1 / p := by field_simp [hp0.ne']; ring
  calc |boxMean S u - boxMean T u|
      ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, |u x - boxMean T u| := habs
    _ ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) ^ ((p - 1) * (1 / p)) *
          finLpNorm T p (fun x ↦ u x - boxMean T u)) := by
        gcongr
        exact hS_norm.trans (mul_le_mul_of_nonneg_left hS_mono (Real.rpow_nonneg hcpos.le _))
    _ = ((S.card : ℝ) ^ (-1 : ℝ) * (S.card : ℝ) ^ ((p - 1) * (1 / p))) *
          finLpNorm T p (fun x ↦ u x - boxMean T u) := by rw [Real.rpow_neg_one, mul_assoc]
    _ = (S.card : ℝ) ^ (-1 / p) * finLpNorm T p (fun x ↦ u x - boxMean T u) := by
        rw [← Real.rpow_add hcpos, hexp]

lemma abs_boxMean_sub_boxMean_le_of_inter {α : Type*} {I Q₁ Q₂ : Finset α}
    (hI1 : I ⊆ Q₁) (hI2 : I ⊆ Q₂) (hI : I.Nonempty) {p : ℝ} (hp : 1 ≤ p) (u : α → ℝ) :
    |boxMean Q₁ u - boxMean Q₂ u| ≤
      (I.card : ℝ) ^ (-1 / p) *
        (finLpNorm Q₁ p (fun x ↦ u x - boxMean Q₁ u) +
          finLpNorm Q₂ p (fun x ↦ u x - boxMean Q₂ u)) := by
  have h1 := abs_boxMean_sub_le_of_subset hI1 hI hp u
  have h2 := abs_boxMean_sub_le_of_subset hI2 hI hp u
  have htri : |boxMean Q₁ u - boxMean Q₂ u| ≤
      |boxMean I u - boxMean Q₁ u| + |boxMean I u - boxMean Q₂ u| := by
    have hsp : boxMean Q₁ u - boxMean Q₂ u =
        -(boxMean I u - boxMean Q₁ u) + (boxMean I u - boxMean Q₂ u) := by ring
    rw [hsp]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  calc |boxMean Q₁ u - boxMean Q₂ u|
      ≤ |boxMean I u - boxMean Q₁ u| + |boxMean I u - boxMean Q₂ u| := htri
    _ ≤ (I.card : ℝ) ^ (-1 / p) * finLpNorm Q₁ p (fun x ↦ u x - boxMean Q₁ u) +
          (I.card : ℝ) ^ (-1 / p) * finLpNorm Q₂ p (fun x ↦ u x - boxMean Q₂ u) :=
        add_le_add h1 h2
    _ = (I.card : ℝ) ^ (-1 / p) *
          (finLpNorm Q₁ p (fun x ↦ u x - boxMean Q₁ u) +
            finLpNorm Q₂ p (fun x ↦ u x - boxMean Q₂ u)) := by ring

lemma sum_edgeDiff_finset_le_sum {d : ℕ} (S : Finset (Fin d → ℤ)) (p : ℝ)
    (u : (Fin d → ℤ) → ℝ) :
    ∑ e ∈ (S ×ˢ S).filter (fun e ↦ IsLatticeEdge e.1 e.2), |edgeDiff u e| ^ p ≤
      ∑ x ∈ S, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p := by
  classical
  rw [Finset.sum_filter, Finset.sum_product]
  have hprod : (∑ x ∈ S, ∑ y ∈ S, if IsLatticeEdge x y then |edgeDiff u (x, y)| ^ p else 0) =
      ∑ x ∈ S, ∑ y ∈ S.filter (fun y ↦ IsLatticeEdge x y), |u y - u x| ^ p :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_filter]; simp [edgeDiff_pair]
  rw [hprod]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
    fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [SimpleGraph.mem_intLatticeNeighbors, ← isLatticeEdge_iff_intLatticeGraph_adj]
  exact (Finset.mem_filter.mp hy).2

lemma finLpNorm_translatedBoxEdges_le_latticeGradNorm {d : ℕ} (c : Fin d → ℤ) (N : ℕ)
    {p : ℝ} (hp : 0 < p) {u : (Fin d → ℤ) → ℝ}
    (hu : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    finLpNorm (translatedBoxEdges d c N) p (edgeDiff u) ≤ latticeGradNorm p u := by
  rw [finLpNorm_def, latticeGradNorm_def]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    ?_ (one_div_nonneg.mpr hp.le)
  have hle := (sum_edgeDiff_finset_le_sum (translatedBox d c N) p u).trans
    (hu.sum_le_tsum (translatedBox d c N) fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  simpa only [Real.norm_eq_abs, translatedBoxEdges_def] using hle

lemma finLpNorm_translatedBox_sub_mean_le {d N : ℕ} (hN : 1 ≤ N) (c : Fin d → ℤ)
    {p : ℝ} (hp : 1 ≤ p) {u : (Fin d → ℤ) → ℝ}
    (hu : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    finLpNorm (translatedBox d c N) p (fun x ↦ u x - boxMean (translatedBox d c N) u) ≤
      (N : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpoinc := translatedBox_poincare_mean hN c hp u
  dsimp only at hpoinc
  have hm := mul_le_mul_of_nonneg_left hpoinc hNpos.le
  have hlhs : (N : ℝ) * ((1 / (N : ℝ)) *
        finLpNorm (translatedBox d c N) p (fun x ↦ u x - boxMean (translatedBox d c N) u)) =
      finLpNorm (translatedBox d c N) p (fun x ↦ u x - boxMean (translatedBox d c N) u) := by
    field_simp [hNpos.ne']
  rw [hlhs] at hm
  have he := finLpNorm_translatedBoxEdges_le_latticeGradNorm c N hp0 hu
  calc finLpNorm (translatedBox d c N) p (fun x ↦ u x - boxMean (translatedBox d c N) u)
      ≤ (N : ℝ) * ((2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) *
          finLpNorm (translatedBoxEdges d c N) p (edgeDiff u)) := hm
    _ ≤ (N : ℝ) * ((2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p u) := by gcongr
    _ = (N : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p u := by ring

end TranslatedBoxAndMean

/-! ### Two-dimensional logarithmic Sobolev inequality (`d = 2, p = 2`) -/

section LogarithmicTwoD

lemma summable_rpow_two_iff {d : ℕ} (v : (Fin d → ℤ) → ℝ) :
    Summable (fun x : Fin d → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℝ)) ↔
      Summable (fun x : Fin d → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℕ)) := by
  have heq : (fun x : Fin d → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℝ)) =
      fun x : Fin d → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℕ) := by
    ext x; exact Finset.sum_congr rfl fun y _ ↦ Real.rpow_two _
  rw [heq]

private lemma translatedBox_halve_subset {d M : ℕ} {a p : Fin d → ℤ}
    (hp : p ∈ translatedBox d a M) :
    translatedBox d (fun i ↦ min (p i) (a i + (M : ℤ) - ((M / 2 : ℕ) : ℤ))) (M / 2) ⊆
      translatedBox d a M := by
  intro z hz
  rw [mem_translatedBox] at hp hz ⊢
  intro i
  have := hp i; have := hz i; have : (M / 2 : ℕ) ≤ M := Nat.div_le_self M 2; omega

private lemma mem_translatedBox_halve {d M : ℕ} {a p : Fin d → ℤ}
    (hp : p ∈ translatedBox d a M) :
    p ∈ translatedBox d (fun i ↦ min (p i) (a i + (M : ℤ) - ((M / 2 : ℕ) : ℤ))) (M / 2) := by
  rw [mem_translatedBox] at hp ⊢
  intro i; have := hp i; omega

private lemma abs_sub_boxMean_le_of_mem_translatedBox (u : (Fin 2 → ℤ) → ℝ)
    (hu : Summable fun x : Fin 2 → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ (2 : ℝ)) :
    ∀ (M : ℕ) (a p : Fin 2 → ℤ), p ∈ translatedBox 2 a M →
      |u p - boxMean (translatedBox 2 a M) u| ≤
        (if M = 0 then 0 else 4 * (Real.log (2 * (M : ℝ)) / Real.log 2) * latticeGradNorm 2 u) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro a p hp
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · rw [translatedBox_zero_side, ite_eq_left rfl]
      rw [mem_translatedBox] at hp
      have hpa : p = a := funext fun i ↦ by have := hp i; omega
      simp [hpa]
    · rw [ite_eq_right (fun h ↦ absurd h hMpos.ne')]
      set M' : ℕ := M / 2
      set a' : Fin 2 → ℤ := fun i ↦ min (p i) (a i + (M : ℤ) - (M' : ℤ))
      have hsub : translatedBox 2 a' M' ⊆ translatedBox 2 a M := translatedBox_halve_subset hp
      have hp' : p ∈ translatedBox 2 a' M' := mem_translatedBox_halve hp
      have hne' : (translatedBox 2 a' M').Nonempty := translatedBox_nonempty 2 a' M'
      have hmean_step : |boxMean (translatedBox 2 a' M') u - boxMean (translatedBox 2 a M) u| ≤
          4 * latticeGradNorm 2 u := by
        have h1 := abs_boxMean_sub_le_of_subset hsub hne' (p := 2) (by norm_num) u
        have hcard : ((translatedBox 2 a' M').card : ℝ) ^ (-(1 : ℝ) / 2) =
            ((M' : ℝ) + 1)⁻¹ := by
          rw [card_translatedBox]
          have hpos : (0 : ℝ) < (M' : ℝ) + 1 := by positivity
          have heq : ((((M' + 1 : ℕ) ^ 2 : ℕ) : ℝ)) = ((M' : ℝ) + 1) ^ (2 : ℝ) := by
            push_cast; rw [Real.rpow_two]
          rw [heq, ← Real.rpow_mul hpos.le]
          norm_num [Real.rpow_neg_one]
        have hfin_le := finLpNorm_translatedBox_sub_mean_le hMpos a (p := 2) (by norm_num) hu
        have hconst : (2 * ((2 : ℕ) : ℝ) ^ ((2 : ℝ) - 1)) ^ ((1 : ℝ) / 2) = 2 := by
          have h4 : 2 * ((2 : ℕ) : ℝ) ^ ((2 : ℝ) - 1) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hconst] at hfin_le
        have hdiv_le : 2 * (M : ℝ) / ((M' : ℝ) + 1) ≤ 4 := by
          have hnat : M ≤ 2 * (M' + 1) := by dsimp [M']; omega
          have hr : (M : ℝ) ≤ 2 * ((M' : ℝ) + 1) := by exact_mod_cast hnat
          rw [div_le_iff₀ (by positivity)]; linarith
        calc |boxMean (translatedBox 2 a' M') u - boxMean (translatedBox 2 a M) u|
            ≤ ((M' : ℝ) + 1)⁻¹ *
                finLpNorm (translatedBox 2 a M) 2
                  (fun x ↦ u x - boxMean (translatedBox 2 a M) u) := by
              simpa only [hcard] using h1
          _ ≤ ((M' : ℝ) + 1)⁻¹ * ((M : ℝ) * 2 * latticeGradNorm 2 u) := by gcongr
          _ = (2 * (M : ℝ) / ((M' : ℝ) + 1)) * latticeGradNorm 2 u := by ring
          _ ≤ 4 * latticeGradNorm 2 u := by gcongr; exact latticeGradNorm_nonneg 2 u
      rcases Nat.eq_zero_or_pos M' with hM'0 | hM'pos
      · have hM1 : M = 1 := by dsimp [M'] at hM'0; omega
        subst hM1
        have hsingle : translatedBox 2 a' 0 = {p} := by
          rw [translatedBox_zero_side]
          congr 1; ext i; have := mem_translatedBox.mp hp i; dsimp [a', M']; omega
        have hu_eq : boxMean (translatedBox 2 a' 0) u = u p := by rw [hsingle, boxMean_singleton]
        have hlog1 : Real.log (2 * ((1 : ℕ) : ℝ)) / Real.log 2 = 1 := by
          have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'; simp [h2]
        rw [hM'0, hu_eq] at hmean_step
        rw [hlog1, mul_one]; exact hmean_step
      · have hih := ih M' (Nat.div_lt_self hMpos (by norm_num)) a' p hp'
        rw [ite_eq_right (fun h ↦ absurd h hM'pos.ne')] at hih
        have htri : |u p - boxMean (translatedBox 2 a M) u| ≤
            |u p - boxMean (translatedBox 2 a' M') u| +
              |boxMean (translatedBox 2 a' M') u - boxMean (translatedBox 2 a M) u| := by
          have hsp : u p - boxMean (translatedBox 2 a M) u =
              (u p - boxMean (translatedBox 2 a' M') u) +
                (boxMean (translatedBox 2 a' M') u - boxMean (translatedBox 2 a M) u) := by ring
          rw [hsp]; exact abs_add_le _ _
        have hlog_step : Real.log (2 * (M' : ℝ)) / Real.log 2 + 1 ≤
            Real.log (2 * (M : ℝ)) / Real.log 2 := by
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h2M'_pos : 0 < 2 * (M' : ℝ) := by positivity
          have hmul : (2 * (M' : ℝ)) * 2 ≤ 2 * (M : ℝ) := by
            have hnat : 2 * M' ≤ M := by dsimp [M']; omega
            have hreal : 2 * (M' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
            linarith
          have hlog_mono := Real.log_le_log (by positivity) hmul
          rw [Real.log_mul h2M'_pos.ne' (by norm_num)] at hlog_mono
          rw [div_add_one hlog2_pos.ne']
          exact div_le_div_of_nonneg_right hlog_mono hlog2_pos.le
        calc |u p - boxMean (translatedBox 2 a M) u|
            ≤ 4 * (Real.log (2 * (M' : ℝ)) / Real.log 2) * latticeGradNorm 2 u +
                4 * latticeGradNorm 2 u := htri.trans (add_le_add hih hmean_step)
          _ = 4 * (Real.log (2 * (M' : ℝ)) / Real.log 2 + 1) * latticeGradNorm 2 u := by ring
          _ ≤ 4 * (Real.log (2 * (M : ℝ)) / Real.log 2) * latticeGradNorm 2 u := by
              gcongr; exact latticeGradNorm_nonneg 2 u

private lemma intLatticeNeighbors_add_left {d : ℕ} (t x : Fin d → ℤ) :
    SimpleGraph.intLatticeNeighbors (t + x) =
      (SimpleGraph.intLatticeNeighbors x).image (fun y ↦ t + y) := by
  ext y
  simp only [SimpleGraph.mem_intLatticeNeighbors, Finset.mem_image,
    ← isLatticeEdge_iff_intLatticeGraph_adj]
  constructor
  · intro hy
    refine ⟨y - t, ?_, add_sub_cancel t y⟩
    rw [isLatticeEdge_def] at hy ⊢
    convert hy using 2 with i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring_nf
  · rintro ⟨w, hw, rfl⟩
    simpa [isLatticeEdge_def, Pi.add_apply, add_sub_add_left_eq_sub] using hw

private lemma latticeGradNorm_translate {d : ℕ} {p : ℝ} (v : (Fin d → ℤ) → ℝ) (t : Fin d → ℤ) :
    latticeGradNorm p (fun z ↦ v (t + z)) = latticeGradNorm p v := by
  rw [latticeGradNorm_def, latticeGradNorm_def]
  congr 1
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addLeft t
  rw [← e.tsum_eq fun x ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p]
  refine tsum_congr fun x ↦ ?_
  dsimp [e]
  rw [intLatticeNeighbors_add_left t x, Finset.sum_image fun _ _ _ _ h ↦ add_right_injective t h]

private lemma summable_grad_translate {d : ℕ} {p : ℝ} {v : (Fin d → ℤ) → ℝ}
    (hv : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p) (t : Fin d → ℤ) :
    Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v (t + y) - v (t + x)| ^ p := by
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addLeft t
  refine (e.summable_iff.mpr hv).congr fun x ↦ ?_
  dsimp [e]
  rw [intLatticeNeighbors_add_left t x, Finset.sum_image fun _ _ _ _ h ↦ add_right_injective t h]

/-- **Two-dimensional logarithmic discrete Sobolev inequality** on $\mathbb{Z}^2$: there exists
a universal constant `C > 0` such that every `v : (Fin 2 → ℤ) → ℝ` with finite $D^{1,2}$ gradient
energy satisfies `|v x - v y| ≤ C * log (2 + ‖x - y‖_∞) * ‖v‖_{D^{1,2}}` for all `x, y ∈ ℤ²`. -/
theorem lattice_logarithmic_ineq_two :
    ∃ C > (0 : ℝ), ∀ (v : (Fin 2 → ℤ) → ℝ),
      Summable (fun x : Fin 2 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ 2) →
      ∀ x y : Fin 2 → ℤ,
        |v x - v y| ≤
          C * Real.log (2 + (Combinatorics.Grid.intLInfDist x y : ℝ)) * latticeGradNorm 2 v := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨16 / Real.log 2, div_pos (by norm_num) hlog2, fun v hv x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, abs_zero, Combinatorics.Grid.intLInfDist_self, Nat.cast_zero, add_zero]
    exact mul_nonneg (mul_nonneg (div_pos (by norm_num) hlog2).le hlog2.le)
      (latticeGradNorm_nonneg 2 v)
  · set R : ℕ := Combinatorics.Grid.intLInfDist x y
    have hRpos : 0 < R := Nat.pos_of_ne_zero fun h0 ↦
      hxy (Combinatorics.Grid.intLInfDist_eq_zero_iff.mp h0)
    let u : (Fin 2 → ℤ) → ℝ := fun z ↦ v (y + z)
    have hu : Summable fun z : Fin 2 → ℤ ↦
        ∑ w ∈ SimpleGraph.intLatticeNeighbors z, |u w - u z| ^ (2 : ℝ) :=
      summable_grad_translate ((summable_rpow_two_iff v).mpr hv) y
    let a : Fin 2 → ℤ := fun _ ↦ -(R : ℤ)
    have hx_mem : x - y ∈ translatedBox 2 a (2 * R) := by
      rw [← intLInfBall_zero_eq_translatedBox, Combinatorics.Grid.mem_intLInfBall,
        Combinatorics.Grid.intLInfDist_zero_left]
      exact (Combinatorics.Grid.intLInfDist_def x y).symm.le
    have h0_mem : (0 : Fin 2 → ℤ) ∈ translatedBox 2 a (2 * R) := by
      rw [← intLInfBall_zero_eq_translatedBox]
      exact Combinatorics.Grid.self_mem_intLInfBall 0 R
    have hbx := abs_sub_boxMean_le_of_mem_translatedBox u hu (2 * R) a (x - y) hx_mem
    have hb0 := abs_sub_boxMean_le_of_mem_translatedBox u hu (2 * R) a 0 h0_mem
    rw [ite_eq_right (fun h ↦ absurd h (by omega))] at hbx hb0
    have htri : |v x - v y| ≤
        |u (x - y) - boxMean (translatedBox 2 a (2 * R)) u| +
          |u 0 - boxMean (translatedBox 2 a (2 * R)) u| := by
      have hsp : v x - v y =
          (u (x - y) - boxMean (translatedBox 2 a (2 * R)) u) -
            (u 0 - boxMean (translatedBox 2 a (2 * R)) u) := by simp [u]
      rw [hsp]; exact abs_sub _ _
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hRpos
    have hlog_cmp : Real.log (2 * ((2 * R : ℕ) : ℝ)) ≤ 2 * Real.log (2 + (R : ℝ)) := by
      have hsq : 2 * ((2 * R : ℕ) : ℝ) ≤ (2 + (R : ℝ)) ^ (2 : ℕ) := by push_cast; nlinarith
      have h1 := Real.log_le_log (by positivity) hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    calc |v x - v y|
        ≤ 8 * (Real.log (2 * ((2 * R : ℕ) : ℝ)) / Real.log 2) * latticeGradNorm 2 u := by
          have hadd := htri.trans (add_le_add hbx hb0); linarith
      _ = 8 * (Real.log (2 * ((2 * R : ℕ) : ℝ)) / Real.log 2) * latticeGradNorm 2 v := by
          rw [latticeGradNorm_translate v y]
      _ ≤ 8 * ((2 * Real.log (2 + (R : ℝ))) / Real.log 2) * latticeGradNorm 2 v := by
          gcongr; exact latticeGradNorm_nonneg 2 v
      _ = (16 / Real.log 2) * Real.log (2 + (R : ℝ)) * latticeGradNorm 2 v := by ring

/-- Origin-anchored specialization of `lattice_logarithmic_ineq_two` (`y = 0`). -/
theorem lattice_logarithmic_ineq_two_origin :
    ∃ C > (0 : ℝ), ∀ (v : (Fin 2 → ℤ) → ℝ),
      Summable (fun x : Fin 2 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ 2) →
      ∀ x : Fin 2 → ℤ,
        |v x - v 0| ≤
          C * Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) * latticeGradNorm 2 v := by
  obtain ⟨C, hC, hlog⟩ := lattice_logarithmic_ineq_two
  exact ⟨C, hC, fun v hv x ↦ by
    simpa only [Combinatorics.Grid.intLInfDist_zero_right] using hlog v hv x 0⟩

/-- Euclidean-distance form of the two-dimensional logarithmic discrete Sobolev inequality on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lattice_logarithmic_ineq_two_euclidean :
    ∃ C > (0 : ℝ), ∀ (v : (Fin 2 → ℤ) → ℝ),
      Summable (fun x : Fin 2 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ 2) →
      ∀ x y : Fin 2 → ℤ,
        |v x - v y| ≤
          C * Real.log (2 +
            ‖(WithLp.toLp 2 fun i ↦ (x i : ℝ)) - (WithLp.toLp 2 fun i ↦ (y i : ℝ))‖) *
              latticeGradNorm 2 v := by
  obtain ⟨C, hC, hlog⟩ := lattice_logarithmic_ineq_two
  refine ⟨C, hC, fun v hv x y ↦ ?_⟩
  let xR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ (x i : ℝ)
  let yR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ (y i : ℝ)
  have hdist : (Combinatorics.Grid.intLInfDist x y : ℝ) ≤ ‖xR - yR‖ := by
    obtain ⟨i, hi⟩ :=
      Combinatorics.Grid.exists_natAbs_eq_intLInfNorm (by norm_num : 0 < 2) (x - y)
    have hcoord : (Combinatorics.Grid.intLInfDist x y : ℝ) = |(xR - yR) i| := by
      rw [Combinatorics.Grid.intLInfDist_def, ← hi]
      change (((x - y) i).natAbs : ℝ) = |(x i : ℝ) - (y i : ℝ)|
      have hcast : (((x - y) i).natAbs : ℝ) = ((|(x - y) i| : ℤ) : ℝ) :=
        congrArg ((↑) : ℤ → ℝ) (Int.natCast_natAbs ((x - y) i))
      rw [hcast, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
    rw [hcoord]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (xR - yR) i
  have hle : 2 + (Combinatorics.Grid.intLInfDist x y : ℝ) ≤ 2 + ‖xR - yR‖ := by linarith
  have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < 2 +
    (Combinatorics.Grid.intLInfDist x y : ℝ)) hle
  calc |v x - v y|
      ≤ C * Real.log (2 + (Combinatorics.Grid.intLInfDist x y : ℝ)) * latticeGradNorm 2 v :=
        hlog v hv x y
    _ ≤ C * Real.log (2 + ‖xR - yR‖) * latticeGradNorm 2 v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_le hC.le) (latticeGradNorm_nonneg 2 v)

/-- Vector-valued (`Fin m → ℝ`) two-dimensional logarithmic discrete Sobolev inequality on `ℤ²`. -/
theorem lattice_logarithmic_ineq_two_fin {m : ℕ} :
    ∃ C > (0 : ℝ), ∀ (v : (Fin 2 → ℤ) → Fin m → ℝ),
      (∀ c : Fin m, Summable (fun x : Fin 2 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y c - v x c| ^ 2)) →
      ∀ x y : Fin 2 → ℤ,
        ‖v x - v y‖ ≤
          C * Real.log (2 + (Combinatorics.Grid.intLInfDist x y : ℝ)) *
            Real.sqrt (∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2) := by
  obtain ⟨C, hC, hlog⟩ := lattice_logarithmic_ineq_two
  refine ⟨C, hC, fun v hv x y ↦ ?_⟩
  let A : ℝ := C * Real.log (2 + (Combinatorics.Grid.intLInfDist x y : ℝ))
  have hdist_nn : (0 : ℝ) ≤ (Combinatorics.Grid.intLInfDist x y : ℝ) := Nat.cast_nonneg _
  have hA_nn : 0 ≤ A := mul_nonneg hC.le (Real.log_nonneg (by linarith))
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hA_nn (Real.sqrt_nonneg _))]
  intro c
  have hg_le : latticeGradNorm 2 (fun z ↦ v z c) ≤
      Real.sqrt (∑ j : Fin m, latticeGradNorm 2 (fun z ↦ v z j) ^ 2) := by
    rw [← Real.sqrt_sq (latticeGradNorm_nonneg 2 (fun z ↦ v z c))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j ↦ latticeGradNorm 2 (fun z ↦ v z j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c))
  calc ‖(v x - v y) c‖
      = |v x c - v y c| := Real.norm_eq_abs _
    _ ≤ A * latticeGradNorm 2 (fun z ↦ v z c) := hlog (fun z ↦ v z c) (hv c) x y
    _ ≤ A * Real.sqrt (∑ j : Fin m, latticeGradNorm 2 (fun z ↦ v z j) ^ 2) :=
        mul_le_mul_of_nonneg_left hg_le hA_nn

end LogarithmicTwoD


lemma abs_intLInfNorm_sub_le_one_of_adj {d : ℕ} {x y : Fin d → ℤ}
    (hxy : IsLatticeEdge x y) :
    ((Combinatorics.Grid.intLInfNorm y : ℤ) -
      (Combinatorics.Grid.intLInfNorm x : ℤ)).natAbs ≤ 1 := by
  have hdist : Combinatorics.Grid.intLInfDist x y ≤ 1 :=
    (Combinatorics.Grid.intLInfDist_le_intL1Dist x y).trans
      ((isLatticeEdge_iff_intL1Dist_eq_one.mp hxy).le)
  have h1 : Combinatorics.Grid.intLInfNorm y ≤ Combinatorics.Grid.intLInfNorm x + 1 := by
    calc Combinatorics.Grid.intLInfNorm y
        = Combinatorics.Grid.intLInfDist y 0 := (Combinatorics.Grid.intLInfDist_zero_right y).symm
      _ ≤ Combinatorics.Grid.intLInfDist y x + Combinatorics.Grid.intLInfDist x 0 :=
          Combinatorics.Grid.intLInfDist_triangle y x 0
      _ = Combinatorics.Grid.intLInfDist x y + Combinatorics.Grid.intLInfNorm x := by
          rw [Combinatorics.Grid.intLInfDist_comm y x, Combinatorics.Grid.intLInfDist_zero_right]
      _ ≤ 1 + Combinatorics.Grid.intLInfNorm x := Nat.add_le_add_right hdist _
      _ = Combinatorics.Grid.intLInfNorm x + 1 := add_comm _ _
  have h2 : Combinatorics.Grid.intLInfNorm x ≤ Combinatorics.Grid.intLInfNorm y + 1 := by
    calc Combinatorics.Grid.intLInfNorm x
        = Combinatorics.Grid.intLInfDist x 0 := (Combinatorics.Grid.intLInfDist_zero_right x).symm
      _ ≤ Combinatorics.Grid.intLInfDist x y + Combinatorics.Grid.intLInfDist y 0 :=
          Combinatorics.Grid.intLInfDist_triangle x y 0
      _ ≤ 1 + Combinatorics.Grid.intLInfNorm y := by
          rw [Combinatorics.Grid.intLInfDist_zero_right]; exact Nat.add_le_add_right hdist _
      _ = Combinatorics.Grid.intLInfNorm y + 1 := add_comm _ _
  omega


lemma abs_log_add_two_sub_le (a b : ℕ) (hab : ((b : ℤ) - (a : ℤ)).natAbs ≤ 1) :
    |Real.log (2 + (b : ℝ)) - Real.log (2 + (a : ℝ))| ≤ 2 / (2 + (a : ℝ)) := by
  have ha_ge : (2 : ℝ) ≤ 2 + (a : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hb_ge : (2 : ℝ) ≤ 2 + (b : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have ha_pos : (0 : ℝ) < 2 + (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < 2 + (b : ℝ) := by linarith
  rcases le_total a b with h | h
  · have hle : (2 + (b : ℝ)) - (2 + (a : ℝ)) ≤ 1 := by
      have : (b : ℤ) - (a : ℤ) ≤ 1 := by omega
      have hr : (b : ℝ) - (a : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    have hlog_nn : 0 ≤ Real.log (2 + (b : ℝ)) - Real.log (2 + (a : ℝ)) :=
      sub_nonneg.mpr (Real.log_le_log ha_pos (by exact_mod_cast Nat.add_le_add_left h 2))
    rw [abs_of_nonneg hlog_nn, ← Real.log_div hb_pos.ne' ha_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hdiv : (2 + (b : ℝ)) / (2 + (a : ℝ)) - 1 ≤ 2 / (2 + (a : ℝ)) := by
      rw [div_sub_one ha_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) ha_pos.le
    exact hlog.trans hdiv
  · have hle : (2 + (a : ℝ)) - (2 + (b : ℝ)) ≤ 1 := by
      have : (a : ℤ) - (b : ℤ) ≤ 1 := by omega
      have hr : (a : ℝ) - (b : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log hb_pos (by exact_mod_cast Nat.add_le_add_left h 2)))]
    rw [← Real.log_div ha_pos.ne' hb_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    have h2b : 2 + (a : ℝ) ≤ 2 * (2 + (b : ℝ)) := by linarith
    have hdiv : (2 + (a : ℝ)) / (2 + (b : ℝ)) - 1 ≤ 2 / (2 + (a : ℝ)) := by
      rw [div_sub_one hb_pos.ne']
      calc ((2 + (a : ℝ)) - (2 + (b : ℝ))) / (2 + (b : ℝ))
          ≤ 1 / (2 + (b : ℝ)) := div_le_div_of_nonneg_right hle hb_pos.le
        _ ≤ 2 / (2 + (a : ℝ)) := by rw [div_le_div_iff₀ hb_pos ha_pos]; linarith
    exact hlog.trans hdiv



/-! ### Sharpness and unboundedness witnesses in dimensions `d = 1` and `d = 2` -/

section Witnesses

/-- One-dimensional truncated linear ramp on `ℤ¹`, growing linearly from `0` at `x ≤ 0` to `L` at
`x ≥ L`. -/
def rampWitness1D (L : ℕ) (x : Fin 1 → ℤ) : ℝ :=
  min (max (x 0 : ℝ) 0) (L : ℝ)

private lemma sum_intLatticeNeighbors_finOne (x : Fin 1 → ℤ) (f : (Fin 1 → ℤ) → ℝ) :
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f y =
      f (fun _ ↦ x 0 + 1) + f (fun _ ↦ x 0 - 1) := by
  have hnb : SimpleGraph.intLatticeNeighbors x =
      {(fun _ : Fin 1 ↦ x 0 + 1), (fun _ : Fin 1 ↦ x 0 - 1)} := by
    ext y
    simp only [SimpleGraph.mem_intLatticeNeighbors, ← isLatticeEdge_iff_intLatticeGraph_adj,
      isLatticeEdge_iff_exists, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, h | h⟩
      · fin_cases i; left; ext j; fin_cases j; simpa using congr_fun h 0
      · fin_cases i; right; ext j; fin_cases j; simpa using congr_fun h 0
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (by ext j; fin_cases j; simp)⟩
      · exact ⟨0, Or.inr (by ext j; fin_cases j; simp)⟩
  have hne : (fun _ : Fin 1 ↦ x 0 + 1) ≠ (fun _ : Fin 1 ↦ x 0 - 1) := fun h ↦ by
    have := congr_fun h 0; omega
  rw [hnb, Finset.sum_pair hne]

private lemma ramp1D_fwd_sq (L : ℕ) (m : ℤ) :
    |min (max ((m + 1 : ℤ) : ℝ) 0) (L : ℝ) - min (max (m : ℝ) 0) (L : ℝ)| ^ (2 : ℝ) =
      if 0 ≤ m ∧ m < (L : ℤ) then 1 else 0 := by
  rw [Real.rpow_two]
  by_cases hm0 : 0 ≤ m
  · by_cases hmL : m < (L : ℤ)
    · rw [ite_eq_left ⟨hm0, hmL⟩]
      have h1 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      have h2 : (0 : ℝ) ≤ ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h3 : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL.le
      have h4 : ((m + 1 : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ (L : ℤ))
      rw [max_eq_left h2, min_eq_left h4, max_eq_left h1, min_eq_left h3]
      push_cast; norm_num
    · rw [ite_eq_right (fun h ↦ absurd h.2 hmL)]
      have h1 : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (L : ℤ) ≤ m)
      have h2 : (L : ℝ) ≤ ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h3 : (0 : ℝ) ≤ (m : ℝ) := (Nat.cast_nonneg L).trans h1
      have h4 : (0 : ℝ) ≤ ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
      rw [max_eq_left h4, min_eq_right h2, max_eq_left h3, min_eq_right h1]; simp
  · rw [ite_eq_right (fun h ↦ absurd h.1 hm0)]
    have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
    have h2 : ((m + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : m + 1 ≤ 0)
    rw [max_eq_right h2, max_eq_right h1, min_eq_left (Nat.cast_nonneg L)]; simp

/-- **Dimension-optimality witness at `d = 1`**: on `ℤ¹`, `rampWitness1D L` has `D^{1,2}` seminorm
`√(2L)` while achieving oscillation `L` over distance `L`, refuting logarithmic growth in `d = 1`.
-/
theorem witness_logarithmic_dim_one (L : ℕ) :
    Summable (fun x : Fin 1 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |rampWitness1D L y - rampWitness1D L x| ^ 2) ∧
      latticeGradNorm 2 (rampWitness1D L) = Real.sqrt (2 * (L : ℝ)) ∧
      |rampWitness1D L (fun _ ↦ (L : ℤ)) - rampWitness1D L 0| = (L : ℝ) := by
  let g : (Fin 1 → ℤ) → ℝ := fun x ↦
    (if 0 ≤ x 0 ∧ x 0 < (L : ℤ) then 1 else 0) +
      (if 1 ≤ x 0 ∧ x 0 ≤ (L : ℤ) then 1 else 0)
  have heq : (fun x : Fin 1 → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        |rampWitness1D L y - rampWitness1D L x| ^ (2 : ℝ)) = g := by
    ext x
    rw [sum_intLatticeNeighbors_finOne]
    have h1 := ramp1D_fwd_sq L (x 0)
    have h2 := ramp1D_fwd_sq L (x 0 - 1)
    rw [abs_sub_comm (rampWitness1D L (fun _ ↦ x 0 - 1)) (rampWitness1D L x)]
    have h2' : |min (max (x 0 : ℝ) 0) (L : ℝ) - min (max ((x 0 : ℝ) - 1) 0) (L : ℝ)| ^ (2 : ℝ) =
        if 1 ≤ x 0 ∧ x 0 ≤ (L : ℤ) then 1 else 0 := by
      have hm : ((x 0 - 1 + 1 : ℤ) : ℝ) = (x 0 : ℝ) := by push_cast; ring
      have hcast : ((x 0 - 1 : ℤ) : ℝ) = (x 0 : ℝ) - 1 := by push_cast; ring
      have hcond : (0 ≤ x 0 - 1 ∧ x 0 - 1 < (L : ℤ)) ↔ (1 ≤ x 0 ∧ x 0 ≤ (L : ℤ)) := by omega
      rw [hm, hcast] at h2
      simpa only [hcond] using h2
    change |min (max ((x 0 + 1 : ℤ) : ℝ) 0) (L : ℝ) - min (max (x 0 : ℝ) 0) (L : ℝ)| ^ (2 : ℝ) +
        |min (max (x 0 : ℝ) 0) (L : ℝ) - min (max ((x 0 - 1 : ℤ) : ℝ) 0) (L : ℝ)| ^ (2 : ℝ) =
      (if 0 ≤ x 0 ∧ x 0 < (L : ℤ) then 1 else 0) +
        (if 1 ≤ x 0 ∧ x 0 ≤ (L : ℤ) then 1 else 0)
    have hcast2 : ((x 0 - 1 : ℤ) : ℝ) = (x 0 : ℝ) - 1 := by push_cast; ring
    rw [hcast2, h1, h2']
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hsum_g : Summable g := by
    refine summable_of_ne_finset_zero (s := (Finset.Icc (0 : ℤ) (L : ℤ)).map
      ⟨fun m _ ↦ m, fun a b h ↦ congr_fun h 0⟩) fun x hx ↦ ?_
    simp only [Finset.mem_map, Finset.mem_Icc, not_exists, not_and] at hx
    have hno := hx (x 0)
    have hneq : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by fin_cases i; rfl
    have hcond : ¬ (0 ≤ x 0 ∧ x 0 ≤ (L : ℤ)) := fun h ↦ hno h hneq
    dsimp [g]
    rw [ite_eq_right (fun h ↦ hcond ⟨h.1, h.2.le⟩),
      ite_eq_right (fun h ↦ hcond ⟨by omega, h.2⟩), add_zero]
  have htsum_g : ∑' x : Fin 1 → ℤ, g x = 2 * (L : ℝ) := by
    have hge : (fun m : ℤ ↦ g (e.symm m)) = fun m : ℤ ↦
        (if 0 ≤ m ∧ m < (L : ℤ) then (1 : ℝ) else 0) +
          (if 1 ≤ m ∧ m ≤ (L : ℤ) then 1 else 0) := rfl
    rw [← e.symm.tsum_eq g, hge, tsum_eq_sum (s := Finset.Icc (0 : ℤ) (L : ℤ))]
    · rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hf1 : (Finset.Icc (0 : ℤ) (L : ℤ)).filter (fun m ↦ 0 ≤ m ∧ m < (L : ℤ)) =
          Finset.Ico (0 : ℤ) (L : ℤ) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
      have hf2 : (Finset.Icc (0 : ℤ) (L : ℤ)).filter (fun m ↦ 1 ≤ m ∧ m ≤ (L : ℤ)) =
          Finset.Ioc (0 : ℤ) (L : ℤ) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hf1, hf2, Finset.sum_const, Finset.sum_const, Int.card_Ico, Int.card_Ioc, nsmul_eq_mul]
      have hcast : ((L : ℤ) - 0).toNat = L := by omega
      rw [hcast]; ring
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [ite_eq_right (fun h ↦ hm ⟨h.1, h.2.le⟩),
        ite_eq_right (fun h ↦ hm ⟨by omega, h.2⟩), add_zero]
  refine ⟨(summable_rpow_two_iff _).mp (heq ▸ hsum_g), ?_, ?_⟩
  · rw [latticeGradNorm_def, heq, htsum_g, Real.sqrt_eq_rpow]
  · simp [rampWitness1D, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]

/-- Negation of the logarithmic Sobolev inequality in dimension `d = 1`. -/
theorem not_exists_logarithmic_ineq_dim_one :
    ¬ ∃ C > (0 : ℝ), ∀ (v : (Fin 1 → ℤ) → ℝ),
      Summable (fun x : Fin 1 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ 2) →
      ∀ x y : Fin 1 → ℤ,
        |v x - v y| ≤
          C * Real.log (2 + (Combinatorics.Grid.intLInfDist x y : ℝ)) * latticeGradNorm 2 v := by
  rintro ⟨C, hC, hlog⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * C + 2)
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < (n : ℝ) := by linarith
    exact Nat.le_of_lt (Nat.cast_lt (α := ℝ).mp this)
  set L : ℕ := n ^ 4
  obtain ⟨hv, hgrad, hjump⟩ := witness_logarithmic_dim_one L
  have h1 := hlog (rampWitness1D L) hv (fun _ ↦ (L : ℤ)) 0
  rw [hgrad, hjump] at h1
  have hdist : Combinatorics.Grid.intLInfDist (fun _ : Fin 1 ↦ (L : ℤ)) 0 = L := by
    rw [Combinatorics.Grid.intLInfDist_zero_right, Combinatorics.Grid.intLInfNorm_def]
    simp [Finset.univ_unique]
  rw [hdist] at h1
  have hlog_le : Real.log (2 + (L : ℝ)) ≤ 8 * (n : ℝ) := by
    have h2n : 2 + (L : ℝ) ≤ (2 * (n : ℝ)) ^ 4 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      dsimp [L]; push_cast
      have h16 : 2 ≤ 15 * (n : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
        linarith
      linarith [show (2 * (n : ℝ)) ^ 4 = 16 * (n : ℝ) ^ 4 by ring]
    have h1' := Real.log_le_log (by positivity) h2n
    rw [Real.log_pow, Nat.cast_ofNat] at h1'
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (n : ℝ))
    linarith
  have hsqrt_le : Real.sqrt (2 * (L : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)]
    apply Real.sqrt_le_sqrt
    dsimp [L]; push_cast; nlinarith [sq_nonneg (n : ℝ)]
  have hbound : (L : ℝ) ≤ 16 * C * (n : ℝ) ^ 3 := by
    have hlog_nn : 0 ≤ Real.log (2 + (L : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
    calc (L : ℝ)
        ≤ C * Real.log (2 + (L : ℝ)) * Real.sqrt (2 * (L : ℝ)) := h1
      _ ≤ C * (8 * (n : ℝ)) * (2 * (n : ℝ) ^ 2) := by gcongr
      _ = 16 * C * (n : ℝ) ^ 3 := by ring
  have hL_eq : (L : ℝ) = (n : ℝ) * (n : ℝ) ^ 3 := by dsimp [L]; push_cast; ring
  rw [hL_eq] at hbound
  have hn3_pos : 0 < (n : ℝ) ^ 3 := pow_pos (by linarith) 3
  nlinarith

/-- Two-dimensional truncated logarithmic bump `max 0 (log (2 + N) - log (2 + ‖x‖_∞))`. -/
noncomputable def logBump2D (N : ℕ) (x : Fin 2 → ℤ) : ℝ :=
  max 0 (Real.log (2 + (N : ℝ)) - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)))

/-- **Dimension-optimality and unboundedness witness at `d = 2`**: `logBump2D N` satisfies
`‖logBump2D N‖_{D^{1,2}} ≤ C * √(log (2 + N))` while `logBump2D N 0 - logBump2D N (N e_0) =
log ((2 + N) / 2)`, showing no uniform `x`-independent bound holds in `d = 2`. -/
theorem witness_logarithmic_dim_two_unbounded :
    ∃ C > (0 : ℝ), ∀ N : ℕ,
      Summable (fun x : Fin 2 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |logBump2D N y - logBump2D N x| ^ 2) ∧
      latticeGradNorm 2 (logBump2D N) ≤ C * Real.sqrt (Real.log (2 + (N : ℝ))) ∧
      logBump2D N 0 - logBump2D N (Combinatorics.Grid.intAxisPoint 2 0 (N : ℤ)) =
        Real.log ((2 + (N : ℝ)) / 2) := by
  refine ⟨Real.sqrt 128, Real.sqrt_pos.mpr (by norm_num), fun N ↦ ?_⟩
  have hsupp : ∀ x ∉ Combinatorics.Grid.intLInfBall (0 : Fin 2 → ℤ) N,
      ∀ y ∈ SimpleGraph.intLatticeNeighbors x, logBump2D N y - logBump2D N x = 0 := by
    intro x hx y hy
    rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_zero_left] at hx
    push Not at hx
    have hdiff := abs_intLInfNorm_sub_le_one_of_adj
      (isLatticeEdge_iff_intLatticeGraph_adj.mpr (SimpleGraph.mem_intLatticeNeighbors.mp hy))
    have hle_x : Real.log (2 + (N : ℝ)) ≤
        Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 + N ≤ 2 + _))
    have hle_y : Real.log (2 + (N : ℝ)) ≤
        Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 + N ≤ 2 + _))
    have hmx : Real.log (2 + (N : ℝ)) -
        Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ≤ 0 := by linarith
    have hmy : Real.log (2 + (N : ℝ)) -
        Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) ≤ 0 := by linarith
    simp [logBump2D, max_eq_left hmx, max_eq_left hmy]
  have hsum : Summable fun x : Fin 2 → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |logBump2D N y - logBump2D N x| ^ 2 := by
    refine summable_of_ne_finset_zero (s := Combinatorics.Grid.intLInfBall 0 N) fun x hx ↦ ?_
    exact Finset.sum_eq_zero fun y hy ↦ by rw [hsupp x hx y hy, abs_zero, sq_eq_zero_iff]
  have hpw : ∀ x : Fin 2 → ℤ,
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |logBump2D N y - logBump2D N x| ^ (2 : ℝ) ≤
        16 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 := fun x ↦ by
    have h1 : ∀ y ∈ SimpleGraph.intLatticeNeighbors x,
        |logBump2D N y - logBump2D N x| ^ (2 : ℝ) ≤
          (2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))) ^ 2 := fun y hy ↦ by
      have hxy := isLatticeEdge_iff_intLatticeGraph_adj.mpr
        (SimpleGraph.mem_intLatticeNeighbors.mp hy)
      have hmax := abs_max_sub_max_le_abs
        (Real.log (2 + (N : ℝ)) - Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)))
        (Real.log (2 + (N : ℝ)) - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))) 0
      rw [max_comm (Real.log _ - _) 0, max_comm (Real.log _ - _) 0] at hmax
      have hsub_eq :
          |(Real.log (2 + (N : ℝ)) - Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ))) -
            (Real.log (2 + (N : ℝ)) - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)))| =
          |Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) -
            Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))| := by
        rw [abs_sub_comm]; congr 1; ring
      have hlog := abs_log_add_two_sub_le (Combinatorics.Grid.intLInfNorm x)
        (Combinatorics.Grid.intLInfNorm y) (abs_intLInfNorm_sub_le_one_of_adj hxy)
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmax.trans (hsub_eq.symm ▸ hlog)) 2
    calc ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |logBump2D N y - logBump2D N x| ^ (2 : ℝ)
        ≤ ∑ _y ∈ SimpleGraph.intLatticeNeighbors x,
            (2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))) ^ 2 := Finset.sum_le_sum h1
      _ = 16 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 := by
          rw [Finset.sum_const, SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat, div_pow, mul_div_assoc', mul_comm (2 * 2 : ℝ),
            show (2 : ℝ) ^ 2 * (2 * 2) = 16 by norm_num]
  have htsum_le : ∑' x : Fin 2 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        |logBump2D N y - logBump2D N x| ^ (2 : ℝ) ≤ 128 * Real.log (2 + (N : ℝ)) := by
    rw [tsum_eq_sum (s := Combinatorics.Grid.intLInfBall 0 N)]
    · have hpart : Combinatorics.Grid.intLInfBall (0 : Fin 2 → ℤ) N =
          (Finset.range (N + 1)).biUnion fun r ↦
            Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r := by
        ext x; simp only [Combinatorics.Grid.mem_intLInfBall,
          Combinatorics.Grid.intLInfDist_zero_left, Finset.mem_biUnion, Finset.mem_range,
          Combinatorics.Grid.mem_intLInfSphere]
        exact ⟨fun h ↦ ⟨_, by omega, rfl⟩, fun ⟨r, hr, hrx⟩ ↦ by omega⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
          fun r ↦ Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r := fun r₁ _ r₂ _ hne ↦ by
        change Disjoint (Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r₁)
          (Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Combinatorics.Grid.mem_intLInfSphere] at hx₁ hx₂
        exact hne (hx₁.symm.trans hx₂)
      have hcard_sph : ∀ r : ℕ, (Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r).card ≤
          8 * (r + 1) := fun r ↦ by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp [Combinatorics.Grid.intLInfSphere_zero]
        · have heq : Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r =
              Combinatorics.Grid.intLInfBall 0 r \ Combinatorics.Grid.intLInfBall 0 (r - 1) := by
            simpa [show r - 1 + 1 = r by omega] using
              Combinatorics.Grid.intLInfSphere_eq_sdiff (0 : Fin 2 → ℤ) (r - 1)
          rw [heq, Finset.card_sdiff_of_subset (Combinatorics.Grid.intLInfBall_mono 0 (by omega)),
            intLInfBall_zero_eq_translatedBox, intLInfBall_zero_eq_translatedBox,
            card_translatedBox, card_translatedBox]
          have hsub : 2 * (r - 1) + 1 = 2 * r - 1 := by omega
          rw [hsub]
          zify [show (2 * r - 1) ^ 2 ≤ (2 * r + 1) ^ 2 by exact Nat.pow_le_pow_left (by omega) 2,
            show 1 ≤ 2 * r by omega]
          nlinarith
      have hharmonic : ∀ r : ℕ, 1 / (2 + (r : ℝ)) ≤
          Real.log (2 + (r : ℝ)) - Real.log (1 + (r : ℝ)) := fun r ↦ by
        have hr1 : 0 < 1 + (r : ℝ) := by positivity
        have hr2 : 0 < 2 + (r : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hr1 hr2)
        rw [Real.log_div hr1.ne' hr2.ne', div_sub_one hr2.ne'] at hlog
        have heq : (1 + (r : ℝ) - (2 + (r : ℝ))) / (2 + (r : ℝ)) = -(1 / (2 + (r : ℝ))) := by ring
        linarith
      calc ∑ x ∈ Combinatorics.Grid.intLInfBall 0 N,
            ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |logBump2D N y - logBump2D N x| ^ (2 : ℝ)
          ≤ ∑ x ∈ Combinatorics.Grid.intLInfBall 0 N,
              16 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ hpw x
        _ = ∑ r ∈ Finset.range (N + 1),
              ∑ x ∈ Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r,
                16 / (2 + (r : ℝ)) ^ 2 := by
            rw [hpart, Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
            rw [Combinatorics.Grid.mem_intLInfSphere,
              Combinatorics.Grid.intLInfDist_zero_left] at hx
            rw [hx]
        _ ≤ ∑ r ∈ Finset.range (N + 1), 128 * (1 / (2 + (r : ℝ))) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc := Nat.cast_le (α := ℝ).mpr (hcard_sph r)
            have h2r : 0 < 2 + (r : ℝ) := by positivity
            have h12 : (r : ℝ) + 1 ≤ 2 + (r : ℝ) := by linarith
            calc ((Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) r).card : ℝ) *
                  (16 / (2 + (r : ℝ)) ^ 2)
                ≤ (8 * ((r : ℝ) + 1)) * (16 / (2 + (r : ℝ)) ^ 2) := by
                  gcongr; simpa using hc
              _ ≤ (8 * (2 + (r : ℝ))) * (16 / (2 + (r : ℝ)) ^ 2) := by gcongr
              _ = 128 * (1 / (2 + (r : ℝ))) := by field_simp [h2r.ne']; ring
        _ ≤ 128 * ∑ r ∈ Finset.range (N + 1),
              (Real.log (2 + (r : ℝ)) - Real.log (1 + (r : ℝ))) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hharmonic r) (by norm_num)
        _ = 128 * Real.log (2 + (N : ℝ)) := by
            have htel := Finset.sum_range_sub (fun r : ℕ ↦ Real.log (1 + (r : ℝ))) (N + 1)
            have hshift : ∑ r ∈ Finset.range (N + 1),
                  (Real.log (2 + (r : ℝ)) - Real.log (1 + (r : ℝ))) =
                ∑ r ∈ Finset.range (N + 1),
                  (Real.log (1 + ((r + 1 : ℕ) : ℝ)) - Real.log (1 + (r : ℝ))) :=
              Finset.sum_congr rfl fun r _ ↦ by push_cast; ring_nf
            rw [hshift, htel]
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, Real.log_one, sub_zero]
            congr 2; ring
    · intro x hx; refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [hsupp x hx y hy, abs_zero, Real.zero_rpow (by norm_num)]
  refine ⟨hsum, ?_, ?_⟩
  · rw [latticeGradNorm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt htsum_le
  · have h0 : logBump2D N 0 = Real.log ((2 + (N : ℝ)) / 2) := by
      have hpos : 0 ≤ Real.log (2 + (N : ℝ)) - Real.log 2 :=
        sub_nonneg.mpr (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      rw [logBump2D, Combinatorics.Grid.intLInfNorm_zero, Nat.cast_zero, add_zero,
        max_eq_right hpos, Real.log_div (by positivity) (by norm_num)]
    have hN : logBump2D N (Combinatorics.Grid.intAxisPoint 2 0 (N : ℤ)) = 0 := by
      simp [logBump2D]
    rw [h0, hN, sub_zero]

/-- No uniform `x`-independent Sobolev bound `|v x - v y| ≤ C * ‖v‖_{D^{1,2}}` holds in `d = 2`. -/
theorem not_exists_uniform_sobolev_dim_two :
    ¬ ∃ C > (0 : ℝ), ∀ (v : (Fin 2 → ℤ) → ℝ),
      Summable (fun x : Fin 2 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ 2) →
      ∀ x y : Fin 2 → ℤ, |v x - v y| ≤ C * latticeGradNorm 2 v := by
  rintro ⟨C, hC, hunif⟩
  obtain ⟨C₀, hC₀, hw⟩ := witness_logarithmic_dim_two_unbounded
  set M : ℝ := C * C₀ + 2
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (M ^ 2))
  obtain ⟨hsum, hgrad, hdiff⟩ := hw N
  have hL : M ^ 2 ≤ Real.log (2 + (N : ℝ)) := by
    calc M ^ 2 = Real.log (Real.exp (M ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (2 + (N : ℝ)) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ C * C₀ := mul_nonneg hC.le hC₀.le
    dsimp [M]; linarith
  have hM_sqrt : M ≤ Real.sqrt (Real.log (2 + (N : ℝ))) := by
    rw [← Real.sqrt_sq hM_nn]
    exact Real.sqrt_le_sqrt hL
  have h1 := hunif (logBump2D N) hsum 0 (Combinatorics.Grid.intAxisPoint 2 0 (N : ℤ))
  have h2 : Real.log ((2 + (N : ℝ)) / 2) ≤ C * (C₀ * Real.sqrt (Real.log (2 + (N : ℝ)))) := by
    have hlog_ge : 0 ≤ Real.log ((2 + (N : ℝ)) / 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hdiff_nn : 0 ≤ logBump2D N 0 - logBump2D N (Combinatorics.Grid.intAxisPoint 2 0 (N : ℤ)) :=
      hdiff.symm ▸ hlog_ge
    rw [← hdiff, ← abs_of_nonneg hdiff_nn]
    exact h1.trans (mul_le_mul_of_nonneg_left hgrad hC.le)
  have hlog_div : Real.log ((2 + (N : ℝ)) / 2) = Real.log (2 + (N : ℝ)) - Real.log 2 :=
    Real.log_div (by positivity) (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [hlog_div] at h2
  have hsq : M * Real.sqrt (Real.log (2 + (N : ℝ))) ≤ Real.log (2 + (N : ℝ)) := by
    calc M * Real.sqrt (Real.log (2 + (N : ℝ)))
        ≤ Real.sqrt (Real.log (2 + (N : ℝ))) * Real.sqrt (Real.log (2 + (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hM_sqrt (Real.sqrt_nonneg _)
      _ = Real.log (2 + (N : ℝ)) := Real.mul_self_sqrt (by
        have : 0 ≤ M ^ 2 := sq_nonneg _; linarith)
  have hsqrt_ge2 : 2 ≤ Real.sqrt (Real.log (2 + (N : ℝ))) := by
    have : 2 ≤ M := by
      have : 0 ≤ C * C₀ := mul_nonneg hC.le hC₀.le
      dsimp [M]; linarith
    linarith
  nlinarith

end Witnesses

end DiscreteBox
