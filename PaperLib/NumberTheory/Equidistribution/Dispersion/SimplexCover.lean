module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.NumberTheory.BracketingCover.LogBounds
import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coordinatewise Dominance Covering of the Standard Simplex

Scaled probability simplices $\Delta^{d-1}_r = \{x \in [0, \infty)^d \mid \sum_i x_i = r\}$,
their canonical bridge to `Convexity.StdSimplex ℝ (Fin d)`, and the Litvak--Livshyts coordinatewise
dominance covering theorem showing that for every $d \ge 2$ and $\gamma > 0$ the standard
probability simplex can be covered coordinatewise from above by at most
$7 d \ln d \, (1 + 1 / \gamma)^d$ points in $(1 + \gamma) \Delta^{d-1}$.

## Main definitions

* `scaledSimplex`: the $r$-scaled probability simplex
  $\{x \in [0, \infty)^d \mid \sum_i x_i = r\}$ in $\mathbb{R}^d$.

## Main results

* `scaledSimplex_def`, `mem_scaledSimplex_iff`, `scaledSimplex_one_eq_range_stdSimplex`,
  `smul_scaledSimplex`, `scaledSimplex_eq_empty_of_neg`, `isClosed_scaledSimplex`,
  `isCompact_scaledSimplex`: bridge to the weight-vector range of
  `Convexity.StdSimplex ℝ (Fin d)`, positive scalar dilation, emptiness at negative scales, and
  topological closedness / compactness.
* `single_mem_scaledSimplex`, `barycenter_mem_scaledSimplex`, `coord_le_of_mem_scaledSimplex`:
  basis-vertex and barycenter witnesses together with the coordinatewise upper bound $x_i \le r$.
* `exists_finset_scaledSimplex_dominating`, `exists_finset_stdSimplex_dominating`: finite
  coordinatewise dominance covering of $\Delta^{d-1}$ inside $(1 + \gamma)\Delta^{d-1}$ of
  cardinality at most $7 d \ln d \, (1 + 1 / \gamma)^d$, stated both on `scaledSimplex` and
  directly on `Convexity.StdSimplex ℝ (Fin d)`.

## References

* J. Matoušek, *Geometric Discrepancy*, Algorithms and Combinatorics 18, Springer, Berlin, 1999.
* J. Dick and F. Pillichshammer, *Digital Nets and Sequences*, Cambridge University Press, 2010.
* J. Sosnovec, *A note on minimal dispersion of point sets in the unit cube*, European J. Combin.
  69 (2018), 255–259.
* M. Ullrich and J. Vybíral, *An upper bound on the minimal dispersion*, J. Complexity 45 (2018),
  120–126.
* A. E. Litvak and G. V. Livshyts, *New bounds on the minimal dispersion*, J. Complexity 72
  (2022), 101648.
-/

public section

open MeasureTheory NumberTheory Set
open scoped BigOperators ENNReal Pointwise

namespace PaperLib.NumberTheory.Dispersion

/-! ### 1. Scaled Probability Simplices and `Convexity.StdSimplex` Bridge -/

section ScaledSimplex

/-- The $r$-scaled probability simplex $\{x \in [0, \infty)^d \mid \sum_i x_i = r\}$ in
$\mathbb{R}^d$. -/
def scaledSimplex (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r}

/-- Definitional unfolding of `scaledSimplex`. -/
theorem scaledSimplex_def (d : ℕ) (r : ℝ) :
    scaledSimplex d r = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r} := by rfl

@[grind =]
theorem mem_scaledSimplex_iff {d : ℕ} {r : ℝ} {x : Fin d → ℝ} :
    x ∈ scaledSimplex d r ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r := by rfl

/-- At unit scale $r = 1$, `scaledSimplex d 1` equals the range of weight vectors of
`Convexity.StdSimplex ℝ (Fin d)`. -/
theorem scaledSimplex_one_eq_range_stdSimplex (d : ℕ) :
    scaledSimplex d 1 = Set.range fun s : Convexity.StdSimplex ℝ (Fin d) ↦ ⇑s.weights := by
  ext x
  rw [mem_scaledSimplex_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- Positive scalar dilation $c \cdot \Delta^{d-1}_r = \Delta^{d-1}_{c r}$ for $c > 0$. -/
theorem smul_scaledSimplex {d : ℕ} {c r : ℝ} (hc : 0 < c) :
    c • scaledSimplex d r = scaledSimplex d (c * r) := by
  ext y
  rw [Set.mem_smul_set, mem_scaledSimplex_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i ↦ mul_nonneg hc.le (hx.1 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2]
  · rintro ⟨hy0, hysum⟩
    refine ⟨c⁻¹ • y, ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hc.le) (hy0 i), ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hysum,
        inv_mul_cancel_left₀ hc.ne']
    · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- For any negative scale $r < 0$, `scaledSimplex d r` is empty. -/
theorem scaledSimplex_eq_empty_of_neg {d : ℕ} {r : ℝ} (hr : r < 0) :
    scaledSimplex d r = ∅ := by
  ext x
  simp only [mem_scaledSimplex_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hsum
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hx i]

/-- Every coordinate of $x \in \mathrm{scaledSimplex}\, d\, r$ satisfies $x_i \le r$. -/
theorem coord_le_of_mem_scaledSimplex {d : ℕ} {r : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ scaledSimplex d r) (i : Fin d) : x i ≤ r :=
  hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

/-- Every scaled probability simplex `scaledSimplex d r` is closed in $\mathbb{R}^d$. -/
theorem isClosed_scaledSimplex (d : ℕ) (r : ℝ) : IsClosed (scaledSimplex d r) := by
  rw [scaledSimplex_def, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Every scaled probability simplex `scaledSimplex d r` is compact in $\mathbb{R}^d$. -/
theorem isCompact_scaledSimplex (d : ℕ) (r : ℝ) : IsCompact (scaledSimplex d r) :=
  (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := fun _ ↦ max r 0)).of_isClosed_subset
    (isClosed_scaledSimplex d r) fun _ hx ↦
      ⟨hx.1, fun i ↦ (coord_le_of_mem_scaledSimplex hx i).trans (le_max_left r 0)⟩

/-- For $r \ge 0$ and any coordinate $i \in \mathrm{Fin}\, d$, the scaled basis vector
`Pi.single i r` belongs to `scaledSimplex d r`. -/
theorem single_mem_scaledSimplex {d : ℕ} (i : Fin d) {r : ℝ} (hr : 0 ≤ r) :
    Pi.single i r ∈ scaledSimplex d r := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hne
    · simp [hr]
    · simp [hne]
  · simp

/-- For $d \ge 1$ and $r \ge 0$, the uniform barycenter with every coordinate equal to $r / d$
belongs to `scaledSimplex d r`. -/
theorem barycenter_mem_scaledSimplex {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (fun _ : Fin d ↦ r / (d : ℝ)) ∈ scaledSimplex d r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun _ ↦ div_nonneg hr hd_pos.le, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ r hd_pos.ne']

end ScaledSimplex

/-! ### 2. Coordinate Projection and Affine Lift from `orthantSimplex` -/

section CoordinateLift

private def simplexLift (m : ℕ) (r : ℝ) (w : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc w (r - ∑ i : Fin m, w i)

private lemma simplexLift_mem_scaledSimplex {m : ℕ} {r : ℝ} {w : Fin m → ℝ}
    (hw : w ∈ MeasureTheory.orthantSimplex m r) :
    simplexLift m r w ∈ scaledSimplex (m + 1) r := by
  rw [MeasureTheory.mem_orthantSimplex_iff] at hw
  rw [mem_scaledSimplex_iff]
  refine ⟨Fin.forall_fin_succ'.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · simp only [simplexLift, Fin.snoc_castSucc]
    exact hw.1 i
  · simp only [simplexLift, Fin.snoc_last]
    exact sub_nonneg.mpr hw.2
  · simp only [simplexLift, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel]

private lemma init_mem_orthantSimplex_of_mem_scaledSimplex {m : ℕ} {r : ℝ}
    {x : Fin (m + 1) → ℝ} (hx : x ∈ scaledSimplex (m + 1) r) :
    (fun i : Fin m ↦ x i.castSucc) ∈ MeasureTheory.orthantSimplex m r := by
  rw [mem_scaledSimplex_iff] at hx
  rw [MeasureTheory.mem_orthantSimplex_iff]
  refine ⟨fun i ↦ hx.1 i.castSucc, ?_⟩
  have hsum : (∑ i : Fin m, x i.castSucc) + x (Fin.last m) = r := by
    rw [← Fin.sum_univ_castSucc]
    exact hx.2
  linarith [hx.1 (Fin.last m)]

private lemma le_simplexLift_of_le_of_sum_sub_le {m : ℕ} {γ : ℝ}
    {x : Fin (m + 1) → ℝ} {w : Fin m → ℝ}
    (hx : x ∈ scaledSimplex (m + 1) 1)
    (hle : ∀ i : Fin m, x i.castSucc ≤ w i)
    (hsum : ∑ i : Fin m, (w i - x i.castSucc) ≤ γ) :
    ∀ j : Fin (m + 1), x j ≤ simplexLift m (1 + γ) w j := by
  rw [Fin.forall_fin_succ']
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [simplexLift, Fin.snoc_castSucc]
    exact hle i
  · simp only [simplexLift, Fin.snoc_last]
    have hx_sum : (∑ i : Fin m, x i.castSucc) + x (Fin.last m) = 1 := by
      rw [← Fin.sum_univ_castSucc]
      exact hx.2
    rw [Finset.sum_sub_distrib] at hsum
    linarith

end CoordinateLift

/-! ### 3. Lattice Grid Cubes and Shifted Corner Simplices -/

section GridAndShiftedSimplices

private noncomputable def gridIndices (m : ℕ) (h : ℝ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Iic ⌊1 / h⌋₊).filter fun k ↦ h * ∑ i, (k i : ℝ) ≤ 1

private lemma mem_gridIndices_iff {m : ℕ} {h : ℝ} (hh : 0 < h) {k : Fin m → ℕ} :
    k ∈ gridIndices m h ↔ h * ∑ i : Fin m, (k i : ℝ) ≤ 1 := by
  simp only [gridIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro hsum i
  apply Nat.le_floor
  rw [le_div_iff₀ hh]
  have hsingle : (k i : ℝ) ≤ ∑ j : Fin m, (k j : ℝ) :=
    Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (k j)) (Finset.mem_univ i)
  linarith [mul_le_mul_of_nonneg_left hsingle hh.le]

private def gridCube {m : ℕ} (h : ℝ) (k : Fin m → ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun i : Fin m ↦ Set.Ico (h * (k i : ℝ)) (h * (k i : ℝ) + h)

private lemma measurableSet_gridCube {m : ℕ} (h : ℝ) (k : Fin m → ℕ) :
    MeasurableSet (gridCube h k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_gridCube {m : ℕ} {h : ℝ} (hh : 0 ≤ h) (k : Fin m → ℕ) :
    volume (gridCube h k) = ENNReal.ofReal (h ^ m) := by
  simp only [gridCube, volume_pi_pi, Real.volume_Ico, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hh]

private lemma pairwiseDisjoint_gridCube {m : ℕ} {h : ℝ} (hh : 0 < h) :
    (Set.univ : Set (Fin m → ℕ)).PairwiseDisjoint (gridCube h) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h₁ : z i ∈ Set.Ico (h * (k₁ i : ℝ)) (h * (k₁ i : ℝ) + h) := hz₁ i (Set.mem_univ i)
  have h₂ : z i ∈ Set.Ico (h * (k₂ i : ℝ)) (h * (k₂ i : ℝ) + h) := hz₂ i (Set.mem_univ i)
  rw [Set.mem_Ico] at h₁ h₂
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hstep : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_left hstep hh.le]
  · have hstep : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [mul_le_mul_of_nonneg_left hstep hh.le]

private lemma gridCube_subset_orthantSimplex {m : ℕ} {h : ℝ} (hh : 0 < h) {k : Fin m → ℕ}
    (hk : k ∈ gridIndices m h) :
    gridCube h k ⊆ MeasureTheory.orthantSimplex m (1 + (m : ℝ) * h) := by
  have hsum_k : h * ∑ i : Fin m, (k i : ℝ) ≤ 1 := (mem_gridIndices_iff hh).mp hk
  intro z hz
  rw [MeasureTheory.mem_orthantSimplex_iff]
  have hz_mem : ∀ i : Fin m, h * (k i : ℝ) ≤ z i ∧ z i < h * (k i : ℝ) + h :=
    fun i ↦ Set.mem_Ico.mp (hz i (Set.mem_univ i))
  refine ⟨fun i ↦ (mul_nonneg hh.le (Nat.cast_nonneg (k i))).trans (hz_mem i).1, ?_⟩
  calc ∑ i : Fin m, z i
      ≤ ∑ i : Fin m, (h * (k i : ℝ) + h) := Finset.sum_le_sum fun i _ ↦ (hz_mem i).2.le
    _ = h * (∑ i : Fin m, (k i : ℝ)) + (m : ℝ) * h := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 1 + (m : ℝ) * h := by linarith

private lemma card_gridIndices_mul_pow_le {m : ℕ} {h : ℝ} (hh : 0 < h) :
    ((gridIndices m h).card : ℝ) * h ^ m ≤ (1 + (m : ℝ) * h) ^ m / (m.factorial : ℝ) := by
  set K := gridIndices m h
  have hdisj : (K : Set (Fin m → ℕ)).PairwiseDisjoint (gridCube h) :=
    (pairwiseDisjoint_gridCube hh).subset (Set.subset_univ _)
  have hsub : (⋃ k ∈ K, gridCube h k) ⊆ MeasureTheory.orthantSimplex m (1 + (m : ℝ) * h) :=
    Set.iUnion₂_subset fun k hk ↦ gridCube_subset_orthantSimplex hh hk
  have hvol : volume (⋃ k ∈ K, gridCube h k) ≤
      volume (MeasureTheory.orthantSimplex m (1 + (m : ℝ) * h)) := measure_mono hsub
  rw [measure_biUnion_finset hdisj (fun k _ ↦ measurableSet_gridCube h k),
    MeasureTheory.volume_orthantSimplex m (by positivity)] at hvol
  have hlhs : ∑ k ∈ K, volume (gridCube h k) = ENNReal.ofReal ((K.card : ℝ) * h ^ m) := by
    simp_rw [volume_gridCube hh.le]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg hh.le m), Finset.sum_const,
      nsmul_eq_mul]
  rw [hlhs] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol

private def shiftedSimplex {m : ℕ} (h r : ℝ) (k : Fin m → ℕ) : Set (Fin m → ℝ) :=
  (fun w : Fin m → ℝ ↦ w + -(fun i ↦ h * (k i : ℝ) + h)) ⁻¹' MeasureTheory.orthantSimplex m r

private lemma mem_shiftedSimplex_iff {m : ℕ} {h r : ℝ} {k : Fin m → ℕ} {w : Fin m → ℝ} :
    w ∈ shiftedSimplex h r k ↔
      (∀ i, h * (k i : ℝ) + h ≤ w i) ∧ ∑ i, (w i - (h * (k i : ℝ) + h)) ≤ r := by
  simp only [shiftedSimplex, Set.mem_preimage, MeasureTheory.mem_orthantSimplex_iff, Pi.add_apply,
    Pi.neg_apply]
  simp only [← sub_eq_add_neg, sub_nonneg]

private lemma measurableSet_shiftedSimplex {m : ℕ} (h r : ℝ) (k : Fin m → ℕ) :
    MeasurableSet (shiftedSimplex h r k) :=
  (MeasureTheory.measurableSet_orthantSimplex m r).preimage (measurable_add_const _)

private lemma volume_real_shiftedSimplex {m : ℕ} (h : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : Fin m → ℕ) :
    volume.real (shiftedSimplex h r k) = r ^ m / (m.factorial : ℝ) := by
  rw [measureReal_def, shiftedSimplex, measure_preimage_add_right, ← measureReal_def,
    MeasureTheory.volume_real_orthantSimplex m hr]

private lemma shiftedSimplex_subset_orthantSimplex {m : ℕ} {h r : ℝ} (hh : 0 < h)
    {k : Fin m → ℕ} (hk : k ∈ gridIndices m h) :
    shiftedSimplex h r k ⊆ MeasureTheory.orthantSimplex m (1 + (m : ℝ) * h + r) := by
  have hsum_k : h * ∑ i : Fin m, (k i : ℝ) ≤ 1 := (mem_gridIndices_iff hh).mp hk
  intro w hw
  rw [mem_shiftedSimplex_iff] at hw
  rw [MeasureTheory.mem_orthantSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hpos_i : 0 ≤ h * (k i : ℝ) + h :=
      add_nonneg (mul_nonneg hh.le (Nat.cast_nonneg (k i))) hh.le
    exact hpos_i.trans (hw.1 i)
  · have hsum_sub :
        ∑ i : Fin m, (w i - (h * (k i : ℝ) + h)) =
          (∑ i : Fin m, w i) - h * (∑ i : Fin m, (k i : ℝ)) - (m : ℝ) * h := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith [hw.2]

private lemma exists_mem_gridIndices_shiftedSimplex_dominating {m : ℕ} {h r : ℝ} (hh : 0 < h)
    {y : Fin m → ℝ} (hy : y ∈ MeasureTheory.orthantSimplex m 1) :
    ∃ k ∈ gridIndices m h, ∀ w ∈ shiftedSimplex h r k,
      (∀ i : Fin m, y i ≤ w i) ∧ ∑ i : Fin m, (w i - y i) ≤ r + (m : ℝ) * h := by
  rw [MeasureTheory.mem_orthantSimplex_iff] at hy
  let k : Fin m → ℕ := fun i ↦ ⌊y i / h⌋₊
  have hk_le : ∀ i : Fin m, h * (k i : ℝ) ≤ y i := fun i ↦ by
    have hfl : (k i : ℝ) ≤ y i / h := Nat.floor_le (div_nonneg (hy.1 i) hh.le)
    exact (le_div_iff₀' hh).mp hfl
  have hk_lt : ∀ i : Fin m, y i < h * (k i : ℝ) + h := fun i ↦ by
    have hlt : y i / h < (k i : ℝ) + 1 := Nat.lt_floor_add_one (y i / h)
    have hmul : h * (y i / h) < h * ((k i : ℝ) + 1) := mul_lt_mul_of_pos_left hlt hh
    rw [mul_div_cancel₀ _ hh.ne'] at hmul
    linarith
  have hk_mem : k ∈ gridIndices m h := by
    rw [mem_gridIndices_iff hh, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ ↦ hk_le i).trans hy.2
  refine ⟨k, hk_mem, fun w hw ↦ ?_⟩
  rw [mem_shiftedSimplex_iff] at hw
  refine ⟨fun i ↦ (hk_lt i).le.trans (hw.1 i), ?_⟩
  calc ∑ i : Fin m, (w i - y i)
      ≤ ∑ i : Fin m, (w i - h * (k i : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ sub_le_sub_left (hk_le i) (w i)
    _ = (∑ i : Fin m, (w i - (h * (k i : ℝ) + h))) + (m : ℝ) * h := by
        have hcongr : ∑ i : Fin m, (w i - h * (k i : ℝ)) =
            ∑ i : Fin m, ((w i - (h * (k i : ℝ) + h)) + h) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ r + (m : ℝ) * h := by linarith [hw.2]

end GridAndShiftedSimplices

/-! ### 4. Normalized Probability Sampling and Two-Phase Piercing on `orthantSimplex` -/

section OrthantPiercing

private noncomputable def orthantUniformMeasure (m : ℕ) (r : ℝ) : Measure (Fin m → ℝ) :=
  if 0 < r then
    (volume (MeasureTheory.orthantSimplex m r))⁻¹ •
      volume.restrict (MeasureTheory.orthantSimplex m r)
  else
    Measure.dirac 0

private lemma volume_orthantSimplex_ne_zero {m : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (MeasureTheory.orthantSimplex m r) ≠ 0 := by
  rw [MeasureTheory.volume_orthantSimplex m hr.le]
  exact (ENNReal.ofReal_pos.mpr
    (div_pos (pow_pos hr m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))).ne'

private lemma volume_orthantSimplex_ne_top (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (MeasureTheory.orthantSimplex m r) ≠ ⊤ := by
  rw [MeasureTheory.volume_orthantSimplex m hr]
  exact ENNReal.ofReal_lt_top.ne

private instance instIsProbabilityMeasureOrthantUniformMeasure (m : ℕ) (r : ℝ) :
    IsProbabilityMeasure (orthantUniformMeasure m r) := by
  refine ⟨?_⟩
  dsimp only [orthantUniformMeasure]
  split_ifs with hr
  · rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (volume_orthantSimplex_ne_zero hr)
      (volume_orthantSimplex_ne_top m hr.le)
  · simp

private noncomputable def sampleOrthantMeasure (M m : ℕ) (r : ℝ) :
    Measure (Fin M → Fin m → ℝ) :=
  Measure.pi fun _ : Fin M ↦ orthantUniformMeasure m r

private instance instIsProbabilityMeasureSampleOrthantMeasure (M m : ℕ) (r : ℝ) :
    IsProbabilityMeasure (sampleOrthantMeasure M m r) := by
  dsimp only [sampleOrthantMeasure]
  infer_instance

private lemma orthantUniformMeasure_orthantSimplex {m : ℕ} {r : ℝ} (hr : 0 < r) :
    orthantUniformMeasure m r (MeasureTheory.orthantSimplex m r) = 1 := by
  simp only [orthantUniformMeasure, hr, ↓reduceIte, smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasureTheory.measurableSet_orthantSimplex m r), Set.inter_self]
  exact ENNReal.inv_mul_cancel (volume_orthantSimplex_ne_zero hr)
    (volume_orthantSimplex_ne_top m hr.le)

private lemma orthantUniformMeasure_real_apply_of_subset {m : ℕ} {r : ℝ} (hr : 0 < r)
    {A : Set (Fin m → ℝ)} (hA : MeasurableSet A)
    (hsub : A ⊆ MeasureTheory.orthantSimplex m r) :
    (orthantUniformMeasure m r).real A =
      volume.real A / volume.real (MeasureTheory.orthantSimplex m r) := by
  simp only [measureReal_def, orthantUniformMeasure, hr, ↓reduceIte, smul_apply, smul_eq_mul,
    Measure.restrict_apply hA, Set.inter_eq_left.mpr hsub, ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

private lemma ae_forall_mem_orthantSimplex {M m : ℕ} {r : ℝ} (hr : 0 < r) :
    ∀ᵐ X ∂sampleOrthantMeasure M m r,
      ∀ j : Fin M, X j ∈ MeasureTheory.orthantSimplex m r := by
  let S : Set (Fin M → Fin m → ℝ) := {X | ∀ j, X j ∈ MeasureTheory.orthantSimplex m r}
  have hS_eq : S = Set.pi Set.univ fun _ : Fin M ↦ MeasureTheory.orthantSimplex m r := by
    ext X
    simp only [S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.univ_pi fun _ ↦ MeasureTheory.measurableSet_orthantSimplex m r
  refine mem_ae_iff.mpr ?_
  change sampleOrthantMeasure M m r Sᶜ = 0
  rw [prob_compl_eq_one_sub hS_meas, hS_eq, sampleOrthantMeasure, Measure.pi_pi]
  have hprod : (∏ _ : Fin M, orthantUniformMeasure m r (MeasureTheory.orthantSimplex m r)) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ orthantUniformMeasure_orthantSimplex hr
  rw [hprod, tsub_self]

private lemma sampleOrthantMeasure_real_disjoint_range_le {M m : ℕ} {r p : ℝ}
    {A : Set (Fin m → ℝ)} (hA : MeasurableSet A)
    (hp : p ≤ (orthantUniformMeasure m r).real A) :
    (sampleOrthantMeasure M m r).real {X : Fin M → Fin m → ℝ | Disjoint (Set.range X) A} ≤
      (1 - p) ^ M := by
  have heq : {X : Fin M → Fin m → ℝ | Disjoint (Set.range X) A} =
      Set.pi Set.univ fun _ : Fin M ↦ Aᶜ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.disjoint_left, forall_mem_range, Set.mem_pi, Set.mem_univ,
      Set.mem_compl_iff, forall_true_left]
  rw [heq, measureReal_def, sampleOrthantMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  have hcompl : (orthantUniformMeasure m r Aᶜ).toReal =
      1 - (orthantUniformMeasure m r).real A := by
    rw [← measureReal_def, probReal_compl_eq_one_sub hA]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcompl]
  have hle_one : (orthantUniformMeasure m r).real A ≤ 1 :=
    (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  exact pow_le_pow_left₀ (sub_nonneg.mpr hle_one) (sub_le_sub_left hp 1) M

private lemma exists_finset_piercing_orthantSimplex {M m : ℕ} {r p : ℝ}
    {ℱ : Finset (Set (Fin m → ℝ))} (hr : 0 < r) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hmeas : ∀ A ∈ ℱ, MeasurableSet A)
    (hsub : ∀ A ∈ ℱ, A ⊆ MeasureTheory.orthantSimplex m r)
    (hprob : ∀ A ∈ ℱ, p ≤ (orthantUniformMeasure m r).real A) :
    ∃ W : Finset (Fin m → ℝ),
      (W : Set (Fin m → ℝ)) ⊆ MeasureTheory.orthantSimplex m r ∧
      (∀ A ∈ ℱ, (A ∩ (W : Set (Fin m → ℝ))).Nonempty) ∧
      (W.card : ℝ) ≤ (M : ℝ) + (ℱ.card : ℝ) * Real.exp (-p * (M : ℝ)) := by
  classical
  let μ : Measure (Fin M → Fin m → ℝ) := sampleOrthantMeasure M m r
  let E : Set (Fin m → ℝ) → Set (Fin M → Fin m → ℝ) := fun A ↦ {X | Disjoint (Set.range X) A}
  have hE_meas : ∀ A ∈ ℱ, MeasurableSet (E A) := fun A hA ↦ by
    have heq : E A = Set.pi Set.univ fun _ : Fin M ↦ Aᶜ := by
      ext X
      simp only [E, Set.mem_ofPred_eq, Set.disjoint_left, forall_mem_range, Set.mem_pi,
        Set.mem_univ, Set.mem_compl_iff, forall_true_left]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ (hmeas A hA).compl
  let bNat : (Fin M → Fin m → ℝ) → ℕ :=
    fun X ↦ (ℱ.filter fun A ↦ Disjoint (Set.range X) A).card
  let b : (Fin M → Fin m → ℝ) → ℝ :=
    fun X ↦ ∑ A ∈ ℱ, (E A).indicator (1 : (Fin M → Fin m → ℝ) → ℝ) X
  have hb_eq : ∀ X, b X = (bNat X : ℝ) := fun X ↦ by
    simp only [b, bNat, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
  have hE_int : ∀ A ∈ ℱ,
      Integrable ((E A).indicator (1 : (Fin M → Fin m → ℝ) → ℝ)) μ := fun A hA ↦
    (integrable_indicator_iff (hE_meas A hA)).mpr integrableOn_const
  have hb_int : Integrable b μ := integrable_finsetSum ℱ hE_int
  set R : ℝ := (ℱ.card : ℝ) * (1 - p) ^ M
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp₁) _)
  have hint_le : ∫ X, b X ∂μ ≤ R := by
    rw [integral_finsetSum ℱ hE_int]
    calc ∑ A ∈ ℱ, ∫ X, (E A).indicator (1 : (Fin M → Fin m → ℝ) → ℝ) X ∂μ
        = ∑ A ∈ ℱ, μ.real (E A) :=
          Finset.sum_congr rfl fun A hA ↦ integral_indicator_one (hE_meas A hA)
      _ ≤ ∑ _ ∈ ℱ, (1 - p) ^ M :=
          Finset.sum_le_sum fun A hA ↦
            sampleOrthantMeasure_real_disjoint_range_le (hmeas A hA) (hprob A hA)
      _ = R := by rw [Finset.sum_const, nsmul_eq_mul]
  have hex_X₀ : ∃ X₀ : Fin M → Fin m → ℝ,
      (∀ j, X₀ j ∈ MeasureTheory.orthantSimplex m r) ∧ bNat X₀ ≤ ⌊R⌋₊ := by
    by_contra! hall
    have hae : ∀ᵐ X ∂μ, (⌊R⌋₊ : ℝ) + 1 ≤ b X :=
      (ae_forall_mem_orthantSimplex hr).mono fun X hX ↦ by
        rw [hb_eq X]
        exact_mod_cast Nat.succ_le_of_lt (hall X hX)
    have hconst : ∫ _, ((⌊R⌋₊ : ℝ) + 1) ∂μ = (⌊R⌋₊ : ℝ) + 1 := by
      rw [integral_const, probReal_univ, one_smul]
    have hle_int : (⌊R⌋₊ : ℝ) + 1 ≤ ∫ X, b X ∂μ :=
      hconst ▸ integral_mono_ae (integrable_const _) hb_int hae
    linarith [hint_le, Nat.lt_floor_add_one R]
  obtain ⟨X₀, hX₀_mem, hb₀⟩ := hex_X₀
  let ℱ₀ : Finset (Set (Fin m → ℝ)) := ℱ.filter fun A ↦ Disjoint (Set.range X₀) A
  let pick : Set (Fin m → ℝ) → (Fin m → ℝ) := fun A ↦ if h : A.Nonempty then h.some else 0
  let Q : Finset (Fin m → ℝ) := Finset.univ.image X₀
  let Q₀ : Finset (Fin m → ℝ) := ℱ₀.image pick
  let W : Finset (Fin m → ℝ) := Q ∪ Q₀
  have hpick_mem : ∀ A ∈ ℱ, pick A ∈ A := fun A hA ↦ by
    have hne : A.Nonempty := by
      by_contra hemp
      have hzero : (orthantUniformMeasure m r).real A = 0 := by
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty]
      linarith [hprob A hA]
    dsimp only [pick]
    split_ifs
    exact hne.some_mem
  have hW_sub : (W : Set (Fin m → ℝ)) ⊆ MeasureTheory.orthantSimplex m r := by
    intro z hz
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzQ | hzQ₀
    · rcases Finset.mem_image.mp hzQ with ⟨j, _, rfl⟩
      exact hX₀_mem j
    · rcases Finset.mem_image.mp hzQ₀ with ⟨A, hA₀, rfl⟩
      have hA : A ∈ ℱ := (Finset.mem_filter.mp hA₀).1
      exact hsub A hA (hpick_mem A hA)
  have hW_pierce : ∀ A ∈ ℱ, (A ∩ (W : Set (Fin m → ℝ))).Nonempty := by
    intro A hA
    by_cases hdisj : Disjoint (Set.range X₀) A
    · refine ⟨pick A, hpick_mem A hA, Finset.mem_coe.mpr (Finset.mem_union_right Q ?_)⟩
      exact Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hA, hdisj⟩)
    · rcases Set.not_disjoint_iff.mp hdisj with ⟨z, ⟨j, rfl⟩, hzA⟩
      exact ⟨X₀ j, hzA, Finset.mem_coe.mpr
        (Finset.mem_union_left Q₀ (Finset.mem_image_of_mem X₀ (Finset.mem_univ j)))⟩
  have hW_card : W.card ≤ M + ⌊R⌋₊ := by
    have hQ_card : Q.card ≤ M :=
      Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    have hQ₀_card : Q₀.card ≤ ⌊R⌋₊ := Finset.card_image_le.trans hb₀
    exact (Finset.card_union_le Q Q₀).trans (Nat.add_le_add hQ_card hQ₀_card)
  have hpow_exp : (1 - p) ^ M ≤ Real.exp (-p * (M : ℝ)) := by
    calc (1 - p) ^ M
        ≤ (Real.exp (-p)) ^ M :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (by linarith [Real.add_one_le_exp (-p)]) M
      _ = Real.exp (-p * (M : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
  have hW_real : (W.card : ℝ) ≤ (M : ℝ) + (ℱ.card : ℝ) * Real.exp (-p * (M : ℝ)) := by
    have hcast : (W.card : ℝ) ≤ (M : ℝ) + (⌊R⌋₊ : ℝ) := by exact_mod_cast hW_card
    have hfloor_le : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR_nonneg
    have hexp_le : R ≤ (ℱ.card : ℝ) * Real.exp (-p * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_exp (Nat.cast_nonneg _)
    linarith
  exact ⟨W, hW_sub, hW_pierce, hW_real⟩

end OrthantPiercing

/-! ### 5. Factorial, Exponential, and Numerical Coefficient Estimates -/

section AnalyticBounds

private lemma pow_div_factorial_le_exp_pow (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
  calc (m : ℝ) ^ m / (m.factorial : ℝ)
      ≤ Real.exp (m : ℝ) := Real.pow_div_factorial_le_exp (x := (m : ℝ)) (Nat.cast_nonneg m) m
    _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]

private lemma one_add_inv_pow_le_exp {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  calc (1 + 1 / (m : ℝ)) ^ m
      ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
    _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul (1 / (m : ℝ)) m).symm
    _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']

private lemma simplex_cover_coeff_le {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) * (1 + Real.log (m : ℝ)) + 1) * (1 + 1 / (m : ℝ)) ^ m + 1 ≤
      7 * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num [Real.log_one]
    linarith [BracketingCover.log_two_gt_069314718]
  · set d_r : ℝ := ((m + 1 : ℕ) : ℝ)
    have hd_ge3 : (3 : ℝ) ≤ d_r := by
      dsimp only [d_r]
      exact_mod_cast (by omega : 3 ≤ m + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_eq : (m : ℝ) = d_r - 1 := by
      simp only [d_r, Nat.cast_add, Nat.cast_one]
      ring
    have hexp_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hlog_gt_one : 1 < Real.log d_r := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
    have hlog_mono : Real.log (m : ℝ) ≤ Real.log d_r :=
      Real.log_le_log hm_pos (by linarith)
    have hlin : (m : ℝ) * (1 + Real.log (m : ℝ)) + 1 ≤ 2 * d_r * Real.log d_r := by
      have h1 : 1 + Real.log (m : ℝ) ≤ 2 * Real.log d_r := by linarith
      have h2 : (m : ℝ) * (1 + Real.log (m : ℝ)) ≤ (d_r - 1) * (2 * Real.log d_r) := by
        calc (m : ℝ) * (1 + Real.log (m : ℝ))
            ≤ (m : ℝ) * (2 * Real.log d_r) := mul_le_mul_of_nonneg_left h1 hm_pos.le
          _ = (d_r - 1) * (2 * Real.log d_r) := by rw [hm_eq]
      nlinarith
    have hpow : (1 + 1 / (m : ℝ)) ^ m ≤ 2.72 :=
      (one_add_inv_pow_le_exp hm).trans hexp_lt.le
    have hprod :
        ((m : ℝ) * (1 + Real.log (m : ℝ)) + 1) * (1 + 1 / (m : ℝ)) ^ m ≤
          5.44 * d_r * Real.log d_r := by
      have hnonneg : 0 ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) + 1 := by
        have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
        positivity
      calc ((m : ℝ) * (1 + Real.log (m : ℝ)) + 1) * (1 + 1 / (m : ℝ)) ^ m
          ≤ (2 * d_r * Real.log d_r) * 2.72 :=
            mul_le_mul hlin hpow (by positivity) (by positivity)
        _ = 5.44 * d_r * Real.log d_r := by ring
    nlinarith

end AnalyticBounds

/-! ### 6. Coordinatewise Dominance Covering of the Standard Simplex -/

section DominanceCover

private lemma prob_mul_card_gridIndices_le {m : ℕ} {γ : ℝ} (hm : 1 ≤ m) (hγ : 0 < γ) :
    let θ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    let h : ℝ := θ * γ / (m : ℝ)
    let r : ℝ := (1 - θ) * γ
    (r / (1 + γ)) ^ m * ((gridIndices m h).card : ℝ) ≤ (Real.exp 1 * (m : ℝ)) ^ m := by
  intro θ h r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos zero_lt_one hm1_pos
  have h1_sub_θ_eq : 1 - θ = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [θ, Nat.cast_add, Nat.cast_one]
    field_simp [hm1_pos.ne']
    ring
  have hh_pos : 0 < h := div_pos (mul_pos hθ_pos hγ) hm_pos
  have hmh_eq : (m : ℝ) * h = θ * γ := mul_div_cancel₀ (θ * γ) hm_pos.ne'
  have hr_eq : r = (m : ℝ) ^ 2 * h := by
    simp only [r, h, θ, h1_sub_θ_eq]
    field_simp [hm_pos.ne', hm1_pos.ne']
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hθ_lt_one : θ < 1 := sub_pos.mp (h1_sub_θ_eq ▸ div_pos hm_pos hm1_pos)
  have hpack : ((gridIndices m h).card : ℝ) * h ^ m ≤ (1 + θ * γ) ^ m / (m.factorial : ℝ) := by
    have h0 := card_gridIndices_mul_pow_le (m := m) hh_pos
    rwa [hmh_eq] at h0
  have hp_factor : (r / (1 + γ)) ^ m = ((m : ℝ) ^ 2 / (1 + γ)) ^ m * h ^ m := by
    rw [hr_eq, mul_div_right_comm, mul_pow]
  have hratio_pow : ((1 + θ * γ) / (1 + γ)) ^ m ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one h1γ_pos).mpr (by nlinarith))
  have hfac_bound : ((m : ℝ) ^ 2) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * (m : ℝ)) ^ m := by
    have hsq_pow : ((m : ℝ) ^ 2) ^ m = (m : ℝ) ^ m * (m : ℝ) ^ m := by rw [sq, mul_pow]
    rw [hsq_pow, mul_div_assoc]
    calc (m : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ))
        ≤ (m : ℝ) ^ m * (Real.exp 1) ^ m :=
          mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp_pow m) (by positivity)
      _ = (Real.exp 1 * (m : ℝ)) ^ m := by rw [mul_pow, mul_comm]
  calc (r / (1 + γ)) ^ m * ((gridIndices m h).card : ℝ)
      = ((m : ℝ) ^ 2 / (1 + γ)) ^ m * (((gridIndices m h).card : ℝ) * h ^ m) := by
          rw [hp_factor]; ring
    _ ≤ ((m : ℝ) ^ 2 / (1 + γ)) ^ m * ((1 + θ * γ) ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hpack (by positivity)
    _ = ((1 + θ * γ) / (1 + γ)) ^ m * (((m : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) := by
          rw [div_pow, div_pow]; ring
    _ ≤ 1 * (Real.exp 1 * (m : ℝ)) ^ m :=
          mul_le_mul hratio_pow hfac_bound (by positivity) zero_le_one
    _ = (Real.exp 1 * (m : ℝ)) ^ m := one_mul _

private lemma exists_finset_scaledSimplex_dominating_succ {m : ℕ} {γ : ℝ}
    (hm : 1 ≤ m) (hγ : 0 < γ) :
    ∃ V : Finset (Fin (m + 1) → ℝ),
      (V : Set (Fin (m + 1) → ℝ)) ⊆ scaledSimplex (m + 1) (1 + γ) ∧
      (V.card : ℝ) ≤
        7 * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) * (1 + 1 / γ) ^ (m + 1) ∧
      ∀ x ∈ scaledSimplex (m + 1) 1, ∃ v ∈ V, ∀ j : Fin (m + 1), x j ≤ v j := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set θ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hθ_pos : 0 < θ := div_pos zero_lt_one hm1_pos
  have h1_sub_θ_eq : 1 - θ = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [θ, Nat.cast_add, Nat.cast_one]
    field_simp [hm1_pos.ne']
    ring
  have h1_sub_θ_pos : 0 < 1 - θ := h1_sub_θ_eq ▸ div_pos hm_pos hm1_pos
  have hθ_lt_one : θ < 1 := sub_pos.mp h1_sub_θ_pos
  set h : ℝ := θ * γ / (m : ℝ)
  have hh_pos : 0 < h := div_pos (mul_pos hθ_pos hγ) hm_pos
  have hmh_eq : (m : ℝ) * h = θ * γ := mul_div_cancel₀ (θ * γ) hm_pos.ne'
  set r : ℝ := (1 - θ) * γ
  have hr_pos : 0 < r := mul_pos h1_sub_θ_pos hγ
  have h1γ_pos : 0 < 1 + γ := by linarith
  set K : Finset (Fin m → ℕ) := gridIndices m h
  let T : (Fin m → ℕ) → Set (Fin m → ℝ) := shiftedSimplex h r
  let ℱ : Finset (Set (Fin m → ℝ)) := K.image T
  set p : ℝ := (r / (1 + γ)) ^ m
  have hp_pos : 0 < p := pow_pos (div_pos hr_pos h1γ_pos) m
  have hp_lt_one : p < 1 :=
    pow_lt_one₀ (div_nonneg hr_pos.le h1γ_pos.le)
      ((div_lt_one h1γ_pos).mpr (by nlinarith)) (by omega)
  have hT_sub : ∀ k ∈ K, T k ⊆ MeasureTheory.orthantSimplex m (1 + γ) := fun k hk ↦ by
    have hsub := shiftedSimplex_subset_orthantSimplex (r := r) hh_pos hk
    have hsum_eq : 1 + (m : ℝ) * h + r = 1 + γ := by rw [hmh_eq]; dsimp only [r]; ring
    rwa [hsum_eq] at hsub
  have hT_prob : ∀ k ∈ K, p ≤ (orthantUniformMeasure m (1 + γ)).real (T k) := fun k hk ↦ by
    rw [orthantUniformMeasure_real_apply_of_subset h1γ_pos (measurableSet_shiftedSimplex h r k)
      (hT_sub k hk), volume_real_shiftedSimplex h hr_pos.le k,
      MeasureTheory.volume_real_orthantSimplex m h1γ_pos.le]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have heq : (r ^ m / (m.factorial : ℝ)) / ((1 + γ) ^ m / (m.factorial : ℝ)) = p := by
      dsimp only [p]; rw [div_pow]; field_simp [hfac_ne, (pow_pos h1γ_pos m).ne']
    exact heq.ge
  set Km : ℝ := (Real.exp 1 * (m : ℝ)) ^ m
  have hKm_pos : 0 < Km := pow_pos (mul_pos (Real.exp_pos 1) hm_pos) m
  have hpK_le : p * (K.card : ℝ) ≤ Km := prob_mul_card_gridIndices_le hm hγ
  have hlogKm_eq : Real.log Km = (m : ℝ) * (1 + Real.log (m : ℝ)) := by
    dsimp only [Km]
    rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp]
  have hlogKm_ge_one : 1 ≤ Real.log Km := by
    rw [hlogKm_eq]
    have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  set M : ℕ := ⌈Real.log Km / p⌉₊
  have hdiv_pos : 0 < Real.log Km / p := div_pos (by linarith) hp_pos
  obtain ⟨W, hW_sub, hW_pierce, hW_card⟩ :=
    exists_finset_piercing_orthantSimplex (M := M) (ℱ := ℱ) h1γ_pos hp_pos hp_lt_one.le
      (fun A hA ↦ by
        rcases Finset.mem_image.mp hA with ⟨k, _, rfl⟩; exact measurableSet_shiftedSimplex h r k)
      (fun A hA ↦ by rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩; exact hT_sub k hk)
      (fun A hA ↦ by rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩; exact hT_prob k hk)
  let V : Finset (Fin (m + 1) → ℝ) := W.image (simplexLift m (1 + γ))
  have hV_sub : (V : Set (Fin (m + 1) → ℝ)) ⊆ scaledSimplex (m + 1) (1 + γ) := by
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨w, hwW, rfl⟩
    exact simplexLift_mem_scaledSimplex (hW_sub (Finset.mem_coe.mpr hwW))
  have hV_dom : ∀ x ∈ scaledSimplex (m + 1) 1, ∃ v ∈ V, ∀ j : Fin (m + 1), x j ≤ v j := by
    intro x hx
    obtain ⟨k, hkK, hk_dom⟩ := exists_mem_gridIndices_shiftedSimplex_dominating (r := r) hh_pos
      (init_mem_orthantSimplex_of_mem_scaledSimplex hx)
    obtain ⟨w, hwTk, hwW⟩ := hW_pierce (T k) (Finset.mem_image_of_mem T hkK)
    obtain ⟨hle_w, hsum_w⟩ := hk_dom w hwTk
    have hr_mh : r + (m : ℝ) * h = γ := by rw [hmh_eq]; dsimp only [r]; ring
    rw [hr_mh] at hsum_w
    exact ⟨simplexLift m (1 + γ) w, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hwW),
      le_simplexLift_of_le_of_sum_sub_le hx hle_w hsum_w⟩
  have hM_le : (M : ℝ) ≤ Real.log Km / p + 1 := (Nat.ceil_lt_add_one hdiv_pos.le).le
  have hpM_ge : Real.log Km ≤ p * (M : ℝ) := by
    linarith [(div_le_iff₀ hp_pos).mp (Nat.le_ceil (Real.log Km / p))]
  have hexp_le : Real.exp (-p * (M : ℝ)) ≤ Km⁻¹ := by
    calc Real.exp (-p * (M : ℝ))
        ≤ Real.exp (-Real.log Km) := Real.exp_le_exp.mpr (by linarith)
      _ = Km⁻¹ := by rw [Real.exp_neg, Real.exp_log hKm_pos]
  have htail_le : (ℱ.card : ℝ) * Real.exp (-p * (M : ℝ)) ≤ 1 / p := by
    have hℱ_le : (ℱ.card : ℝ) ≤ Km / p :=
      (Nat.cast_le.mpr Finset.card_image_le).trans ((le_div_iff₀' hp_pos).mpr hpK_le)
    calc (ℱ.card : ℝ) * Real.exp (-p * (M : ℝ))
        ≤ (Km / p) * Km⁻¹ := mul_le_mul hℱ_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = 1 / p := by field_simp [hp_pos.ne', hKm_pos.ne']
  have hp_inv_eq : 1 / p = (1 + 1 / (m : ℝ)) ^ m * (1 + 1 / γ) ^ m := by
    have hbase : (1 + γ) / r = (1 + 1 / (m : ℝ)) * (1 + 1 / γ) := by
      simp only [r, h1_sub_θ_eq, Nat.cast_add, Nat.cast_one]
      field_simp [hm_pos.ne', hm1_pos.ne', hγ.ne']
      ring
    dsimp only [p]
    rw [one_div, ← inv_pow, inv_div, hbase, mul_pow]
  have h1_le_powγ : 1 ≤ (1 + 1 / γ) ^ m :=
    one_le_pow₀ (by have : 0 < 1 / γ := div_pos zero_lt_one hγ; linarith)
  have hpowγ_mono : (1 + 1 / γ) ^ m ≤ (1 + 1 / γ) ^ (m + 1) :=
    pow_le_pow_right₀ (by have : 0 < 1 / γ := div_pos zero_lt_one hγ; linarith) (Nat.le_succ m)
  have hV_card :
      (V.card : ℝ) ≤
        7 * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) * (1 + 1 / γ) ^ (m + 1) := by
    have hVW : (V.card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    calc (V.card : ℝ)
        ≤ (M : ℝ) + (ℱ.card : ℝ) * Real.exp (-p * (M : ℝ)) := hVW.trans hW_card
      _ ≤ (Real.log Km / p + 1) + 1 / p := add_le_add hM_le htail_le
      _ = (Real.log Km + 1) * (1 / p) + 1 := by ring
      _ = (Real.log Km + 1) * (1 + 1 / (m : ℝ)) ^ m * (1 + 1 / γ) ^ m + 1 := by
          rw [hp_inv_eq]; ring
      _ ≤ ((Real.log Km + 1) * (1 + 1 / (m : ℝ)) ^ m + 1) * (1 + 1 / γ) ^ m := by
          nlinarith [h1_le_powγ]
      _ ≤ (7 * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) * (1 + 1 / γ) ^ m := by
          rw [hlogKm_eq]
          exact mul_le_mul_of_nonneg_right (simplex_cover_coeff_le hm) (by positivity)
      _ ≤ 7 * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) * (1 + 1 / γ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpowγ_mono (mul_nonneg (by positivity)
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))))
  exact ⟨V, hV_sub, hV_card, hV_dom⟩

/-- Coordinatewise dominance covering of the standard probability simplex: for every integer
$d \ge 2$ and real $\gamma > 0$, there exists a finite subset $V \subseteq (1 + \gamma)\Delta^{d-1}$
of cardinality at most $7 d \ln d \, (1 + 1 / \gamma)^d$ such that every $x \in \Delta^{d-1}$ is
dominated coordinatewise by at least one $v \in V$. -/
theorem exists_finset_scaledSimplex_dominating {d : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hγ : 0 < γ) :
    ∃ V : Finset (Fin d → ℝ),
      (V : Set (Fin d → ℝ)) ⊆ scaledSimplex d (1 + γ) ∧
      (V.card : ℝ) ≤ 7 * (d : ℝ) * Real.log (d : ℝ) * (1 + 1 / γ) ^ d ∧
      ∀ x ∈ scaledSimplex d 1, ∃ v ∈ V, ∀ i : Fin d, x i ≤ v i := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  exact exists_finset_scaledSimplex_dominating_succ (by omega) hγ

/-- Coordinatewise dominance covering of `Convexity.StdSimplex ℝ (Fin d)`: for every integer
$d \ge 2$ and real $\gamma > 0$, there exists a finite set $V$ of vectors in the
$(1 + \gamma)$-dilated weight-vector range of `Convexity.StdSimplex ℝ (Fin d)` of cardinality at
most $7 d \ln d \, (1 + 1 / \gamma)^d$ dominating every point of the standard simplex
coordinatewise. -/
theorem exists_finset_stdSimplex_dominating {d : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hγ : 0 < γ) :
    ∃ V : Finset (Fin d → ℝ),
      (V : Set (Fin d → ℝ)) ⊆
        (1 + γ) • (Set.range fun s : Convexity.StdSimplex ℝ (Fin d) ↦ ⇑s.weights) ∧
      (V.card : ℝ) ≤ 7 * (d : ℝ) * Real.log (d : ℝ) * (1 + 1 / γ) ^ d ∧
      ∀ s : Convexity.StdSimplex ℝ (Fin d), ∃ v ∈ V, ∀ i : Fin d, s.weights i ≤ v i := by
  obtain ⟨V, hV_sub, hV_card, hV_dom⟩ := exists_finset_scaledSimplex_dominating hd hγ
  refine ⟨V, ?_, hV_card, fun s ↦ ?_⟩
  · rw [← scaledSimplex_one_eq_range_stdSimplex d, smul_scaledSimplex (by linarith : 0 < 1 + γ),
      mul_one]
    exact hV_sub
  · refine hV_dom (⇑s.weights) ?_
    rw [scaledSimplex_one_eq_range_stdSimplex d]
    exact Set.mem_range_self s

end DominanceCover

end PaperLib.NumberTheory.Dispersion
