/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Metric Entropy of 1-Lipschitz Functions on the Unit Cube

This module defines the Euclidean unit cube $Q_d = [0, 1]^d \subseteq \mathbb{R}^d$, the class
$\mathrm{Lip}_1^0([0, 1]^d)$ of normalized $1$-Lipschitz continuous real-valued functions on
$[0, 1]^d$ vanishing at $0$, and proves a quantitative finite covering bound for
$\mathrm{Lip}_1^0([0, 1]^d)$ in the uniform norm (Chewi--Niles-Weed--Rigollet, Lemma 2.7), together
with `Metric.coveringNumber` and `Metric.externalCoveringNumber` corollaries and $1$-dimensional
witnesses, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Metric.unitCube`: the closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$.
* `Metric.lipschitzUnitCube`: normalized $1$-Lipschitz functions on $[0, 1]^d$ vanishing at $0$.
* `Metric.coordZeroCube`: the first coordinate functional $x \mapsto x_0$ on $[0, 1]^1$.

## Main results

* `Metric.isClosed_unitCube`, `Metric.isCompact_unitCube`, `Metric.convex_unitCube`,
  `Metric.dist_le_sqrt_of_mem_unitCube`, `Metric.norm_le_sqrt_of_mem_unitCube`:
  compactness, convexity, and diameter bound $\sqrt{d}$ for `[0, 1]^d`.
* `Metric.zero_mem_lipschitzUnitCube`, `Metric.norm_le_sqrt_of_mem_lipschitzUnitCube`:
  nonemptiness and uniform-norm bound $\sqrt{d}$ on `Metric.lipschitzUnitCube d`.
* `Metric.exists_finset_isCover_lipschitzUnitCube`: for $d \ge 1$ and $\varepsilon > 0$, there
  exists a finite internal $\varepsilon$-cover $F \subseteq \mathrm{Lip}_1^0([0, 1]^d)$ of size at
  most $\exp(2 (4 \sqrt{d} / \varepsilon)^d)$.
* `Metric.coveringNumber_lipschitzUnitCube_le`, `Metric.coveringNumber_lipschitzUnitCube_ne_top`,
  `Metric.coveringNumber_toNat_lipschitzUnitCube_le`,
  `Metric.externalCoveringNumber_lipschitzUnitCube_le`: covering-number corollaries.
* `Metric.coordZeroCube_mem_lipschitzUnitCube`, `Metric.norm_coordZeroCube`,
  `Metric.one_lt_coveringNumber_lipschitzUnitCube_one`: nontriviality and sharpness witnesses at
  $d = 1$.

## References

* S. Chewi, J. Niles-Weed, and P. Rigollet, *Statistical Optimal Transport*, Lecture Notes in
  Mathematics, Springer, 2025, Lemma 2.7, `doi:10.1007/978-3-031-85160-5`.
* A. N. Kolmogorov and V. M. Tikhomirov, *$\varepsilon$-Entropy and $\varepsilon$-Capacity of Sets
  in Functional Spaces*, Selected Works of A. N. Kolmogorov, Vol. III, Kluwer Academic Publishers,
  1993, pp. 86–170, `doi:10.1007/978-94-017-2973-4_7`.

## Tags

metric entropy, covering number, unit cube, Lipschitz functions
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace Metric

/-! ### Unit Cube in Euclidean Space -/

section UnitCube

/-- The closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ in Euclidean space. -/
@[expose] def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `Metric.unitCube`. -/
lemma unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership in `Metric.unitCube d` holds iff every coordinate belongs to $[0, 1]$. -/
@[simp, grind =]
lemma mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `Metric.unitCube d`. -/
lemma zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- `Metric.unitCube d` is nonempty for every dimension `d`. -/
lemma nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, zero_mem_unitCube d⟩

/-- Subtype instance witnessing nonemptiness of `Metric.unitCube d`. -/
instance instNonemptyUnitCube (d : ℕ) : Nonempty (unitCube d) :=
  ⟨⟨0, zero_mem_unitCube d⟩⟩

/-- `Metric.unitCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  have h_eq : unitCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [h_eq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))

/-- Any two points in `Metric.unitCube d` have Euclidean distance at most $\sqrt{d}$. -/
theorem dist_le_sqrt_of_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) : dist x y ≤ Real.sqrt d := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  have hterm : ∀ i : Fin d, dist (x i) (y i) ^ 2 ≤ (1 : ℝ) := fun i ↦ by
    rw [Real.dist_eq]
    have hxi := mem_unitCube_iff.mp hx i
    have hyi := mem_unitCube_iff.mp hy i
    have h1 : |x i - y i| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
    nlinarith [abs_nonneg (x i - y i)]
  calc ∑ i : Fin d, dist (x i) (y i) ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = d := by simp

/-- Every point in `Metric.unitCube d` has Euclidean norm at most $\sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) : ‖x‖ ≤ Real.sqrt d := by
  simpa [dist_zero_right] using dist_le_sqrt_of_mem_unitCube hx (zero_mem_unitCube d)

/-- `Metric.unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d)).of_isClosed_subset
    (isClosed_unitCube d) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact norm_le_sqrt_of_mem_unitCube hx

/-- Compact-space instance on the subtype `↥(Metric.unitCube d)`. -/
instance instCompactSpaceUnitCube (d : ℕ) : CompactSpace (unitCube d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube d)

/-- `Metric.unitCube d` is convex over $\mathbb{R}$. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  have hxi := mem_unitCube_iff.mp hx i
  have hyi := mem_unitCube_iff.mp hy i
  exact ⟨by nlinarith [hxi.1, hyi.1], by nlinarith [hxi.2, hyi.2]⟩

end UnitCube

/-! ### Normalized 1-Lipschitz Functions on the Unit Cube -/

section LipschitzUnitCube

/-- The set of continuous $1$-Lipschitz functions $f : [0, 1]^d \to \mathbb{R}$ vanishing at $0$.
-/
@[expose] def lipschitzUnitCube (d : ℕ) : Set C(unitCube d, ℝ) :=
  {f | LipschitzWith 1 f ∧ f ⟨0, zero_mem_unitCube d⟩ = 0}

/-- Definitional unfolding of `Metric.lipschitzUnitCube`. -/
lemma lipschitzUnitCube_def (d : ℕ) :
    lipschitzUnitCube d = {f : C(unitCube d, ℝ) |
      LipschitzWith 1 f ∧ f ⟨0, zero_mem_unitCube d⟩ = 0} := rfl

/-- Membership in `Metric.lipschitzUnitCube d`. -/
@[simp, grind =]
lemma mem_lipschitzUnitCube_iff {d : ℕ} {f : C(unitCube d, ℝ)} :
    f ∈ lipschitzUnitCube d ↔ LipschitzWith 1 f ∧ f ⟨0, zero_mem_unitCube d⟩ = 0 := Iff.rfl

/-- The zero function belongs to `Metric.lipschitzUnitCube d`. -/
lemma zero_mem_lipschitzUnitCube (d : ℕ) : (0 : C(unitCube d, ℝ)) ∈ lipschitzUnitCube d :=
  ⟨LipschitzWith.const' 0, rfl⟩

/-- Every $f \in \mathrm{Lip}_1^0([0, 1]^d)$ has uniform norm at most $\sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_lipschitzUnitCube {d : ℕ} {f : C(unitCube d, ℝ)}
    (hf : f ∈ lipschitzUnitCube d) : ‖f‖ ≤ Real.sqrt d := by
  rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg d)]
  intro x
  have hdist : dist (f x) (f ⟨0, zero_mem_unitCube d⟩) ≤
      (1 : ℝ≥0) * dist x ⟨0, zero_mem_unitCube d⟩ :=
    hf.1.dist_le_mul x ⟨0, zero_mem_unitCube d⟩
  rw [hf.2, dist_zero_right, NNReal.coe_one, one_mul] at hdist
  have hxnorm : dist x ⟨0, zero_mem_unitCube d⟩ ≤ Real.sqrt d := by
    rw [Subtype.dist_eq, dist_zero_right]
    exact norm_le_sqrt_of_mem_unitCube x.2
  exact hdist.trans hxnorm

end LipschitzUnitCube

/-! ### Grid Discretization and Covering Bound -/

section GridCovering

private noncomputable def gridPt (d K : ℕ) (hK : 1 ≤ K) (i : Fin d → Fin (K + 1)) : unitCube d :=
  ⟨WithLp.toLp 2 (fun r : Fin d ↦ ((i r : ℕ) : ℝ) / (K : ℝ)), fun r ↦ by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    refine ⟨div_nonneg (Nat.cast_nonneg _) hKpos.le, ?_⟩
    rw [div_le_one hKpos]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (i r).isLt)⟩

private noncomputable def nearestGrid (d K : ℕ) (x : unitCube d) : Fin d → Fin (K + 1) :=
  fun r ↦ ⟨min (Nat.floor ((K : ℝ) * x.1 r + 1 / 2)) K,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma abs_sub_nearestGrid_coord_le {d K : ℕ} (hK : 1 ≤ K) (x : unitCube d) (r : Fin d) :
    |x.1 r - (((nearestGrid d K x r : Fin (K + 1)) : ℕ) : ℝ) / (K : ℝ)| ≤
      1 / (2 * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hxr := (mem_unitCube_iff.mp x.2) r
  set t : ℝ := (K : ℝ) * x.1 r
  have ht0 : 0 ≤ t := mul_nonneg hKpos.le hxr.1
  have htK : t ≤ (K : ℝ) := by
    simpa [t] using mul_le_mul_of_nonneg_left hxr.2 hKpos.le
  set m : ℕ := Nat.floor (t + 1 / 2)
  have hm_le_K : m ≤ K := by
    by_contra hm
    push Not at hm
    have hm1 : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hfloor : (m : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
    linarith
  have hcoe_nat : (nearestGrid d K x r : ℕ) = m := min_eq_left hm_le_K
  have hcoe : (((nearestGrid d K x r : Fin (K + 1)) : ℕ) : ℝ) = (m : ℝ) := by
    rw [hcoe_nat]
  have hfloor1 : (m : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
  have hfloor2 : t + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs : |t - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hcoe]
  calc |x.1 r - (m : ℝ) / (K : ℝ)|
      = |(t - (m : ℝ)) / (K : ℝ)| := by
          congr 1; simp only [t]; field_simp [hKpos.ne']
    _ = |t - (m : ℝ)| / (K : ℝ) := by rw [abs_div, abs_of_pos hKpos]
    _ ≤ (1 / 2) / (K : ℝ) := div_le_div_of_nonneg_right habs hKpos.le
    _ = 1 / (2 * (K : ℝ)) := by ring

private lemma dist_gridPt_nearestGrid_le {d K : ℕ} (hK : 1 ≤ K) (x : unitCube d) :
    dist x (gridPt d K hK (nearestGrid d K x)) ≤ Real.sqrt d / (2 * (K : ℝ)) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  have hsum : ∑ r : Fin d, dist (x.1 r) ((gridPt d K hK (nearestGrid d K x)).1 r) ^ 2 ≤
      (d : ℝ) * (1 / (2 * (K : ℝ))) ^ 2 := by
    calc ∑ r : Fin d, dist (x.1 r) ((gridPt d K hK (nearestGrid d K x)).1 r) ^ 2
        ≤ ∑ _r : Fin d, (1 / (2 * (K : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [Real.dist_eq]
            have hr := abs_sub_nearestGrid_coord_le hK x r
            have h0 : 0 ≤ |x.1 r - (((nearestGrid d K x r : Fin (K + 1)) : ℕ) : ℝ) / (K : ℝ)| :=
              abs_nonneg _
            simpa [gridPt] using pow_le_pow_left₀ h0 hr 2
      _ = (d : ℝ) * (1 / (2 * (K : ℝ))) ^ 2 := by simp
  calc Real.sqrt (∑ r : Fin d, dist (x.1 r) ((gridPt d K hK (nearestGrid d K x)).1 r) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (1 / (2 * (K : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt ((1 / (2 * (K : ℝ))) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * (1 / (2 * (K : ℝ))) := by
        rw [Real.sqrt_sq (by positivity)]
    _ = Real.sqrt d / (2 * (K : ℝ)) := by ring

private def gridWeight {d K : ℕ} (i : Fin d → Fin (K + 1)) : ℕ :=
  ∑ r : Fin d, (i r : ℕ)

private noncomputable def gridPred {d K : ℕ} (i : Fin d → Fin (K + 1)) :
    Fin d → Fin (K + 1) := by
  classical
  exact if h : ∃ r : Fin d, i r ≠ 0 then
    let r₀ := Classical.choose h
    Function.update i r₀ ⟨(i r₀ : ℕ) - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (i r₀).isLt⟩
  else 0

private lemma gridPred_eq_update {d K : ℕ} {i : Fin d → Fin (K + 1)} (hi : i ≠ 0) :
    ∃ r₀ : Fin d, (i r₀ : ℕ) ≠ 0 ∧
      gridPred i = Function.update i r₀
        ⟨(i r₀ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (i r₀).isLt⟩ := by
  classical
  have hex : ∃ r : Fin d, i r ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (funext h)
  exact ⟨Classical.choose hex, Fin.val_ne_zero_iff.mpr (Classical.choose_spec hex), by
    simp only [gridPred, hex, ↓reduceDIte]⟩

private lemma gridWeight_gridPred_lt {d K : ℕ} {i : Fin d → Fin (K + 1)} (hi : i ≠ 0) :
    gridWeight (gridPred i) < gridWeight i := by
  obtain ⟨r₀, hr₀, hpred⟩ := gridPred_eq_update hi
  rw [hpred, gridWeight, gridWeight]
  refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · by_cases hr : r = r₀
    · rw [hr]; simp
    · simp [Function.update_of_ne hr]
  · simp [Nat.sub_lt (Nat.pos_of_ne_zero hr₀) Nat.one_pos]

private lemma dist_gridPt_gridPred_le {d K : ℕ} (hK : 1 ≤ K) {i : Fin d → Fin (K + 1)}
    (hi : i ≠ 0) :
    dist (gridPt d K hK i) (gridPt d K hK (gridPred i)) ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨r₀, hr₀, hpred⟩ := gridPred_eq_update hi
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  have hsum : ∑ r : Fin d, dist ((gridPt d K hK i).1 r)
      ((gridPt d K hK (gridPred i)).1 r) ^ 2 = (1 / (K : ℝ)) ^ 2 := by
    have hterm : ∀ r : Fin d, dist ((gridPt d K hK i).1 r)
        ((gridPt d K hK (gridPred i)).1 r) ^ 2 =
        if r = r₀ then (1 / (K : ℝ)) ^ 2 else 0 := fun r ↦ by
      by_cases hr : r = r₀
      · simp only [hr, ↓reduceIte, gridPt, hpred, Function.update_self, Real.dist_eq]
        have hsub : ((i r₀ : ℕ) : ℝ) - (((i r₀ : ℕ) - 1 : ℕ) : ℝ) = 1 := by
          have h1 : 1 ≤ (i r₀ : ℕ) := Nat.pos_of_ne_zero hr₀
          rw [Nat.cast_sub h1, Nat.cast_one]
          ring
        have hdiff : ((i r₀ : ℕ) : ℝ) / (K : ℝ) -
            (((i r₀ : ℕ) - 1 : ℕ) : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
          rw [← sub_div, hsub]
        rw [hdiff, abs_of_pos (one_div_pos.mpr hKpos)]
      · simp [hr, gridPt, hpred]
    simp_rw [hterm]
    simp
  rw [hsum, Real.sqrt_sq (by positivity)]

private noncomputable def quantize {d K : ℕ} (hK : 1 ≤ K) (δ : ℝ) (f : C(unitCube d, ℝ)) :
    (Fin d → Fin (K + 1)) → ℤ :=
  fun i ↦ Int.floor (f (gridPt d K hK i) / δ)

private noncomputable def quantizeDiff {d K : ℕ} (q : (Fin d → Fin (K + 1)) → ℤ) :
    (Fin d → Fin (K + 1)) → ℤ :=
  fun i ↦ if i = 0 then q 0 else q i - q (gridPred i)

private lemma quantizeDiff_injective {d K : ℕ} :
    Function.Injective (quantizeDiff (d := d) (K := K)) := by
  intro q₁ q₂ h
  ext i
  induction hN : gridWeight i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases hi : i = 0
    · have h0 := congr_fun h 0
      simpa [quantizeDiff, hi] using h0
    · have hlt : gridWeight (gridPred i) < n := hN ▸ gridWeight_gridPred_lt hi
      have hpred_eq := ih (gridWeight (gridPred i)) hlt (gridPred i) rfl
      have hi_eq := congr_fun h i
      simp only [quantizeDiff, hi, ↓reduceIte] at hi_eq
      linarith

private lemma abs_floor_sub_floor_le_three {a b : ℝ} (hab : |a - b| ≤ 2) :
    |Int.floor a - Int.floor b| ≤ 3 := by
  have ha1 : (Int.floor a : ℝ) ≤ a := Int.floor_le a
  have ha2 : a < (Int.floor a : ℝ) + 1 := Int.lt_floor_add_one a
  have hb1 : (Int.floor b : ℝ) ≤ b := Int.floor_le b
  have hb2 : b < (Int.floor b : ℝ) + 1 := Int.lt_floor_add_one b
  rw [abs_le] at hab
  have h1 : (Int.floor a : ℝ) - (Int.floor b : ℝ) < 3 := by linarith
  have h2 : -3 < (Int.floor a : ℝ) - (Int.floor b : ℝ) := by linarith
  have hz1 : Int.floor a - Int.floor b < 3 := by exact_mod_cast h1
  have hz2 : -3 < Int.floor a - Int.floor b := by exact_mod_cast h2
  exact abs_le.mpr ⟨by omega, by omega⟩

private lemma dist_le_eps_of_quantize_eq {d K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (h_grid_dist : ∀ x : unitCube d, dist x (gridPt d K hK (nearestGrid d K x)) ≤ ε / 4)
    {f g : C(unitCube d, ℝ)} (hf : f ∈ lipschitzUnitCube d) (hg : g ∈ lipschitzUnitCube d)
    (hq : quantize hK (ε / 4) g = quantize hK (ε / 4) f) :
    dist f g ≤ ε := by
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  rw [ContinuousMap.dist_le hε.le]
  intro x
  set p := gridPt d K hK (nearestGrid d K x)
  have hq_eq : Int.floor (f p / δ) = Int.floor (g p / δ) :=
    (congr_fun hq (nearestGrid d K x)).symm
  have hfg_grid : |f p - g p| ≤ δ := by
    have hf1 : (Int.floor (f p / δ) : ℝ) ≤ f p / δ := Int.floor_le _
    have hf2 : f p / δ < (Int.floor (f p / δ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hg1 : (Int.floor (g p / δ) : ℝ) ≤ g p / δ := Int.floor_le _
    have hg2 : g p / δ < (Int.floor (g p / δ) : ℝ) + 1 := Int.lt_floor_add_one _
    rw [← hq_eq] at hg1 hg2
    have hdiv : |f p / δ - g p / δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [← sub_div, abs_div, abs_of_pos hδ, div_le_one hδ] at hdiv
  have hfx : |f x - f p| ≤ δ := by
    have h1 := hf.1.dist_le_mul x p
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans (h_grid_dist x)
  have hgx : |g p - g x| ≤ δ := by
    have h1 := hg.1.dist_le_mul p x
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans (dist_comm x p ▸ h_grid_dist x)
  rw [Real.dist_eq]
  calc |f x - g x|
      = |(f x - f p) + (f p - g p) + (g p - g x)| := by ring_nf
    _ ≤ |f x - f p| + |f p - g p| + |g p - g x| := by
        linarith [abs_add_le (f x - f p) (f p - g p),
          abs_add_le ((f x - f p) + (f p - g p)) (g p - g x)]
    _ ≤ δ + δ + δ := by linarith
    _ ≤ ε := by simp only [δ]; linarith

private lemma seven_le_exp_two : (7 : ℝ) ≤ Real.exp 2 := by
  have hexp1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsq : (7 : ℝ) ≤ (2.71 : ℝ) ^ 2 := by norm_num
  have hpow : (2.71 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
  have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  linarith [hsq, hpow, hexp2]

end GridCovering

/-! ### Main Covering Theorem -/

/-- Quantitative covering bound for normalized $1$-Lipschitz functions on the unit cube
$[0, 1]^d$ (Chewi--Niles-Weed--Rigollet, Lemma 2.7): for every $d \ge 1$ and $\varepsilon > 0$,
there exists a finite internal $\varepsilon$-cover $F \subseteq \mathrm{Lip}_1^0([0, 1]^d)$ with
$|F| \le \exp(2 (4 \sqrt{d} / \varepsilon)^d)$. -/
theorem exists_finset_isCover_lipschitzUnitCube {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset C(unitCube d, ℝ),
      (F : Set C(unitCube d, ℝ)) ⊆ lipschitzUnitCube d ∧
      (∀ f ∈ lipschitzUnitCube d, ∃ g ∈ F, dist f g ≤ ε) ∧
      (F.card : ℝ) ≤ Real.exp (2 * (4 * Real.sqrt d / ε) ^ d) := by
  classical
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  by_cases hdiam : Real.sqrt d ≤ ε
  -- Step 1: Large-radius regime (`√d ≤ ε`), covered by `{0}`.
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      exact zero_mem_lipschitzUnitCube d
    · intro f hf
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      rw [dist_zero_right]
      exact (norm_le_sqrt_of_mem_lipschitzUnitCube hf).trans hdiam
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
  -- Step 2: Small-radius regime (`ε < √d`); choose grid resolution `K = ⌈2√d / ε⌉` and `δ = ε / 4`.
  · push Not at hdiam
    set K : ℕ := Nat.ceil (2 * Real.sqrt d / ε)
    have hratio1 : (1 : ℝ) < 2 * Real.sqrt d / ε := by
      rw [lt_div_iff₀ hε]; linarith
    have hratio : 2 < 2 * Real.sqrt d / ε := by
      rw [lt_div_iff₀ hε]; linarith
    have hK_ge_two : 2 ≤ K := Nat.lt_ceil.mpr (by exact_mod_cast hratio1)
    have hK : 1 ≤ K := le_trans (by norm_num) hK_ge_two
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK_lower : 2 * Real.sqrt d / ε ≤ (K : ℝ) := Nat.le_ceil _
    have hK_upper : (K : ℝ) + 1 ≤ 4 * Real.sqrt d / ε := by
      have hceil_lt : (K : ℝ) < 2 * Real.sqrt d / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      calc (K : ℝ) + 1 ≤ 2 * Real.sqrt d / ε + 1 + 1 := by linarith
        _ ≤ 2 * Real.sqrt d / ε + 2 * Real.sqrt d / ε := by linarith
        _ = 4 * Real.sqrt d / ε := by ring
    have h_step : 1 / (K : ℝ) ≤ ε / (2 * Real.sqrt d) := by
      rw [one_div, inv_le_iff_one_le_mul₀ hKpos]
      have h_mul : (1 : ℝ) ≤ (ε / (2 * Real.sqrt d)) * (K : ℝ) :=
        calc (1 : ℝ) = (ε / (2 * Real.sqrt d)) * (2 * Real.sqrt d / ε) := by
              field_simp [hε.ne', hsqrt_pos.ne']
          _ ≤ (ε / (2 * Real.sqrt d)) * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hK_lower (by positivity)
      linarith
    set δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    have h_grid_dist : ∀ x : unitCube d,
        dist x (gridPt d K hK (nearestGrid d K x)) ≤ δ := fun x ↦ by
      refine (dist_gridPt_nearestGrid_le hK x).trans ?_
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hK_lower
      calc Real.sqrt d = (2 * Real.sqrt d) / 2 := by ring
        _ ≤ ((K : ℝ) * ε) / 2 := by linarith
        _ = δ * (2 * (K : ℝ)) := by simp only [δ]; ring
    have h_grid_step : ∀ {i : Fin d → Fin (K + 1)}, i ≠ 0 →
        dist (gridPt d K hK i) (gridPt d K hK (gridPred i)) ≤ 2 * δ := fun {i} hi ↦ by
      refine (dist_gridPt_gridPred_le hK hi).trans ?_
      have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt d := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
      calc 1 / (K : ℝ) ≤ ε / (2 * Real.sqrt d) := h_step
        _ ≤ ε / (2 * 1) := by gcongr
        _ = 2 * δ := by simp [δ]; ring
    -- Step 3: Encode quantized values via difference signatures in `B ⊆ ∏ i, {-3..3}` (0 at `0`).
    let B_coord : (Fin d → Fin (K + 1)) → Finset ℤ := fun i ↦
      if i = 0 then {0} else Finset.Icc (-3 : ℤ) 3
    let B : Finset ((Fin d → Fin (K + 1)) → ℤ) := Fintype.piFinset B_coord
    have h_mem_B : ∀ f ∈ lipschitzUnitCube d, quantizeDiff (quantize hK δ f) ∈ B := by
      intro f hf
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = 0
      · subst hi
        have hzero : gridPt d K hK 0 = ⟨0, zero_mem_unitCube d⟩ := by
          ext r; simp [gridPt]
        simp only [B_coord, ↓reduceIte, quantizeDiff, Finset.mem_singleton]
        simp [quantize, hzero, hf.2]
      · simp only [B_coord, hi, ↓reduceIte, Finset.mem_Icc, quantizeDiff, quantize]
        have hlip : |f (gridPt d K hK i) - f (gridPt d K hK (gridPred i))| ≤ 2 * δ := by
          have hdist := hf.1.dist_le_mul (gridPt d K hK i) (gridPt d K hK (gridPred i))
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
          exact hdist.trans (h_grid_step hi)
        have hdiv : |f (gridPt d K hK i) / δ - f (gridPt d K hK (gridPred i)) / δ| ≤ 2 := by
          rw [← sub_div, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
          exact hlip
        exact abs_le.mp (abs_floor_sub_floor_le_three hdiv)
    -- Step 4: Pick one representative from `lipschitzUnitCube d` per realizable difference pattern.
    let B' : Finset ((Fin d → Fin (K + 1)) → ℤ) :=
      B.filter fun h ↦ ∃ f ∈ lipschitzUnitCube d, quantizeDiff (quantize hK δ f) = h
    let chooseRep : ((Fin d → Fin (K + 1)) → ℤ) → C(unitCube d, ℝ) := fun h ↦
      if hh : ∃ f ∈ lipschitzUnitCube d, quantizeDiff (quantize hK δ f) = h
      then hh.choose else 0
    let F : Finset C(unitCube d, ℝ) := B'.image chooseRep
    refine ⟨F, ?_, ?_, ?_⟩
    · intro g hg
      simp only [Finset.mem_coe, F, Finset.mem_image, B', Finset.mem_filter] at hg
      obtain ⟨h, ⟨_, hex⟩, rfl⟩ := hg
      simp only [chooseRep, hex, ↓reduceDIte]
      exact hex.choose_spec.1
    · intro f hf
      set h := quantizeDiff (quantize hK δ f)
      have hhB' : h ∈ B' := Finset.mem_filter.mpr ⟨h_mem_B f hf, ⟨f, hf, rfl⟩⟩
      refine ⟨chooseRep h, Finset.mem_image_of_mem chooseRep hhB', ?_⟩
      have hex : ∃ g ∈ lipschitzUnitCube d, quantizeDiff (quantize hK δ g) = h := ⟨f, hf, rfl⟩
      set g := hex.choose
      have hg_mem : g ∈ lipschitzUnitCube d := hex.choose_spec.1
      have hg_quant : quantize hK δ g = quantize hK δ f :=
        quantizeDiff_injective hex.choose_spec.2
      have hchoose : chooseRep h = g := by simp only [chooseRep, hex, ↓reduceDIte, g]
      rw [hchoose]
      exact dist_le_eps_of_quantize_eq hK hε h_grid_dist hf hg_mem hg_quant
    -- Step 5: Bound `|F| ≤ |B| ≤ 7^{(K + 1)^d} ≤ exp(2 (4√d / ε)^d)`.
    · have hF_le_B : F.card ≤ B.card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      have hB_card : B.card ≤ 7 ^ (K + 1) ^ d := by
        have h_prod : B.card = ∏ i : Fin d → Fin (K + 1), (B_coord i).card :=
          Fintype.card_piFinset B_coord
        have h_le : ∀ i : Fin d → Fin (K + 1), (B_coord i).card ≤ 7 := fun i ↦ by
          by_cases hi : i = 0 <;> simp [B_coord, hi]
        calc B.card
            = ∏ i : Fin d → Fin (K + 1), (B_coord i).card := h_prod
          _ ≤ ∏ _i : Fin d → Fin (K + 1), 7 := by gcongr with i _; exact h_le i
          _ = 7 ^ Fintype.card (Fin d → Fin (K + 1)) := by simp
          _ = 7 ^ (K + 1) ^ d := by simp [Fintype.card_fin]
      have hF_real : (F.card : ℝ) ≤ (7 : ℝ) ^ ((K + 1) ^ d) := by
        exact_mod_cast hF_le_B.trans hB_card
      calc (F.card : ℝ)
          ≤ (7 : ℝ) ^ ((K + 1) ^ d) := hF_real
        _ ≤ (Real.exp 2) ^ ((K + 1) ^ d) := by
            gcongr; exact seven_le_exp_two
        _ = Real.exp (((K + 1) ^ d : ℕ) * 2) := (Real.exp_nat_mul 2 ((K + 1) ^ d)).symm
        _ = Real.exp (2 * ((K : ℝ) + 1) ^ d) := by
            congr 1; push_cast; ring
        _ ≤ Real.exp (2 * (4 * Real.sqrt d / ε) ^ d) := by
            gcongr

/-! ### Covering Number Corollaries and 1D Witnesses -/

section CoveringNumberAndWitnesses

/-- The internal covering number of `Metric.lipschitzUnitCube d` at radius `ε > 0` ($d \ge 1$) is
at most $\exp(2 (4 \sqrt{d} / \varepsilon)^d)$. -/
theorem coveringNumber_lipschitzUnitCube_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ≥0} (hε : 0 < ε) :
    (coveringNumber ε (lipschitzUnitCube d) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (2 * (4 * Real.sqrt d / (ε : ℝ)) ^ d)) := by
  obtain ⟨F, hF_sub, hF_cov, hF_card⟩ :=
    exists_finset_isCover_lipschitzUnitCube hd (NNReal.coe_pos.mpr hε)
  have hIsCov : IsCover ε (lipschitzUnitCube d) (F : Set C(unitCube d, ℝ)) := fun f hf ↦ by
    obtain ⟨g, hgF, hdist⟩ := hF_cov f hf
    refine ⟨g, hgF, ?_⟩
    change edist f g ≤ (ε : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hdist
  have hcov_enat : coveringNumber ε (lipschitzUnitCube d) ≤ (F.card : ℕ∞) :=
    (hIsCov.coveringNumber_le_encard hF_sub).trans_eq (Set.encard_coe_eq_coe_finsetCard F)
  calc (coveringNumber ε (lipschitzUnitCube d) : ℝ≥0∞)
      ≤ ((F.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcov_enat
    _ = ENNReal.ofReal (F.card : ℝ) := by simp
    _ ≤ ENNReal.ofReal (Real.exp (2 * (4 * Real.sqrt d / (ε : ℝ)) ^ d)) :=
        ENNReal.ofReal_le_ofReal hF_card

/-- The internal covering number of `Metric.lipschitzUnitCube d` at radius `ε > 0` ($d \ge 1$) is
finite. -/
theorem coveringNumber_lipschitzUnitCube_ne_top {d : ℕ} (hd : 1 ≤ d) {ε : ℝ≥0} (hε : 0 < ε) :
    coveringNumber ε (lipschitzUnitCube d) ≠ ⊤ := by
  intro htop
  have h := coveringNumber_lipschitzUnitCube_le hd hε
  rw [htop] at h
  simp at h

/-- Natural-number covering bound for `Metric.lipschitzUnitCube d`. -/
theorem coveringNumber_toNat_lipschitzUnitCube_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ≥0} (hε : 0 < ε) :
    ((coveringNumber ε (lipschitzUnitCube d)).toNat : ℝ) ≤
      Real.exp (2 * (4 * Real.sqrt d / (ε : ℝ)) ^ d) := by
  have hfin := coveringNumber_lipschitzUnitCube_ne_top hd hε
  have h := coveringNumber_lipschitzUnitCube_le hd hε
  rw [← ENat.natCast_toNat hfin] at h
  have hcoe : (((coveringNumber ε (lipschitzUnitCube d)).toNat : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (((coveringNumber ε (lipschitzUnitCube d)).toNat : ℕ) : ℝ) := by simp
  rw [hcoe] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h

/-- The external covering number of `Metric.lipschitzUnitCube d` at radius `ε > 0` ($d \ge 1$) is
at most $\exp(2 (4 \sqrt{d} / \varepsilon)^d)$. -/
theorem externalCoveringNumber_lipschitzUnitCube_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ≥0} (hε : 0 < ε) :
    (externalCoveringNumber ε (lipschitzUnitCube d) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (2 * (4 * Real.sqrt d / (ε : ℝ)) ^ d)) :=
  (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber ε (lipschitzUnitCube d))).trans
    (coveringNumber_lipschitzUnitCube_le hd hε)

/-- The first coordinate functional $x \mapsto x_0$ restricted to $[0, 1]^1$. -/
@[expose] def coordZeroCube : C(unitCube 1, ℝ) where
  toFun x := x.1 0
  continuous_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val

/-- Evaluation of `Metric.coordZeroCube`. -/
@[simp, grind =]
lemma coordZeroCube_apply (x : unitCube 1) : coordZeroCube x = x.1 0 := rfl

/-- `Metric.coordZeroCube` belongs to `Metric.lipschitzUnitCube 1`. -/
theorem coordZeroCube_mem_lipschitzUnitCube : coordZeroCube ∈ lipschitzUnitCube 1 := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, by simp⟩
  simp only [NNReal.coe_one, one_mul, coordZeroCube_apply, Real.dist_eq]
  calc |x.1 0 - y.1 0|
      = dist (x.1 0) (y.1 0) := (Real.dist_eq _ _).symm
    _ ≤ dist x.1 y.1 := by
        rw [EuclideanSpace.dist_eq]
        refine Real.le_sqrt_of_sq_le ?_
        simp
    _ = dist x y := (Subtype.dist_eq x y).symm

/-- `Metric.coordZeroCube` achieves the sharp sup-norm bound $\|f\|_\infty = \sqrt{1} = 1$ in
`Metric.lipschitzUnitCube 1`. -/
theorem norm_coordZeroCube : ‖coordZeroCube‖ = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using norm_le_sqrt_of_mem_lipschitzUnitCube coordZeroCube_mem_lipschitzUnitCube
  · let e : unitCube 1 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
    have he : coordZeroCube e = 1 := rfl
    calc (1 : ℝ) = ‖coordZeroCube e‖ := by simp [he]
      _ ≤ ‖coordZeroCube‖ := coordZeroCube.norm_coe_le_norm e

/-- `Metric.lipschitzUnitCube 1` is nontrivial and has covering number strictly greater than `1` at
radius `1 / 4`. -/
theorem one_lt_coveringNumber_lipschitzUnitCube_one :
    1 < coveringNumber (1 / 4 : ℝ≥0) (lipschitzUnitCube 1) := by
  by_contra hle
  push Not at hle
  have hne : coveringNumber (1 / 4 : ℝ≥0) (lipschitzUnitCube 1) ≠ ⊤ :=
    coveringNumber_lipschitzUnitCube_ne_top le_rfl (by norm_num)
  obtain ⟨C, hC_sub, _, hC_cov, hC_card⟩ := exists_set_encard_eq_coveringNumber hne
  have hpos : 0 < coveringNumber (1 / 4 : ℝ≥0) (lipschitzUnitCube 1) :=
    coveringNumber_pos_iff.mpr ⟨0, zero_mem_lipschitzUnitCube 1⟩
  have hcard_one : C.encard = 1 := hC_card.trans (le_antisymm hle (Order.one_le_iff_pos.mpr hpos))
  obtain ⟨g, rfl⟩ := Set.encard_eq_one.mp hcard_one
  have h0 := hC_cov (zero_mem_lipschitzUnitCube 1)
  have h1 := hC_cov coordZeroCube_mem_lipschitzUnitCube
  simp only [Set.mem_singleton_iff, exists_eq_left] at h0 h1
  have h0' : edist (0 : C(unitCube 1, ℝ)) g ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := h0
  have h1' : edist coordZeroCube g ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := h1
  have hd0 : dist (0 : C(unitCube 1, ℝ)) g ≤ (1 / 4 : ℝ) := by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h0'
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h0'
  have hd1 : dist coordZeroCube g ≤ (1 / 4 : ℝ) := by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h1'
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1'
  have hdist : dist (0 : C(unitCube 1, ℝ)) coordZeroCube ≤ 1 / 2 := by
    calc dist (0 : C(unitCube 1, ℝ)) coordZeroCube
        ≤ dist (0 : C(unitCube 1, ℝ)) g + dist g coordZeroCube := dist_triangle _ _ _
      _ = dist (0 : C(unitCube 1, ℝ)) g + dist coordZeroCube g := by rw [dist_comm g _]
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hd0 hd1
      _ = 1 / 2 := by norm_num
  rw [dist_zero_left, norm_coordZeroCube] at hdist
  norm_num at hdist

end CoveringNumberAndWitnesses

end Metric
