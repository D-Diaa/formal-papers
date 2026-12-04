/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Geometry.Riemannian.LatticeTorus
public import PaperLib.Geometry.Riemannian.Quantization.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Hexagonal Crystallization and Clustered Sharpness

Let `(M, g)` be a compact `C¹` Riemannian manifold equipped with a metric `dist` compatible with its
manifold topology and its Riemannian volume measure `TauCeti.riemannianVolume I M` of total volume
`TauCeti.riemannianTotalVolume I M`. This module defines the unit-density two-dimensional hexagonal
lattice spacing `PaperLib.Manifold.hexagonalSpacing`, locally regular `ε`-nice hexagonal points
`PaperLib.Manifold.IsNiceHexagonalPoint`, and asymptotically regular hexagonal sequences
`PaperLib.Manifold.IsAsympRegularHexagonal`, evaluates `hexagonalSpacing` on the regular hexagonal
flat torus `UnitAddTorus.HexagonalTorus`, and constructs an explicit `O(n⁻²)` clustered sequence
`PaperLib.Manifold.clusteredHexagonalSeq` on `UnitAddTorus.HexagonalTorus` violating Delone
`n^{-1/d}` scaling for every `d > 1 / 2` (in particular `d = 2`).

All declarations in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Manifold.hexagonalSpacing`: two-dimensional unit-density hexagonal lattice spacing
  `Real.sqrt (2 * TauCeti.riemannianTotalVolume I M / (Real.sqrt 3 * n))`.
* `PaperLib.Manifold.IsNiceHexagonalPoint`: locally regular `ε`-nice hexagonal site predicate with
  six surrounding sites at approximate spacing `hexagonalSpacing I M n` and no extraneous sites
  within radius `(11 / 10) * hexagonalSpacing I M n`.
* `PaperLib.Manifold.IsAsympRegularHexagonal`: asymptotic regular hexagonal crystallization
  predicate requiring `ε_n → 0` (`ε_n > 0`) with `o(n)` non-nice defect sites.
* `PaperLib.Manifold.clusteredHexagonalPoint`, `PaperLib.Manifold.clusteredHexagonalSeq`: explicit
  `O(n⁻²)` clustered point sequence on `UnitAddTorus.HexagonalTorus`.

## Main results

* `PaperLib.Manifold.hexagonalSpacing_hexagonalTorus`: exact identity
  `hexagonalSpacing (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) UnitAddTorus.HexagonalTorus n =
  1 / Real.sqrt n`.
* `PaperLib.Manifold.IsNiceHexagonalPoint.mono_eps`: monotonicity of `IsNiceHexagonalPoint` in `ε`.
* `PaperLib.Manifold.card_clusteredHexagonalSeq`: `(clusteredHexagonalSeq n).card = n` for all `n`.
* `PaperLib.Manifold.not_hasDeloneScaling_clusteredHexagonalSeq`,
  `PaperLib.Manifold.not_hasDeloneScaling_two_clusteredHexagonalSeq`: failure of Delone
  `n^{-1/d}` scaling for `clusteredHexagonalSeq` whenever `1 / 2 < d` (in particular `d = 2`).

## References

* L. Fejes Tóth, *Sur la représentation d'une population infinie par un nombre fini d'éléments*,
  Acta Math. Acad. Sci. Hungar. **10** (1959), 299--304, DOI `10.1007/bf02024494`.
* S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*, Lecture
  Notes in Math. **1730**, Springer, 2000, DOI `10.1007/bfb0103945`.
* P. M. Gruber, *Optimum quantization and its applications*, Adv. Math. **186** (2004), no. 2,
  456--497, DOI `10.1016/j.aim.2003.07.017`.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set
open scoped Manifold PiLp Topology

universe u

namespace PaperLib

namespace Manifold

/-! ### Hexagonal lattice spacing and asymptotic hexagonal crystallization -/

section HexagonalSpacing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u)
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]

/-- The two-dimensional unit-density hexagonal lattice spacing at `n` points on a compact `C¹`
Riemannian manifold `M`, given by `Real.sqrt (2 * Vol(M) / (Real.sqrt 3 * n))`. -/
def hexagonalSpacing (n : ℕ) : ℝ :=
  Real.sqrt (2 * TauCeti.riemannianTotalVolume I M / (Real.sqrt 3 * (n : ℝ)))

/-- Unapplied definition lemma for `PaperLib.Manifold.hexagonalSpacing`. -/
theorem hexagonalSpacing_def (n : ℕ) :
    hexagonalSpacing I M n =
      Real.sqrt (2 * TauCeti.riemannianTotalVolume I M / (Real.sqrt 3 * (n : ℝ))) :=
  (rfl)

/-- `PaperLib.Manifold.hexagonalSpacing` is always nonnegative. -/
theorem hexagonalSpacing_nonneg (n : ℕ) : 0 ≤ hexagonalSpacing I M n :=
  Real.sqrt_nonneg _

@[simp]
theorem hexagonalSpacing_zero : hexagonalSpacing I M 0 = 0 := by
  simp [hexagonalSpacing]

/-- On a nonempty compact `C¹` Riemannian manifold, `hexagonalSpacing I M n` is strictly positive
for every `n ≥ 1`. -/
theorem hexagonalSpacing_pos [Nonempty M] {n : ℕ} (hn : 1 ≤ n) :
    0 < hexagonalSpacing I M n := by
  rw [hexagonalSpacing]
  have hvol : 0 < TauCeti.riemannianTotalVolume I M := TauCeti.riemannianTotalVolume_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Squaring `hexagonalSpacing I M n` yields `2 * Vol(M) / (Real.sqrt 3 * n)`. -/
theorem hexagonalSpacing_sq (n : ℕ) :
    (hexagonalSpacing I M n) ^ 2 =
      2 * TauCeti.riemannianTotalVolume I M / (Real.sqrt 3 * (n : ℝ)) := by
  rw [hexagonalSpacing]
  have hvol : 0 ≤ TauCeti.riemannianTotalVolume I M := TauCeti.riemannianTotalVolume_nonneg
  exact Real.sq_sqrt (by positivity)

end HexagonalSpacing

/-- On the regular hexagonal flat torus `UnitAddTorus.HexagonalTorus`, `hexagonalSpacing` equals
`1 / Real.sqrt n`. -/
theorem hexagonalSpacing_hexagonalTorus (n : ℕ) :
    hexagonalSpacing (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        UnitAddTorus.HexagonalTorus n =
      1 / Real.sqrt n := by
  rw [hexagonalSpacing, UnitAddTorus.riemannianTotalVolume_hexagonalTorus]
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdiv : 2 * (Real.sqrt 3 / 2) / (Real.sqrt 3 * (n : ℝ)) = 1 / (n : ℝ) := by
    calc
      2 * (Real.sqrt 3 / 2) / (Real.sqrt 3 * (n : ℝ))
        = (Real.sqrt 3 * 1) / (Real.sqrt 3 * (n : ℝ)) := by ring
      _ = 1 / (n : ℝ) := mul_div_mul_left 1 (n : ℝ) h3
  rw [hdiv, one_div, Real.sqrt_inv, ← one_div]

section HexagonalCrystallization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]

/-- A site `y ∈ M` is an **`ε`-nice hexagonal point** of `Y` at scale `n` if `y ∈ Y` and there
exists an injective cyclic six-tuple `z : Fin 6 → M` of sites in `Y \ {y}` such that
`ball y ((11 / 10) * hexagonalSpacing I M n) ∩ Y = insert y (range z)` and all radial distances
`dist y (z j)` and cyclic edge distances `dist (z j) (z (j + 1))` lie in
`[(1 - ε) * s_n(M), (1 + ε) * s_n(M)]`. -/
def IsNiceHexagonalPoint (ε : ℝ) (n : ℕ) (Y : Finset M) (y : M) : Prop :=
  y ∈ Y ∧
    ∃ z : Fin 6 → M,
      Function.Injective z ∧
        (∀ j : Fin 6, z j ∈ Y ∧ z j ≠ y) ∧
        _root_.Metric.ball y ((11 / 10 : ℝ) * hexagonalSpacing I M n) ∩ (Y : Set M) =
          insert y (Set.range z) ∧
        ∀ j : Fin 6,
          dist y (z j) ∈
              Set.Icc ((1 - ε) * hexagonalSpacing I M n) ((1 + ε) * hexagonalSpacing I M n) ∧
            dist (z j) (z (j + 1)) ∈
              Set.Icc ((1 - ε) * hexagonalSpacing I M n) ((1 + ε) * hexagonalSpacing I M n)

/-- A sequence `Y : ℕ → Finset M` is **asymptotically regular hexagonal** if there exists a
positive sequence `ε n → 0` such that the number of sites in `Y n` failing to be
`(ε n)`-nice hexagonal points at scale `n` is `o(n)` as `n → ∞`. -/
def IsAsympRegularHexagonal (Y : ℕ → Finset M) : Prop :=
  ∃ ε : ℕ → ℝ,
    (∀ n, 0 < ε n) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      (fun n : ℕ ↦
        ((@Finset.filter M (fun y ↦ ¬ IsNiceHexagonalPoint I (ε n) n (Y n) y)
          (Classical.decPred _) (Y n)).card : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)

end HexagonalCrystallization

section HexagonalCrystallizationLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]

/-- Equivalence characterization of `PaperLib.Manifold.IsNiceHexagonalPoint`. -/
theorem isNiceHexagonalPoint_iff {ε : ℝ} {n : ℕ} {Y : Finset M} {y : M} :
    IsNiceHexagonalPoint I ε n Y y ↔
      y ∈ Y ∧
        ∃ z : Fin 6 → M,
          Function.Injective z ∧
            (∀ j : Fin 6, z j ∈ Y ∧ z j ≠ y) ∧
            _root_.Metric.ball y ((11 / 10 : ℝ) * hexagonalSpacing I M n) ∩ (Y : Set M) =
              insert y (Set.range z) ∧
            ∀ j : Fin 6,
              dist y (z j) ∈
                  Set.Icc ((1 - ε) * hexagonalSpacing I M n) ((1 + ε) * hexagonalSpacing I M n) ∧
                dist (z j) (z (j + 1)) ∈
                  Set.Icc ((1 - ε) * hexagonalSpacing I M n)
                    ((1 + ε) * hexagonalSpacing I M n) :=
  Iff.rfl

/-- Every `ε`-nice hexagonal point of `Y` belongs to `Y`. -/
theorem IsNiceHexagonalPoint.mem {ε : ℝ} {n : ℕ} {Y : Finset M} {y : M}
    (h : IsNiceHexagonalPoint I ε n Y y) : y ∈ Y := by
  rcases h with ⟨hy, -⟩
  exact hy

/-- Monotonicity of `PaperLib.Manifold.IsNiceHexagonalPoint` in the tolerance `ε`. -/
theorem IsNiceHexagonalPoint.mono_eps {ε₁ ε₂ : ℝ} {n : ℕ} {Y : Finset M} {y : M}
    (h : IsNiceHexagonalPoint I ε₁ n Y y) (hε : ε₁ ≤ ε₂) :
    IsNiceHexagonalPoint I ε₂ n Y y := by
  rcases h with ⟨hy, z, hinj, hzmem, hball, hdist⟩
  refine ⟨hy, z, hinj, hzmem, hball, fun j ↦ ?_⟩
  have hs : 0 ≤ hexagonalSpacing I M n := hexagonalSpacing_nonneg I M n
  have hsub :
      Set.Icc ((1 - ε₁) * hexagonalSpacing I M n) ((1 + ε₁) * hexagonalSpacing I M n) ⊆
        Set.Icc ((1 - ε₂) * hexagonalSpacing I M n) ((1 + ε₂) * hexagonalSpacing I M n) :=
    Set.Icc_subset_Icc
      (mul_le_mul_of_nonneg_right (by linarith) hs)
      (mul_le_mul_of_nonneg_right (by linarith) hs)
  exact ⟨hsub (hdist j).left, hsub (hdist j).right⟩

/-- Equivalence characterization of `PaperLib.Manifold.IsAsympRegularHexagonal`. -/
theorem isAsympRegularHexagonal_iff {Y : ℕ → Finset M} :
    IsAsympRegularHexagonal I Y ↔
      ∃ ε : ℕ → ℝ,
        (∀ n, 0 < ε n) ∧
          Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          (fun n : ℕ ↦
            ((@Finset.filter M (fun y ↦ ¬ IsNiceHexagonalPoint I (ε n) n (Y n) y)
              (Classical.decPred _) (Y n)).card : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) :=
  Iff.rfl

end HexagonalCrystallizationLemmas

/-! ### Clustered non-Delone configurations on the hexagonal torus -/

section ClusteredConfiguration

/-- The `k`-th point of the `n`-point clustered configuration on `UnitAddTorus.HexagonalTorus`,
defined as the image of `(k / (4 * n ^ 2), 0)` under `UnitAddTorus.mkLatticeTorus`. -/
def clusteredHexagonalPoint (n k : ℕ) : UnitAddTorus.HexagonalTorus :=
  UnitAddTorus.mkLatticeTorus UnitAddTorus.hexBasisCLE !₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0]

/-- Unapplied definition lemma for `PaperLib.Manifold.clusteredHexagonalPoint`. -/
theorem clusteredHexagonalPoint_def (n k : ℕ) :
    clusteredHexagonalPoint n k =
      UnitAddTorus.mkLatticeTorus UnitAddTorus.hexBasisCLE
        !₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] :=
  (rfl)

/-- The `n`-point `O(n⁻²)`-clustered finite configuration on `UnitAddTorus.HexagonalTorus`. -/
def clusteredHexagonalSeq (n : ℕ) : Finset UnitAddTorus.HexagonalTorus :=
  @Finset.image ℕ UnitAddTorus.HexagonalTorus (Classical.decEq _)
    (clusteredHexagonalPoint n) (Finset.range n)

/-- Unapplied definition lemma for `PaperLib.Manifold.clusteredHexagonalSeq`. -/
theorem clusteredHexagonalSeq_def (n : ℕ) :
    clusteredHexagonalSeq n =
      @Finset.image ℕ UnitAddTorus.HexagonalTorus (Classical.decEq _)
        (clusteredHexagonalPoint n) (Finset.range n) :=
  (rfl)

private lemma mem_closedBall_clusteredVec {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (!₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) / 2) := by
  rw [_root_.Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have h1_le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 :
      (!₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
        (k : ℝ) / (4 * (n : ℝ) ^ 2) :=
    rfl
  have h1 : (!₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := rfl
  rw [h0, h1]
  simp only [Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
    abs_abs]
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) (by positivity))]
  calc
    (k : ℝ) / (4 * (n : ℝ) ^ 2)
      ≤ (n : ℝ) / (4 * (n : ℝ) ^ 2) := div_le_div_of_nonneg_right hk_le (by positivity)
    _ = 1 / (4 * (n : ℝ)) := by field_simp
    _ ≤ 1 / (4 * (1 : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1_le (by norm_num))
    _ = (1 / 2 : ℝ) / 2 := by norm_num

private lemma dist_clusteredHexagonalPoint_eq {n j k : ℕ} (hn : 1 ≤ n) (hj : j < n)
    (hk : k < n) :
    dist (clusteredHexagonalPoint n j) (clusteredHexagonalPoint n k) =
      |(j : ℝ) - k| / (4 * (n : ℝ) ^ 2) := by
  rw [clusteredHexagonalPoint, clusteredHexagonalPoint]
  have hsyst : 2 * (1 / 2 : ℝ) ≤ UnitAddTorus.latticeSystole UnitAddTorus.hexBasisCLE := by
    rw [UnitAddTorus.latticeSystole_hexBasisCLE]
    norm_num
  rw [UnitAddTorus.dist_mkLatticeTorus_eq_norm_of_le_latticeSystole UnitAddTorus.hexBasisCLE 0
    hsyst (mem_closedBall_clusteredVec hn hj) (mem_closedBall_clusteredVec hn hk)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 :
      (!₂[(j : ℝ) / (4 * (n : ℝ) ^ 2), 0] -
          !₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
        ((j : ℝ) - k) / (4 * (n : ℝ) ^ 2) := by
    simp [sub_div]
  have h1 :
      (!₂[(j : ℝ) / (4 * (n : ℝ) ^ 2), 0] -
          !₂[(k : ℝ) / (4 * (n : ℝ) ^ 2), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := by
    simp
  rw [h0, h1]
  simp only [Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (abs_nonneg _), abs_div]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)]

/-- For every `n : ℕ`, the clustered configuration `clusteredHexagonalSeq n` has cardinality `n`. -/
theorem card_clusteredHexagonalSeq (n : ℕ) : (clusteredHexagonalSeq n).card = n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [clusteredHexagonalSeq]
  · rw [clusteredHexagonalSeq, Finset.card_image_of_injOn, Finset.card_range]
    intro j hj k hk hjk
    have hj' : j < n := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hk' : k < n := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    have hdist : dist (clusteredHexagonalPoint n j) (clusteredHexagonalPoint n k) = 0 := by
      rw [hjk, dist_self]
    rw [dist_clusteredHexagonalPoint_eq hn hj' hk'] at hdist
    have hn_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by positivity
    have habs : |(j : ℝ) - k| = 0 := (div_eq_zero_iff.mp hdist).resolve_right hn_pos.ne'
    have heq : (j : ℝ) = k := sub_eq_zero.mp (abs_eq_zero.mp habs)
    exact Nat.cast_injective heq

/-- For every `d > 1 / 2`, `clusteredHexagonalSeq` does not satisfy Delone `n^{-1/d}` scaling on
`UnitAddTorus.HexagonalTorus`. -/
theorem not_hasDeloneScaling_clusteredHexagonalSeq {d : ℝ} (hd : 1 / 2 < d) :
    ¬ PaperLib.Metric.HasDeloneScaling d clusteredHexagonalSeq := by
  classical
  rw [PaperLib.Metric.hasDeloneScaling_iff]
  rintro ⟨C, hC, C', -, hspec⟩
  have hd_pos : 0 < d := by linarith
  have hα : 0 < 2 - 1 / d := by
    have : 1 / d < 2 := by
      rw [div_lt_iff₀ hd_pos]
      linarith
    linarith
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / d)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 / (4 * C) < (n : ℝ) ^ (2 - 1 / d) :=
    ((Filter.tendsto_atTop.mp htend) (1 / (4 * C) + 1)).mono fun n hn ↦ by linarith
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let n : ℕ := max 2 N
  have hn2 : 2 ≤ n := le_max_left 2 N
  have hn1 : 1 ≤ n := by omega
  have hN_le : N ≤ n := le_max_right 2 N
  have hC_n : 1 / (4 * C) < (n : ℝ) ^ (2 - 1 / d) := hN n hN_le
  have hsep := (hspec n hn1).left
    (clusteredHexagonalPoint n 0)
    (by
      rw [clusteredHexagonalSeq]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    (clusteredHexagonalPoint n 1)
    (by
      rw [clusteredHexagonalSeq]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    (by
      intro heq
      have hdist := dist_clusteredHexagonalPoint_eq hn1 (by omega : 0 < n) (by omega : 1 < n)
      rw [heq, dist_self] at hdist
      have hpos : (0 : ℝ) < |((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)| / (4 * (n : ℝ) ^ 2) := by
        simp only [Nat.cast_zero, Nat.cast_one, zero_sub, abs_neg, abs_one]
        positivity
      linarith)
  have hdist01 :
      dist (clusteredHexagonalPoint n 0) (clusteredHexagonalPoint n 1) =
        1 / (4 * (n : ℝ) ^ 2) := by
    rw [dist_clusteredHexagonalPoint_eq hn1 (by omega : 0 < n) (by omega : 1 < n)]
    simp
  rw [hdist01] at hsep
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / d) := Real.rpow_pos_of_pos hn_pos (1 / d)
  have hmul : C * (4 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 / d) := by
    rwa [div_le_div_iff₀ hrpow_pos (by positivity), one_mul] at hsep
  have hpow : 4 * C * (n : ℝ) ^ (2 - 1 / d) ≤ 1 := by
    calc
      4 * C * (n : ℝ) ^ (2 - 1 / d)
        = 4 * C * ((n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (1 / d)) := by
          rw [Real.rpow_sub hn_pos]
      _ = (C * (4 * (n : ℝ) ^ 2)) / (n : ℝ) ^ (1 / d) := by
          rw [Real.rpow_two]
          ring
      _ ≤ (n : ℝ) ^ (1 / d) / (n : ℝ) ^ (1 / d) :=
          div_le_div_of_nonneg_right hmul hrpow_pos.le
      _ = 1 := div_self hrpow_pos.ne'
  have hlt1 : 1 < 4 * C * (n : ℝ) ^ (2 - 1 / d) := by
    have h4C : 0 < 4 * C := by positivity
    calc
      1 = 4 * C * (1 / (4 * C)) := by field_simp
      _ < 4 * C * (n : ℝ) ^ (2 - 1 / d) := mul_lt_mul_of_pos_left hC_n h4C
  linarith

/-- In particular (`d = 2`), `clusteredHexagonalSeq` does not satisfy Delone `n^{-1/2}` scaling
on `UnitAddTorus.HexagonalTorus`. -/
theorem not_hasDeloneScaling_two_clusteredHexagonalSeq :
    ¬ PaperLib.Metric.HasDeloneScaling 2 clusteredHexagonalSeq :=
  not_hasDeloneScaling_clusteredHexagonalSeq (by norm_num)

end ClusteredConfiguration

section Examples

example :
    ∃ Y : Finset UnitAddTorus.HexagonalTorus, ∃ y : UnitAddTorus.HexagonalTorus,
      IsNiceHexagonalPoint (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 0 25 Y y := by
  classical
  let I₀ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let u : Fin 6 → EuclideanSpace ℝ (Fin 2)
    | 0 => !₂[1, 0]
    | 1 => !₂[1 / 2, Real.sqrt 3 / 2]
    | 2 => !₂[-(1 / 2), Real.sqrt 3 / 2]
    | 3 => !₂[-1, 0]
    | 4 => !₂[-(1 / 2), -(Real.sqrt 3 / 2)]
    | 5 => !₂[1 / 2, -(Real.sqrt 3 / 2)]
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu_norm : ∀ j : Fin 6, ‖u j‖ = 1 := by
    intro j
    fin_cases j <;>
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num [h3]
  have hu_step : ∀ j : Fin 6, ‖u j - u (j + 1)‖ = 1 := by
    intro j
    fin_cases j <;>
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [u, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      norm_num [h3]
  have hu_inj : Function.Injective u := by
    intro j k hjk
    have h3pos : (0 : ℝ) < Real.sqrt 3 := by positivity
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hjk
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hjk
    fin_cases j <;> fin_cases k <;>
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 <;>
      first | rfl | linarith
  let v : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun j ↦ (1 / 5 : ℝ) • u j
  have hv_ball : ∀ j : Fin 6,
      v j ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) / 2) := by
    intro j
    rw [_root_.Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm j, mul_one,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have h0_ball :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ _root_.Metric.closedBall 0 ((1 / 2 : ℝ) / 2) := by
    rw [_root_.Metric.mem_closedBall, dist_self]
    norm_num
  have hsyst : 2 * (1 / 2 : ℝ) ≤ UnitAddTorus.latticeSystole UnitAddTorus.hexBasisCLE := by
    rw [UnitAddTorus.latticeSystole_hexBasisCLE]
    norm_num
  let z : Fin 6 → UnitAddTorus.HexagonalTorus :=
    fun j ↦ UnitAddTorus.mkLatticeTorus UnitAddTorus.hexBasisCLE (v j)
  let y : UnitAddTorus.HexagonalTorus := UnitAddTorus.mkLatticeTorus UnitAddTorus.hexBasisCLE 0
  let Y : Finset UnitAddTorus.HexagonalTorus := insert y (Finset.univ.image z)
  have hspac : hexagonalSpacing I₀ UnitAddTorus.HexagonalTorus 25 = 1 / 5 := by
    rw [hexagonalSpacing_hexagonalTorus]
    have h25 : Real.sqrt ((25 : ℕ) : ℝ) = 5 := by
      rw [Nat.cast_ofNat, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h25]
  have hz_dist : ∀ j : Fin 6, dist y (z j) = 1 / 5 := by
    intro j
    rw [UnitAddTorus.dist_mkLatticeTorus_eq_norm_of_le_latticeSystole UnitAddTorus.hexBasisCLE 0
      hsyst h0_ball (hv_ball j), zero_sub, norm_neg, norm_smul, hu_norm j, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  have hz_step : ∀ j : Fin 6, dist (z j) (z (j + 1)) = 1 / 5 := by
    intro j
    rw [UnitAddTorus.dist_mkLatticeTorus_eq_norm_of_le_latticeSystole UnitAddTorus.hexBasisCLE 0
      hsyst (hv_ball j) (hv_ball (j + 1)), ← smul_sub, norm_smul, hu_step j, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  refine ⟨Y, y, ?_⟩
  rw [isNiceHexagonalPoint_iff]
  refine ⟨Finset.mem_insert_self y _, z, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    have hinj := UnitAddTorus.injOn_mkLatticeTorus_closedBall_half UnitAddTorus.hexBasisCLE 0
      (r := 1 / 2) (by norm_num)
      (fun w hw ↦ (UnitAddTorus.latticeSystole_le UnitAddTorus.hexBasisCLE hw).trans'
        (by rw [UnitAddTorus.latticeSystole_hexBasisCLE]; norm_num))
    exact hu_inj (smul_right_injective _ (by norm_num) (hinj (hv_ball j) (hv_ball k) hjk))
  · intro j
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ j)), ?_⟩
    intro heq
    have hd := hz_dist j
    rw [heq, dist_self] at hd
    norm_num at hd
  · have hY_coe : (Y : Set UnitAddTorus.HexagonalTorus) = insert y (Set.range z) := by
      simp [Y]
    rw [hY_coe, Set.inter_eq_right]
    intro w hw
    rw [_root_.Metric.mem_ball', hspac]
    rcases hw with rfl | ⟨j, rfl⟩
    · simp
    · rw [hz_dist j]; norm_num
  · intro j
    rw [hspac, hz_dist j, hz_step j]
    simp

end Examples

end Manifold

end PaperLib
