module

public import PaperLib.Analysis.Subadditive.ErodedCubeFekete
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.PointProcess.SpecificEntropy
public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Probability.PointProcess.ExponentialTilting
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Euclidean Cube Windows, Eroded Packings, Stationarity, and Point-Configuration Calculus

Bridges Euclidean geometry in `EuclideanSpace ℝ (Fin d)` with `PointConfig`,
`poissonConfigMeasure`, `windowPoissonConfigMeasure`, `Measure.shift`, `IsStationaryMeasureLaw`,
`windowRelativeEntropy`, and `Subadditive.cubeVol`:

- **Cube windows & lattice partitions**: `closedCube`, `halfOpenCube`, `unitCube`,
  `halfOpenUnitCube`, `latticeCube`, `latticeIndexFinset`, exact `volume` via `Subadditive.cubeVol`,
  zero boundary volume, disjointness, finite partition of `halfOpenCube d n`, and full cover.
- **Minkowski halos & eroded packings**: `minkowskiHalo Λ R` (boundedness, compactness,
  measurability, translation equivariance, cube enlargement) and `subcubeCenter d m n j`
  (inclusion, disjointness, separation `2 * R₀ ≤ dist x y`, halo disjointness, union volume).
- **Spatial shifts, stationarity, & intensity**: `PointConfig.shift` intertwining `Measure.shift`,
  `IsStationaryConfigLaw` ↔ `IsStationaryMeasureLaw (P.map toMeasure)`, Poisson stationarity,
  Haar intensity proportionality, and `P`-a.e. emptiness of Lebesgue-null sets.
- **Finite configs, moments, factorization, & entropy**: `PointConfig.ofFinset`, `windowFinset`,
  `spliceFin`, `windowCount`, `windowCountENN`, all-sign Poisson MGF formulas, disjoint window
  factorization into `Measure.pi`, `klDiv` ↔ `windowRelativeEntropy`, and `ℝ¹` witnesses.

## Main declarations

- `closedCube`, `halfOpenCube`, `unitCube`, `halfOpenUnitCube`, `latticeCube`,
  `latticeIndexFinset`, `volume_closedCube`, `volume_halfOpenCube`,
  `volume_closedCube_sdiff_halfOpenCube`, `biUnion_latticeIndexFinset_latticeCube`.
- `minkowskiHalo`, `isCompact_minkowskiHalo`, `minkowskiHalo_closedCube_subset`, `subcubeCenter`,
  `two_mul_le_dist_of_mem_vadd_closedCube_subcubeCenter`,
  `volume_iUnion_vadd_closedCube_subcubeCenter`.
- `PointConfig.shift`, `IsStationaryConfigLaw`,
  `isStationaryConfigLaw_iff_isStationaryMeasureLaw_map_toMeasure`,
  `isStationaryConfigLaw_poissonConfigMeasure`, `lintegral_encard_window_eq_mul_volume`,
  `ae_inter_closedCube_eq_halfOpenCube`.
- `PointConfig.ofFinset`, `PointConfig.windowFinset`, `PointConfig.spliceFin`, `windowCount`,
  `windowCountENN`, `lintegral_exp_mul_windowCount_windowPoissonConfigMeasure`,
  `integral_exp_mul_windowCount_windowPoissonConfigMeasure`,
  `map_window_windowPoissonConfigMeasure_iUnion_eq_pi`,
  `klDiv_map_window_windowPoissonConfigMeasure_one`.
- `exists_isStationaryConfigLaw_euclidean`, `not_isStationaryConfigLaw_dirac_singleton_zero`.
-/

public section
noncomputable section

open Bornology Filter Function InformationTheory MeasureTheory Set TopologicalSpace WithLp
open TauCeti.Probability
open scoped ENNReal NNReal Pointwise Topology

namespace ProbabilityTheory

/-! ### 1. Euclidean cube windows, volumes, and lattice partitions -/

section EuclideanCubes

/-- Centered closed integer cube `[-n, n]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedCube (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, -(n : ℝ) ≤ x i ∧ x i ≤ n}

theorem closedCube_def (d n : ℕ) :
    closedCube d n = {x : EuclideanSpace ℝ (Fin d) | ∀ i, -(n : ℝ) ≤ x i ∧ x i ≤ n} := (rfl)

@[simp, grind =] theorem mem_closedCube {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d n ↔ ∀ i, -(n : ℝ) ≤ x i ∧ x i ≤ n := (Iff.rfl)

/-- Centered half-open integer cube `[-n, n)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def halfOpenCube (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, -(n : ℝ) ≤ x i ∧ x i < n}

theorem halfOpenCube_def (d n : ℕ) :
    halfOpenCube d n = {x : EuclideanSpace ℝ (Fin d) | ∀ i, -(n : ℝ) ≤ x i ∧ x i < n} := (rfl)

@[simp, grind =] theorem mem_halfOpenCube {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenCube d n ↔ ∀ i, -(n : ℝ) ≤ x i ∧ x i < n := (Iff.rfl)

/-- Closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := (rfl)

@[simp, grind =] theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := (Iff.rfl)

/-- Half-open unit cube `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def halfOpenUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

theorem halfOpenUnitCube_def (d : ℕ) :
    halfOpenUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i ∧ x i < 1} := (rfl)

@[simp, grind =] theorem mem_halfOpenUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenUnitCube d ↔ ∀ i, 0 ≤ x i ∧ x i < 1 := (Iff.rfl)

/-- Unit lattice cell `∏ i, [k i, k i + 1)` anchored at `k : Fin d → ℤ`. -/
def latticeCube (d : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1}

theorem latticeCube_def (d : ℕ) (k : Fin d → ℤ) :
    latticeCube d k =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1} := (rfl)

@[simp, grind =] theorem mem_latticeCube {d : ℕ} {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ latticeCube d k ↔ ∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1 := (Iff.rfl)

/-- Finite index set `{-n, ..., n - 1}^d` of unit lattice cells partitioning `halfOpenCube d n`. -/
def latticeIndexFinset (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(n : ℤ)) (n : ℤ)

theorem latticeIndexFinset_def (d n : ℕ) :
    latticeIndexFinset d n = Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(n : ℤ)) (n : ℤ) := (rfl)

@[simp, grind =] theorem mem_latticeIndexFinset {d n : ℕ} {k : Fin d → ℤ} :
    k ∈ latticeIndexFinset d n ↔ ∀ i, -(n : ℤ) ≤ k i ∧ k i < (n : ℤ) := by
  simp [latticeIndexFinset_def, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Inclusion `[-n, n)^d ⊆ [-n, n]^d`. -/
theorem halfOpenCube_subset_closedCube (d n : ℕ) : halfOpenCube d n ⊆ closedCube d n :=
  fun _ hx i ↦ ⟨(hx i).1, (hx i).2.le⟩

/-- Inclusion `[0, 1)^d ⊆ [0, 1]^d`. -/
theorem halfOpenUnitCube_subset_unitCube (d : ℕ) : halfOpenUnitCube d ⊆ unitCube d :=
  fun _ hx i ↦ ⟨(hx i).1, (hx i).2.le⟩

@[simp, grind =] theorem latticeCube_zero (d : ℕ) : latticeCube d 0 = halfOpenUnitCube d := by
  ext x; simp

/-- Every lattice cube `latticeCube d k` is a translate of `halfOpenUnitCube d`. -/
theorem latticeCube_eq_vadd_halfOpenUnitCube (d : ℕ) (k : Fin d → ℤ) :
    latticeCube d k = toLp 2 (fun i ↦ (k i : ℝ)) +ᵥ halfOpenUnitCube d := by
  ext x; simp only [mem_latticeCube, Set.mem_vadd_set, mem_halfOpenUnitCube, vadd_eq_add]
  refine ⟨fun hx ↦ ⟨x - toLp 2 (fun i ↦ (k i : ℝ)), fun i ↦ ?_, add_sub_cancel _ _⟩,
    fun ⟨y, hy, hyx⟩ i ↦ ?_⟩
  · have hxi := hx i; simp only [PiLp.sub_apply]; constructor <;> linarith
  · have hyi := hy i; rw [← hyx]; simp only [PiLp.add_apply]; constructor <;> linarith

/-- Monotonicity of `closedCube d` in `n`. -/
theorem monotone_closedCube (d : ℕ) : Monotone (closedCube d) := fun _ _ hmn _ hx i ↦
  ⟨by linarith [(hx i).1, (Nat.cast_le.mpr hmn : (_ : ℝ) ≤ _)],
   (hx i).2.trans (Nat.cast_le.mpr hmn)⟩

/-- Monotonicity of `halfOpenCube d` in `n`. -/
theorem monotone_halfOpenCube (d : ℕ) : Monotone (halfOpenCube d) := fun _ _ hmn _ hx i ↦
  ⟨by linarith [(hx i).1, (Nat.cast_le.mpr hmn : (_ : ℝ) ≤ _)],
   (hx i).2.trans_le (Nat.cast_le.mpr hmn)⟩

/-- `0` belongs to `closedCube d n` for every `d, n : ℕ`. -/
theorem zero_mem_closedCube (d n : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ closedCube d n :=
  fun _ ↦ ⟨neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩

private lemma preimage_ofLp_pi_Icc {d : ℕ} (a b : Fin d → ℝ) :
    (ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' (univ.pi fun i ↦ Icc (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  ext x; simp only [mem_preimage, mem_univ_pi, mem_Icc, mem_ofPred_eq]

private lemma preimage_ofLp_pi_Ico {d : ℕ} (a b : Fin d → ℝ) :
    (ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' (univ.pi fun i ↦ Ico (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i < b i} := by
  ext x; simp only [mem_preimage, mem_univ_pi, mem_Ico, mem_ofPred_eq]

private lemma isCompact_box_Icc {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} :=
  preimage_ofLp_pi_Icc a b ▸ (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma measurableSet_box_Ico {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i < b i} :=
  preimage_ofLp_pi_Ico a b ▸ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

private lemma volume_box_Icc {d : ℕ} (a b : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [← preimage_ofLp_pi_Icc, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc

private lemma volume_box_Ico {d : ℕ} (a b : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i < b i} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [← preimage_ofLp_pi_Ico, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Ico

theorem isCompact_closedCube (d n : ℕ) : IsCompact (closedCube d n) :=
  closedCube_def d n ▸ isCompact_box_Icc (fun _ ↦ -(n : ℝ)) (fun _ ↦ n)

theorem isClosed_closedCube (d n : ℕ) : IsClosed (closedCube d n) :=
  (isCompact_closedCube d n).isClosed

theorem isBounded_closedCube (d n : ℕ) : IsBounded (closedCube d n) :=
  (isCompact_closedCube d n).isBounded

theorem measurableSet_closedCube (d n : ℕ) : MeasurableSet (closedCube d n) :=
  (isClosed_closedCube d n).measurableSet

theorem isBounded_halfOpenCube (d n : ℕ) : IsBounded (halfOpenCube d n) :=
  (isBounded_closedCube d n).subset (halfOpenCube_subset_closedCube d n)

theorem measurableSet_halfOpenCube (d n : ℕ) : MeasurableSet (halfOpenCube d n) :=
  halfOpenCube_def d n ▸ measurableSet_box_Ico (fun _ ↦ -(n : ℝ)) (fun _ ↦ n)

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  unitCube_def d ▸ isCompact_box_Icc (fun _ ↦ 0) (fun _ ↦ 1)

theorem isBounded_unitCube (d : ℕ) : IsBounded (unitCube d) := (isCompact_unitCube d).isBounded

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isCompact_unitCube d).isClosed.measurableSet

theorem isBounded_halfOpenUnitCube (d : ℕ) : IsBounded (halfOpenUnitCube d) :=
  (isBounded_unitCube d).subset (halfOpenUnitCube_subset_unitCube d)

theorem measurableSet_halfOpenUnitCube (d : ℕ) : MeasurableSet (halfOpenUnitCube d) :=
  halfOpenUnitCube_def d ▸ measurableSet_box_Ico (fun _ ↦ 0) (fun _ ↦ 1)

theorem measurableSet_latticeCube (d : ℕ) (k : Fin d → ℤ) : MeasurableSet (latticeCube d k) :=
  latticeCube_def d k ▸ measurableSet_box_Ico (fun i ↦ (k i : ℝ)) (fun i ↦ (k i : ℝ) + 1)

private lemma prod_ofReal_cubeVol (d n : ℕ) :
    (∏ _ : Fin d, ENNReal.ofReal ((n : ℝ) - -(n : ℝ))) =
      ENNReal.ofReal (Subadditive.cubeVol d n) := by
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Subadditive.cubeVol_apply]
  exact (ENNReal.ofReal_pow (by positivity) d).symm

/-- Exact Lebesgue volume of `closedCube d n`: `volume (closedCube d n) = ofReal ((2n)^d)`. -/
@[simp, grind =] theorem volume_closedCube (d n : ℕ) :
    volume (closedCube d n) = ENNReal.ofReal (Subadditive.cubeVol d n) :=
  (closedCube_def d n ▸ volume_box_Icc (fun _ ↦ -(n : ℝ)) (fun _ ↦ n)).trans
    (prod_ofReal_cubeVol d n)

/-- Exact Lebesgue volume of `halfOpenCube d n`: `volume (halfOpenCube d n) = ofReal ((2n)^d)`. -/
@[simp, grind =] theorem volume_halfOpenCube (d n : ℕ) :
    volume (halfOpenCube d n) = ENNReal.ofReal (Subadditive.cubeVol d n) :=
  (halfOpenCube_def d n ▸ volume_box_Ico (fun _ ↦ -(n : ℝ)) (fun _ ↦ n)).trans
    (prod_ofReal_cubeVol d n)

@[simp, grind =] theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube_def, volume_box_Icc]; simp

@[simp, grind =] theorem volume_halfOpenUnitCube (d : ℕ) : volume (halfOpenUnitCube d) = 1 := by
  rw [halfOpenUnitCube_def, volume_box_Ico]; simp

@[simp, grind =] theorem volume_latticeCube (d : ℕ) (k : Fin d → ℤ) :
    volume (latticeCube d k) = 1 := by rw [latticeCube_def, volume_box_Ico]; simp

/-- The upper boundary `closedCube d n \ halfOpenCube d n` has Lebesgue measure zero. -/
@[simp, grind =] theorem volume_closedCube_sdiff_halfOpenCube (d n : ℕ) :
    volume (closedCube d n \ halfOpenCube d n) = 0 := by
  rw [measure_sdiff (halfOpenCube_subset_closedCube d n)
    (measurableSet_halfOpenCube d n).nullMeasurableSet
    (by rw [volume_halfOpenCube]; exact ENNReal.ofReal_ne_top),
    volume_closedCube, volume_halfOpenCube, tsub_self]

/-- The lattice cells `latticeCube d k` are pairwise disjoint across `k : Fin d → ℤ`. -/
theorem pairwise_disjoint_latticeCube (d : ℕ) : Pairwise (Disjoint on latticeCube d) := by
  intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  wlog hlt : k₁ i < k₂ i generalizing k₁ k₂
  · exact this hne.symm hx₂ hx₁ hi.symm (lt_of_le_of_ne (not_lt.mp hlt) hi.symm)
  have h1 := hx₁ i; have h2 := hx₂ i
  have : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  linarith

/-- The lattice cells `latticeCube d k` cover all of `EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem iUnion_latticeCube (d : ℕ) : (⋃ k : Fin d → ℤ, latticeCube d k) = univ :=
  eq_univ_iff_forall.mpr fun x ↦
    mem_iUnion.mpr ⟨fun i ↦ ⌊x i⌋, fun i ↦ ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩

/-- Cardinality of `latticeIndexFinset d n` is `(2 * n) ^ d`. -/
@[simp, grind =] theorem card_latticeIndexFinset (d n : ℕ) :
    (latticeIndexFinset d n).card = (2 * n) ^ d := by
  rw [latticeIndexFinset_def, Fintype.card_piFinset]
  simp only [Int.card_Ico, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((n : ℤ) + (n : ℤ)).toNat = 2 * n by omega]

/-- Exact finite partition of `halfOpenCube d n` into `(2 * n) ^ d` lattice cubes. -/
theorem biUnion_latticeIndexFinset_latticeCube (d n : ℕ) :
    (⋃ k ∈ latticeIndexFinset d n, latticeCube d k) = halfOpenCube d n := by
  ext x; simp only [mem_iUnion, mem_latticeIndexFinset, mem_latticeCube, mem_halfOpenCube]
  refine ⟨fun ⟨k, hk, hx⟩ i ↦ ?_, fun hx ↦ ⟨fun i ↦ ⌊x i⌋, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · exact ⟨(by exact_mod_cast (hk i).1 : -(n : ℝ) ≤ (k i : ℝ)).trans (hx i).1,
      (hx i).2.trans_le (by exact_mod_cast Int.add_one_le_iff.mpr (hk i).2)⟩
  · exact ⟨Int.le_floor.mpr (by exact_mod_cast (hx i).1),
      Int.floor_lt.mpr (by exact_mod_cast (hx i).2)⟩
  · exact ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩

/-- Every bounded subset of `EuclideanSpace ℝ (Fin d)` lies in `halfOpenCube d n` for some `n`. -/
theorem exists_subset_halfOpenCube_of_isBounded {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsBounded s) : ∃ n : ℕ, s ⊆ halfOpenCube d n := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0; obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨n, fun x hx i ↦ ?_⟩
  have habs : |x i| < (n : ℝ) := ((PiLp.norm_apply_le x i).trans
    (by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hr hx))).trans_lt hn
  exact ⟨(neg_lt_of_abs_lt habs).le, lt_of_abs_lt habs⟩

end EuclideanCubes

/-! ### 2. Minkowski halos and eroded sub-cube packings -/

section MinkowskiHalo

section PseudoMetric
variable {E : Type*} [PseudoMetricSpace E]

/-- Closed `R`-neighborhood (Minkowski halo) `{x | ∃ y ∈ Λ, dist x y ≤ R}` of `Λ`. -/
def minkowskiHalo (Λ : Set E) (R : ℝ) : Set E := {x | ∃ y ∈ Λ, dist x y ≤ R}

theorem minkowskiHalo_def (Λ : Set E) (R : ℝ) :
    minkowskiHalo Λ R = {x | ∃ y ∈ Λ, dist x y ≤ R} := (rfl)

@[simp, grind =] theorem mem_minkowskiHalo {Λ : Set E} {R : ℝ} {x : E} :
    x ∈ minkowskiHalo Λ R ↔ ∃ y ∈ Λ, dist x y ≤ R := (Iff.rfl)

/-- Every set is contained in its Minkowski halo of nonnegative radius `R ≥ 0`. -/
theorem subset_minkowskiHalo (Λ : Set E) {R : ℝ} (hR : 0 ≤ R) : Λ ⊆ minkowskiHalo Λ R :=
  fun x hx ↦ ⟨x, hx, by simpa using hR⟩

@[simp, grind =] theorem minkowskiHalo_empty (R : ℝ) : minkowskiHalo (∅ : Set E) R = ∅ := by
  ext x; simp

/-- Monotonicity of `minkowskiHalo` in both the set and the radius. -/
theorem minkowskiHalo_mono {Λ₁ Λ₂ : Set E} {R₁ R₂ : ℝ} (hΛ : Λ₁ ⊆ Λ₂) (hR : R₁ ≤ R₂) :
    minkowskiHalo Λ₁ R₁ ⊆ minkowskiHalo Λ₂ R₂ := fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, hΛ hy, hxy.trans hR⟩

/-- Distributivity of `minkowskiHalo` over binary unions. -/
@[simp] theorem minkowskiHalo_union (Λ₁ Λ₂ : Set E) (R : ℝ) :
    minkowskiHalo (Λ₁ ∪ Λ₂) R = minkowskiHalo Λ₁ R ∪ minkowskiHalo Λ₂ R := by
  ext x; simp [or_and_right, exists_or]

/-- Boundedness of `minkowskiHalo Λ R` for bounded `Λ` and any `R : ℝ`. -/
theorem isBounded_minkowskiHalo {Λ : Set E} (hΛ : IsBounded Λ) (R : ℝ) :
    IsBounded (minkowskiHalo Λ R) := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨y₀, _⟩
  · simp
  · obtain ⟨r, hr⟩ := hΛ.subset_closedBall y₀
    exact (Metric.isBounded_closedBall (x := y₀) (r := R + r)).subset fun x ⟨y, hy, hxy⟩ ↦
      Metric.mem_closedBall.mpr
        ((dist_triangle x y y₀).trans (add_le_add hxy (Metric.mem_closedBall.mp (hr hy))))

end PseudoMetric

section Metric
variable {E : Type*} [MetricSpace E]

/-- On a metric space, the radius-`0` Minkowski halo of `Λ` is `Λ` itself. -/
@[simp, grind =] theorem minkowskiHalo_zero (Λ : Set E) : minkowskiHalo Λ 0 = Λ := by
  ext x; simp [dist_le_zero]

/-- On a metric space, the Minkowski halo of a compact set is closed. -/
theorem isClosed_minkowskiHalo {Λ : Set E} (hΛ : IsCompact Λ) (R : ℝ) :
    IsClosed (minkowskiHalo Λ R) := by
  rw [← isSeqClosed_iff_isClosed]; intro u x hu hlim
  choose y hy hdist using hu
  obtain ⟨y₀, hy₀, φ, hφ, hy_lim⟩ := hΛ.tendsto_subseq hy
  exact ⟨y₀, hy₀, le_of_tendsto ((hlim.comp hφ.tendsto_atTop).dist hy_lim)
    (Eventually.of_forall fun n ↦ hdist (φ n))⟩

/-- On a proper metric space, the Minkowski halo of a compact set is compact. -/
theorem isCompact_minkowskiHalo [ProperSpace E] {Λ : Set E} (hΛ : IsCompact Λ) (R : ℝ) :
    IsCompact (minkowskiHalo Λ R) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_minkowskiHalo hΛ R)
    (isBounded_minkowskiHalo hΛ.isBounded R)

/-- On a metric space with measurable open sets, the halo of a compact set is measurable. -/
theorem measurableSet_minkowskiHalo [MeasurableSpace E] [OpensMeasurableSpace E] {Λ : Set E}
    (hΛ : IsCompact Λ) (R : ℝ) : MeasurableSet (minkowskiHalo Λ R) :=
  (isClosed_minkowskiHalo hΛ R).measurableSet

end Metric

/-- Translation equivariance of `minkowskiHalo` on seminormed abelian groups. -/
theorem minkowskiHalo_vadd {E : Type*} [SeminormedAddCommGroup E] (v : E) (Λ : Set E) (R : ℝ) :
    minkowskiHalo (v +ᵥ Λ) R = v +ᵥ minkowskiHalo Λ R := by
  ext x; simp only [mem_minkowskiHalo, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ ↦ ⟨x - v, ⟨z, hz, ?_⟩, add_sub_cancel v x⟩,
    fun ⟨u, ⟨z, hz, huz⟩, hux⟩ ↦ ⟨v + z, ⟨z, hz, rfl⟩, ?_⟩⟩
  · subst hyz; simpa only [dist_eq_norm, show x - v - z = x - (v + z) by abel] using hxy
  · subst hux; simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using huz

/-- For `R ≤ R₀` (`R₀ : ℕ`), `minkowskiHalo (closedCube d n) R ⊆ closedCube d (n + R₀)`. -/
theorem minkowskiHalo_closedCube_subset (d n R₀ : ℕ) {R : ℝ} (hR_le : R ≤ R₀) :
    minkowskiHalo (closedCube d n) R ⊆ closedCube d (n + R₀) := by
  rintro x ⟨y, hy, hxy⟩ i
  have hcoord : |x i - y i| ≤ R := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - y) i).trans hxy
  have hbounds := abs_le.mp (hcoord.trans hR_le)
  have hyi := hy i; push_cast; exact ⟨by linarith, by linarith⟩

end MinkowskiHalo

section ErodedSubcubePacking

/-- Center of the `j`-th sub-cube of half-side `m` in the regular `(n / m)^d`-grid packed inside
`[-n, n]^d`, with `i`-th coordinate `-n + (2 * j i + 1) * m`. -/
def subcubeCenter (d m n : ℕ) (j : Fin d → Fin (n / m)) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun i ↦ -(n : ℝ) + (2 * ((j i : ℕ) : ℝ) + 1) * (m : ℝ)

theorem subcubeCenter_def (d m n : ℕ) (j : Fin d → Fin (n / m)) :
    subcubeCenter d m n j =
      toLp 2 fun i ↦ -(n : ℝ) + (2 * ((j i : ℕ) : ℝ) + 1) * (m : ℝ) := (rfl)

@[simp, grind =] theorem subcubeCenter_apply (d m n : ℕ) (j : Fin d → Fin (n / m)) (i : Fin d) :
    subcubeCenter d m n j i = -(n : ℝ) + (2 * ((j i : ℕ) : ℝ) + 1) * (m : ℝ) := (rfl)

private lemma subcube_index_bound {d m n : ℕ} (j : Fin d → Fin (n / m)) (i : Fin d) :
    (((j i : ℕ) : ℝ) + 1) * (m : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (Nat.mul_le_mul_right m (j i).isLt).trans (Nat.div_mul_le_self n m)

/-- Inclusion `subcubeCenter d m n j +ᵥ halfOpenCube d m ⊆ halfOpenCube d n`. -/
theorem vadd_halfOpenCube_subcubeCenter_subset (d m n : ℕ) (j : Fin d → Fin (n / m)) :
    subcubeCenter d m n j +ᵥ halfOpenCube d m ⊆ halfOpenCube d n := by
  rintro x ⟨u, hu, rfl⟩ i; have hui := hu i; have hj := subcube_index_bound j i
  have hnonneg : (0 : ℝ) ≤ 2 * ((j i : ℕ) : ℝ) * (m : ℝ) := by positivity
  simp only [vadd_eq_add, PiLp.add_apply, subcubeCenter_apply]; exact ⟨by linarith, by linarith⟩

/-- Inclusion `subcubeCenter d m n j +ᵥ closedCube d (m - R₀) ⊆ closedCube d n`. -/
theorem vadd_closedCube_subcubeCenter_subset (d R₀ m n : ℕ) (j : Fin d → Fin (n / m)) :
    subcubeCenter d m n j +ᵥ closedCube d (m - R₀) ⊆ closedCube d n := by
  rintro x ⟨u, hu, rfl⟩ i; have hui := hu i; have hj := subcube_index_bound j i
  have hsub_le : ((m - R₀ : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m R₀)
  have hnonneg : (0 : ℝ) ≤ 2 * ((j i : ℕ) : ℝ) * (m : ℝ) := by positivity
  simp only [vadd_eq_add, PiLp.add_apply, subcubeCenter_apply]; exact ⟨by linarith, by linarith⟩

/-- Pairwise disjointness of `subcubeCenter d m n j +ᵥ halfOpenCube d m`. -/
theorem pairwise_disjoint_vadd_halfOpenCube_subcubeCenter (d m n : ℕ) :
    Pairwise (Disjoint on fun j : Fin d → Fin (n / m) ↦
      subcubeCenter d m n j +ᵥ halfOpenCube d m) := by
  intro j₁ j₂ hne; rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  wlog hlt : (j₁ i : ℕ) < j₂ i generalizing j₁ j₂ u₁ u₂
  · exact this hne.symm u₂ hu₂ hx₂ u₁ hu₁ hx₁ hi.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hi).symm)
  have heq : subcubeCenter d m n j₁ i + u₁ i = subcubeCenter d m n j₂ i + u₂ i := by
    simpa [vadd_eq_add] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (hx₁.trans hx₂.symm)
  have h1 := hu₁ i; have h2 := hu₂ i; simp only [subcubeCenter_apply] at heq
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have : (((j₁ i : ℕ) : ℝ) + 1) ≤ ((j₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
  nlinarith

/-- Distinct eroded closed sub-cubes (`R₀ ≤ m`) are separated by Euclidean distance `≥ 2 * R₀`. -/
theorem two_mul_le_dist_of_mem_vadd_closedCube_subcubeCenter {d R₀ m n : ℕ} (hR₀ : R₀ ≤ m)
    {j₁ j₂ : Fin d → Fin (n / m)} (hne : j₁ ≠ j₂) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ subcubeCenter d m n j₁ +ᵥ closedCube d (m - R₀))
    (hy : y ∈ subcubeCenter d m n j₂ +ᵥ closedCube d (m - R₀)) : 2 * (R₀ : ℝ) ≤ dist x y := by
  rcases hx with ⟨u₁, hu₁, rfl⟩; rcases hy with ⟨u₂, hu₂, rfl⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  wlog hlt : (j₁ i : ℕ) < j₂ i generalizing j₁ j₂ u₁ u₂
  · rw [dist_comm]
    exact this hne.symm u₂ hu₂ u₁ hu₁ hi.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hi).symm)
  have h1 := hu₁ i; have h2 := hu₂ i; rw [Nat.cast_sub hR₀] at h1 h2
  have hcoord : |(subcubeCenter d m n j₂ + u₂) i - (subcubeCenter d m n j₁ + u₁) i| ≤
      dist (subcubeCenter d m n j₁ +ᵥ u₁) (subcubeCenter d m n j₂ +ᵥ u₂) := by
    rw [dist_comm]
    simpa [vadd_eq_add, dist_eq_norm, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((subcubeCenter d m n j₂ + u₂) - (subcubeCenter d m n j₁ + u₁)) i
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have : (((j₁ i : ℕ) : ℝ) + 1) ≤ ((j₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
  simp only [PiLp.add_apply, subcubeCenter_apply] at hcoord
  exact (show 2 * (R₀ : ℝ) ≤ (-(n : ℝ) + (2 * ((j₂ i : ℕ) : ℝ) + 1) * (m : ℝ) + u₂ i) -
    (-(n : ℝ) + (2 * ((j₁ i : ℕ) : ℝ) + 1) * (m : ℝ) + u₁ i) by nlinarith).trans
    ((le_abs_self _).trans hcoord)

/-- For `R₀ ≤ m` and `R < 2 * R₀`, the `R`-halo of one eroded sub-cube misses all others. -/
theorem disjoint_minkowskiHalo_vadd_closedCube_subcubeCenter {d R₀ m n : ℕ} (hR₀ : R₀ ≤ m)
    {R : ℝ} (hR : R < 2 * (R₀ : ℝ)) {j₁ j₂ : Fin d → Fin (n / m)} (hne : j₁ ≠ j₂) :
    Disjoint (minkowskiHalo (subcubeCenter d m n j₁ +ᵥ closedCube d (m - R₀)) R)
      (subcubeCenter d m n j₂ +ᵥ closedCube d (m - R₀)) := by
  rw [Set.disjoint_left]; rintro y ⟨x, hx, hxy⟩ hy
  have hsep := two_mul_le_dist_of_mem_vadd_closedCube_subcubeCenter hR₀ hne hx hy
  rw [dist_comm] at hxy; linarith

/-- For `R₀ ≤ m` and `R < R₀`, the `R`-halos of distinct eroded sub-cubes are pairwise disjoint. -/
theorem disjoint_minkowskiHalo_minkowskiHalo_subcubeCenter {d R₀ m n : ℕ} (hR₀ : R₀ ≤ m)
    {R : ℝ} (hR : R < (R₀ : ℝ)) {j₁ j₂ : Fin d → Fin (n / m)} (hne : j₁ ≠ j₂) :
    Disjoint (minkowskiHalo (subcubeCenter d m n j₁ +ᵥ closedCube d (m - R₀)) R)
      (minkowskiHalo (subcubeCenter d m n j₂ +ᵥ closedCube d (m - R₀)) R) := by
  rw [Set.disjoint_left]; rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  have hsep := two_mul_le_dist_of_mem_vadd_closedCube_subcubeCenter hR₀ hne hx hy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri; linarith

/-- For `0 < R₀ ≤ m`, the eroded closed sub-cubes are pairwise disjoint. -/
theorem pairwise_disjoint_vadd_closedCube_subcubeCenter {d R₀ m n : ℕ} (hR₀_pos : 0 < R₀)
    (hR₀ : R₀ ≤ m) :
    Pairwise (Disjoint on fun j : Fin d → Fin (n / m) ↦
      subcubeCenter d m n j +ᵥ closedCube d (m - R₀)) := by
  intro j₁ j₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  have hsep := two_mul_le_dist_of_mem_vadd_closedCube_subcubeCenter hR₀ hne hx₁ hx₂
  rw [dist_self] at hsep; linarith [show (0 : ℝ) < 2 * (R₀ : ℝ) by positivity]

/-- Total volume of the union of the `(n / m) ^ d` eroded closed sub-cubes. -/
theorem volume_iUnion_vadd_closedCube_subcubeCenter (d R₀ m n : ℕ) :
    volume (⋃ j : Fin d → Fin (n / m), subcubeCenter d m n j +ᵥ closedCube d (m - R₀)) =
      ENNReal.ofReal (((n / m : ℕ) : ℝ) ^ d * Subadditive.cubeVol d (m - R₀)) := by
  let H (j : Fin d → Fin (n / m)) := subcubeCenter d m n j +ᵥ halfOpenCube d (m - R₀)
  let C (j : Fin d → Fin (n / m)) := subcubeCenter d m n j +ᵥ closedCube d (m - R₀)
  have hsub : (⋃ j, H j) ⊆ (⋃ j, C j) :=
    iUnion_mono fun _ ↦ Set.image_mono (halfOpenCube_subset_closedCube d (m - R₀))
  have hdiff_null : volume ((⋃ j, C j) \ (⋃ j, H j)) = 0 := by
    refine measure_mono_null (t := ⋃ j, C j \ H j) (fun x hx ↦ ?_) (measure_iUnion_null fun j ↦ ?_)
    · rcases mem_iUnion.mp hx.1 with ⟨j, hxj⟩
      exact mem_iUnion.mpr ⟨j, hxj, fun hjH ↦ hx.2 (mem_iUnion.mpr ⟨j, hjH⟩)⟩
    · rw [show C j \ H j = subcubeCenter d m n j +ᵥ
          (closedCube d (m - R₀) \ halfOpenCube d (m - R₀)) from
        (Set.image_sdiff (add_right_injective _) _ _).symm, measure_vadd,
        volume_closedCube_sdiff_halfOpenCube]
  have hvol_eq : volume (⋃ j, C j) = volume (⋃ j, H j) := le_antisymm (by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    exact (measure_union_le _ _).trans_eq (by rw [hdiff_null, add_zero])) (measure_mono hsub)
  have hH_disj : Pairwise (Disjoint on H) := fun j₁ j₂ hne ↦
    (pairwise_disjoint_vadd_halfOpenCube_subcubeCenter d m n hne).mono
      (Set.image_mono (monotone_halfOpenCube d (Nat.sub_le m R₀)))
      (Set.image_mono (monotone_halfOpenCube d (Nat.sub_le m R₀)))
  rw [hvol_eq, measure_iUnion hH_disj fun j ↦ (measurableSet_halfOpenCube d (m - R₀)).const_vadd _,
    tsum_fintype]
  simp only [H, measure_vadd, volume_halfOpenCube, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, Nat.cast_pow]

end ErodedSubcubePacking

/-! ### 3. Spatial shifts, stationarity, and intensity bridge on `PointConfig` -/

section PointConfigShift

/-- Translating a bounded set by `v` preserves boundedness. -/
theorem isBounded_vadd {G : Type*} [SeminormedAddCommGroup G] (v : G) {Λ : Set G}
    (hΛ : IsBounded Λ) : IsBounded (v +ᵥ Λ) :=
  (Isometry.of_dist_eq fun x y ↦ by
    simp only [vadd_eq_add, dist_eq_norm, add_sub_add_left_eq_sub]).lipschitzWith.isBounded_image hΛ

/-- Right translation `y ↦ y - v` preserves local finiteness in a seminormed abelian group. -/
theorem IsLocallyFiniteSet.shift {G : Type*} [SeminormedAddCommGroup G] (v : G)
    {ω : Set G} (hω : IsLocallyFiniteSet ω) : IsLocallyFiniteSet ((fun y ↦ y - v) '' ω) := by
  rw [isLocallyFiniteSet_iff]; intro Λ hΛ
  exact ((isLocallyFiniteSet_iff.mp hω (isBounded_vadd v hΛ)).image (fun y ↦ y - v)).subset
    fun x ⟨⟨y, hyω, hyx⟩, hxΛ⟩ ↦
      ⟨y, ⟨hyω, x, hxΛ, by change v + x = y; rw [add_comm, ← hyx, sub_add_cancel]⟩, hyx⟩

namespace PointConfig
variable {G : Type*} [SeminormedAddCommGroup G]

/-- Spatial translation `ω.shift v` moving each point `y ∈ ω.pts` to `y - v` (matching
`MeasureTheory.Measure.shift`). -/
def shift (v : G) (ω : PointConfig G) : PointConfig G :=
  ⟨(fun y ↦ y - v) '' ω.pts, ω.isLocallyFinite.shift v⟩

theorem shift_def (v : G) (ω : PointConfig G) :
    ω.shift v = ⟨(fun y ↦ y - v) '' ω.pts, ω.isLocallyFinite.shift v⟩ := (rfl)

/-- Underlying point set of `ω.shift v`. -/
theorem pts_shift (v : G) (ω : PointConfig G) : (ω.shift v).pts = (fun y ↦ y - v) '' ω.pts := (rfl)

@[simp, grind =] theorem mem_pts_shift {v : G} {ω : PointConfig G} {x : G} :
    x ∈ (ω.shift v).pts ↔ x + v ∈ ω.pts := by
  rw [pts_shift, mem_image]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ by rwa [← hyx, sub_add_cancel],
    fun hx ↦ ⟨x + v, hx, add_sub_cancel_right x v⟩⟩

@[simp, grind =] theorem shift_zero (ω : PointConfig G) : ω.shift 0 = ω := by ext x; simp

@[simp, grind =] theorem shift_empty (v : G) : (empty : PointConfig G).shift v = empty := by
  ext x; simp

@[simp, grind =] theorem shift_singleton (v x : G) : (singleton x).shift v = singleton (x - v) := by
  ext y; simp only [mem_pts_shift, pts_singleton, mem_singleton_iff]
  exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩

@[simp, grind =] theorem shift_shift (u v : G) (ω : PointConfig G) :
    (ω.shift u).shift v = ω.shift (u + v) := by
  ext x; simp only [mem_pts_shift]; rw [add_assoc, add_comm v u]

/-- Splitting a shift by `u + v` into sequential shifts by `u` and `v`. -/
theorem shift_add (u v : G) (ω : PointConfig G) : ω.shift (u + v) = (ω.shift u).shift v :=
  (shift_shift u v ω).symm

/-- Shifting by `v` and then `-v` recovers `ω`. -/
theorem shift_shift_neg (v : G) (ω : PointConfig G) : (ω.shift v).shift (-v) = ω := by simp

/-- Shifting by `-v` and then `v` recovers `ω`. -/
theorem shift_neg_shift (v : G) (ω : PointConfig G) : (ω.shift (-v)).shift v = ω := by simp

/-- Equivariance of `PointConfig.window` with `PointConfig.shift`. -/
theorem window_shift (v : G) (Λ : Set G) (ω : PointConfig G) :
    (ω.shift v).window Λ = (ω.window (v +ᵥ Λ)).shift v := by
  ext x; simp only [pts_window, mem_inter_iff, mem_pts_shift, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨hxω, hxΛ⟩ ↦ ⟨hxω, x, hxΛ, add_comm v x⟩,
    fun ⟨hxω, _, hyΛ, hyx⟩ ↦ ⟨hxω, add_left_cancel (hyx.trans (add_comm x v)) ▸ hyΛ⟩⟩

/-- Translating a windowed configuration shifts the window by `-v`. -/
theorem shift_window (v : G) (Λ : Set G) (ω : PointConfig G) :
    (ω.window Λ).shift v = (ω.shift v).window ((-v) +ᵥ Λ) := by
  rw [window_shift, vadd_vadd, add_neg_cancel, zero_vadd]

/-- Equivariance of `PointConfig.concat` with `PointConfig.shift`. -/
theorem concat_shift (v : G) (Λ : Set G) (ω γ : PointConfig G) :
    concat Λ (ω.shift v) (γ.shift v) = (concat (v +ᵥ Λ) ω γ).shift v := by
  ext x
  have hvadd : x + v ∈ v +ᵥ Λ ↔ x ∈ Λ := by
    simp only [Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ add_left_cancel (hyx.trans (add_comm x v)) ▸ hy,
      fun hx ↦ ⟨x, hx, add_comm v x⟩⟩
  simp only [pts_concat, mem_union, mem_inter_iff, mem_compl_iff, mem_pts_shift, hvadd]

/-- Shifting a concatenated configuration translates the splitting window by `-v`. -/
theorem shift_concat (v : G) (Λ : Set G) (ω γ : PointConfig G) :
    (concat Λ ω γ).shift v = concat ((-v) +ᵥ Λ) (ω.shift v) (γ.shift v) := by
  rw [concat_shift, vadd_vadd, add_neg_cancel, zero_vadd]

/-- Measurability of `PointConfig.shift v` on `PointConfig G`. -/
@[fun_prop] theorem measurable_shift [MeasurableSpace G] [MeasurableAdd G] (v : G) :
    Measurable (PointConfig.shift v : PointConfig G → PointConfig G) := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  have heq : (fun ω : PointConfig G ↦ ((ω.shift v).pts ∩ Λ).ncard) =
      fun ω ↦ (ω.pts ∩ (v +ᵥ Λ)).ncard := funext fun ω ↦ by
    have hset : (ω.shift v).pts ∩ Λ = (fun y ↦ y - v) '' (ω.pts ∩ (v +ᵥ Λ)) := by
      ext x; simp only [mem_inter_iff, mem_pts_shift, mem_image, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨hxω, hxΛ⟩ ↦ ⟨x + v, ⟨hxω, x, hxΛ, add_comm v x⟩, add_sub_cancel_right x v⟩,
        fun ⟨y, ⟨hyω, z, hzΛ, hzy⟩, hyx⟩ ↦ by
          have hy : y = x + v := eq_add_of_sub_eq hyx
          exact ⟨hy ▸ hyω, add_left_cancel (hzy.trans (hy.trans (add_comm x v))) ▸ hzΛ⟩⟩
    rw [hset, (sub_left_injective (b := v)).injOn.ncard_image]
  rw [heq]
  exact measurable_ncard_inter_of_isBounded (isBounded_vadd v hΛb) (hΛm.const_vadd v)

/-- `PointConfig.toMeasure` intertwines `PointConfig.shift v` with `Measure.shift v`. -/
@[simp, grind =] theorem toMeasure_shift [MeasurableSpace G] [MeasurableAdd G] (v : G)
    (ω : PointConfig G) : (ω.shift v).toMeasure = ω.toMeasure.shift v := by
  ext A hA
  rw [toMeasure_apply _ hA, Measure.shift_apply, toMeasure_apply _ ((measurable_sub_const' v) hA)]
  congr 1
  have hset : (ω.shift v).pts ∩ A = (fun y ↦ y - v) '' (ω.pts ∩ (fun y ↦ y - v) ⁻¹' A) := by
    ext x; simp only [mem_inter_iff, mem_pts_shift, mem_image, mem_preimage]
    exact ⟨fun ⟨hxω, hxA⟩ ↦ ⟨x + v, ⟨hxω, by simpa using hxA⟩, add_sub_cancel_right x v⟩,
      fun ⟨_, ⟨hyω, hyA⟩, hyx⟩ ↦ by rw [← hyx]; exact ⟨by simpa using hyω, hyA⟩⟩
  rw [hset, (sub_left_injective (b := v)).injOn.encard_image]

end PointConfig

/-- Two measures on `PointConfig S` with equal Giry pushforwards along `toMeasure` are equal. -/
theorem measure_eq_of_map_toMeasure_eq {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {P₁ P₂ : Measure (PointConfig S)}
    (h : P₁.map PointConfig.toMeasure = P₂.map PointConfig.toMeasure) : P₁ = P₂ := by
  ext E hE; rw [eq_comap_toMeasure_instMeasurableSpacePointConfig] at hE
  rcases hE with ⟨B, hB, rfl⟩
  rw [← Measure.map_apply PointConfig.measurable_toMeasure hB,
    ← Measure.map_apply PointConfig.measurable_toMeasure hB, h]

section Stationarity
variable {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G]

/-- Stationarity predicate for a measure `P` on `PointConfig G`: invariance under pushforward along
every spatial shift `PointConfig.shift v`. -/
def IsStationaryConfigLaw (P : Measure (PointConfig G)) : Prop :=
  ∀ v : G, P.map (PointConfig.shift v) = P

theorem isStationaryConfigLaw_def (P : Measure (PointConfig G)) :
    IsStationaryConfigLaw P = ∀ v : G, P.map (PointConfig.shift v) = P := (rfl)

@[simp, grind =] theorem isStationaryConfigLaw_iff {P : Measure (PointConfig G)} :
    IsStationaryConfigLaw P ↔ ∀ v : G, P.map (PointConfig.shift v) = P := (Iff.rfl)

/-- The zero measure on `PointConfig G` is vacuously stationary. -/
theorem isStationaryConfigLaw_zero : IsStationaryConfigLaw (0 : Measure (PointConfig G)) :=
  isStationaryConfigLaw_iff.mpr fun _ ↦ Measure.map_zero _

/-- The Dirac mass at `PointConfig.empty` is stationary. -/
theorem isStationaryConfigLaw_dirac_empty [MeasurableAdd G] :
    IsStationaryConfigLaw (Measure.dirac (PointConfig.empty : PointConfig G)) :=
  isStationaryConfigLaw_iff.mpr fun v ↦ by
    rw [Measure.map_dirac' (PointConfig.measurable_shift v), PointConfig.shift_empty]

/-- Equivalence between stationarity of `P` on `PointConfig G` and stationarity of its Giry
pushforward `P.map PointConfig.toMeasure`. -/
theorem isStationaryConfigLaw_iff_isStationaryMeasureLaw_map_toMeasure [OpensMeasurableSpace G]
    [MeasurableAdd G] {P : Measure (PointConfig G)} :
    IsStationaryConfigLaw P ↔ IsStationaryMeasureLaw (P.map PointConfig.toMeasure) := by
  rw [isStationaryConfigLaw_iff, isStationaryMeasureLaw_iff]; refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rw [Measure.map_map (Measure.measurable_shift v) PointConfig.measurable_toMeasure,
      show Measure.shift v ∘ (PointConfig.toMeasure (S := G)) =
        PointConfig.toMeasure ∘ PointConfig.shift v from funext fun ω ↦ (ω.toMeasure_shift v).symm,
      ← Measure.map_map PointConfig.measurable_toMeasure (PointConfig.measurable_shift v), h v]
  · refine measure_eq_of_map_toMeasure_eq ?_
    rw [Measure.map_map PointConfig.measurable_toMeasure (PointConfig.measurable_shift v),
      show PointConfig.toMeasure ∘ PointConfig.shift v =
        Measure.shift v ∘ (PointConfig.toMeasure (S := G)) from funext fun ω ↦ ω.toMeasure_shift v,
      ← Measure.map_map (Measure.measurable_shift v) PointConfig.measurable_toMeasure]
    exact h v

/-- Every stationary probability law on `PointConfig G` makes `toMeasure` stationary. -/
theorem isStationaryRandomMeasure_toMeasure_of_isStationaryConfigLaw [OpensMeasurableSpace G]
    [MeasurableAdd G] {P : Measure (PointConfig G)} [IsProbabilityMeasure P]
    (hP : IsStationaryConfigLaw P) : IsStationaryRandomMeasure P PointConfig.toMeasure :=
  (isStationaryRandomMeasure_iff_isStationaryMeasureLaw_map PointConfig.measurable_toMeasure).mpr
    (isStationaryConfigLaw_iff_isStationaryMeasureLaw_map_toMeasure.mp hP)

end Stationarity

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : d ≠ 0) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨0, toLp 2 fun _ ↦ 1, fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, Nat.pos_of_ne_zero hd⟩) h
  simp at h0⟩⟩

/-- On any proper normed abelian Borel group `G`, `poissonConfigMeasure z ν` of a right-invariant
locally finite atomless intensity `ν` is stationary. -/
theorem isStationaryConfigLaw_poissonConfigMeasure {G : Type*} [NormedAddCommGroup G]
    [ProperSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd G] (z : ℝ≥0) (ν : Measure G)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] [ν.IsAddRightInvariant] :
    IsStationaryConfigLaw (poissonConfigMeasure z ν) := by
  rw [isStationaryConfigLaw_iff_isStationaryMeasureLaw_map_toMeasure,
    map_toMeasure_poissonConfigMeasure]
  exact isStationaryMeasureLaw_poissonLaw (z • ν)

/-- On `EuclideanSpace ℝ (Fin d)` (`d : ℕ`), `poissonConfigMeasure z volume` is stationary for every
`z : ℝ≥0` (including `d = 0`). -/
theorem isStationaryConfigLaw_poissonConfigMeasure_volume (d : ℕ) (z : ℝ≥0) :
    IsStationaryConfigLaw
      (poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  by_cases hd : d = 0
  · subst hd; rw [isStationaryConfigLaw_iff]; intro v
    rw [Subsingleton.elim v 0, show (PointConfig.shift (0 : EuclideanSpace ℝ (Fin 0))) = id from
      funext PointConfig.shift_zero, Measure.map_id]
  · have := nontrivial_euclideanSpace hd
    exact isStationaryConfigLaw_poissonConfigMeasure z volume

section EuclideanIntensity
variable {d : ℕ} {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]

private lemma isFiniteMeasureOnCompacts_bind_toMeasure (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞) :
    IsFiniteMeasureOnCompacts (P.bind PointConfig.toMeasure) := by
  have :=
    (isStationaryRandomMeasure_toMeasure_of_isStationaryConfigLaw hstat).isAddLeftInvariant_bind
  refine ⟨fun K hK ↦ ?_⟩; obtain ⟨n, hn⟩ := exists_subset_halfOpenCube_of_isBounded hK.isBounded
  have hunit_lt : (P.bind PointConfig.toMeasure) (halfOpenUnitCube d) < ∞ := by
    rw [Measure.bind_apply (measurableSet_halfOpenUnitCube d)
      PointConfig.measurable_toMeasure.aemeasurable]
    simpa [PointConfig.toMeasure_apply _ (measurableSet_halfOpenUnitCube d)] using hfin.lt_top
  calc (P.bind PointConfig.toMeasure) K
      ≤ (P.bind PointConfig.toMeasure) (halfOpenCube d n) := measure_mono hn
    _ = (P.bind PointConfig.toMeasure) (⋃ k ∈ latticeIndexFinset d n, latticeCube d k) := by
        rw [biUnion_latticeIndexFinset_latticeCube]
    _ ≤ ∑ k ∈ latticeIndexFinset d n, (P.bind PointConfig.toMeasure) (latticeCube d k) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _ ∈ latticeIndexFinset d n, (P.bind PointConfig.toMeasure) (halfOpenUnitCube d) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [latticeCube_eq_vadd_halfOpenUnitCube, measure_vadd]
    _ < ∞ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hunit_lt

/-- **Stationary intensity proportionality**: for any stationary probability measure `P` on
`PointConfig (EuclideanSpace ℝ (Fin d))` with finite intensity on `halfOpenUnitCube d`, the mean
point count in every measurable `Λ` equals `intensity * volume Λ`. -/
theorem lintegral_encard_window_eq_mul_volume (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ) :
    ∫⁻ ω, ((ω.pts ∩ Λ).encard : ℝ≥0∞) ∂P =
      (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P) * volume Λ := by
  have hrm := isStationaryRandomMeasure_toMeasure_of_isStationaryConfigLaw hstat
  have := isFiniteMeasureOnCompacts_bind_toMeasure hstat hfin
  have hvol1 := volume_halfOpenUnitCube d
  have hbind := hrm.bind_eq_div_smul volume (B := halfOpenUnitCube d)
    (by rw [hvol1]; exact zero_lt_one) (by rw [hvol1]; exact ENNReal.one_ne_top)
  rw [hvol1, div_one] at hbind
  have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Λ) hbind
  simp only [Measure.bind_apply hΛ PointConfig.measurable_toMeasure.aemeasurable,
    Measure.bind_apply (measurableSet_halfOpenUnitCube d)
      PointConfig.measurable_toMeasure.aemeasurable, smul_apply, smul_eq_mul] at heval
  simpa [PointConfig.toMeasure_apply _ hΛ,
    PointConfig.toMeasure_apply _ (measurableSet_halfOpenUnitCube d)] using heval

/-- Any Lebesgue-null subset `A` (not necessarily measurable) is `P`-a.e. disjoint from `ω.pts`. -/
theorem ae_pts_inter_eq_empty_of_volume_eq_zero (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : volume A = 0) : ∀ᵐ ω ∂P, ω.pts ∩ A = ∅ := by
  let B := toMeasurable volume A; have hBm : MeasurableSet B := measurableSet_toMeasurable volume A
  have hint0 : ∫⁻ ω, ((ω.pts ∩ B).encard : ℝ≥0∞) ∂P = 0 := by
    rw [lintegral_encard_window_eq_mul_volume hstat hfin hBm, measure_toMeasurable, hA, mul_zero]
  have hmeas : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ((ω.pts ∩ B).encard : ℝ≥0∞) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_encard_inter_pointConfig hBm)
  filter_upwards [(lintegral_eq_zero_iff hmeas).mp hint0] with ω hω
  exact eq_empty_of_subset (inter_subset_inter_right _ (subset_toMeasurable volume A))
    (by rwa [Pi.zero_apply, ENat.toENNReal_eq_zero, encard_eq_zero] at hω)

/-- Under a stationary probability law `P` of finite intensity, `ω` almost surely agrees on
`closedCube d n` and `halfOpenCube d n`. -/
theorem ae_inter_closedCube_eq_halfOpenCube (n : ℕ) (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ω.window (closedCube d n) = ω.window (halfOpenCube d n) := by
  filter_upwards [ae_pts_inter_eq_empty_of_volume_eq_zero hstat hfin
    (volume_closedCube_sdiff_halfOpenCube d n)] with ω hω
  ext x; simp only [PointConfig.pts_window, mem_inter_iff]
  exact ⟨fun ⟨hxω, hxc⟩ ↦ ⟨hxω, by_contra fun hnot ↦
    eq_empty_iff_forall_notMem.mp hω x ⟨hxω, hxc, hnot⟩⟩,
    fun ⟨hxω, hxh⟩ ↦ ⟨hxω, halfOpenCube_subset_closedCube d n hxh⟩⟩

/-- Simultaneous `P`-a.e. equality `ω.window (closedCube d n) = ω.window (halfOpenCube d n)` for
all `n : ℕ`. -/
theorem ae_forall_window_closedCube_eq_halfOpenCube (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ω.window (closedCube d n) = ω.window (halfOpenCube d n) :=
  ae_all_iff.mpr fun n ↦ ae_inter_closedCube_eq_halfOpenCube n hstat hfin

end EuclideanIntensity

end PointConfigShift

/-! ### 4. Finite configuration bridge, Poisson exponential moments, factorization, and entropy -/

section FiniteConfigBridge

/-- Finite unions of locally finite sets are locally finite. -/
theorem IsLocallyFiniteSet.iUnion_finite {S ι : Type*} [Bornology S] [Finite ι]
    {ω : ι → Set S} (hω : ∀ i, IsLocallyFiniteSet (ω i)) : IsLocallyFiniteSet (⋃ i, ω i) :=
  isLocallyFiniteSet_iff.mpr fun _ hΛ ↦ by
    rw [iUnion_inter]; exact finite_iUnion fun i ↦ isLocallyFiniteSet_iff.mp (hω i) hΛ

namespace PointConfig

section General
variable {S : Type*} [Bornology S]

/-- Finite point configuration built from a `Finset S`. -/
def ofFinset (s : Finset S) : PointConfig S :=
  ⟨(s : Set S), IsLocallyFiniteSet.of_finite s.finite_toSet⟩

theorem ofFinset_def (s : Finset S) :
    ofFinset s = ⟨(s : Set S), IsLocallyFiniteSet.of_finite s.finite_toSet⟩ := (rfl)

@[simp, grind =] theorem pts_ofFinset (s : Finset S) : (ofFinset s).pts = (s : Set S) := (rfl)

@[simp, grind =] theorem ofFinset_empty : ofFinset (∅ : Finset S) = empty := by ext x; simp

@[simp, grind =] theorem ofFinset_singleton (x : S) : ofFinset ({x} : Finset S) = singleton x := by
  ext y; simp

@[simp, grind =] theorem ofFinset_insert [DecidableEq S] (x : S) (s : Finset S) :
    ofFinset (insert x s) = insertPt x (ofFinset s) := by ext y; simp

@[simp, grind =] theorem ofFinset_union [DecidableEq S] (s t : Finset S) :
    ofFinset (s ∪ t) = (ofFinset s).union (ofFinset t) := by ext y; simp

/-- Injectivity of `PointConfig.ofFinset`. -/
theorem ofFinset_injective : Function.Injective (ofFinset (S := S)) := fun _ _ h ↦
  Finset.coe_injective (congrArg PointConfig.pts h)

/-- The `Finset` of points of `ω` lying in a bounded window `Λ`. -/
def windowFinset (ω : PointConfig S) {Λ : Set S} (hΛ : IsBounded Λ) : Finset S :=
  (ω.finite_inter hΛ).toFinset

theorem windowFinset_def (ω : PointConfig S) {Λ : Set S} (hΛ : IsBounded Λ) :
    ω.windowFinset hΛ = (ω.finite_inter hΛ).toFinset := (rfl)

@[simp, grind =] theorem mem_windowFinset (ω : PointConfig S) {Λ : Set S} (hΛ : IsBounded Λ)
    {x : S} : x ∈ ω.windowFinset hΛ ↔ x ∈ ω.pts ∧ x ∈ Λ := (ω.finite_inter hΛ).mem_toFinset

@[simp, grind =] theorem coe_windowFinset (ω : PointConfig S) {Λ : Set S} (hΛ : IsBounded Λ) :
    (ω.windowFinset hΛ : Set S) = ω.pts ∩ Λ := (ω.finite_inter hΛ).coe_toFinset

@[simp, grind =] theorem ofFinset_windowFinset (ω : PointConfig S) {Λ : Set S}
    (hΛ : IsBounded Λ) : ofFinset (ω.windowFinset hΛ) = ω.window Λ := by ext x; simp

@[simp] theorem windowFinset_ofFinset (s : Finset S) {Λ : Set S} (hΛ : IsBounded Λ)
    (hs : (s : Set S) ⊆ Λ) : (ofFinset s).windowFinset hΛ = s := by
  ext x; simp only [mem_windowFinset, pts_ofFinset, Finset.mem_coe, and_iff_left_iff_imp]
  exact fun hx ↦ hs hx

@[simp, grind =] theorem card_windowFinset_eq_ncard (ω : PointConfig S) {Λ : Set S}
    (hΛ : IsBounded Λ) : (ω.windowFinset hΛ).card = (ω.pts ∩ Λ).ncard := by
  rw [← coe_windowFinset, Set.ncard_coe_finset]

@[simp, grind =] theorem windowFinset_empty {Λ : Set S} (hΛ : IsBounded Λ) :
    (empty : PointConfig S).windowFinset hΛ = ∅ := by ext x; simp

/-- Splicing windowed configurations `(f i).pts ∩ W i` over a finite index type `ι`. -/
def spliceFin {ι : Type*} [Finite ι] (W : ι → Set S) (f : ι → PointConfig S) : PointConfig S :=
  ⟨⋃ i, (f i).pts ∩ W i,
    IsLocallyFiniteSet.iUnion_finite fun i ↦ (f i).isLocallyFinite.inter_left (W i)⟩

theorem spliceFin_def {ι : Type*} [Finite ι] (W : ι → Set S) (f : ι → PointConfig S) :
    spliceFin W f = ⟨⋃ i, (f i).pts ∩ W i,
      IsLocallyFiniteSet.iUnion_finite fun i ↦ (f i).isLocallyFinite.inter_left (W i)⟩ := (rfl)

@[simp, grind =] theorem pts_spliceFin {ι : Type*} [Finite ι] (W : ι → Set S)
    (f : ι → PointConfig S) : (spliceFin W f).pts = ⋃ i, (f i).pts ∩ W i := (rfl)

@[simp] theorem spliceFin_window {ι : Type*} [Finite ι] (W : ι → Set S) (ω : PointConfig S) :
    spliceFin W (fun i ↦ ω.window (W i)) = ω.window (⋃ i, W i) := by
  ext x; simp only [pts_spliceFin, pts_window, mem_iUnion, mem_inter_iff]
  exact ⟨fun ⟨i, ⟨hx, _⟩, hxW⟩ ↦ ⟨hx, i, hxW⟩, fun ⟨hx, i, hxW⟩ ↦ ⟨i, ⟨hx, hxW⟩, hxW⟩⟩

end General

/-- Shifting a configuration maps its window finset via `Equiv.subRight v`. -/
theorem windowFinset_shift {G : Type*} [SeminormedAddCommGroup G] (v : G) (ω : PointConfig G)
    {Λ : Set G} (hΛ : IsBounded Λ) :
    (ω.shift v).windowFinset hΛ =
      (ω.windowFinset (isBounded_vadd v hΛ)).map (Equiv.subRight v).toEmbedding := by
  ext x; simp only [mem_windowFinset, mem_pts_shift, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.subRight_apply, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨hxω, hxΛ⟩ ↦ ⟨x + v, ⟨hxω, x, hxΛ, add_comm v x⟩, add_sub_cancel_right x v⟩,
    fun ⟨y, ⟨hyω, _, hzΛ, hzy⟩, hyx⟩ ↦ ?_⟩
  have h1 : y = x + v := eq_add_of_sub_eq hyx
  exact ⟨h1 ▸ hyω, add_left_cancel (hzy.trans (h1.trans (add_comm x v))) ▸ hzΛ⟩

end PointConfig

section WindowCount
variable {S : Type*} [Bornology S]

/-- Finite point count `windowCount Λ ω = (ω.pts ∩ Λ).ncard` in window `Λ`. -/
def windowCount (Λ : Set S) (ω : PointConfig S) : ℕ := (ω.pts ∩ Λ).ncard

theorem windowCount_def (Λ : Set S) :
    windowCount (S := S) Λ = fun ω ↦ (ω.pts ∩ Λ).ncard := (rfl)

@[simp, grind =] theorem windowCount_apply (Λ : Set S) (ω : PointConfig S) :
    windowCount Λ ω = (ω.pts ∩ Λ).ncard := (rfl)

/-- Extended point count `windowCountENN Λ ω = ((ω.pts ∩ Λ).encard : ℝ≥0∞)` in window `Λ`. -/
def windowCountENN (Λ : Set S) (ω : PointConfig S) : ℝ≥0∞ := ((ω.pts ∩ Λ).encard : ℝ≥0∞)

theorem windowCountENN_def (Λ : Set S) :
    windowCountENN (S := S) Λ = fun ω ↦ ((ω.pts ∩ Λ).encard : ℝ≥0∞) := (rfl)

@[simp, grind =] theorem windowCountENN_apply (Λ : Set S) (ω : PointConfig S) :
    windowCountENN Λ ω = ((ω.pts ∩ Λ).encard : ℝ≥0∞) := (rfl)

/-- On bounded windows, `windowCountENN Λ ω` equals `(windowCount Λ ω : ℝ≥0∞)`. -/
theorem windowCountENN_eq_coe_windowCount_of_isBounded {Λ : Set S} (hΛ : IsBounded Λ)
    (ω : PointConfig S) : windowCountENN Λ ω = (windowCount Λ ω : ℝ≥0∞) := by
  rw [windowCountENN_apply, windowCount_apply, ← (ω.finite_inter hΛ).cast_ncard_eq,
    ENat.toENNReal_coe]

/-- On measurable windows, `windowCountENN Λ ω` agrees with `ω.toMeasure Λ`. -/
theorem windowCountENN_eq_toMeasure [MeasurableSpace S] {Λ : Set S} (hΛ : MeasurableSet Λ)
    (ω : PointConfig S) : windowCountENN Λ ω = ω.toMeasure Λ := (ω.toMeasure_apply hΛ).symm

/-- Measurability of `windowCount Λ` on bounded measurable windows. -/
@[fun_prop] theorem measurable_windowCount_of_isBounded [MeasurableSpace S] {Λ : Set S}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    Measurable (windowCount Λ : PointConfig S → ℕ) := measurable_ncard_inter_of_isBounded hΛb hΛm

/-- Measurability of `windowCountENN Λ` on bounded measurable windows. -/
@[fun_prop] theorem measurable_windowCountENN_of_isBounded [MeasurableSpace S] {Λ : Set S}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    Measurable (windowCountENN Λ : PointConfig S → ℝ≥0∞) :=
  (Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_encard_inter_of_isBounded hΛb hΛm)

/-- Measurability of `PointConfig.spliceFin W` for pairwise disjoint measurable windows `W`. -/
theorem measurable_spliceFin {ι : Type*} [Finite ι] [MeasurableSpace S] {W : ι → Set S}
    (hW : ∀ i, MeasurableSet (W i)) (hdisj : Pairwise (Disjoint on W)) :
    Measurable (PointConfig.spliceFin W) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  have hcnt : (fun f : ι → PointConfig S ↦ ((PointConfig.spliceFin W f).pts ∩ Λ).ncard) =
      fun f ↦ ∑ i : ι, ((f i).pts ∩ (W i ∩ Λ)).ncard := by
    ext f
    have hset : (PointConfig.spliceFin W f).pts ∩ Λ =
        ⋃ i ∈ (Finset.univ : Finset ι), (f i).pts ∩ (W i ∩ Λ) := by
      ext x; simp only [PointConfig.pts_spliceFin, mem_inter_iff, mem_iUnion, Finset.mem_univ]
      exact ⟨fun ⟨⟨i, hxf, hxW⟩, hxΛ⟩ ↦ ⟨i, trivial, hxf, hxW, hxΛ⟩,
        fun ⟨i, _, hxf, hxW, hxΛ⟩ ↦ ⟨⟨i, hxf, hxW⟩, hxΛ⟩⟩
    rw [hset]
    have hfin (i : ι) : ((f i).pts ∩ (W i ∩ Λ)).Finite :=
      (f i).finite_inter (hΛb.subset inter_subset_right)
    classical
    suffices ∀ s : Finset ι, (⋃ i ∈ s, (f i).pts ∩ (W i ∩ Λ)).ncard =
        ∑ i ∈ s, ((f i).pts ∩ (W i ∩ Λ)).ncard from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have ha_disj : Disjoint ((f a).pts ∩ (W a ∩ Λ)) (⋃ i ∈ s, (f i).pts ∩ (W i ∩ Λ)) :=
        disjoint_iUnion₂_right.mpr fun i hi ↦ (hdisj (by rintro rfl; exact has hi)).mono
          (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_left)
      rw [Finset.set_biUnion_insert,
        Set.ncard_union_eq ha_disj (hfin a) (s.finite_toSet.biUnion fun i _ ↦ hfin i),
        Finset.sum_insert has, ih]
  rw [hcnt]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_ncard_inter_of_isBounded
    (hΛb.subset inter_subset_right) ((hW i).inter hΛm)).comp (measurable_pi_apply i)

end WindowCount

/-- Measurability of `windowCount Λ` on any measurable set. -/
@[fun_prop] theorem measurable_windowCount {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {Λ : Set S} (hΛm : MeasurableSet Λ) :
    Measurable (windowCount Λ : PointConfig S → ℕ) := measurable_ncard_inter_pointConfig hΛm

/-- Measurability of `windowCountENN Λ` on any measurable set. -/
@[fun_prop] theorem measurable_windowCountENN {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {Λ : Set S} (hΛm : MeasurableSet Λ) :
    Measurable (windowCountENN Λ : PointConfig S → ℝ≥0∞) :=
  (Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_encard_inter_pointConfig hΛm)

end FiniteConfigBridge

private lemma smul_measure_ne_top {S : Type*} [MeasurableSpace S] (z : ℝ≥0) (ν : Measure S)
    {Λ : Set S} (hΛ_fin : ν Λ ≠ ∞) : (z • ν) Λ ≠ ∞ := by
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hΛ_fin

private lemma integral_exp_mul_ncard_of_isPRM {S : Type*} [Bornology S] [MeasurableSpace S]
    {P : Measure (PointConfig S)} {μ : Measure S}
    (hprm : IsPoissonRandomMeasure P PointConfig.toMeasure μ)
    (a : ℝ) {Λ : Set S} (hΛ : MeasurableSet Λ) (hfin : μ Λ ≠ ∞) :
    ∫ ω : PointConfig S, Real.exp (a * ((ω.pts ∩ Λ).ncard : ℝ)) ∂P =
      Real.exp (μ.real Λ * (Real.exp a - 1)) := by
  have h := hprm.integral_exp_neg_mul_measureReal (-a) hΛ hfin
  simp only [neg_neg, PointConfig.toMeasure_real_apply _ hΛ] at h; rw [h]; congr 1; ring

section PoissonMomentsAndFactorization
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
variable (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]

/-- Bochner integrability of `ω ↦ exp (a * (ω.pts ∩ Λ).ncard)` under `poissonConfigMeasure z ν`. -/
theorem integrable_exp_mul_windowCount_poissonConfigMeasure (a : ℝ) {Λ : Set S}
    (hΛ : MeasurableSet Λ) (hΛ_fin : ν Λ ≠ ∞) :
    Integrable (fun ω : PointConfig S ↦ Real.exp (a * ((ω.pts ∩ Λ).ncard : ℝ)))
      (poissonConfigMeasure z ν) := by
  simpa [PointConfig.toMeasure_real_apply _ hΛ, neg_neg] using
    (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).integrable_exp_neg_mul_measureReal
      (-a) hΛ (smul_measure_ne_top z ν hΛ_fin)

/-- All-sign Bochner MGF of `(ω.pts ∩ Λ).ncard` under `poissonConfigMeasure z ν`. -/
theorem integral_exp_mul_windowCount_poissonConfigMeasure (a : ℝ) {Λ : Set S}
    (hΛ : MeasurableSet Λ) (hΛ_fin : ν Λ ≠ ∞) :
    ∫ ω : PointConfig S, Real.exp (a * ((ω.pts ∩ Λ).ncard : ℝ)) ∂(poissonConfigMeasure z ν) =
      Real.exp ((z : ℝ) * ν.real Λ * (Real.exp a - 1)) := by
  rw [integral_exp_mul_ncard_of_isPRM (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν)
    a hΛ (smul_measure_ne_top z ν hΛ_fin), measureReal_def, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def]

/-- Bochner integrability of `ω ↦ exp (a * (ω.pts ∩ Λ).ncard)` under
`windowPoissonConfigMeasure z ν Λ`. -/
theorem integrable_exp_mul_windowCount_windowPoissonConfigMeasure (a : ℝ) {Λ : Set S}
    (hΛ : MeasurableSet Λ) (hΛ_fin : ν Λ ≠ ∞) :
    Integrable (fun ω : PointConfig S ↦ Real.exp (a * ((ω.pts ∩ Λ).ncard : ℝ)))
      (windowPoissonConfigMeasure z ν Λ) := by
  have hfin : ((z • ν).restrict Λ) Λ ≠ ∞ := by
    rw [Measure.restrict_apply hΛ, inter_self]; exact smul_measure_ne_top z ν hΛ_fin
  simpa [PointConfig.toMeasure_real_apply _ hΛ, neg_neg] using
    (isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure z ν hΛ)
      |>.integrable_exp_neg_mul_measureReal (-a) hΛ hfin

/-- **All-sign Bochner MGF of `(ω.pts ∩ Λ).ncard`** under `windowPoissonConfigMeasure z ν Λ`. -/
theorem integral_exp_mul_windowCount_windowPoissonConfigMeasure (a : ℝ) {Λ : Set S}
    (hΛ : MeasurableSet Λ) (hΛ_fin : ν Λ ≠ ∞) :
    ∫ ω : PointConfig S, Real.exp (a * ((ω.pts ∩ Λ).ncard : ℝ))
        ∂(windowPoissonConfigMeasure z ν Λ) =
      Real.exp ((z : ℝ) * ν.real Λ * (Real.exp a - 1)) := by
  have hfin : ((z • ν).restrict Λ) Λ ≠ ∞ := by
    rw [Measure.restrict_apply hΛ, inter_self]; exact smul_measure_ne_top z ν hΛ_fin
  rw [integral_exp_mul_ncard_of_isPRM
    (isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure z ν hΛ) a hΛ hfin,
    measureReal_def, Measure.restrict_apply hΛ, inter_self, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def]

/-- **All-sign Lebesgue (`ℝ≥0∞`) MGF of `(ω.pts ∩ Λ).ncard`** under
`windowPoissonConfigMeasure z ν Λ`. -/
theorem lintegral_exp_mul_windowCount_windowPoissonConfigMeasure (a : ℝ) {Λ : Set S}
    (hΛ : MeasurableSet Λ) (hΛ_fin : ν Λ ≠ ∞) :
    ∫⁻ ω : PointConfig S, ENNReal.ofReal (Real.exp (a * ((ω.pts ∩ Λ).ncard : ℝ)))
        ∂(windowPoissonConfigMeasure z ν Λ) =
      ENNReal.ofReal (Real.exp ((z : ℝ) * ν.real Λ * (Real.exp a - 1))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_windowCount_windowPoissonConfigMeasure z ν a hΛ hΛ_fin)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    integral_exp_mul_windowCount_windowPoissonConfigMeasure z ν a hΛ hΛ_fin]

/-- Mutual independence of window restrictions `ω ↦ ω.window (W i)` on pairwise disjoint
measurable windows `W : ι → Set S` under `poissonConfigMeasure z ν`. -/
theorem iIndepFun_window_poissonConfigMeasure {ι : Type*} {W : ι → Set S}
    (hW : ∀ i, MeasurableSet (W i)) (hdisj : Pairwise (Disjoint on W)) :
    iIndepFun (fun i (ω : PointConfig S) ↦ ω.window (W i)) (poissonConfigMeasure z ν) := by
  have hcomp := ((isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).iIndepFun_restrict
    hW hdisj).comp (fun _ ↦ PointConfig.ofMeasure) (fun _ ↦ PointConfig.measurable_ofMeasure)
  convert hcomp using 1; funext i ω
  simp only [Function.comp_apply, ← PointConfig.toMeasure_window ω (hW i),
    PointConfig.ofMeasure_toMeasure]

/-- **Finite disjoint window factorization** of `windowPoissonConfigMeasure z ν (⋃ i, W i)` into
`Measure.pi (fun i ↦ windowPoissonConfigMeasure z ν (W i))`. -/
theorem map_window_windowPoissonConfigMeasure_iUnion_eq_pi {ι : Type*} [Fintype ι]
    {W : ι → Set S} (hW : ∀ i, MeasurableSet (W i)) (hdisj : Pairwise (Disjoint on W)) :
    (windowPoissonConfigMeasure z ν (⋃ i, W i)).map
        (fun ω : PointConfig S ↦ fun i ↦ ω.window (W i)) =
      Measure.pi fun i ↦ windowPoissonConfigMeasure z ν (W i) := by
  have hUm : MeasurableSet (⋃ i, W i) := MeasurableSet.iUnion hW
  have hmap_m : Measurable (fun ω : PointConfig S ↦ fun i ↦ ω.window (W i)) :=
    Measurable.of_eval fun i ↦ measurable_window_of_measurableSet (hW i)
  rw [windowPoissonConfigMeasure_of_measurableSet z ν hUm,
    Measure.map_map hmap_m (measurable_window_of_measurableSet hUm),
    show (fun ω : PointConfig S ↦ fun i ↦ ω.window (W i)) ∘ PointConfig.window (⋃ i, W i) =
      fun ω i ↦ ω.window (W i) from funext fun ω ↦ funext fun i ↦ by
        simp [PointConfig.window_window, inter_eq_right.mpr (subset_iUnion W i)],
    (iIndepFun_window_poissonConfigMeasure z ν hW hdisj).map_fun_eq_pi_map fun i ↦
      (measurable_window_of_measurableSet (hW i)).aemeasurable]
  congr 1; funext i; exact (windowPoissonConfigMeasure_of_measurableSet z ν (hW i)).symm

/-- Reconstructing `windowPoissonConfigMeasure z ν (⋃ i, W i)` from `Measure.pi` along
`PointConfig.spliceFin W`. -/
theorem map_spliceFin_pi_windowPoissonConfigMeasure {ι : Type*} [Fintype ι]
    {W : ι → Set S} (hW : ∀ i, MeasurableSet (W i)) (hdisj : Pairwise (Disjoint on W)) :
    (Measure.pi fun i ↦ windowPoissonConfigMeasure z ν (W i)).map (PointConfig.spliceFin W) =
      windowPoissonConfigMeasure z ν (⋃ i, W i) := by
  have hUm : MeasurableSet (⋃ i, W i) := MeasurableSet.iUnion hW
  have hmeas_win : Measurable (fun ω : PointConfig S ↦ fun i ↦ ω.window (W i)) :=
    Measurable.of_eval fun i ↦ measurable_window_of_measurableSet (hW i)
  rw [← map_window_windowPoissonConfigMeasure_iUnion_eq_pi z ν hW hdisj,
    Measure.map_map (measurable_spliceFin hW hdisj) hmeas_win,
    show PointConfig.spliceFin W ∘ (fun ω : PointConfig S ↦ fun i ↦ ω.window (W i)) =
      PointConfig.window (⋃ i, W i) from funext (PointConfig.spliceFin_window W),
    windowPoissonConfigMeasure_of_measurableSet z ν hUm,
    Measure.map_map (measurable_window_of_measurableSet hUm)
      (measurable_window_of_measurableSet hUm),
    show PointConfig.window (⋃ i, W i) ∘ PointConfig.window (⋃ i, W i) =
      PointConfig.window (⋃ i, W i) from funext fun ω ↦ by simp [PointConfig.window_window]]

/-- Bochner product-of-integrals factorization under `windowPoissonConfigMeasure`. -/
theorem integral_prod_windowPoissonConfigMeasure_iUnion {ι : Type*} [Fintype ι]
    {W : ι → Set S} (hW : ∀ i, MeasurableSet (W i)) (hdisj : Pairwise (Disjoint on W))
    {f : ι → PointConfig S → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) (windowPoissonConfigMeasure z ν (W i))) :
    ∫ ω : PointConfig S, (∏ i, f i (ω.window (W i)))
        ∂(windowPoissonConfigMeasure z ν (⋃ i, W i)) =
      ∏ i, ∫ ω : PointConfig S, f i ω ∂(windowPoissonConfigMeasure z ν (W i)) := by
  have hmap_m : Measurable (fun ω : PointConfig S ↦ fun i ↦ ω.window (W i)) :=
    Measurable.of_eval fun i ↦ measurable_window_of_measurableSet (hW i)
  have hfact := map_window_windowPoissonConfigMeasure_iUnion_eq_pi z ν hW hdisj
  have hpi_meas : AEStronglyMeasurable (fun g : ι → PointConfig S ↦ ∏ i, f i (g i))
      ((windowPoissonConfigMeasure z ν (⋃ i, W i)).map fun ω i ↦ ω.window (W i)) := by
    rw [hfact]
    exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
      (hf i).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  rw [← integral_map hmap_m.aemeasurable hpi_meas, hfact, integral_fintype_prod_eq_prod]

end PoissonMomentsAndFactorization

section EntropyBridge
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Invariance of Kullback–Leibler divergence under the Giry embedding `PointConfig.toMeasure`. -/
theorem klDiv_map_toMeasure (μ ν : Measure (PointConfig S))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map PointConfig.toMeasure) (ν.map PointConfig.toMeasure) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν PointConfig.measurable_toMeasure) ?_
  have hle := klDiv_map_le (μ.map PointConfig.toMeasure) (ν.map PointConfig.toMeasure)
    PointConfig.measurable_ofMeasure
  rw [Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure,
    Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure,
    show PointConfig.ofMeasure ∘ (PointConfig.toMeasure (S := S)) = id from
      funext PointConfig.ofMeasure_toMeasure, Measure.map_id, Measure.map_id] at hle
  exact hle

/-- Agreement of window `klDiv` on `PointConfig S` and `windowRelativeEntropy` on Giry laws. -/
theorem klDiv_map_window_eq_windowRelativeEntropy (P Q : Measure (PointConfig S))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {Λ : Set S} (hΛ : MeasurableSet Λ) :
    klDiv (P.map (PointConfig.window Λ)) (Q.map (PointConfig.window Λ)) =
      windowRelativeEntropy Λ (P.map PointConfig.toMeasure) (Q.map PointConfig.toMeasure) := by
  rw [← klDiv_map_toMeasure,
    Measure.map_map PointConfig.measurable_toMeasure (measurable_window_of_measurableSet hΛ),
    Measure.map_map PointConfig.measurable_toMeasure (measurable_window_of_measurableSet hΛ),
    show PointConfig.toMeasure ∘ PointConfig.window Λ =
      (fun μ : Measure S ↦ μ.restrict Λ) ∘ PointConfig.toMeasure from
      funext fun ω ↦ ω.toMeasure_window hΛ,
    ← Measure.map_map (Measure.measurable_restrict hΛ) PointConfig.measurable_toMeasure,
    ← Measure.map_map (Measure.measurable_restrict hΛ) PointConfig.measurable_toMeasure,
    windowRelativeEntropy_def]

/-- Exact `klDiv` ↔ `windowRelativeEntropy` bridge against `windowPoissonConfigMeasure z ν Λ`. -/
theorem klDiv_map_window_windowPoissonConfigMeasure (z : ℝ≥0) (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (P : Measure (PointConfig S)) [IsFiniteMeasure P] {Λ : Set S} (hΛ : MeasurableSet Λ) :
    klDiv (P.map (PointConfig.window Λ)) (windowPoissonConfigMeasure z ν Λ) =
      windowRelativeEntropy Λ (P.map PointConfig.toMeasure) (z • ν).poissonLaw := by
  rw [windowPoissonConfigMeasure_of_measurableSet z ν hΛ,
    klDiv_map_window_eq_windowRelativeEntropy P (poissonConfigMeasure z ν) hΛ,
    map_toMeasure_poissonConfigMeasure]

/-- Specialization at `z = 1` against `windowPoissonConfigMeasure 1 ν Λ`. -/
theorem klDiv_map_window_windowPoissonConfigMeasure_one (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (P : Measure (PointConfig S)) [IsFiniteMeasure P] {Λ : Set S} (hΛ : MeasurableSet Λ) :
    klDiv (P.map (PointConfig.window Λ)) (windowPoissonConfigMeasure 1 ν Λ) =
      windowRelativeEntropy Λ (P.map PointConfig.toMeasure) ν.poissonLaw := by
  rw [klDiv_map_window_windowPoissonConfigMeasure 1 ν P hΛ, Measure.poissonLaw_one_smul]

end EntropyBridge

/-! ### 5. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Exact intensity of `poissonConfigMeasure z volume` on `halfOpenUnitCube d` (`[NeZero d]`). -/
theorem lintegral_encard_halfOpenUnitCube_poissonConfigMeasure {d : ℕ} [NeZero d] (z : ℝ≥0) :
    ∫⁻ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
        ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞)
        ∂(poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))) = (z : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace (NeZero.ne d)
  have hm := measurableSet_halfOpenUnitCube d
  calc ∫⁻ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
          ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂(poissonConfigMeasure z volume)
      = ∫⁻ ω, ω.toMeasure (halfOpenUnitCube d) ∂(poissonConfigMeasure z volume) :=
        lintegral_congr fun ω ↦ (ω.toMeasure_apply hm).symm
    _ = ∫⁻ μ, μ (halfOpenUnitCube d) ∂((poissonConfigMeasure z volume).map PointConfig.toMeasure) :=
        (lintegral_map (Measure.measurable_coe hm) PointConfig.measurable_toMeasure).symm
    _ = ((z • (volume : Measure (EuclideanSpace ℝ (Fin d)))).poissonLaw.join)
          (halfOpenUnitCube d) := by
        rw [map_toMeasure_poissonConfigMeasure, Measure.join_apply hm]
    _ = (z : ℝ≥0∞) := by
        rw [Measure.join_poissonLaw, smul_apply, ENNReal.smul_def, smul_eq_mul,
          volume_halfOpenUnitCube, mul_one]

/-- Positive witness: `poissonConfigMeasure 1 volume` on `ℝ¹` is stationary with intensity `1`. -/
theorem exists_isStationaryConfigLaw_euclidean :
    ∃ P : Measure (PointConfig (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ IsStationaryConfigLaw P ∧
        ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube 1).encard : ℝ≥0∞) ∂P = 1 :=
  ⟨poissonConfigMeasure 1 (volume : Measure (EuclideanSpace ℝ (Fin 1))), inferInstance,
    isStationaryConfigLaw_poissonConfigMeasure_volume 1 1, by
      simpa using lintegral_encard_halfOpenUnitCube_poissonConfigMeasure (d := 1) 1⟩

/-- Negative witness: `Measure.dirac (PointConfig.singleton 0)` on `ℝ¹` is not stationary. -/
theorem not_isStationaryConfigLaw_dirac_singleton_zero :
    ¬ IsStationaryConfigLaw
      (Measure.dirac (PointConfig.singleton (0 : EuclideanSpace ℝ (Fin 1)))) := by
  intro hstat; let v : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ 1
  have hv_ne : (-v : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h ↦ by
    simpa [v] using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
  have hv := isStationaryConfigLaw_iff.mp hstat v
  rw [Measure.map_dirac' (PointConfig.measurable_shift v), PointConfig.shift_singleton,
    zero_sub] at hv
  let E : Set (PointConfig (EuclideanSpace ℝ (Fin 1))) := {ω | ω.pts ∩ {0} = ∅}
  have hE : MeasurableSet E := measurableSet_pts_inter_eq_empty (measurableSet_singleton 0)
  have heval := congrArg (fun M : Measure _ ↦ M E) hv
  rw [Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE,
    indicator_of_mem (by simp [E, inter_singleton_eq_empty, hv_ne.symm]),
    indicator_of_notMem (by simp [E])] at heval
  exact one_ne_zero heval

/-- Non-tautology witness: there exists a non-stationary probability law on `PointConfig ℝ¹`. -/
theorem exists_not_isStationaryConfigLaw_euclidean :
    ∃ P : Measure (PointConfig (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ ¬ IsStationaryConfigLaw P :=
  ⟨Measure.dirac (PointConfig.singleton 0), inferInstance,
    not_isStationaryConfigLaw_dirac_singleton_zero⟩

end Witnesses

end ProbabilityTheory
