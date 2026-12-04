module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Segregated Strongly Competing Systems on the Planar Unit Disk

Foundational definitions and structural lemmas for limiting segregated configurations of $k$
strongly competing species on the planar open unit disk $D = \{z \in \mathbb{C} \mid \|z\| < 1\}$:
admissible boundary data (`IsAdmissibleSegregationDatum`, `alternatingSegregationDatum`),
continuous boundary traces (`HasUnitDiskTrace`), weak subharmonicity and superharmonicity
(`IsWeakSubharmonicDisk`, `IsWeakSuperharmonicDisk`), segregated Sobolev densities and competing
limits (`IsSegregatedDensity`, `IsCompetingLimit`), pointwise nodal geometry (`nodalRegion`,
`totalDensity`, `multiplicity`, `multiplePoints`, `multiplicityIndex`, `interface`), and the
concrete two-species semicircle witness `twoSpeciesSinDatum`.

## Main declarations

* `SegregatedSystem.unitDiskOpens`, `SegregatedSystem.coe_unitDiskOpens`,
  `SegregatedSystem.nextAngle`.
* `SegregatedSystem.IsAdmissibleSegregationDatum`,
  `SegregatedSystem.continuousOn_of_isAdmissibleSegregationDatum`,
  `SegregatedSystem.sum_eq_zero_iff`,
  `SegregatedSystem.card_zeros_sum_eq`, `SegregatedSystem.alternatingSegregationDatum`,
  `SegregatedSystem.exists_lipschitzOnWith_alternatingSegregationDatum`,
  `SegregatedSystem.alternatingSegregationDatum_eq_zero_iff`,
  `SegregatedSystem.zeros_alternatingSegregationDatum_eq`,
  `SegregatedSystem.sign_mul_alternatingSegregationDatum_pos_of_mem_Ioo`.
* `SegregatedSystem.HasUnitDiskTrace`, `SegregatedSystem.hasUnitDiskTrace_of_continuousOn`,
  `SegregatedSystem.sub_mem_w1p0Submodule_of_hasUnitDiskTrace`,
  `SegregatedSystem.IsWeakSubharmonicDisk`, `SegregatedSystem.IsWeakSuperharmonicDisk`,
  `SegregatedSystem.isWeakSuperharmonicDisk_neg_iff`, `SegregatedSystem.isWeakSubharmonicDisk_sum`.
* `SegregatedSystem.IsSegregatedDensity`, `SegregatedSystem.IsCompetingLimit`.
* `SegregatedSystem.nodalRegion`, `SegregatedSystem.totalDensity`, `SegregatedSystem.multiplicity`,
  `SegregatedSystem.multiplePoints`, `SegregatedSystem.multiplicityIndex`,
  `SegregatedSystem.interface`, `SegregatedSystem.multiplicity_le`,
  `SegregatedSystem.isOpen_nodalRegion`, `SegregatedSystem.multiplicity_eq_card_mem_closure`,
  `SegregatedSystem.multiplicity_eq_one_of_mem_nodalRegion`,
  `SegregatedSystem.multiplePoints_sphere_subset_zeros`,
  `SegregatedSystem.finite_multiplePoints_sphere`,
  `SegregatedSystem.finite_multiplePoints`.
* `SegregatedSystem.twoSpeciesSinDatum`,
  `SegregatedSystem.isAdmissibleSegregationDatum_twoSpeciesSinDatum`,
  `SegregatedSystem.exists_isSegregatedDensity_twoSpeciesSinDatum`,
  `SegregatedSystem.zero_mem_interface_twoSpeciesSinDatum`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace SegregatedSystem

/-! ### 1. Open Planar Unit Disk -/

/-- The open planar unit disk `{z ∈ ℂ | ‖z‖ < 1}` bundled as an element of `Opens ℂ`. -/
def unitDiskOpens : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitDiskOpens_def : unitDiskOpens = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := rfl

@[simp, grind =] theorem coe_unitDiskOpens : (unitDiskOpens : Set ℂ) = Metric.ball 0 1 := rfl

@[simp, grind =]
theorem mem_unitDiskOpens_iff {z : ℂ} : z ∈ unitDiskOpens ↔ z ∈ Metric.ball 0 1 := Iff.rfl

/-! ### 2. Admissible Segregation Boundary Data and Alternating Sums -/

/-- Next angle after `θ i` in cyclic counterclockwise order across a period of `2π`. -/
def nextAngle {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : (i : ℕ) + 1 < k then θ ⟨(i : ℕ) + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi

theorem nextAngle_def {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : nextAngle θ i =
    if h : (i : ℕ) + 1 < k then θ ⟨(i : ℕ) + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi := rfl

@[simp, grind =] theorem nextAngle_of_lt {k : ℕ} (θ : Fin k → ℝ) {i : Fin k}
    (h : (i : ℕ) + 1 < k) : nextAngle θ i = θ ⟨(i : ℕ) + 1, h⟩ := by simp [nextAngle, h]

@[simp, grind =] theorem nextAngle_of_not_lt {k : ℕ} (θ : Fin k → ℝ) {i : Fin k}
    (h : ¬ ((i : ℕ) + 1 < k)) : nextAngle θ i = θ ⟨0, by omega⟩ + 2 * Real.pi := by
  simp [nextAngle, h]

/-- If `θ : Fin k → ℝ` is strictly monotone in `[θ₀, θ₀ + 2π)`, then `θ i < nextAngle θ i`. -/
theorem lt_nextAngle {k : ℕ} {θ₀ : ℝ} {θ : Fin k → ℝ} (hmono : StrictMono θ)
    (hIco : ∀ i, θ i ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) (i : Fin k) : θ i < nextAngle θ i := by
  rw [nextAngle_def]; split_ifs with h
  · exact hmono (Nat.lt_succ_self (i : ℕ))
  · linarith [(hIco i).2, (hIco ⟨0, by omega⟩).1]

/-- If `θ : Fin k → ℝ` is strictly monotone in `[θ₀, θ₀ + 2π)`, then `nextAngle θ i - θ i ≤ 2π`. -/
theorem nextAngle_sub_le_two_pi {k : ℕ} {θ₀ : ℝ} {θ : Fin k → ℝ} (hmono : StrictMono θ)
    (hIco : ∀ i, θ i ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) (i : Fin k) :
    nextAngle θ i - θ i ≤ 2 * Real.pi := by
  rw [nextAngle_def]; split_ifs with h
  · linarith [(hIco i).1, (hIco ⟨(i : ℕ) + 1, h⟩).2]
  · linarith [show θ ⟨0, by omega⟩ ≤ θ i from hmono.monotone (Nat.zero_le (i : ℕ))]

/-- Admissible boundary datum `Φ : Fin k → ℂ → ℝ` on `Metric.sphere 0 1` for the `k`-species strong
competition system: `1 ≤ k`, Lipschitz and nonnegative components on `Metric.sphere 0 1`, pairwise
disjoint supports (`Φ i z * Φ j z = 0` for `i ≠ j`), and counterclockwise open-arc positivity sets
partitioning `Metric.sphere 0 1` up to `k` endpoint angles in `[θ₀, θ₀ + 2π)`. -/
def IsAdmissibleSegregationDatum (k : ℕ) (Φ : Fin k → ℂ → ℝ) : Prop :=
  1 ≤ k ∧ (∀ i : Fin k, ∃ C : NNReal, LipschitzOnWith C (Φ i) (Metric.sphere 0 1)) ∧
  (∀ i : Fin k, ∀ z ∈ Metric.sphere 0 1, 0 ≤ Φ i z) ∧
  (∀ i j : Fin k, i ≠ j → ∀ z ∈ Metric.sphere 0 1, Φ i z * Φ j z = 0) ∧
  ∃ (θ₀ : ℝ) (θ : Fin k → ℝ), StrictMono θ ∧
    (∀ i : Fin k, θ i ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) ∧
    ∀ i : Fin k, {z ∈ Metric.sphere 0 1 | 0 < Φ i z} = circleMap 0 1 '' Set.Ioo (θ i)
      (if h : (i : ℕ) + 1 < k then θ ⟨(i : ℕ) + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi)

theorem isAdmissibleSegregationDatum_def (k : ℕ) (Φ : Fin k → ℂ → ℝ) :
    IsAdmissibleSegregationDatum k Φ =
      (1 ≤ k ∧ (∀ i : Fin k, ∃ C : NNReal, LipschitzOnWith C (Φ i) (Metric.sphere 0 1)) ∧
      (∀ i : Fin k, ∀ z ∈ Metric.sphere 0 1, 0 ≤ Φ i z) ∧
      (∀ i j : Fin k, i ≠ j → ∀ z ∈ Metric.sphere 0 1, Φ i z * Φ j z = 0) ∧
      ∃ (θ₀ : ℝ) (θ : Fin k → ℝ), StrictMono θ ∧
        (∀ i : Fin k, θ i ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) ∧
        ∀ i : Fin k, {z ∈ Metric.sphere 0 1 | 0 < Φ i z} = circleMap 0 1 '' Set.Ioo (θ i)
          (if h : (i : ℕ) + 1 < k then θ ⟨(i : ℕ) + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi)) :=
  rfl

@[simp, grind =] theorem isAdmissibleSegregationDatum_iff (k : ℕ) (Φ : Fin k → ℂ → ℝ) :
    IsAdmissibleSegregationDatum k Φ ↔
      1 ≤ k ∧ (∀ i : Fin k, ∃ C : NNReal, LipschitzOnWith C (Φ i) (Metric.sphere 0 1)) ∧
      (∀ i : Fin k, ∀ z ∈ Metric.sphere 0 1, 0 ≤ Φ i z) ∧
      (∀ i j : Fin k, i ≠ j → ∀ z ∈ Metric.sphere 0 1, Φ i z * Φ j z = 0) ∧
      ∃ (θ₀ : ℝ) (θ : Fin k → ℝ), StrictMono θ ∧
        (∀ i : Fin k, θ i ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) ∧
        ∀ i : Fin k, {z ∈ Metric.sphere 0 1 | 0 < Φ i z} = circleMap 0 1 '' Set.Ioo (θ i)
          (if h : (i : ℕ) + 1 < k then θ ⟨(i : ℕ) + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi) :=
  Iff.rfl

/-- Number-of-species positivity `1 ≤ k` for an admissible segregation datum. -/
theorem IsAdmissibleSegregationDatum.one_le {k : ℕ} {Φ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) : 1 ≤ k := hΦ.1

/-- Lipschitz regularity of `Φ i` on `Metric.sphere 0 1`. -/
theorem IsAdmissibleSegregationDatum.exists_lipschitzOnWith {k : ℕ} {Φ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) (i : Fin k) :
    ∃ C : NNReal, LipschitzOnWith C (Φ i) (Metric.sphere 0 1) := hΦ.2.1 i

/-- Nonnegativity of `Φ i` on `Metric.sphere 0 1`. -/
theorem IsAdmissibleSegregationDatum.nonneg {k : ℕ} {Φ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) (i : Fin k) {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    0 ≤ Φ i z := hΦ.2.2.1 i z hz

/-- Pairwise disjointness `Φ i z * Φ j z = 0` on `Metric.sphere 0 1` for `i ≠ j`. -/
theorem IsAdmissibleSegregationDatum.mul_eq_zero {k : ℕ} {Φ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) {i j : Fin k} (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ Metric.sphere 0 1) : Φ i z * Φ j z = 0 := hΦ.2.2.2.1 i j hij z hz

/-- Counterclockwise angle partition witness `(θ₀, θ)` written with `nextAngle θ i`. -/
theorem IsAdmissibleSegregationDatum.exists_angles {k : ℕ} {Φ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) :
    ∃ (θ₀ : ℝ) (θ : Fin k → ℝ), StrictMono θ ∧
      (∀ i : Fin k, θ i ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) ∧
      ∀ i : Fin k, {z ∈ Metric.sphere 0 1 | 0 < Φ i z} =
        circleMap 0 1 '' Set.Ioo (θ i) (nextAngle θ i) := hΦ.2.2.2.2

/-- Admissibility depends only on the values of `Φ` along `Metric.sphere 0 1`. -/
theorem IsAdmissibleSegregationDatum.congr_sphere {k : ℕ} {Φ Ψ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) (heq : ∀ i, Set.EqOn (Φ i) (Ψ i) (Metric.sphere 0 1)) :
    IsAdmissibleSegregationDatum k Ψ := by
  rcases hΦ with ⟨hk, hlip, hnn, hmul, θ₀, θ, hmono, hIco, harc⟩
  refine ⟨hk, fun i ↦ ?_, fun i z hz ↦ heq i hz ▸ hnn i z hz,
    fun i j hij z hz ↦ by rw [← heq i hz, ← heq j hz]; exact hmul i j hij z hz,
    θ₀, θ, hmono, hIco, fun i ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hlip i
    exact ⟨C, fun x hx y hy ↦ by rw [← heq i hx, ← heq i hy]; exact hC hx hy⟩
  · rw [← harc i]; ext z
    exact ⟨fun ⟨hz, hp⟩ ↦ ⟨hz, by rwa [heq i hz]⟩, fun ⟨hz, hp⟩ ↦ ⟨hz, by rwa [← heq i hz]⟩⟩

/-- Every component of an admissible segregation datum is continuous on the unit circle. -/
theorem continuousOn_of_isAdmissibleSegregationDatum {k : ℕ} {Φ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) (i : Fin k) : ContinuousOn (Φ i) (Metric.sphere 0 1) :=
  let ⟨_, hC⟩ := hΦ.exists_lipschitzOnWith i; hC.continuousOn

/-- On `Metric.sphere 0 1`, `∑ i, Φ i z = 0` holds iff every `Φ i z = 0`. -/
theorem sum_eq_zero_iff {k : ℕ} {Φ : Fin k → ℂ → ℝ} (hΦ : IsAdmissibleSegregationDatum k Φ)
    {z : ℂ} (hz : z ∈ Metric.sphere 0 1) : ∑ i : Fin k, Φ i z = 0 ↔ ∀ i : Fin k, Φ i z = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hΦ.nonneg i hz]; simp

private lemma image_circleMap_zero_one_Ico (a : ℝ) :
    circleMap 0 1 '' Set.Ico a (a + 2 * Real.pi) = Metric.sphere 0 1 := by
  ext z; refine ⟨fun ⟨t, _, ht⟩ ↦ ht ▸ circleMap_mem_sphere 0 zero_le_one t, fun hz ↦ ?_⟩
  obtain ⟨s, hs⟩ := Complex.range_exp_mul_I.symm.subset hz
  obtain ⟨t, ht_mem, hts⟩ := (periodic_circleMap 0 1).exists_mem_Ico Real.two_pi_pos s a
  exact ⟨t, ht_mem, hts.symm.trans (by simpa [circleMap] using hs)⟩

private lemma zeros_sum_eq_range_angles {k : ℕ} {Φ : Fin k → ℂ → ℝ} (hk : 1 ≤ k)
    (hnn : ∀ i : Fin k, ∀ z ∈ Metric.sphere 0 1, 0 ≤ Φ i z) {θ₀ : ℝ} {θ : Fin k → ℝ}
    (hmono : StrictMono θ) (hIco : ∀ i : Fin k, θ i ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi))
    (harc : ∀ i : Fin k, {z ∈ Metric.sphere 0 1 | 0 < Φ i z} =
      circleMap 0 1 '' Set.Ioo (θ i) (nextAngle θ i)) :
    {z ∈ Metric.sphere 0 1 | ∑ i : Fin k, Φ i z = 0} =
      Set.range fun i : Fin k ↦ circleMap 0 1 (θ i) := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let a : ℝ := θ i₀
  have ha_le : ∀ i : Fin k, a ≤ θ i := fun i ↦ hmono.monotone (Nat.zero_le (i : ℕ))
  have hθ_lt : ∀ i : Fin k, θ i < a + 2 * Real.pi := fun i ↦ by linarith [(hIco i).2, (hIco i₀).1]
  have hθ_mem : ∀ i : Fin k, θ i ∈ Set.Ico a (a + 2 * Real.pi) := fun i ↦ ⟨ha_le i, hθ_lt i⟩
  have hIoo_sub : ∀ j : Fin k, Set.Ioo (θ j) (nextAngle θ j) ⊆ Set.Ico a (a + 2 * Real.pi) := by
    intro j t ht; refine ⟨(ha_le j).trans ht.1.le, ?_⟩
    rw [nextAngle_def] at ht; split_ifs at ht with hj
    · exact ht.2.trans (hθ_lt ⟨(j : ℕ) + 1, hj⟩)
    · exact ht.2
  have hinj : Set.InjOn (circleMap 0 1) (Set.Ico a (a + 2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_range]; refine ⟨?_, ?_⟩
  · rintro ⟨hz_sph, hsum0⟩
    have hall0 : ∀ j : Fin k, Φ j z = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hnn m z hz_sph).mp hsum0 j (Finset.mem_univ j)
    rw [← image_circleMap_zero_one_Ico a] at hz_sph; rcases hz_sph with ⟨t, ht_mem, rfl⟩
    let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ θ j ≤ t
    have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_mem.1⟩⟩
    let j := S.max' hS_ne
    have hj_le : θ j ≤ t := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have ht_lt_next : t < nextAngle θ j := by
      rw [nextAngle_def]; split_ifs with hj_lt
      · by_contra! hge
        exact Nat.not_succ_le_self (j : ℕ)
          (S.le_max' ⟨(j : ℕ) + 1, hj_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
      · exact ht_mem.2
    rcases eq_or_lt_of_le hj_le with heq | hgt
    · exact ⟨j, congrArg (circleMap 0 1) heq⟩
    · have hz_pos : circleMap 0 1 t ∈ {w ∈ Metric.sphere 0 1 | 0 < Φ j w} := by
        rw [harc j]; exact ⟨t, ⟨hgt, ht_lt_next⟩, rfl⟩
      linarith [hall0 j, hz_pos.2]
  · rintro ⟨i, rfl⟩
    have hz_sph : circleMap 0 1 (θ i) ∈ Metric.sphere (0 : ℂ) 1 :=
      circleMap_mem_sphere 0 zero_le_one (θ i)
    refine ⟨hz_sph, Finset.sum_eq_zero fun j _ ↦ ?_⟩; by_contra hne
    have hpos : 0 < Φ j (circleMap 0 1 (θ i)) := lt_of_le_of_ne (hnn j _ hz_sph) (Ne.symm hne)
    have hmem_arc : circleMap 0 1 (θ i) ∈ circleMap 0 1 '' Set.Ioo (θ j) (nextAngle θ j) := by
      rw [← harc j]; exact ⟨hz_sph, hpos⟩
    rcases hmem_arc with ⟨t, ht_Ioo, ht_eq⟩
    rw [hinj (hIoo_sub j ht_Ioo) (hθ_mem i) ht_eq] at ht_Ioo
    have hji : j < i := hmono.lt_iff_lt.mp ht_Ioo.1
    have hj_lt : (j : ℕ) + 1 < k := by omega
    rw [nextAngle_of_lt θ hj_lt] at ht_Ioo
    exact not_lt_of_ge (hmono.monotone (Nat.succ_le_of_lt hji)) ht_Ioo.2

/-- The boundary zero locus `{z ∈ Metric.sphere 0 1 | ∑ i, Φ i z = 0}` is finite. -/
theorem finite_zeros_sum_of_isAdmissibleSegregationDatum {k : ℕ} {Φ : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ) :
    {z ∈ Metric.sphere 0 1 | ∑ i : Fin k, Φ i z = 0}.Finite := by
  obtain ⟨θ₀, θ, hmono, hIco, harc⟩ := hΦ.exists_angles
  rw [zeros_sum_eq_range_angles hΦ.one_le (fun i z hz ↦ hΦ.nonneg i hz) hmono hIco harc]
  exact Set.finite_range _

/-- For an admissible segregation datum `Φ : Fin k → ℂ → ℝ`, `∑ i, Φ i` vanishes at exactly `k`
points of `Metric.sphere 0 1`. -/
theorem card_zeros_sum_eq {k : ℕ} {Φ : Fin k → ℂ → ℝ} (hΦ : IsAdmissibleSegregationDatum k Φ) :
    Set.ncard {z ∈ Metric.sphere 0 1 | ∑ i : Fin k, Φ i z = 0} = k := by
  obtain ⟨θ₀, θ, hmono, hIco, harc⟩ := hΦ.exists_angles
  have hk : 1 ≤ k := hΦ.one_le
  rw [zeros_sum_eq_range_angles hk (fun i z hz ↦ hΦ.nonneg i hz) hmono hIco harc]
  let i₀ : Fin k := ⟨0, by omega⟩
  let a : ℝ := θ i₀
  have hθ_mem : ∀ i : Fin k, θ i ∈ Set.Ico a (a + 2 * Real.pi) := fun i ↦
    ⟨hmono.monotone (Nat.zero_le (i : ℕ)), by linarith [(hIco i).2, (hIco i₀).1]⟩
  have hinj_circle : Set.InjOn (circleMap 0 1) (Set.Ico a (a + 2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
  have hinj : Function.Injective (fun i : Fin k ↦ circleMap 0 1 (θ i)) := fun i j hij ↦
    hmono.injective (hinj_circle (hθ_mem i) (hθ_mem j) hij)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Alternating boundary datum `Φᵃ(z) = ∑_{j=0}^{2s-1} (-1)^(j + 1) Φ_j(z)` for `2 * s` species. -/
def alternatingSegregationDatum {s : ℕ} (Φ : Fin (2 * s) → ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ j : Fin (2 * s), (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j z

theorem alternatingSegregationDatum_def {s : ℕ} (Φ : Fin (2 * s) → ℂ → ℝ) :
    alternatingSegregationDatum Φ =
      fun z ↦ ∑ j : Fin (2 * s), (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j z := rfl

theorem alternatingSegregationDatum_apply {s : ℕ} (Φ : Fin (2 * s) → ℂ → ℝ) (z : ℂ) :
    alternatingSegregationDatum Φ z = ∑ j : Fin (2 * s), (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j z := rfl

/-- If every `Φ j` is Lipschitz on `Metric.sphere 0 1`, then `alternatingSegregationDatum Φ` is
Lipschitz on `Metric.sphere 0 1`. -/
theorem exists_lipschitzOnWith_alternatingSegregationDatum {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hlip : ∀ j : Fin (2 * s), ∃ C : NNReal, LipschitzOnWith C (Φ j) (Metric.sphere 0 1)) :
    ∃ C : NNReal, LipschitzOnWith C (alternatingSegregationDatum Φ) (Metric.sphere 0 1) := by
  choose C hC using hlip
  refine ⟨∑ j : Fin (2 * s), C j, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [alternatingSegregationDatum_apply, alternatingSegregationDatum_apply, Real.dist_eq,
    ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin (2 * s), ((-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j x - (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j y)|
        ≤ ∑ j : Fin (2 * s),
            |(-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j x - (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (2 * s), dist (Φ j x) (Φ j y) := Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.dist_eq]
    _ ≤ ∑ j : Fin (2 * s), (C j : ℝ) * dist x y :=
      Finset.sum_le_sum fun j _ ↦ (hC j).dist_le_mul x hx y hy
    _ = (↑(∑ j : Fin (2 * s), C j) : ℝ) * dist x y := by rw [NNReal.coe_sum, Finset.sum_mul]

/-- Lipschitzness of `alternatingSegregationDatum Φ` for an admissible segregation datum. -/
theorem IsAdmissibleSegregationDatum.exists_lipschitzOnWith_alternatingSegregationDatum {s : ℕ}
    {Φ : Fin (2 * s) → ℂ → ℝ} (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) :
    ∃ C : NNReal, LipschitzOnWith C (alternatingSegregationDatum Φ) (Metric.sphere 0 1) :=
  SegregatedSystem.exists_lipschitzOnWith_alternatingSegregationDatum hΦ.exists_lipschitzOnWith

/-- Continuity of `alternatingSegregationDatum Φ` on `Metric.sphere 0 1`. -/
theorem continuousOn_alternatingSegregationDatum {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) :
    ContinuousOn (alternatingSegregationDatum Φ) (Metric.sphere 0 1) :=
  let ⟨_, hC⟩ := hΦ.exists_lipschitzOnWith_alternatingSegregationDatum; hC.continuousOn

/-- On `Metric.sphere 0 1`, `|alternatingSegregationDatum Φ z| = ∑ j, Φ j z`. -/
theorem abs_alternatingSegregationDatum_eq_sum {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    |alternatingSegregationDatum Φ z| = ∑ j : Fin (2 * s), Φ j z := by
  by_cases hall : ∀ j : Fin (2 * s), Φ j z = 0
  · simp [alternatingSegregationDatum_apply, hall]
  · push Not at hall; rcases hall with ⟨j₀, hj₀⟩
    have hzero : ∀ j : Fin (2 * s), j ≠ j₀ → Φ j z = 0 := fun j hj ↦
      (mul_eq_zero.mp (hΦ.mul_eq_zero hj hz)).resolve_right hj₀
    rw [alternatingSegregationDatum_apply,
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hzero j hj]) (by simp),
      Finset.sum_eq_single j₀ (fun j _ hj ↦ hzero j hj) (by simp),
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hΦ.nonneg j₀ hz)]

/-- On `Metric.sphere 0 1`, `alternatingSegregationDatum Φ z = 0 ↔ ∑ j, Φ j z = 0`. -/
theorem alternatingSegregationDatum_eq_zero_iff {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    alternatingSegregationDatum Φ z = 0 ↔ ∑ j : Fin (2 * s), Φ j z = 0 := by
  rw [← abs_eq_zero, abs_alternatingSegregationDatum_eq_sum hΦ hz]

/-- On `Metric.sphere 0 1`, the zero set of `alternatingSegregationDatum Φ` equals that of
`∑ j, Φ j`. -/
theorem zeros_alternatingSegregationDatum_eq {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) :
    {z ∈ Metric.sphere 0 1 | alternatingSegregationDatum Φ z = 0} =
      {z ∈ Metric.sphere 0 1 | ∑ j : Fin (2 * s), Φ j z = 0} := by
  ext z; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hz ↦ alternatingSegregationDatum_eq_zero_iff hΦ hz

/-- Along the `j`-th open arc `Ioo (θ j) (nextAngle θ j)`, only species `j` is active in
`alternatingSegregationDatum Φ`. -/
theorem alternatingSegregationDatum_circleMap_of_mem_Ioo {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) {θ : Fin (2 * s) → ℝ}
    (harc : ∀ i : Fin (2 * s), {z ∈ Metric.sphere 0 1 | 0 < Φ i z} =
      circleMap 0 1 '' Set.Ioo (θ i) (nextAngle θ i))
    (j : Fin (2 * s)) {t : ℝ} (ht : t ∈ Set.Ioo (θ j) (nextAngle θ j)) :
    alternatingSegregationDatum Φ (circleMap 0 1 t) =
      (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j (circleMap 0 1 t) := by
  have hz_pos : circleMap 0 1 t ∈ {z ∈ Metric.sphere 0 1 | 0 < Φ j z} := by
    rw [harc j]; exact ⟨t, ht, rfl⟩
  rw [alternatingSegregationDatum_apply]
  refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)
  rcases mul_eq_zero.mp (hΦ.mul_eq_zero hij hz_pos.1) with hi0 | hj0
  · simp [hi0]
  · linarith [hz_pos.2]

/-- Alternating sign rule on each open arc `Ioo (θ j) (nextAngle θ j)`:
`0 < (-1)^(j + 1) * alternatingSegregationDatum Φ (circleMap 0 1 t)`. -/
theorem sign_mul_alternatingSegregationDatum_pos_of_mem_Ioo {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) {θ : Fin (2 * s) → ℝ}
    (harc : ∀ i : Fin (2 * s), {z ∈ Metric.sphere 0 1 | 0 < Φ i z} =
      circleMap 0 1 '' Set.Ioo (θ i) (nextAngle θ i))
    (j : Fin (2 * s)) {t : ℝ} (ht : t ∈ Set.Ioo (θ j) (nextAngle θ j)) :
    0 < (-1 : ℝ) ^ ((j : ℕ) + 1) * alternatingSegregationDatum Φ (circleMap 0 1 t) := by
  have hz_pos : circleMap 0 1 t ∈ {z ∈ Metric.sphere 0 1 | 0 < Φ j z} := by
    rw [harc j]; exact ⟨t, ht, rfl⟩
  rw [alternatingSegregationDatum_circleMap_of_mem_Ioo hΦ harc j ht, ← mul_assoc, ← sq]
  have hsq : ((-1 : ℝ) ^ ((j : ℕ) + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp [pow_mul]
  rw [hsq, one_mul]; exact hz_pos.2

/-- On an even-indexed arc (`Even (j : ℕ)`), `alternatingSegregationDatum Φ < 0`. -/
theorem alternatingSegregationDatum_neg_of_even_of_mem_Ioo {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) {θ : Fin (2 * s) → ℝ}
    (harc : ∀ i : Fin (2 * s), {z ∈ Metric.sphere 0 1 | 0 < Φ i z} =
      circleMap 0 1 '' Set.Ioo (θ i) (nextAngle θ i))
    {j : Fin (2 * s)} (hj : Even (j : ℕ)) {t : ℝ} (ht : t ∈ Set.Ioo (θ j) (nextAngle θ j)) :
    alternatingSegregationDatum Φ (circleMap 0 1 t) < 0 := by
  have hpos := sign_mul_alternatingSegregationDatum_pos_of_mem_Ioo hΦ harc j ht
  rwa [(hj.add_one).neg_one_pow, neg_one_mul, neg_pos] at hpos

/-- On an odd-indexed arc (`Odd (j : ℕ)`), `0 < alternatingSegregationDatum Φ`. -/
theorem alternatingSegregationDatum_pos_of_odd_of_mem_Ioo {s : ℕ} {Φ : Fin (2 * s) → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum (2 * s) Φ) {θ : Fin (2 * s) → ℝ}
    (harc : ∀ i : Fin (2 * s), {z ∈ Metric.sphere 0 1 | 0 < Φ i z} =
      circleMap 0 1 '' Set.Ioo (θ i) (nextAngle θ i))
    {j : Fin (2 * s)} (hj : Odd (j : ℕ)) {t : ℝ} (ht : t ∈ Set.Ioo (θ j) (nextAngle θ j)) :
    0 < alternatingSegregationDatum Φ (circleMap 0 1 t) := by
  have hpos := sign_mul_alternatingSegregationDatum_pos_of_mem_Ioo hΦ harc j ht
  rwa [(hj.add_odd odd_one).neg_one_pow, one_mul] at hpos

/-! ### 3. Unit-Disk Continuous Boundary Traces -/

/-- A Sobolev function `u ∈ H¹(D)` has boundary trace `φ` on `Metric.sphere 0 1` when `u - g` lies
in `H¹₀(D)` for some `g ∈ H¹(D)` represented almost everywhere by a function `gRep` continuous on
`Metric.closedBall 0 1` that agrees with `φ` on `Metric.sphere 0 1`. -/
def HasUnitDiskTrace (u : TauCeti.W1p volume unitDiskOpens 2) (φ : ℂ → ℝ) : Prop :=
  ∃ (g : TauCeti.W1p volume unitDiskOpens 2) (gRep : ℂ → ℝ),
    ContinuousOn gRep (Metric.closedBall 0 1) ∧ Set.EqOn gRep φ (Metric.sphere 0 1) ∧
    TauCeti.W1p.value g =ᵐ[volume.restrict unitDiskOpens] gRep ∧
    u - g ∈ TauCeti.w1p0Submodule volume unitDiskOpens 2

theorem hasUnitDiskTrace_def (u : TauCeti.W1p volume unitDiskOpens 2) (φ : ℂ → ℝ) :
    HasUnitDiskTrace u φ = (∃ (g : TauCeti.W1p volume unitDiskOpens 2) (gRep : ℂ → ℝ),
      ContinuousOn gRep (Metric.closedBall 0 1) ∧ Set.EqOn gRep φ (Metric.sphere 0 1) ∧
      TauCeti.W1p.value g =ᵐ[volume.restrict unitDiskOpens] gRep ∧
      u - g ∈ TauCeti.w1p0Submodule volume unitDiskOpens 2) := rfl

@[simp, grind =] theorem hasUnitDiskTrace_iff (u : TauCeti.W1p volume unitDiskOpens 2)
    (φ : ℂ → ℝ) : HasUnitDiskTrace u φ ↔
      ∃ (g : TauCeti.W1p volume unitDiskOpens 2) (gRep : ℂ → ℝ),
        ContinuousOn gRep (Metric.closedBall 0 1) ∧ Set.EqOn gRep φ (Metric.sphere 0 1) ∧
        TauCeti.W1p.value g =ᵐ[volume.restrict unitDiskOpens] gRep ∧
        u - g ∈ TauCeti.w1p0Submodule volume unitDiskOpens 2 := Iff.rfl

/-- If `u ∈ H¹(D)` agrees almost everywhere on `D` with `φ` continuous on `Metric.closedBall 0 1`,
then `u` has unit-disk trace `φ`. -/
theorem hasUnitDiskTrace_of_continuousOn {u : TauCeti.W1p volume unitDiskOpens 2} {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall 0 1))
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict unitDiskOpens] φ) : HasUnitDiskTrace u φ :=
  ⟨u, φ, hφ, Set.eqOn_refl φ _, hu,
    (sub_self u).symm ▸ (TauCeti.w1p0Submodule volume unitDiskOpens 2).toSubmodule.zero_mem⟩

/-- `HasUnitDiskTrace u φ` depends on `φ` only through `Metric.sphere 0 1`. -/
theorem HasUnitDiskTrace.congr_sphere {u : TauCeti.W1p volume unitDiskOpens 2} {φ ψ : ℂ → ℝ}
    (hu : HasUnitDiskTrace u φ) (hφψ : Set.EqOn φ ψ (Metric.sphere 0 1)) : HasUnitDiskTrace u ψ :=
  let ⟨g, gRep, hcont, heq, hval, hmem⟩ := hu; ⟨g, gRep, hcont, heq.trans hφψ, hval, hmem⟩

/-- Two `H¹(D)` functions having the same continuous boundary trace `φ` on `Metric.sphere 0 1`
differ by an element of `H¹₀(D) = TauCeti.w1p0Submodule volume unitDiskOpens 2`. -/
theorem sub_mem_w1p0Submodule_of_hasUnitDiskTrace
    {u₁ u₂ : TauCeti.W1p volume unitDiskOpens 2} {φ : ℂ → ℝ}
    (hu₁ : HasUnitDiskTrace u₁ φ) (hu₂ : HasUnitDiskTrace u₂ φ) :
    u₁ - u₂ ∈ TauCeti.w1p0Submodule volume unitDiskOpens 2 := by
  rcases hu₁ with ⟨g₁, gRep₁, hg₁_cont, hg₁_eq, hg₁_val, hu₁g₁⟩
  rcases hu₂ with ⟨g₂, gRep₂, hg₂_cont, hg₂_eq, hg₂_val, hu₂g₂⟩
  have hclosure : closure (unitDiskOpens : Set ℂ) = Metric.closedBall 0 1 := by
    rw [coe_unitDiskOpens, closure_ball (0 : ℂ) one_ne_zero]
  have hfrontier : frontier (unitDiskOpens : Set ℂ) = Metric.sphere 0 1 := by
    rw [coe_unitDiskOpens, frontier_ball (0 : ℂ) one_ne_zero]
  have hg_sub_val : TauCeti.W1p.value (g₁ - g₂) =ᵐ[volume.restrict unitDiskOpens]
      gRep₁ - gRep₂ := by
    filter_upwards [TauCeti.W1p.value_sub_ae g₁ g₂, hg₁_val, hg₂_val] with z hz hz₁ hz₂
    rw [hz, Pi.sub_apply, hz₁, hz₂, Pi.sub_apply]
  have hg_sub_mem : g₁ - g₂ ∈ TauCeti.w1p0Submodule volume unitDiskOpens 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      Metric.isBounded_ball (hclosure ▸ hg₁_cont.sub hg₂_cont)
      (fun z hz ↦ by rw [hfrontier] at hz; simp [hg₁_eq hz, hg₂_eq hz]) hg_sub_val
  have hdecomp : u₁ - u₂ = (u₁ - g₁) + (g₁ - g₂) - (u₂ - g₂) := by abel
  rw [hdecomp]
  exact (TauCeti.w1p0Submodule volume unitDiskOpens 2).toSubmodule.sub_mem
    ((TauCeti.w1p0Submodule volume unitDiskOpens 2).toSubmodule.add_mem hu₁g₁ hg_sub_mem) hu₂g₂

/-! ### 4. Weak Subharmonicity and Superharmonicity on the Unit Disk -/

/-- Weak subharmonicity (`-Δ w ≤ 0` in `D`): `∫_D ⟪∇w, ∇v⟫_ℝ ≤ 0` for all `0 ≤ v ∈ H¹₀(D)`. -/
def IsWeakSubharmonicDisk (w : TauCeti.W1p volume unitDiskOpens 2) : Prop :=
  ∀ v : TauCeti.W1p0 volume unitDiskOpens 2,
    (∀ᵐ x ∂volume.restrict unitDiskOpens,
      0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume unitDiskOpens 2) x) →
      ∫ x in (unitDiskOpens : Set ℂ),
        ⟪TauCeti.W1p.gradient w x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume unitDiskOpens 2) x⟫_ℝ ≤ 0

theorem isWeakSubharmonicDisk_def (w : TauCeti.W1p volume unitDiskOpens 2) :
    IsWeakSubharmonicDisk w = (∀ v : TauCeti.W1p0 volume unitDiskOpens 2,
      (∀ᵐ x ∂volume.restrict unitDiskOpens,
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume unitDiskOpens 2) x) →
        ∫ x in (unitDiskOpens : Set ℂ),
          ⟪TauCeti.W1p.gradient w x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume unitDiskOpens 2) x⟫_ℝ ≤ 0) := rfl

@[simp, grind =] theorem isWeakSubharmonicDisk_iff (w : TauCeti.W1p volume unitDiskOpens 2) :
    IsWeakSubharmonicDisk w ↔ ∀ v : TauCeti.W1p0 volume unitDiskOpens 2,
      (∀ᵐ x ∂volume.restrict unitDiskOpens,
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume unitDiskOpens 2) x) →
        ∫ x in (unitDiskOpens : Set ℂ),
          ⟪TauCeti.W1p.gradient w x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume unitDiskOpens 2) x⟫_ℝ ≤ 0 := Iff.rfl

/-- Weak superharmonicity (`-Δ w ≥ 0` in `D`): `0 ≤ ∫_D ⟪∇w, ∇v⟫_ℝ` for all `0 ≤ v ∈ H¹₀(D)`. -/
def IsWeakSuperharmonicDisk (w : TauCeti.W1p volume unitDiskOpens 2) : Prop :=
  ∀ v : TauCeti.W1p0 volume unitDiskOpens 2,
    (∀ᵐ x ∂volume.restrict unitDiskOpens,
      0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume unitDiskOpens 2) x) →
      0 ≤ ∫ x in (unitDiskOpens : Set ℂ),
        ⟪TauCeti.W1p.gradient w x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume unitDiskOpens 2) x⟫_ℝ

theorem isWeakSuperharmonicDisk_def (w : TauCeti.W1p volume unitDiskOpens 2) :
    IsWeakSuperharmonicDisk w = (∀ v : TauCeti.W1p0 volume unitDiskOpens 2,
      (∀ᵐ x ∂volume.restrict unitDiskOpens,
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume unitDiskOpens 2) x) →
        0 ≤ ∫ x in (unitDiskOpens : Set ℂ),
          ⟪TauCeti.W1p.gradient w x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume unitDiskOpens 2) x⟫_ℝ) := rfl

@[simp, grind =] theorem isWeakSuperharmonicDisk_iff (w : TauCeti.W1p volume unitDiskOpens 2) :
    IsWeakSuperharmonicDisk w ↔ ∀ v : TauCeti.W1p0 volume unitDiskOpens 2,
      (∀ᵐ x ∂volume.restrict unitDiskOpens,
        0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume unitDiskOpens 2) x) →
        0 ≤ ∫ x in (unitDiskOpens : Set ℂ),
          ⟪TauCeti.W1p.gradient w x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume unitDiskOpens 2) x⟫_ℝ := Iff.rfl

/-- The Dirichlet gradient integral on `unitDiskOpens` equals the `L²` gradient inner product. -/
theorem setIntegral_inner_gradient_eq_inner (w u : TauCeti.W1p volume unitDiskOpens 2) :
    (∫ x in (unitDiskOpens : Set ℂ), ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient u x⟫_ℝ) =
      ⟪TauCeti.W1p.gradient w, TauCeti.W1p.gradient u⟫_ℝ :=
  (L2.inner_def (𝕜 := ℝ) (TauCeti.W1p.gradient w) (TauCeti.W1p.gradient u)).symm

/-- The zero function is weakly subharmonic on `unitDiskOpens`. -/
theorem isWeakSubharmonicDisk_zero : IsWeakSubharmonicDisk 0 := fun v _ ↦ by
  rw [setIntegral_inner_gradient_eq_inner, ← TauCeti.W1p.gradientL_apply, map_zero, inner_zero_left]

/-- The zero function is weakly superharmonic on `unitDiskOpens`. -/
theorem isWeakSuperharmonicDisk_zero : IsWeakSuperharmonicDisk 0 := fun v _ ↦ by
  rw [setIntegral_inner_gradient_eq_inner, ← TauCeti.W1p.gradientL_apply, map_zero, inner_zero_left]

/-- Negation duality `IsWeakSuperharmonicDisk (-w) ↔ IsWeakSubharmonicDisk w`. -/
theorem isWeakSuperharmonicDisk_neg_iff {w : TauCeti.W1p volume unitDiskOpens 2} :
    IsWeakSuperharmonicDisk (-w) ↔ IsWeakSubharmonicDisk w := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have h' := h v hv
    rw [setIntegral_inner_gradient_eq_inner, TauCeti.W1p.gradient_neg, inner_neg_left] at h'
    rw [setIntegral_inner_gradient_eq_inner]; linarith
  · have h' := h v hv
    rw [setIntegral_inner_gradient_eq_inner] at h'
    rw [setIntegral_inner_gradient_eq_inner, TauCeti.W1p.gradient_neg, inner_neg_left]; linarith

/-- Dual negation equivalence `IsWeakSubharmonicDisk (-w) ↔ IsWeakSuperharmonicDisk w`. -/
theorem isWeakSubharmonicDisk_neg_iff {w : TauCeti.W1p volume unitDiskOpens 2} :
    IsWeakSubharmonicDisk (-w) ↔ IsWeakSuperharmonicDisk w := by
  rw [← isWeakSuperharmonicDisk_neg_iff, neg_neg]

/-- Negating a weakly subharmonic function gives a weakly superharmonic function. -/
theorem IsWeakSubharmonicDisk.neg {w : TauCeti.W1p volume unitDiskOpens 2}
    (hw : IsWeakSubharmonicDisk w) : IsWeakSuperharmonicDisk (-w) :=
  isWeakSuperharmonicDisk_neg_iff.mpr hw

/-- Negating a weakly superharmonic function gives a weakly subharmonic function. -/
theorem IsWeakSuperharmonicDisk.neg {w : TauCeti.W1p volume unitDiskOpens 2}
    (hw : IsWeakSuperharmonicDisk w) : IsWeakSubharmonicDisk (-w) :=
  isWeakSubharmonicDisk_neg_iff.mpr hw

/-- Weak subharmonicity on the disk is closed under addition. -/
theorem IsWeakSubharmonicDisk.add {w₁ w₂ : TauCeti.W1p volume unitDiskOpens 2}
    (hw₁ : IsWeakSubharmonicDisk w₁) (hw₂ : IsWeakSubharmonicDisk w₂) :
    IsWeakSubharmonicDisk (w₁ + w₂) := fun v hv ↦ by
  have h₁ := hw₁ v hv; have h₂ := hw₂ v hv
  rw [setIntegral_inner_gradient_eq_inner] at h₁ h₂ ⊢
  rw [TauCeti.W1p.gradient_add, inner_add_left]; exact add_nonpos h₁ h₂

/-- Weak superharmonicity on the disk is closed under addition. -/
theorem IsWeakSuperharmonicDisk.add {w₁ w₂ : TauCeti.W1p volume unitDiskOpens 2}
    (hw₁ : IsWeakSuperharmonicDisk w₁) (hw₂ : IsWeakSuperharmonicDisk w₂) :
    IsWeakSuperharmonicDisk (w₁ + w₂) := by
  rw [← isWeakSubharmonicDisk_neg_iff, neg_add]; exact hw₁.neg.add hw₂.neg

/-- Nonnegative scalar multiples preserve weak subharmonicity on the disk. -/
theorem IsWeakSubharmonicDisk.smul {w : TauCeti.W1p volume unitDiskOpens 2} {c : ℝ}
    (hc : 0 ≤ c) (hw : IsWeakSubharmonicDisk w) : IsWeakSubharmonicDisk (c • w) := fun v hv ↦ by
  have h := hw v hv
  rw [setIntegral_inner_gradient_eq_inner] at h ⊢
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc h

/-- Nonnegative scalar multiples preserve weak superharmonicity on the disk. -/
theorem IsWeakSuperharmonicDisk.smul {w : TauCeti.W1p volume unitDiskOpens 2} {c : ℝ}
    (hc : 0 ≤ c) (hw : IsWeakSuperharmonicDisk w) : IsWeakSuperharmonicDisk (c • w) := by
  have hneg : -(c • w) = c • (-w) := (smul_neg c w).symm
  rw [← isWeakSubharmonicDisk_neg_iff, hneg]; exact hw.neg.smul hc

/-- A finite sum of weakly subharmonic functions on the unit disk is weakly subharmonic. -/
theorem isWeakSubharmonicDisk_sum {ι : Type*} (s : Finset ι)
    {f : ι → TauCeti.W1p volume unitDiskOpens 2} (hf : ∀ i ∈ s, IsWeakSubharmonicDisk (f i)) :
    IsWeakSubharmonicDisk (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isWeakSubharmonicDisk_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 5. Segregated Densities `𝒰_Φ` and Competing Limits `𝒮_Φ` -/

/-- Segregated Sobolev densities `𝒰_Φ`: each `U i ∈ H¹(D)` has trace `Φ i`, satisfies `0 ≤ U i`
almost everywhere, and satisfies `U i * U j = 0` almost everywhere for `i ≠ j`. -/
def IsSegregatedDensity {k : ℕ} (Φ : Fin k → ℂ → ℝ)
    (U : Fin k → TauCeti.W1p volume unitDiskOpens 2) : Prop :=
  (∀ i : Fin k, HasUnitDiskTrace (U i) (Φ i)) ∧
  (∀ i : Fin k, ∀ᵐ x ∂volume.restrict unitDiskOpens, 0 ≤ TauCeti.W1p.value (U i) x) ∧
  (∀ i j : Fin k, i ≠ j → ∀ᵐ x ∂volume.restrict unitDiskOpens,
    TauCeti.W1p.value (U i) x * TauCeti.W1p.value (U j) x = 0)

theorem isSegregatedDensity_def {k : ℕ} (Φ : Fin k → ℂ → ℝ)
    (U : Fin k → TauCeti.W1p volume unitDiskOpens 2) :
    IsSegregatedDensity Φ U = ((∀ i : Fin k, HasUnitDiskTrace (U i) (Φ i)) ∧
      (∀ i : Fin k, ∀ᵐ x ∂volume.restrict unitDiskOpens, 0 ≤ TauCeti.W1p.value (U i) x) ∧
      (∀ i j : Fin k, i ≠ j → ∀ᵐ x ∂volume.restrict unitDiskOpens,
        TauCeti.W1p.value (U i) x * TauCeti.W1p.value (U j) x = 0)) := rfl

@[simp, grind =] theorem isSegregatedDensity_iff {k : ℕ} (Φ : Fin k → ℂ → ℝ)
    (U : Fin k → TauCeti.W1p volume unitDiskOpens 2) :
    IsSegregatedDensity Φ U ↔ (∀ i : Fin k, HasUnitDiskTrace (U i) (Φ i)) ∧
      (∀ i : Fin k, ∀ᵐ x ∂volume.restrict unitDiskOpens, 0 ≤ TauCeti.W1p.value (U i) x) ∧
      (∀ i j : Fin k, i ≠ j → ∀ᵐ x ∂volume.restrict unitDiskOpens,
        TauCeti.W1p.value (U i) x * TauCeti.W1p.value (U j) x = 0) := Iff.rfl

/-- The Conti–Terracini–Verzini asymptotic limit class `𝒮_Φ` of strongly competing species on the
unit disk: `U ∈ 𝒰_Φ` with `-Δ U_i ≤ 0` and `-Δ (U_i - ∑_{j ≠ i} U_j) ≥ 0` weakly in `D`. -/
def IsCompetingLimit {k : ℕ} (Φ : Fin k → ℂ → ℝ)
    (U : Fin k → TauCeti.W1p volume unitDiskOpens 2) : Prop :=
  IsSegregatedDensity Φ U ∧ (∀ i : Fin k, IsWeakSubharmonicDisk (U i)) ∧
  (∀ i : Fin k, IsWeakSuperharmonicDisk (U i - ∑ j ∈ Finset.univ.erase i, U j))

theorem isCompetingLimit_def {k : ℕ} (Φ : Fin k → ℂ → ℝ)
    (U : Fin k → TauCeti.W1p volume unitDiskOpens 2) :
    IsCompetingLimit Φ U = (IsSegregatedDensity Φ U ∧ (∀ i : Fin k, IsWeakSubharmonicDisk (U i)) ∧
      (∀ i : Fin k, IsWeakSuperharmonicDisk (U i - ∑ j ∈ Finset.univ.erase i, U j))) := rfl

@[simp, grind =] theorem isCompetingLimit_iff {k : ℕ} (Φ : Fin k → ℂ → ℝ)
    (U : Fin k → TauCeti.W1p volume unitDiskOpens 2) :
    IsCompetingLimit Φ U ↔ IsSegregatedDensity Φ U ∧ (∀ i : Fin k, IsWeakSubharmonicDisk (U i)) ∧
      (∀ i : Fin k, IsWeakSuperharmonicDisk (U i - ∑ j ∈ Finset.univ.erase i, U j)) := Iff.rfl

/-! ### 6. Nodal Regions, Multiplicity, Multiple Points, and Interfaces -/

/-- The `i`-th nodal region `ω_i = {p ∈ D | 0 < u_i(p)}` inside the open unit disk. -/
def nodalRegion {k : ℕ} (u : Fin k → ℂ → ℝ) (i : Fin k) : Set ℂ :=
  {p ∈ Metric.ball 0 1 | 0 < u i p}

theorem nodalRegion_def {k : ℕ} (u : Fin k → ℂ → ℝ) (i : Fin k) :
    nodalRegion u i = {p ∈ Metric.ball 0 1 | 0 < u i p} := rfl

@[simp, grind =] theorem mem_nodalRegion_iff {k : ℕ} {u : Fin k → ℂ → ℝ} {i : Fin k} {p : ℂ} :
    p ∈ nodalRegion u i ↔ p ∈ Metric.ball 0 1 ∧ 0 < u i p := Iff.rfl

/-- The pointwise total density `z ↦ ∑ i, u i z` of a `k`-species configuration. -/
def totalDensity {k : ℕ} (u : Fin k → ℂ → ℝ) : ℂ → ℝ := fun z ↦ ∑ i : Fin k, u i z

theorem totalDensity_def {k : ℕ} (u : Fin k → ℂ → ℝ) :
    totalDensity u = fun z ↦ ∑ i : Fin k, u i z := rfl

@[simp, grind =] theorem totalDensity_apply {k : ℕ} (u : Fin k → ℂ → ℝ) (z : ℂ) :
    totalDensity u z = ∑ i : Fin k, u i z := rfl

/-- Measure-theoretic multiplicity `m(p)`: the number of species `i` whose nodal region
`nodalRegion u i` has positive planar Lebesgue measure inside every `Metric.ball p r` (`r > 0`). -/
def multiplicity {k : ℕ} (u : Fin k → ℂ → ℝ) (p : ℂ) : ℕ :=
  (@Finset.filter (Fin k)
    (fun i : Fin k ↦ ∀ r : ℝ, 0 < r → 0 < volume (nodalRegion u i ∩ Metric.ball p r))
    (Classical.decPred _) Finset.univ).card

theorem multiplicity_def {k : ℕ} (u : Fin k → ℂ → ℝ) (p : ℂ)
    [DecidablePred fun i : Fin k ↦
      ∀ r : ℝ, 0 < r → 0 < volume (nodalRegion u i ∩ Metric.ball p r)] :
    multiplicity u p = (Finset.univ.filter fun i : Fin k ↦
      ∀ r : ℝ, 0 < r → 0 < volume (nodalRegion u i ∩ Metric.ball p r)).card := by
  unfold multiplicity; congr 1
  exact Finset.filter_congr_decidable Finset.univ _ (Classical.decPred _)

/-- The set `𝒵_h(u) = {p ∈ closedBall 0 1 | h ≤ multiplicity u p}` of multiple points. -/
def multiplePoints {k : ℕ} (u : Fin k → ℂ → ℝ) (h : ℕ) : Set ℂ :=
  {p ∈ Metric.closedBall 0 1 | h ≤ multiplicity u p}

theorem multiplePoints_def {k : ℕ} (u : Fin k → ℂ → ℝ) (h : ℕ) :
    multiplePoints u h = {p ∈ Metric.closedBall 0 1 | h ≤ multiplicity u p} := rfl

@[simp, grind =] theorem mem_multiplePoints_iff {k : ℕ} {u : Fin k → ℂ → ℝ} {h : ℕ} {p : ℂ} :
    p ∈ multiplePoints u h ↔ p ∈ Metric.closedBall 0 1 ∧ h ≤ multiplicity u p := Iff.rfl

/-- The multiplicity index `i(p) = m(p) - 2 ∈ ℤ` associated to a point `p`. -/
def multiplicityIndex {k : ℕ} (u : Fin k → ℂ → ℝ) (p : ℂ) : ℤ := (multiplicity u p : ℤ) - 2

theorem multiplicityIndex_def {k : ℕ} (u : Fin k → ℂ → ℝ) (p : ℂ) :
    multiplicityIndex u p = (multiplicity u p : ℤ) - 2 := rfl

@[simp, grind =] theorem multiplicityIndex_apply {k : ℕ} (u : Fin k → ℂ → ℝ) (p : ℂ) :
    multiplicityIndex u p = (multiplicity u p : ℤ) - 2 := rfl

/-- The interior interface `Γ_{ij} = ∂ω_i ∩ ∂ω_j ∩ {p ∈ D | m(p) = 2}` between species `i` and
`j`. -/
def interface {k : ℕ} (u : Fin k → ℂ → ℝ) (i j : Fin k) : Set ℂ :=
  frontier (nodalRegion u i) ∩ frontier (nodalRegion u j) ∩
    {p ∈ Metric.ball 0 1 | multiplicity u p = 2}

theorem interface_def {k : ℕ} (u : Fin k → ℂ → ℝ) (i j : Fin k) :
    interface u i j = frontier (nodalRegion u i) ∩ frontier (nodalRegion u j) ∩
      {p ∈ Metric.ball 0 1 | multiplicity u p = 2} := rfl

@[simp, grind =] theorem mem_interface_iff {k : ℕ} {u : Fin k → ℂ → ℝ} {i j : Fin k} {p : ℂ} :
    p ∈ interface u i j ↔ p ∈ frontier (nodalRegion u i) ∧ p ∈ frontier (nodalRegion u j) ∧
      p ∈ Metric.ball 0 1 ∧ multiplicity u p = 2 := by simp [interface, and_assoc]

/-- The multiplicity `multiplicity u p` of any point `p` is at most `k`. -/
theorem multiplicity_le {k : ℕ} (u : Fin k → ℂ → ℝ) (p : ℂ) : multiplicity u p ≤ k := by
  classical rw [multiplicity_def]; exact (Finset.card_le_univ _).trans (by simp)

/-- When `u i` is continuous on `Metric.ball 0 1`, its nodal region `nodalRegion u i` is open. -/
theorem isOpen_nodalRegion {k : ℕ} {u : Fin k → ℂ → ℝ} {i : Fin k}
    (hu : ContinuousOn (u i) (Metric.ball 0 1)) : IsOpen (nodalRegion u i) :=
  hu.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi

private lemma forall_measure_inter_ball_pos_iff_mem_closure {ω : Set ℂ} (hω : IsOpen ω) {p : ℂ} :
    (∀ r : ℝ, 0 < r → 0 < volume (ω ∩ Metric.ball p r)) ↔ p ∈ closure ω := by
  rw [Metric.mem_closure_iff]; refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨q, hqω, hqp⟩ := nonempty_of_measure_ne_zero (h r hr).ne'
    exact ⟨q, hqω, by simpa [dist_comm] using Metric.mem_ball.mp hqp⟩
  · obtain ⟨q, hqω, hpq⟩ := h r hr
    exact (hω.inter Metric.isOpen_ball).measure_pos volume
      ⟨q, hqω, Metric.mem_ball.mpr (by rwa [dist_comm])⟩

/-- When every `u i` is continuous on `Metric.ball 0 1`, `multiplicity u p` equals the number of
indices `i` with `p ∈ closure (nodalRegion u i)`. -/
theorem multiplicity_eq_card_mem_closure {k : ℕ} {u : Fin k → ℂ → ℝ}
    (hu : ∀ i : Fin k, ContinuousOn (u i) (Metric.ball 0 1)) (p : ℂ) :
    multiplicity u p = (@Finset.filter (Fin k)
      (fun i : Fin k ↦ p ∈ closure (nodalRegion u i)) (Classical.decPred _) Finset.univ).card := by
  unfold multiplicity; congr 1; ext i
  simp [forall_measure_inter_ball_pos_iff_mem_closure (isOpen_nodalRegion (hu i))]

private lemma measure_nodalRegion_inter_ball_eq_zero_of_pos_on {k : ℕ} {u : Fin k → ℂ → ℝ}
    {i j : Fin k} {p : ℂ} {r₀ : ℝ} (hpos : ∀ z ∈ Metric.ball 0 1 ∩ Metric.ball p r₀, 0 < u i z)
    (hseg : ∀ z ∈ Metric.ball 0 1, u i z * u j z = 0) :
    volume (nodalRegion u j ∩ Metric.ball p r₀) = 0 := by
  suffices h : nodalRegion u j ∩ Metric.ball p r₀ = ∅ by simp [h]
  ext z; simp only [Set.mem_inter_iff, mem_nodalRegion_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  exact fun ⟨hz_ball, hzj_pos⟩ hzp ↦
    by linarith [mul_pos (hpos z ⟨hz_ball, hzp⟩) hzj_pos, hseg z hz_ball]

/-- Every point `p ∈ nodalRegion u i` of a continuous segregated configuration has `m(p) = 1`. -/
theorem multiplicity_eq_one_of_mem_nodalRegion {k : ℕ} {u : Fin k → ℂ → ℝ} {i : Fin k}
    (hu : ContinuousOn (u i) (Metric.ball 0 1))
    (hseg : ∀ j : Fin k, j ≠ i → ∀ z ∈ Metric.ball 0 1, u i z * u j z = 0)
    {p : ℂ} (hp : p ∈ nodalRegion u i) : multiplicity u p = 1 := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp (isOpen_nodalRegion hu) p hp
  have hfilt : (Finset.univ.filter fun j : Fin k ↦
      ∀ r : ℝ, 0 < r → 0 < volume (nodalRegion u j ∩ Metric.ball p r)) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hj ↦ by_contra fun hne ↦ ?_, fun hji ↦ hji ▸ fun r hr ↦
      ((isOpen_nodalRegion hu).inter Metric.isOpen_ball).measure_pos volume
        ⟨p, hp, Metric.mem_ball_self hr⟩⟩
    exact (hj r₀ hr₀_pos).ne'
      (measure_nodalRegion_inter_ball_eq_zero_of_pos_on (fun z hz ↦ (hr₀_sub hz.2).2) (hseg j hne))
  rw [multiplicity_def, hfilt, Finset.card_singleton]

/-- Any boundary point `p ∈ Metric.sphere 0 1` of multiplicity `≥ h` (`2 ≤ h`) for a continuous
segregated configuration `u` on `Metric.closedBall 0 1` with nonnegative boundary values is a zero
of `totalDensity u`. -/
theorem multiplePoints_sphere_subset_totalDensity_zeros {k : ℕ} {u : Fin k → ℂ → ℝ}
    (hu : ∀ i : Fin k, ContinuousOn (u i) (Metric.closedBall 0 1))
    (hnn : ∀ i : Fin k, ∀ z ∈ Metric.sphere 0 1, 0 ≤ u i z)
    (hseg : ∀ i j : Fin k, i ≠ j → ∀ z ∈ Metric.ball 0 1, u i z * u j z = 0)
    {h : ℕ} (hh : 2 ≤ h) :
    multiplePoints u h ∩ Metric.sphere 0 1 ⊆ {z ∈ Metric.sphere 0 1 | totalDensity u z = 0} := by
  classical
  rintro p ⟨hp_mult, hp_sph⟩; refine ⟨hp_sph, ?_⟩
  rw [totalDensity_apply]; by_contra hsum_ne
  obtain ⟨i₀, _, hi₀_ne⟩ : ∃ i₀ ∈ Finset.univ, u i₀ p ≠ 0 := by
    by_contra! hall; exact hsum_ne (Finset.sum_eq_zero hall)
  have hi₀_pos : 0 < u i₀ p := lt_of_le_of_ne (hnn i₀ p hp_sph) (Ne.symm hi₀_ne)
  obtain ⟨r₀, hr₀_pos, hr₀_pos_on⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hu i₀ p (Metric.sphere_subset_closedBall hp_sph)).eventually (eventually_gt_nhds hi₀_pos))
  have hsub : (Finset.univ.filter fun j : Fin k ↦
      ∀ r : ℝ, 0 < r → 0 < volume (nodalRegion u j ∩ Metric.ball p r)) ⊆ {i₀} := fun j hj ↦ by
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]; by_contra hne
    exact (hj.2 r₀ hr₀_pos).ne' (measure_nodalRegion_inter_ball_eq_zero_of_pos_on
      (fun z hz ↦ hr₀_pos_on ⟨hz.2, Metric.ball_subset_closedBall hz.1⟩) (hseg i₀ j (Ne.symm hne)))
  have hle_one : multiplicity u p ≤ 1 := by
    rw [multiplicity_def]; exact (Finset.card_le_card hsub).trans (by simp)
  have hge_two : 2 ≤ multiplicity u p := hh.trans hp_mult.2
  omega

/-- Every boundary multiple point `p ∈ multiplePoints u h ∩ Metric.sphere 0 1` (`2 ≤ h`) of a
continuous segregated configuration `u` matching an admissible datum `Φ` on `Metric.sphere 0 1` is
a zero of `∑ i, Φ i`. -/
theorem multiplePoints_sphere_subset_zeros {k : ℕ} {Φ u : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ)
    (hu : ∀ i : Fin k, ContinuousOn (u i) (Metric.closedBall 0 1))
    (hbdy : ∀ i : Fin k, Set.EqOn (u i) (Φ i) (Metric.sphere 0 1))
    (hseg : ∀ i j : Fin k, i ≠ j → ∀ z ∈ Metric.ball 0 1, u i z * u j z = 0)
    {h : ℕ} (hh : 2 ≤ h) :
    multiplePoints u h ∩ Metric.sphere 0 1 ⊆
      {z ∈ Metric.sphere 0 1 | ∑ i : Fin k, Φ i z = 0} := fun p hp ↦ by
  have hnn : ∀ i : Fin k, ∀ z ∈ Metric.sphere 0 1, 0 ≤ u i z :=
    fun i z hz ↦ (hbdy i hz).symm ▸ hΦ.nonneg i hz
  obtain ⟨hp_sph, htot⟩ := multiplePoints_sphere_subset_totalDensity_zeros hu hnn hseg hh hp
  refine ⟨hp_sph, ?_⟩; rw [totalDensity_apply] at htot
  rwa [Finset.sum_congr rfl fun i _ ↦ (hbdy i hp_sph).symm]

/-- Finiteness of boundary multiple points `multiplePoints u h ∩ Metric.sphere 0 1` for `2 ≤ h`. -/
theorem finite_multiplePoints_sphere {k : ℕ} {Φ u : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ)
    (hu : ∀ i : Fin k, ContinuousOn (u i) (Metric.closedBall 0 1))
    (hbdy : ∀ i : Fin k, Set.EqOn (u i) (Φ i) (Metric.sphere 0 1))
    (hseg : ∀ i j : Fin k, i ≠ j → ∀ z ∈ Metric.ball 0 1, u i z * u j z = 0)
    {h : ℕ} (hh : 2 ≤ h) : (multiplePoints u h ∩ Metric.sphere 0 1).Finite :=
  (finite_zeros_sum_of_isAdmissibleSegregationDatum hΦ).subset
    (multiplePoints_sphere_subset_zeros hΦ hu hbdy hseg hh)

/-- When `multiplePoints u h ∩ Metric.ball 0 1` is finite and `2 ≤ h`, the full multiple-point set
`multiplePoints u h` on `Metric.closedBall 0 1` is finite. -/
theorem finite_multiplePoints {k : ℕ} {Φ u : Fin k → ℂ → ℝ}
    (hΦ : IsAdmissibleSegregationDatum k Φ)
    (hu : ∀ i : Fin k, ContinuousOn (u i) (Metric.closedBall 0 1))
    (hbdy : ∀ i : Fin k, Set.EqOn (u i) (Φ i) (Metric.sphere 0 1))
    (hseg : ∀ i j : Fin k, i ≠ j → ∀ z ∈ Metric.ball 0 1, u i z * u j z = 0)
    {h : ℕ} (hh : 2 ≤ h) (hint : (multiplePoints u h ∩ Metric.ball 0 1).Finite) :
    (multiplePoints u h).Finite := by
  have hunion : multiplePoints u h =
      (multiplePoints u h ∩ Metric.ball 0 1) ∪ (multiplePoints u h ∩ Metric.sphere 0 1) := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff, mem_multiplePoints_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1)⟩
    exact (Metric.ball_union_sphere.ge hz.1).elim (fun hb ↦ Or.inl ⟨hz, hb⟩)
      (fun hs ↦ Or.inr ⟨hz, hs⟩)
  rw [hunion]; exact hint.union (finite_multiplePoints_sphere hΦ hu hbdy hseg hh)

/-! ### 7. Concrete Unconditional Two-Species Witness -/

/-- Canonical two-species boundary and disk configuration `Φ₀(z) = max 0 (Im z)`,
`Φ₁(z) = max 0 (-Im z)` supported on the upper and lower open semicircles. -/
def twoSpeciesSinDatum : Fin 2 → ℂ → ℝ := ![fun z ↦ max 0 z.im, fun z ↦ max 0 (-z.im)]

theorem twoSpeciesSinDatum_def :
    twoSpeciesSinDatum = ![fun z ↦ max 0 z.im, fun z ↦ max 0 (-z.im)] := rfl

@[simp, grind =]
theorem twoSpeciesSinDatum_zero_apply (z : ℂ) : twoSpeciesSinDatum 0 z = max 0 z.im := rfl

@[simp, grind =]
theorem twoSpeciesSinDatum_one_apply (z : ℂ) : twoSpeciesSinDatum 1 z = max 0 (-z.im) := rfl

private lemma mul_twoSpeciesSinDatum_eq_zero (z : ℂ) : max 0 z.im * max 0 (-z.im) = 0 := by
  rcases le_total z.im 0 with hle | hge
  · simp [max_eq_left hle]
  · simp [max_eq_left (neg_nonpos.mpr hge)]

private lemma sin_shift_pi (t : ℝ) : Real.sin t = -Real.sin (t - Real.pi) := by
  conv_lhs => rw [show t = (t - Real.pi) + Real.pi by ring]
  exact Real.sin_add_pi (t - Real.pi)

/-- `twoSpeciesSinDatum` unconditionally satisfies `IsAdmissibleSegregationDatum 2`. -/
theorem isAdmissibleSegregationDatum_twoSpeciesSinDatum :
    IsAdmissibleSegregationDatum 2 twoSpeciesSinDatum := by
  refine ⟨by omega, ?_, fun i _ _ ↦ by fin_cases i <;> simp, ?_, 0, ![0, Real.pi], ?_, ?_, ?_⟩
  · intro i; refine ⟨1, LipschitzOnWith.of_dist_le_mul fun z _ w _ ↦ ?_⟩; fin_cases i
    · simp only [Fin.zero_eta, twoSpeciesSinDatum_zero_apply, NNReal.coe_one, one_mul, dist_eq_norm]
      rw [max_comm 0 z.im, max_comm 0 w.im]
      exact (abs_max_sub_max_le_abs z.im w.im 0).trans
        (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w))
    · simp only [Fin.mk_one, twoSpeciesSinDatum_one_apply, NNReal.coe_one, one_mul, dist_eq_norm]
      rw [max_comm 0 (-z.im), max_comm 0 (-w.im)]
      refine (abs_max_sub_max_le_abs (-z.im) (-w.im) 0).trans ?_
      simpa [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, Complex.sub_im, norm_sub_rev] using
        Complex.abs_im_le_norm (w - z)
  · intro i j hij z _; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact mul_twoSpeciesSinDatum_eq_zero z
    · simpa [mul_comm] using mul_twoSpeciesSinDatum_eq_zero z
    · exact absurd rfl hij
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact Real.pi_pos
    · exact absurd hij (not_lt_of_gt Fin.zero_lt_one)
    · exact absurd hij (lt_irrefl _)
  · intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, zero_add, Set.mem_Ico]
      exact ⟨le_rfl, Real.two_pi_pos⟩
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add, Set.mem_Ico]
      exact ⟨Real.pi_nonneg, by linarith [Real.pi_pos]⟩
  · intro i; fin_cases i
    · simp only [Fin.zero_eta, twoSpeciesSinDatum_zero_apply, zero_add,
        Nat.one_lt_ofNat, ↓reduceDIte, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one]
      ext z
      simp only [Set.mem_ofPred_eq, lt_max_iff, lt_irrefl, false_or, Set.mem_image, Set.mem_Ioo]
      refine ⟨?_, fun ⟨t, ⟨ht0, htpi⟩, htz⟩ ↦ htz ▸ ⟨circleMap_mem_sphere 0 zero_le_one t,
        by simpa [circleMap_zero_im] using Real.sin_pos_of_pos_of_lt_pi ht0 htpi⟩⟩
      rintro ⟨hz_sph, hzim⟩; rw [← image_circleMap_zero_one_Ico 0, zero_add] at hz_sph
      rcases hz_sph with ⟨t, ht_mem, rfl⟩; rw [circleMap_zero_im, one_mul] at hzim
      refine ⟨t, ⟨ht_mem.1.lt_of_ne' (by rintro rfl; simp at hzim), ?_⟩, rfl⟩
      by_contra! hge; linarith [sin_shift_pi t,
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge) (by linarith [ht_mem.2])]
    · simp only [Fin.mk_one, twoSpeciesSinDatum_one_apply, Fin.zero_eta, Nat.reduceAdd,
        lt_irrefl, ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      ext z
      simp only [Set.mem_ofPred_eq, lt_max_iff, lt_irrefl, Left.neg_pos_iff, false_or,
        Set.mem_image, Set.mem_Ioo]
      refine ⟨?_, fun ⟨t, ⟨htpi, ht2pi⟩, htz⟩ ↦ htz ▸ ⟨circleMap_mem_sphere 0 zero_le_one t, by
        rw [circleMap_zero_im, one_mul, sin_shift_pi]
        linarith [Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr htpi) (by linarith)]⟩⟩
      rintro ⟨hz_sph, hzim⟩; rw [← image_circleMap_zero_one_Ico 0, zero_add] at hz_sph
      rcases hz_sph with ⟨t, ht_mem, rfl⟩; rw [circleMap_zero_im, one_mul] at hzim
      refine ⟨t, ⟨by_contra fun hle ↦ ?_, ht_mem.2⟩, rfl⟩
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi ht_mem.1 (not_lt.mp hle)]

/-- Unconditional inhabitation of `IsSegregatedDensity` for `twoSpeciesSinDatum`. -/
theorem exists_isSegregatedDensity_twoSpeciesSinDatum :
    ∃ U : Fin 2 → TauCeti.W1p volume unitDiskOpens 2,
      IsSegregatedDensity twoSpeciesSinDatum U := by
  obtain ⟨w, hw_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := unitDiskOpens) (p := 2) Metric.isBounded_ball Complex.imCLM
  let u₀ : TauCeti.W1p volume unitDiskOpens 2 := TauCeti.W1p.posPart ENNReal.ofNat_ne_top w
  let u₁ : TauCeti.W1p volume unitDiskOpens 2 := TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-w)
  have hu₀_ae : TauCeti.W1p.value u₀ =ᵐ[volume.restrict unitDiskOpens] twoSpeciesSinDatum 0 := by
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value w), hw_val] with z hpos hval
    rw [TauCeti.W1p.value_posPart, hpos, hval, Complex.imCLM_apply, twoSpeciesSinDatum_zero_apply,
      max_comm]
  have hu₁_ae : TauCeti.W1p.value u₁ =ᵐ[volume.restrict unitDiskOpens] twoSpeciesSinDatum 1 := by
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (-w)),
      TauCeti.W1p.value_neg_ae w, hw_val] with z hpos hneg hval
    rw [TauCeti.W1p.value_posPart, hpos, hneg, Pi.neg_apply, hval, Complex.imCLM_apply,
      twoSpeciesSinDatum_one_apply, max_comm]
  refine ⟨![u₀, u₁], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hasUnitDiskTrace_of_continuousOn
        (continuous_const.max Complex.continuous_im).continuousOn hu₀_ae
    · exact hasUnitDiskTrace_of_continuousOn
        (continuous_const.max Complex.continuous_im.neg).continuousOn hu₁_ae
  · intro i; fin_cases i
    · filter_upwards [hu₀_ae] with z hz
      simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [hz]; exact le_max_left 0 _
    · filter_upwards [hu₁_ae] with z hz
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hz]
      exact le_max_left 0 _
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · filter_upwards [hu₀_ae, hu₁_ae] with z hz₀ hz₁
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hz₀, hz₁]; exact mul_twoSpeciesSinDatum_eq_zero z
    · filter_upwards [hu₀_ae, hu₁_ae] with z hz₀ hz₁
      simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hz₁, hz₀, twoSpeciesSinDatum_one_apply, twoSpeciesSinDatum_zero_apply, mul_comm]
      exact mul_twoSpeciesSinDatum_eq_zero z
    · exact absurd rfl hij

private lemma zero_mem_closure_halfDisk {f : ℂ → ℝ} (s : ℝ) (hs : ‖(s : ℂ)‖ = 1)
    (hf : ∀ δ : ℝ, 0 < δ → 0 < f ((δ : ℂ) * (s : ℂ) * Complex.I)) :
    (0 : ℂ) ∈ closure {p ∈ Metric.ball 0 1 | 0 < f p} := by
  rw [Metric.mem_closure_iff]; intro r hr
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  let q : ℂ := (δ : ℂ) * (s : ℂ) * Complex.I
  have hnorm : ‖q‖ = δ := by
    rw [norm_mul, norm_mul, Complex.norm_real, hs, Complex.norm_I, mul_one, mul_one,
      Real.norm_of_nonneg hδ_pos.le]
  refine ⟨q, ⟨?_, hf δ hδ_pos⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, hnorm]; exact (min_le_right _ _).trans_lt (by norm_num)
  · rw [dist_zero_left, hnorm]; exact (min_le_left _ _).trans_lt (half_lt_self hr)

/-- The origin `0 ∈ D` lies on `interface twoSpeciesSinDatum 0 1` with multiplicity `2`. -/
theorem zero_mem_interface_twoSpeciesSinDatum :
    (0 : ℂ) ∈ interface twoSpeciesSinDatum 0 1 := by
  classical
  have hcont : ∀ i : Fin 2, ContinuousOn (twoSpeciesSinDatum i) (Metric.ball 0 1) := by
    intro i; fin_cases i
    · exact (continuous_const.max Complex.continuous_im).continuousOn
    · exact (continuous_const.max Complex.continuous_im.neg).continuousOn
  have hcl0 : (0 : ℂ) ∈ closure (nodalRegion twoSpeciesSinDatum 0) :=
    zero_mem_closure_halfDisk 1 (by simp) fun δ hδ ↦ by simp [hδ]
  have hcl1 : (0 : ℂ) ∈ closure (nodalRegion twoSpeciesSinDatum 1) :=
    zero_mem_closure_halfDisk (-1) (by simp) fun δ hδ ↦ by simp [hδ]
  have hmult : multiplicity twoSpeciesSinDatum 0 = 2 := by
    rw [multiplicity_eq_card_mem_closure hcont 0]
    have hfilt : (@Finset.filter (Fin 2)
        (fun i : Fin 2 ↦ (0 : ℂ) ∈ closure (nodalRegion twoSpeciesSinDatum i))
        (Classical.decPred _) Finset.univ) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i
      · exact hcl0
      · exact hcl1
    simp [hfilt]
  rw [mem_interface_iff]
  refine ⟨⟨hcl0, ?_⟩, ⟨hcl1, ?_⟩, Metric.mem_ball_self zero_lt_one, hmult⟩
  · rw [(isOpen_nodalRegion (hcont 0)).interior_eq]; simp
  · rw [(isOpen_nodalRegion (hcont 1)).interior_eq]; simp

end SegregatedSystem
