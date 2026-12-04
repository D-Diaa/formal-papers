module

public import PaperLib.Probability.PointProcess.ContinuumGibbs.DisagreementCoupling
public import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction

/-!
# Continuum Disagreement Percolation Uniqueness for Finite-Range Gibbs Point Processes

Proof of the Hofer-Temmel--Houdebert (2018) continuum disagreement percolation uniqueness theorem
for nonnegative symmetric finite-range pair potentials on `EuclideanSpace ℝ (Fin d)`.

Given a symmetric Borel pair potential `φ` of finite interaction range `r ≥ 0`, activity `z : ℝ≥0`,
and inverse temperature `β : ℝ≥0`, if there exists a positive margin `ε > 0` at which the
homogeneous Poisson--Gilbert percolation probability `gilbertPercolationProb d z (r + ε)` vanishes
(in particular whenever `r = 0`, or whenever `0 < r` and
`(z : ℝ≥0∞) * ENNReal.ofReal (r ^ d) < unitConnectionThreshold d`), then there is at most one
continuum Gibbs (DLR) measure `IsContinuumGibbsMeasure volume φ z β`.

## Proof architecture

1. **Measure uniqueness from bounded-window marginals** (`eq_of_forall_map_closedBall_eq`,
   `eq_of_forall_probTvDist_map_closedBall_eq_zero`): on a proper metric Borel space `S`, the
   bounded-window cylinder events `PointConfig.window Λ ⁻¹' E` form a generating `π`-system for
   `instMeasurableSpacePointConfig S`, so probability measures agreeing on `closedBall x₀ K`
   marginals for all `K : ℕ` coincide globally.
2. **Fine Euclidean grid partition and cell interaction graph** (`gridCenter`, `gridCube`,
   `gridIndexOf`, `gridBox`, `gridCellGraph`): half-open `a`-mesh cubes `gridCube a u` partition
   `EuclideanSpace ℝ (Fin d)` with Euclidean radius `≤ √d · a / 2` and diameter `≤ √d · a`. Choosing
   `a := ε / (2 * (d + 1))` makes `2 * √d * a ≤ ε`, so `PairPotentialRespectsGraph` holds for
   `gridCellGraph a r` while every open vertex walk lifts to a `gilbertConfigGraph (r + ε)` path.
3. **Peeling-to-Gilbert comparison and `R → ∞` crossing decay**: on exhausting boxes `gridBox M`
   with outer shell `B_R ⊆ {v | gridCube a v ⊆ (closedBall 0 R)ᶜ}`,
   `probTvDist_map_window_le_of_isContinuumGibbsMeasure` bounds the `U_K`-window total-variation
   distance by the Poisson probability of a Gilbert `(r + ε)`-crossing from `cellUnion U_K` to
   `(closedBall 0 R)ᶜ`, which tends to `0` by
   `tendsto_poissonConfigMeasure_hasGilbertPath_compl_closedBall_of_eq_zero`.

## Main declarations (`ProbabilityTheory.*`)

- `probTvDist_eq_zero_iff`
- `eq_of_forall_map_window_eq`, `eq_of_forall_map_closedBall_eq`,
  `eq_of_forall_probTvDist_map_closedBall_eq_zero`
- `gridCenter`, `gridCube`, `gridIndexOf`, `gridBox`, `gridCellGraph`,
  `pairPotentialRespectsGraph_gridCellGraph`, `hasGilbertPath_of_hasOpenVertexPath_gridCellGraph`
- `eq_of_isContinuumGibbsMeasure_of_exists_eps_subcritical`
- `eq_of_isContinuumGibbsMeasure_of_finiteRange_zero`
- `eq_of_isContinuumGibbsMeasure_of_mul_lt_unitConnectionThreshold`
- `eq_of_isContinuumGibbsMeasure_of_lt_threshold_div`,
  `eq_of_isContinuumGibbsMeasure_of_lt_toReal_threshold_div`
- `eq_of_isContinuumGibbsMeasure_of_mul_unitBallVolume_lt_one`
- `exists_continuumDisagreementPercolation_uniqueness_witness`
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Total-variation characterization and uniqueness from bounded-window marginals -/

section WindowDetermination

/-- Two finite measures have zero `probTvDist` if and only if they are equal. -/
@[simp, grind =] theorem probTvDist_eq_zero_iff {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist μ ν = 0 ↔ μ = ν := by
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [probTvDist_def, mul_eq_zero_iff_left hne, tvDist_eq_zero_iff]

/-- Two probability measures on `PointConfig S` agreeing on `PointConfig.window Λ` marginals for
every bounded measurable window `Λ ⊆ S` are equal. -/
theorem eq_of_forall_map_window_eq {S : Type*} [Bornology S] [MeasurableSpace S]
    {P₁ P₂ : Measure (PointConfig S)} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hwin : ∀ ⦃Λ : Set S⦄, IsBounded Λ → MeasurableSet Λ →
      P₁.map (PointConfig.window Λ) = P₂.map (PointConfig.window Λ)) :
    P₁ = P₂ := by
  let C : Set (Set (PointConfig S)) :=
    {A | ∃ (Λ : Set S) (_ : IsBounded Λ) (_ : MeasurableSet Λ) (E : Set (PointConfig S)),
      MeasurableSet E ∧ A = PointConfig.window Λ ⁻¹' E}
  have hpi : IsPiSystem C := by
    rintro A₁ ⟨Λ₁, h₁b, h₁m, E₁, hE₁, rfl⟩ A₂ ⟨Λ₂, h₂b, h₂m, E₂, hE₂, rfl⟩ _
    have h1 := measurable_window_of_measurableSet h₁m hE₁
    have h2 := measurable_window_of_measurableSet h₂m hE₂
    refine ⟨Λ₁ ∪ Λ₂, h₁b.union h₂b, h₁m.union h₂m,
      PointConfig.window Λ₁ ⁻¹' E₁ ∩ PointConfig.window Λ₂ ⁻¹' E₂, h1.inter h2, ?_⟩
    ext ω; simp only [mem_inter_iff, mem_preimage, PointConfig.window_window,
      inter_eq_right.mpr subset_union_left, inter_eq_right.mpr subset_union_right]
  have hgen : instMeasurableSpacePointConfig S = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup₂_le fun Λ hΛb ↦ iSup_le fun hΛm ↦ ?_
      rintro A ⟨s, _, rfl⟩
      have hpre : (fun ω : PointConfig S ↦ (ω.pts ∩ Λ).ncard) ⁻¹' s =
          PointConfig.window Λ ⁻¹' ((fun ω : PointConfig S ↦ (ω.pts ∩ Λ).ncard) ⁻¹' s) := by
        ext ω; simp [PointConfig.pts_window]
      rw [hpre]
      exact MeasurableSpace.measurableSet_generateFrom ⟨Λ, hΛb, hΛm, _,
        measurable_ncard_inter_of_isBounded hΛb hΛm MeasurableSet.of_discrete, rfl⟩
    · rintro _ ⟨Λ, _, hΛm, E, hE, rfl⟩
      exact measurable_window_of_measurableSet hΛm hE
  refine ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro A ⟨Λ, hΛb, hΛm, E, hE, rfl⟩
  have hm := measurable_window_of_measurableSet hΛm
  rw [← Measure.map_apply hm hE, ← Measure.map_apply hm hE, hwin hΛb hΛm]

/-- On a metric Borel space, two probability measures on `PointConfig S` agreeing on
`PointConfig.window (closedBall x₀ K)` marginals for all `K : ℕ` are equal. -/
theorem eq_of_forall_map_closedBall_eq {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (x₀ : S) {P₁ P₂ : Measure (PointConfig S)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hball : ∀ K : ℕ,
      P₁.map (PointConfig.window (closedBall x₀ K)) =
        P₂.map (PointConfig.window (closedBall x₀ K))) :
    P₁ = P₂ := by
  refine eq_of_forall_map_window_eq fun Λ hΛb hΛm ↦ ?_
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall x₀
  obtain ⟨K, hK⟩ := exists_nat_ge R
  have hsub : Λ ⊆ closedBall x₀ K := hR.trans (closedBall_subset_closedBall hK)
  have hfac (P : Measure (PointConfig S)) :
      P.map (PointConfig.window Λ) =
        (P.map (PointConfig.window (closedBall x₀ K))).map (PointConfig.window Λ) := by
    rw [Measure.map_map (measurable_window_of_measurableSet hΛm)
      (measurable_window_of_measurableSet measurableSet_closedBall)]
    congr 1; funext ω; simp [PointConfig.window_window, inter_eq_right.mpr hsub]
  rw [hfac P₁, hfac P₂, hball K]

/-- On a metric Borel space, if `probTvDist` between the `closedBall x₀ K` window marginals of two
probability measures `P₁, P₂` vanishes for every `K : ℕ`, then `P₁ = P₂`. -/
theorem eq_of_forall_probTvDist_map_closedBall_eq_zero {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (x₀ : S) {P₁ P₂ : Measure (PointConfig S)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (htv : ∀ K : ℕ,
      probTvDist (P₁.map (PointConfig.window (closedBall x₀ K)))
        (P₂.map (PointConfig.window (closedBall x₀ K))) = 0) :
    P₁ = P₂ := by
  refine eq_of_forall_map_closedBall_eq x₀ fun K ↦ ?_
  have hm : Measurable (PointConfig.window (closedBall x₀ (K : ℝ))) :=
    measurable_window_of_measurableSet measurableSet_closedBall
  have : IsProbabilityMeasure (P₁.map (PointConfig.window (closedBall x₀ K))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P₂.map (PointConfig.window (closedBall x₀ K))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact probTvDist_eq_zero_iff.mp (htv K)

end WindowDetermination

/-! ### Fine Euclidean grid partition and cell interaction graph -/

section EuclideanGrid

/-- Scaled integer grid center `m ↦ a * u m` in `EuclideanSpace ℝ (Fin d)`. -/
def gridCenter {d : ℕ} (a : ℝ) (u : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun m : Fin d ↦ a * (u m : ℝ)

/-- Definitional unfolding of `gridCenter`. -/
theorem gridCenter_def {d : ℕ} (a : ℝ) (u : Fin d → ℤ) :
    gridCenter a u = WithLp.toLp 2 fun m : Fin d ↦ a * (u m : ℝ) := rfl

/-- Coordinate evaluation of `gridCenter a u`. -/
@[simp, grind =] theorem gridCenter_apply {d : ℕ} (a : ℝ) (u : Fin d → ℤ) (m : Fin d) :
    (gridCenter a u).ofLp m = a * (u m : ℝ) := rfl

/-- Half-open `a`-mesh grid cube centered at `gridCenter a u` in `EuclideanSpace ℝ (Fin d)`. -/
def gridCube {d : ℕ} (a : ℝ) (u : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ m : Fin d, a * (u m : ℝ) - a / 2 < x.ofLp m ∧ x.ofLp m ≤ a * (u m : ℝ) + a / 2}

/-- Definitional unfolding of `gridCube`. -/
theorem gridCube_def {d : ℕ} (a : ℝ) (u : Fin d → ℤ) :
    gridCube a u =
      {x | ∀ m : Fin d, a * (u m : ℝ) - a / 2 < x.ofLp m ∧ x.ofLp m ≤ a * (u m : ℝ) + a / 2} :=
  rfl

/-- Membership characterization for `gridCube a u`. -/
@[simp, grind =] theorem mem_gridCube_iff {d : ℕ} {a : ℝ} {u : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gridCube a u ↔
      ∀ m : Fin d, a * (u m : ℝ) - a / 2 < x.ofLp m ∧ x.ofLp m ≤ a * (u m : ℝ) + a / 2 :=
  Iff.rfl

/-- Every `gridCube a u` is Borel measurable. -/
theorem measurableSet_gridCube {d : ℕ} (a : ℝ) (u : Fin d → ℤ) :
    MeasurableSet (gridCube a u) := by
  have heq : gridCube a u =
      ⋂ m : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp m) ⁻¹'
        Ioc (a * (u m : ℝ) - a / 2) (a * (u m : ℝ) + a / 2) := by
    ext x; simp [mem_gridCube_iff, mem_Ioc]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ (EuclideanSpace.proj m).continuous.measurable measurableSet_Ioc

/-- Euclidean distance from `x ∈ gridCube a u` to `gridCenter a u` is at most `√d · a / 2`. -/
theorem dist_gridCenter_le_of_mem_gridCube {d : ℕ} {a : ℝ} (ha : 0 ≤ a) {u : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCube a u) :
    dist x (gridCenter a u) ≤ Real.sqrt d * a / 2 := by
  rw [dist_eq_norm]
  have hsq : ‖x - gridCenter a u‖ ^ 2 ≤ (Real.sqrt d * a / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord (m : Fin d) : ((x - gridCenter a u).ofLp m) ^ 2 ≤ (a / 2) ^ 2 := by
      have hm := hx m
      rw [sq_le_sq, abs_of_nonneg (div_nonneg ha zero_le_two), PiLp.sub_apply, gridCenter_apply]
      exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    calc ∑ m : Fin d, ((x - gridCenter a u).ofLp m) ^ 2
      _ ≤ ∑ _ : Fin d, (a / 2) ^ 2 := Finset.sum_le_sum fun m _ ↦ hcoord m
      _ = (d : ℝ) * (a / 2) ^ 2 := by simp
      _ = (Real.sqrt d * a / 2) ^ 2 := by
        symm; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Every `gridCube a u` (`0 ≤ a`) is bounded. -/
theorem isBounded_gridCube {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Fin d → ℤ) :
    IsBounded (gridCube a u) :=
  (isBounded_closedBall (x := gridCenter a u) (r := Real.sqrt d * a / 2)).subset fun _ hx ↦
    mem_closedBall.mpr (dist_gridCenter_le_of_mem_gridCube ha hx)

/-- Every `gridCube a u` (`0 ≤ a`) has finite Lebesgue volume. -/
theorem volume_gridCube_ne_top {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube a u) ≠ ⊤ :=
  (isBounded_gridCube ha u).measure_lt_top.ne

/-- Unique grid multi-index `u : Fin d → ℤ` whose cube `gridCube a u` contains `x` (`0 < a`). -/
noncomputable def gridIndexOf {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d) : ℤ :=
  -Int.floor (1 / 2 - x.ofLp m / a)

/-- Definitional unfolding of `gridIndexOf`. -/
theorem gridIndexOf_def {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    gridIndexOf a x m = -Int.floor (1 / 2 - x.ofLp m / a) := rfl

/-- For `0 < a`, `x ∈ gridCube a u ↔ u = gridIndexOf a x`. -/
theorem mem_gridCube_iff_eq_gridIndexOf {d : ℕ} {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin d)} {u : Fin d → ℤ} :
    x ∈ gridCube a u ↔ u = gridIndexOf a x := by
  constructor
  · intro hx; funext m; simp only [gridIndexOf]
    have hm := hx m
    have hd1 : -1 / 2 < x.ofLp m / a - (u m : ℝ) := by
      have hdiv := div_lt_div_of_pos_right (show -a / 2 < x.ofLp m - a * (u m : ℝ) by linarith) ha
      rw [sub_div, mul_div_cancel_left₀ _ ha.ne'] at hdiv
      have : (-a / 2) / a = -1 / 2 := by field_simp
      linarith
    have hd2 : x.ofLp m / a - (u m : ℝ) ≤ 1 / 2 := by
      have hdiv := div_le_div_of_nonneg_right
        (show x.ofLp m - a * (u m : ℝ) ≤ a / 2 by linarith) ha.le
      rw [sub_div, mul_div_cancel_left₀ _ ha.ne'] at hdiv
      have : (a / 2) / a = 1 / 2 := by field_simp
      linarith
    have hfl : Int.floor (1 / 2 - x.ofLp m / a) = -u m := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    rw [hfl, neg_neg]
  · rintro rfl m; simp only [gridIndexOf]
    set q : ℝ := 1 / 2 - x.ofLp m / a
    have h1 : -1 / 2 < x.ofLp m / a + ((Int.floor q : ℤ) : ℝ) := by
      have : 1 / 2 - x.ofLp m / a < ((Int.floor q : ℤ) : ℝ) + 1 := Int.lt_floor_add_one q
      linarith
    have h2 : x.ofLp m / a + ((Int.floor q : ℤ) : ℝ) ≤ 1 / 2 := by
      have : ((Int.floor q : ℤ) : ℝ) ≤ 1 / 2 - x.ofLp m / a := Int.floor_le q
      linarith
    have hm1 := mul_lt_mul_of_pos_left h1 ha
    have hm2 := mul_le_mul_of_nonneg_left h2 ha.le
    have hrew : a * (x.ofLp m / a + ((Int.floor q : ℤ) : ℝ)) =
        x.ofLp m - a * ((-Int.floor q : ℤ) : ℝ) := by
      push_cast; rw [mul_add, mul_div_cancel₀ _ ha.ne']; ring
    exact ⟨by linarith, by linarith⟩

/-- Every point `x` belongs to `gridCube a (gridIndexOf a x)` when `0 < a`. -/
theorem mem_gridCube_gridIndexOf {d : ℕ} {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ gridCube a (gridIndexOf a x) :=
  (mem_gridCube_iff_eq_gridIndexOf ha).mpr rfl

/-- The cubes `gridCube a u` (`u : Fin d → ℤ`) are pairwise disjoint when `0 < a`. -/
theorem gridCube_pairwiseDisjoint {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Pairwise (Disjoint on gridCube (d := d) a) := fun _ _ huv ↦
  Set.disjoint_left.mpr fun _ hxu hxv ↦
    huv (((mem_gridCube_iff_eq_gridIndexOf ha).mp hxu).trans
      ((mem_gridCube_iff_eq_gridIndexOf ha).mp hxv).symm)

/-- Finite integer hypercube `[-M, M]^d` in `Fin d → ℤ`. -/
def gridBox (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

/-- Definitional unfolding of `gridBox`. -/
theorem gridBox_def (d M : ℕ) :
    gridBox d M = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ) := rfl

/-- Membership in `gridBox d M` holds iff every coordinate has `|u m| ≤ M`. -/
@[simp, grind =] theorem mem_gridBox_iff {d M : ℕ} {u : Fin d → ℤ} :
    u ∈ gridBox d M ↔ ∀ m : Fin d, -(M : ℤ) ≤ u m ∧ u m ≤ (M : ℤ) := by
  simp [gridBox, Fintype.mem_piFinset, Finset.mem_Icc]

/-- If `0 < a` and `L < a * ((M : ℝ) + 1 / 2)`, then `closedBall 0 L` is covered by the finite box
`cellUnion (gridCube a) (gridBox d M)`. (Strict `<` is sharp because `gridCube a (-M)` is open on
the left at `-a * (M + 1 / 2)`.) -/
theorem closedBall_subset_cellUnion_gridBox {d M : ℕ} {a L : ℝ} (ha : 0 < a)
    (hcov : L < a * ((M : ℝ) + 1 / 2)) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) L ⊆ cellUnion (gridCube a) (gridBox d M) := by
  intro x hx
  refine mem_cellUnion.mpr ⟨gridIndexOf a x, mem_gridBox_iff.mpr fun m ↦ ?_,
    mem_gridCube_gridIndexOf ha x⟩
  have hxm : |x.ofLp m| ≤ L := by
    have hnorm : ‖x‖ ≤ L := by simpa [mem_closedBall, dist_zero_right] using hx
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x m).trans hnorm
  have hc := (mem_gridCube_gridIndexOf ha x) m
  have hlt1 : a * (-(M : ℝ) - 1) < a * (gridIndexOf a x m : ℝ) := by
    calc a * (-(M : ℝ) - 1)
      _ = -(a * ((M : ℝ) + 1 / 2)) - a / 2 := by ring
      _ < -L - a / 2 := by linarith
      _ ≤ x.ofLp m - a / 2 := by linarith [(abs_le.mp hxm).1]
      _ ≤ a * (gridIndexOf a x m : ℝ) := by linarith [hc.2]
  have hlt2 : a * (gridIndexOf a x m : ℝ) < a * ((M : ℝ) + 1) := by
    calc a * (gridIndexOf a x m : ℝ)
      _ < x.ofLp m + a / 2 := by linarith [hc.1]
      _ ≤ L + a / 2 := by linarith [(abs_le.mp hxm).2]
      _ < a * ((M : ℝ) + 1 / 2) + a / 2 := by linarith
      _ = a * ((M : ℝ) + 1) := by ring
  have hu1 : -(M : ℝ) - 1 < (gridIndexOf a x m : ℝ) :=
    lt_of_mul_lt_mul_left hlt1 ha.le
  have hu2 : (gridIndexOf a x m : ℝ) < (M : ℝ) + 1 :=
    lt_of_mul_lt_mul_left hlt2 ha.le
  have hz1 : -(M : ℤ) - 1 < gridIndexOf a x m := by exact_mod_cast hu1
  have hz2 : gridIndexOf a x m < (M : ℤ) + 1 := by exact_mod_cast hu2
  omega

/-- Geometric cell graph on `Fin d → ℤ`: distinct cells `u ≠ v` are adjacent iff
`dist (gridCenter a u) (gridCenter a v) ≤ r + √d · a`. -/
noncomputable def gridCellGraph {d : ℕ} (a r : ℝ) : SimpleGraph (Fin d → ℤ) :=
  SimpleGraph.geometricGraph (gridCenter (d := d) a) (r + Real.sqrt d * a)

/-- Definitional unfolding of `gridCellGraph`. -/
theorem gridCellGraph_def {d : ℕ} (a r : ℝ) :
    gridCellGraph (d := d) a r =
      SimpleGraph.geometricGraph (gridCenter (d := d) a) (r + Real.sqrt d * a) := rfl

/-- Adjacency characterization for `gridCellGraph a r`. -/
@[simp, grind =] theorem gridCellGraph_adj_iff {d : ℕ} (a r : ℝ) (u v : Fin d → ℤ) :
    (gridCellGraph a r).Adj u v ↔
      u ≠ v ∧ dist (gridCenter a u) (gridCenter a v) ≤ r + Real.sqrt d * a :=
  SimpleGraph.geometricGraph_adj (gridCenter a) (r + Real.sqrt d * a) u v

/-- Any `IsFiniteRangePotential φ r` respects `gridCellGraph a r` (`0 ≤ a`). -/
theorem pairPotentialRespectsGraph_gridCellGraph {d : ℕ} {a r : ℝ} (ha : 0 ≤ a)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_range : IsFiniteRangePotential φ r) :
    PairPotentialRespectsGraph (gridCellGraph a r) (gridCube a) φ := by
  rw [pairPotentialRespectsGraph_iff]
  intro u v huv hnot x hx y hy
  refine isFiniteRangePotential_iff.mp hφ_range x y ?_
  have hgt : r + Real.sqrt d * a < dist (gridCenter a u) (gridCenter a v) := by
    by_contra hle
    exact hnot ((gridCellGraph_adj_iff a r u v).mpr ⟨huv, not_lt.mp hle⟩)
  have htri1 := dist_triangle (gridCenter a u) x y
  have htri2 := dist_triangle (gridCenter a u) y (gridCenter a v)
  have hxu : dist (gridCenter a u) x ≤ Real.sqrt d * a / 2 := by
    rw [dist_comm]; exact dist_gridCenter_le_of_mem_gridCube ha hx
  have hyv : dist y (gridCenter a v) ≤ Real.sqrt d * a / 2 :=
    dist_gridCenter_le_of_mem_gridCube ha hy
  linarith

/-- Any two points in adjacent cells of `gridCellGraph a r` (`0 ≤ a`) lie at distance at most
`r + 2 * √d * a`. -/
theorem dist_le_of_gridCellGraph_adj {d : ℕ} {a r : ℝ} (ha : 0 ≤ a) {u v : Fin d → ℤ}
    (hadj : (gridCellGraph a r).Adj u v) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridCube a u) (hy : y ∈ gridCube a v) :
    dist x y ≤ r + 2 * Real.sqrt d * a := by
  have hc := ((gridCellGraph_adj_iff a r u v).mp hadj).2
  have hxu := dist_gridCenter_le_of_mem_gridCube ha hx
  have hyv : dist (gridCenter a v) y ≤ Real.sqrt d * a / 2 := by
    rw [dist_comm]; exact dist_gridCenter_le_of_mem_gridCube ha hy
  have htri1 := dist_triangle x (gridCenter a u) y
  have htri2 := dist_triangle (gridCenter a u) (gridCenter a v) y
  linarith

private lemma reachable_gilbert_of_isChain_gridCellGraph {d : ℕ} {a r r' : ℝ} (ha : 0 < a)
    (hrr' : r + 2 * Real.sqrt d * a ≤ r') {W : Finset (Fin d → ℤ)}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (pick : ∀ v : ↥W, cellOccupancy (gridCube a) W ω v = true →
      {x : ω.pts // x.1 ∈ gridCube a v.1}) :
    ∀ {l : List (Fin d → ℤ)} (hne : l ≠ [])
      (hopen : ∀ v ∈ l, ∃ hv : v ∈ W, cellOccupancy (gridCube a) W ω ⟨v, hv⟩ = true),
      l.IsChain (gridCellGraph a r).Adj →
      (gilbertConfigGraph r' ω).Reachable
        (pick ⟨l.head hne, (hopen _ (List.head_mem hne)).1⟩ (hopen _ (List.head_mem hne)).2).1
        (pick ⟨l.getLast hne, (hopen _ (List.getLast_mem hne)).1⟩
          (hopen _ (List.getLast_mem hne)).2).1
  | [], hne, _, _ => (hne rfl).elim
  | [_], _, _, _ => SimpleGraph.Reachable.refl _
  | u :: v :: t, _, hopen, hch => by
    obtain ⟨huv, hvt⟩ := List.isChain_cons_cons.mp hch
    have hopen' : ∀ w ∈ v :: t, ∃ hw : w ∈ W, cellOccupancy (gridCube a) W ω ⟨w, hw⟩ = true :=
      fun w hw ↦ hopen w (List.mem_cons_of_mem u hw)
    let pu := pick ⟨u, (hopen u (by simp)).1⟩ (hopen u (by simp)).2
    let pv := pick ⟨v, (hopen' v (by simp)).1⟩ (hopen' v (by simp)).2
    have hadj : (gilbertConfigGraph r' ω).Adj pu.1 pv.1 := by
      rw [gilbertConfigGraph_adj_iff]
      refine ⟨fun heq ↦ ?_, (dist_le_of_gridCellGraph_adj ha.le huv pu.2 pv.2).trans hrr'⟩
      have hval : pu.1.1 = pv.1.1 := congrArg Subtype.val heq
      exact ((gridCellGraph_adj_iff a r u v).mp huv).1
        (((mem_gridCube_iff_eq_gridIndexOf ha).mp pu.2).trans
          ((mem_gridCube_iff_eq_gridIndexOf ha).mp (hval ▸ pv.2)).symm)
    exact hadj.reachable.trans
      (reachable_gilbert_of_isChain_gridCellGraph ha hrr' pick (by simp) hopen' hvt)

/-- **Deterministic peeling-to-Gilbert path lift**: if `0 < a` and `r + 2 * √d * a ≤ r'`, any open
vertex path in `gridCellGraph a r` from `U` to `B` under `cellOccupancy (gridCube a) W ω` lifts to
a `HasGilbertPath r' (cellUnion (gridCube a) U) A ω` whenever `cellUnion (gridCube a) B ⊆ A`. -/
theorem hasGilbertPath_of_hasOpenVertexPath_gridCellGraph {d : ℕ} {a r r' : ℝ} (ha : 0 < a)
    (hrr' : r + 2 * Real.sqrt d * a ≤ r') {W U B : Finset (Fin d → ℤ)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hBA : cellUnion (gridCube a) B ⊆ A)
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hpath : HasOpenVertexPath (gridCellGraph a r) W U B (cellOccupancy (gridCube a) W ω)) :
    HasGilbertPath r' (cellUnion (gridCube a) U) A ω := by
  obtain ⟨l, hne, hhead, hlast, hopen, hch⟩ := hasOpenVertexPath_iff.mp hpath
  let pick (v : ↥W) (hv : cellOccupancy (gridCube a) W ω v = true) :
      {x : ω.pts // x.1 ∈ gridCube a v.1} := by
    have hne_pt : (ω.pts ∩ gridCube a v.1).Nonempty := cellOccupancy_eq_true_iff.mp hv
    exact ⟨⟨hne_pt.choose, hne_pt.choose_spec.1⟩, hne_pt.choose_spec.2⟩
  let x₀ := pick ⟨l.head hne, (hopen _ (List.head_mem hne)).1⟩ (hopen _ (List.head_mem hne)).2
  let y₀ := pick ⟨l.getLast hne, (hopen _ (List.getLast_mem hne)).1⟩
    (hopen _ (List.getLast_mem hne)).2
  exact hasGilbertPath_iff_reachable.mpr
    ⟨x₀.1, y₀.1, mem_cellUnion.mpr ⟨l.head hne, hhead, x₀.2⟩,
      hBA (mem_cellUnion.mpr ⟨l.getLast hne, hlast, y₀.2⟩),
      reachable_gilbert_of_isChain_gridCellGraph ha hrr' pick hne hopen hch⟩

end EuclideanGrid

/-! ### Main disagreement percolation uniqueness theorems -/

section DisagreementPercolationUniqueness

private lemma two_mul_sqrt_mul_div_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    2 * Real.sqrt d * (ε / (2 * ((d : ℝ) + 1))) ≤ ε := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsqrt : Real.sqrt d ≤ (d : ℝ) + 1 := by
    have hsq : (Real.sqrt d) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]; nlinarith [ (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ]
    exact le_of_sq_le_sq hsq hd1.le
  calc 2 * Real.sqrt d * (ε / (2 * ((d : ℝ) + 1)))
    _ ≤ 2 * ((d : ℝ) + 1) * (ε / (2 * ((d : ℝ) + 1))) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma nullSingletonClass_volume_euclidean (d : ℕ) (hd : 0 < d) :
    NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun x ↦ ?_⟩
  have hsub : ({x} : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall x 0 := by simp
  exact le_antisymm ((measure_mono hsub).trans_eq (by
    rw [volume_closedBall_eq_unitBallVolume x le_rfl, zero_pow hd.ne', zero_mul,
      ENNReal.ofReal_zero])) bot_le

/-- **Continuum Disagreement Percolation Uniqueness (Hofer-Temmel--Houdebert, `ε`-margin form)**:
for a symmetric Borel pair potential `φ` on `EuclideanSpace ℝ (Fin d)` of finite range `r : ℝ`, if
there exists `ε > 0` with `gilbertPercolationProb d z (r + ε) = 0`, then any two continuum Gibbs
measures `P₁, P₂` for `(volume, φ, z, β)` are equal (`P₁ = P₂`). -/
theorem eq_of_isContinuumGibbsMeasure_of_exists_eps_subcritical {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {r : ℝ} (hφ_range : IsFiniteRangePotential φ r) {z β : ℝ≥0}
    (hsub : ∃ ε > 0, gilbertPercolationProb d z (r + ε) = 0)
    {P₁ P₂ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hP₁ : IsContinuumGibbsMeasure volume φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure volume φ z β P₂) :
    P₁ = P₂ := by
  have := hP₁.isProbabilityMeasure; have := hP₂.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let E₀ := EuclideanSpace ℝ (Fin 0)
    have hgibbs_eq (γ₁ γ₂ : PointConfig E₀) :
        gibbsSpecMeasure (volume : Measure E₀) φ z β univ γ₁ =
          gibbsSpecMeasure (volume : Measure E₀) φ z β univ γ₂ := by
      have hbw (ω γ : PointConfig E₀) :
          windowBoltzmannWeight φ β univ ω γ =
            expNegENNReal ((β : ℝ≥0∞) * internalPairEnergy φ univ ω) := by
        simp [windowBoltzmannWeight_def, windowPairHamiltonian_def, boundaryPairEnergy_def]
      have hpart : windowPartitionFun (volume : Measure E₀) φ z β univ γ₁ =
          windowPartitionFun (volume : Measure E₀) φ z β univ γ₂ := by
        simp_rw [windowPartitionFun_def, hbw]
      simp_rw [gibbsSpecMeasure_def, hpart, hbw]
    have huniv_bdd : IsBounded (univ : Set E₀) :=
      (isBounded_closedBall (x := (0 : E₀)) (r := 0)).subset fun x _ ↦ by
        simp [Subsingleton.elim x 0]
    have hP_eq_spec (P : Measure (PointConfig E₀)) [IsProbabilityMeasure P]
        (hP : IsContinuumGibbsMeasure volume φ z β P) :
        P = gibbsSpecMeasure volume φ z β univ PointConfig.empty := by
      ext A hA
      have hdlr := hP.lintegral_eq huniv_bdd MeasurableSet.univ (f := A.indicator 1)
        (measurable_one.indicator hA)
      rw [lintegral_indicator_one hA] at hdlr
      simp only [PointConfig.concat_univ_window] at hdlr
      have hrhs : (∫⁻ γ, ∫⁻ ω, A.indicator 1 ω ∂gibbsSpecMeasure volume φ z β univ γ ∂P) =
          gibbsSpecMeasure volume φ z β univ PointConfig.empty A := by
        have hconst (γ : PointConfig E₀) :
            (∫⁻ ω, A.indicator 1 ω ∂gibbsSpecMeasure volume φ z β univ γ) =
              gibbsSpecMeasure volume φ z β univ PointConfig.empty A := by
          rw [lintegral_indicator_one hA, hgibbs_eq γ PointConfig.empty]
        simp_rw [hconst, lintegral_const, measure_univ, mul_one]
      exact hdlr.trans hrhs
    rw [hP_eq_spec P₁ hP₁, hP_eq_spec P₂ hP₂]
  · have : NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      nullSingletonClass_volume_euclidean d hd
    obtain ⟨ε, hε, hperc0⟩ := hsub
    let a : ℝ := ε / (2 * ((d : ℝ) + 1))
    have ha : 0 < a := div_pos hε (by positivity)
    have hmesh : 2 * Real.sqrt d * a ≤ ε := two_mul_sqrt_mul_div_le hε
    have hrr' : r + 2 * Real.sqrt d * a ≤ r + ε := by linarith
    let C := gridCube (d := d) a
    let G := gridCellGraph (d := d) a r
    have hC_disj : Pairwise (Disjoint on C) := gridCube_pairwiseDisjoint ha
    have hC_meas : ∀ u, MeasurableSet (C u) := measurableSet_gridCube a
    have hφ_graph : PairPotentialRespectsGraph G C φ :=
      pairPotentialRespectsGraph_gridCellGraph ha.le hφ_range
    refine eq_of_forall_probTvDist_map_closedBall_eq_zero 0 fun K ↦ ?_
    obtain ⟨MK, hMK⟩ := exists_nat_ge ((K : ℝ) / a)
    let U : Finset (Fin d → ℤ) := gridBox d MK
    have hK_sub_U : closedBall (0 : EuclideanSpace ℝ (Fin d)) K ⊆ cellUnion C U := by
      refine closedBall_subset_cellUnion_gridBox ha ?_
      have h1 : (K : ℝ) ≤ a * (MK : ℝ) := by
        have := mul_le_mul_of_nonneg_left hMK ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      linarith
    have hU_bdd : IsBounded (cellUnion C U) :=
      isBounded_cellUnion fun u _ ↦ isBounded_gridCube ha.le u
    have hU_meas : MeasurableSet (cellUnion C U) := measurableSet_cellUnion fun u _ ↦ hC_meas u
    have htv_K_le_U : probTvDist (P₁.map (PointConfig.window (closedBall 0 K)))
        (P₂.map (PointConfig.window (closedBall 0 K))) ≤
        probTvDist (P₁.map (PointConfig.window (cellUnion C U)))
          (P₂.map (PointConfig.window (cellUnion C U))) := by
      have hfac (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) :
          P.map (PointConfig.window (closedBall 0 K)) =
            (P.map (PointConfig.window (cellUnion C U))).map
              (PointConfig.window (closedBall 0 K)) := by
        rw [Measure.map_map (measurable_window_of_measurableSet measurableSet_closedBall)
          (measurable_window_of_measurableSet hU_meas)]
        congr 1; funext ω; simp [PointConfig.window_window, inter_eq_right.mpr hK_sub_U]
      rw [hfac P₁, hfac P₂]
      exact probTvDist_map_le (measurable_window_of_measurableSet measurableSet_closedBall) _ _
    have htv_bound (R : ℕ) :
        probTvDist (P₁.map (PointConfig.window (cellUnion C U)))
            (P₂.map (PointConfig.window (cellUnion C U))) ≤
          (poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
            {ω | HasGilbertPath (r + ε) (cellUnion C U) (closedBall 0 R)ᶜ ω} := by
      classical
      let rad : ℝ := max (K : ℝ) ((R : ℝ) + r + ε + 1)
      obtain ⟨MR, hMR⟩ := exists_nat_ge (rad / a)
      let M : ℕ := max MK MR
      let W : Finset (Fin d → ℤ) := gridBox d M
      have hUW : U ⊆ W := fun u hu ↦ mem_gridBox_iff.mpr fun m ↦ by
        have hm := (mem_gridBox_iff.mp hu) m
        have hle : (MK : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr (le_max_left MK MR)
        exact ⟨by omega, by omega⟩
      have hrad_sub_W : closedBall (0 : EuclideanSpace ℝ (Fin d)) rad ⊆ cellUnion C W := by
        refine closedBall_subset_cellUnion_gridBox ha ?_
        have hle_M : (MR : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right MK MR)
        have h1 : rad ≤ a * (MR : ℝ) := by
          have := mul_le_mul_of_nonneg_left hMR ha.le
          rwa [mul_div_cancel₀ _ ha.ne'] at this
        have h2 : a * (MR : ℝ) ≤ a * (M : ℝ) := mul_le_mul_of_nonneg_left hle_M ha.le
        linarith
      let B : Finset (Fin d → ℤ) :=
        W.filter fun v ↦ ∃ x ∈ C v, ∃ y ∈ (cellUnion C W)ᶜ, dist x y ≤ r
      have hzero_ext : ∀ v ∈ W, v ∉ B → ∀ x ∈ C v, ∀ y ∈ (cellUnion C W)ᶜ, φ x y = 0 := by
        intro v hvW hvB x hx y hy
        refine isFiniteRangePotential_iff.mp hφ_range x y ?_
        by_contra hle
        exact hvB (Finset.mem_filter.mpr ⟨hvW, x, hx, y, hy, not_lt.mp hle⟩)
      have hB_compl : cellUnion C B ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
        intro z₀ hz₀
        obtain ⟨v, hvB, hzv⟩ := mem_cellUnion.mp hz₀
        obtain ⟨_, x, hxv, y, hyW, hxy⟩ := Finset.mem_filter.mp hvB
        have hy_gt : rad < dist y 0 := by
          by_contra hle; exact hyW (hrad_sub_W (mem_closedBall.mpr (not_lt.mp hle)))
        have hzx : dist z₀ x ≤ ε := by
          have h1 := dist_gridCenter_le_of_mem_gridCube ha.le hzv
          have h2 : dist (gridCenter a v) x ≤ Real.sqrt d * a / 2 := by
            rw [dist_comm]; exact dist_gridCenter_le_of_mem_gridCube ha.le hxv
          have htri := dist_triangle z₀ (gridCenter a v) x
          linarith
        have htri1 := dist_triangle y x 0
        have htri2 := dist_triangle x z₀ 0
        rw [dist_comm x z₀] at htri2
        have hxy' : dist y x ≤ r := by rwa [dist_comm]
        have hrad_ge : (R : ℝ) + r + ε + 1 ≤ rad := le_max_right _ _
        rw [mem_compl_iff, mem_closedBall, not_le]
        linarith
      have hpeel := probTvDist_map_window_le_of_isContinuumGibbsMeasure
        (G := G) (C := C) (ν := volume) hφ_symm hφ_meas hC_disj hC_meas hφ_graph
        hUW (fun v _ ↦ isBounded_gridCube ha.le v) (fun v _ ↦ volume_gridCube_ne_top ha.le v)
        hzero_ext hP₁ hP₂
      rw [cellBernoulliProb_eq_poissonConfigMeasure_real z volume hC_disj hC_meas W] at hpeel
      refine hpeel.trans ?_
      rw [measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ?_)
      exact hasGilbertPath_of_hasOpenVertexPath_gridCellGraph ha hrr' hB_compl hω
    have htend_enn :=
      tendsto_poissonConfigMeasure_hasGilbertPath_compl_closedBall_of_eq_zero hperc0 hU_bdd hU_meas
    have htend_real : Tendsto
        (fun R : ℕ ↦ (poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))).real
          {ω | HasGilbertPath (r + ε) (cellUnion C U) (closedBall 0 R)ᶜ ω}) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn
      simpa [measureReal_def, Function.comp_def] using h
    have hle0 : probTvDist (P₁.map (PointConfig.window (cellUnion C U)))
        (P₂.map (PointConfig.window (cellUnion C U))) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend_real htv_bound
    exact le_antisymm (htv_K_le_U.trans hle0) (probTvDist_nonneg _ _)

/-- **Range-zero uniqueness**: if `φ` is a symmetric Borel pair potential with `φ x y = 0` for all
distinct points (`IsFiniteRangePotential φ 0`), then the continuum Gibbs measure on
`EuclideanSpace ℝ (Fin d)` is unique at every activity `z` and inverse temperature `β`. -/
theorem eq_of_isContinuumGibbsMeasure_of_finiteRange_zero {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_range : IsFiniteRangePotential φ 0) {z β : ℝ≥0}
    {P₁ P₂ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hP₁ : IsContinuumGibbsMeasure volume φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure volume φ z β P₂) :
    P₁ = P₂ := by
  refine eq_of_isContinuumGibbsMeasure_of_exists_eps_subcritical hφ_symm hφ_meas hφ_range
    ?_ hP₁ hP₂
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, zero_lt_one, gilbertPercolationProb_zero_dim z _⟩
  · by_cases hz : z = 0
    · subst hz; exact ⟨1, zero_lt_one, gilbertPercolationProb_zero_left d _⟩
    · have hz_pos : (0 : ℝ) < (z : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have hv_pos : 0 < unitBallVolume d := unitBallVolume_pos d
      let q : ℝ := 1 / (2 * (z : ℝ) * unitBallVolume d)
      have hq_pos : 0 < q := div_pos zero_lt_one (by positivity)
      let ε : ℝ := q ^ (1 / (d : ℝ))
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos hq_pos _
      refine ⟨ε, hε_pos, ?_⟩
      rw [zero_add]
      refine gilbertPercolationProb_eq_zero_of_mul_lt_one hε_pos.le ?_
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hpow : ε ^ d = q := by
        rw [← Real.rpow_natCast ε d, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hd_ne,
          Real.rpow_one]
      have hval : (z : ℝ≥0∞) * ENNReal.ofReal (ε ^ d * unitBallVolume d) =
          ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul z.coe_nonneg, hpow]
        congr 1; dsimp only [q]; field_simp [hz_pos.ne', hv_pos.ne']
      rw [hval, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)

/-- **Hofer-Temmel--Houdebert Continuum Disagreement Percolation Uniqueness Theorem**: for any
symmetric Borel pair potential `φ` of finite range `r ≥ 0` on `EuclideanSpace ℝ (Fin d)`, if
`(z : ℝ≥0∞) * ENNReal.ofReal (r ^ d) < unitConnectionThreshold d`, then there is at most one
continuum Gibbs measure for `(volume, φ, z, β)`. -/
theorem eq_of_isContinuumGibbsMeasure_of_mul_lt_unitConnectionThreshold {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {r : ℝ} (hr : 0 ≤ r) (hφ_range : IsFiniteRangePotential φ r) {z β : ℝ≥0}
    (hz : (z : ℝ≥0∞) * ENNReal.ofReal (r ^ d) < unitConnectionThreshold d)
    {P₁ P₂ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hP₁ : IsContinuumGibbsMeasure volume φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure volume φ z β P₂) :
    P₁ = P₂ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact eq_of_isContinuumGibbsMeasure_of_finiteRange_zero hφ_symm hφ_meas hφ_range hP₁ hP₂
  · refine eq_of_isContinuumGibbsMeasure_of_exists_eps_subcritical hφ_symm hφ_meas hφ_range
      ?_ hP₁ hP₂
    have hcont : Continuous fun s : ℝ ↦ (z : ℝ≥0∞) * ENNReal.ofReal (s ^ d) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (ENNReal.continuous_ofReal.comp (continuous_pow d))
    have hev : ∀ᶠ s : ℝ in 𝓝 r,
        (z : ℝ≥0∞) * ENNReal.ofReal (s ^ d) < unitConnectionThreshold d :=
      (isOpen_Iio.preimage hcont).mem_nhds hz
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ / 2, half_pos hδ,
      gilbertPercolationProb_eq_zero_of_mul_lt_unitConnectionThreshold (by linarith) ?_⟩
    refine hball (y := r + δ / 2) ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ

/-- **Quotient form (`z < z_c(d) / r^d` in `ℝ≥0∞`)** of continuum disagreement percolation
uniqueness for `0 < r`. -/
theorem eq_of_isContinuumGibbsMeasure_of_lt_threshold_div {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {r : ℝ} (hr : 0 < r) (hφ_range : IsFiniteRangePotential φ r) {z β : ℝ≥0}
    (hz : (z : ℝ≥0∞) < unitConnectionThreshold d / ENNReal.ofReal (r ^ d))
    {P₁ P₂ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hP₁ : IsContinuumGibbsMeasure volume φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure volume φ z β P₂) :
    P₁ = P₂ := by
  have hr_ne0 : ENNReal.ofReal (r ^ d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
  exact eq_of_isContinuumGibbsMeasure_of_mul_lt_unitConnectionThreshold
    hφ_symm hφ_meas hr.le hφ_range
    ((ENNReal.lt_div_iff_mul_lt (Or.inl hr_ne0) (Or.inl ENNReal.ofReal_ne_top)).mp hz) hP₁ hP₂

/-- **Real-valued threshold form (`(z : ℝ) < z_c(d).toReal / r^d`)** when
`unitConnectionThreshold d ≠ ⊤` (`0 < r`). -/
theorem eq_of_isContinuumGibbsMeasure_of_lt_toReal_threshold_div {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {r : ℝ} (hr : 0 < r) (hφ_range : IsFiniteRangePotential φ r) {z β : ℝ≥0}
    (htop : unitConnectionThreshold d ≠ ⊤)
    (hz : (z : ℝ) < (unitConnectionThreshold d).toReal / r ^ d)
    {P₁ P₂ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hP₁ : IsContinuumGibbsMeasure volume φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure volume φ z β P₂) :
    P₁ = P₂ := by
  refine eq_of_isContinuumGibbsMeasure_of_mul_lt_unitConnectionThreshold
    hφ_symm hφ_meas hr.le hφ_range ?_ hP₁ hP₂
  have hmul : (z : ℝ) * r ^ d < (unitConnectionThreshold d).toReal :=
    (lt_div_iff₀ (pow_pos hr d)).mp hz
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul z.coe_nonneg,
    ← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (unitConnectionThreshold_pos d).ne' htop)
    |>.mpr hmul

/-- **Explicit branching-bound uniqueness corollary (`z r^d v_d < 1`)**: if `0 ≤ r` and
`(z : ℝ) * r ^ d * unitBallVolume d < 1`, then there is at most one continuum Gibbs measure for
`(volume, φ, z, β)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem eq_of_isContinuumGibbsMeasure_of_mul_unitBallVolume_lt_one {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {r : ℝ} (hr : 0 ≤ r) (hφ_range : IsFiniteRangePotential φ r) {z β : ℝ≥0}
    (hz : (z : ℝ) * r ^ d * unitBallVolume d < 1)
    {P₁ P₂ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hP₁ : IsContinuumGibbsMeasure volume φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure volume φ z β P₂) :
    P₁ = P₂ := by
  refine eq_of_isContinuumGibbsMeasure_of_mul_lt_unitConnectionThreshold
    hφ_symm hφ_meas hr hφ_range ?_ hP₁ hP₂
  have hv_pos := unitBallVolume_pos d
  have hlt_inv : (z : ℝ) * r ^ d < (unitBallVolume d)⁻¹ :=
    ((lt_div_iff₀ hv_pos).mpr hz).trans_eq (one_div (unitBallVolume d))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul z.coe_nonneg]
  exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hv_pos) |>.mpr hlt_inv).trans_le
    (inv_unitBallVolume_le_unitConnectionThreshold d)

end DisagreementPercolationUniqueness

/-! ### Non-vacuity witness -/

section Witness

/-- **Nontrivial `d = 1` witness**: on `EuclideanSpace ℝ (Fin 1)` at subcritical activity
`z = 1 / 4 < 1 / 2 = (unitBallVolume 1)⁻¹` and interaction range `r = 1`, the branching condition
`(1 / 4 : ℝ) * 1 ^ 1 * unitBallVolume 1 < 1` holds strictly, every hard-core / finite-range step
potential `φ(x, y) = 1_{dist x y ≤ 1}` has at most one continuum Gibbs measure at every `β : ℝ≥0`,
and at `β = 0` the homogeneous Poisson process is the unique continuum Gibbs measure. -/
theorem exists_continuumDisagreementPercolation_uniqueness_witness :
    Nontrivial (PointConfig (EuclideanSpace ℝ (Fin 1))) ∧
      ((1 / 4 : ℝ≥0) : ℝ) * (1 : ℝ) ^ 1 * unitBallVolume 1 < 1 ∧
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) ^ 1) < unitConnectionThreshold 1 ∧
      (∃ φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞,
        (∃ x y, φ x y ≠ 0) ∧ IsSymmetricPairPotential φ ∧
        Measurable (Function.uncurry φ) ∧ IsFiniteRangePotential φ 1 ∧
        (∀ (β : ℝ≥0) (P₁ P₂ : Measure (PointConfig (EuclideanSpace ℝ (Fin 1)))),
          IsContinuumGibbsMeasure volume φ (1 / 4) β P₁ →
          IsContinuumGibbsMeasure volume φ (1 / 4) β P₂ → P₁ = P₂) ∧
        (∃! P : Measure (PointConfig (EuclideanSpace ℝ (Fin 1))),
          IsContinuumGibbsMeasure volume φ (1 / 4) 0 P)) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  have hne : (PointConfig.empty : PointConfig E₁) ≠ PointConfig.singleton 0 := fun h ↦ by
    have := congrArg PointConfig.pts h
    simp [PointConfig.pts_empty, PointConfig.pts_singleton] at this
  have hbranch : ((1 / 4 : ℝ≥0) : ℝ) * (1 : ℝ) ^ 1 * unitBallVolume 1 < 1 := by
    rw [unitBallVolume_one]; push_cast; norm_num
  have hthresh : ((1 / 4 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) ^ 1) <
      unitConnectionThreshold 1 := by
    refine lt_of_lt_of_le ?_ unitConnectionThreshold_one_ge_half.1
    rw [one_pow, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by push_cast; norm_num)
  let S_pair : Set (E₁ × E₁) := {p | dist p.1 p.2 ≤ 1}
  have hS_meas : MeasurableSet S_pair :=
    isClosed_le continuous_dist continuous_const |>.measurableSet
  let φ : E₁ → E₁ → ℝ≥0∞ := fun x y ↦ S_pair.indicator 1 (x, y)
  have hφ_symm : IsSymmetricPairPotential φ := isSymmetricPairPotential_iff.mpr fun x y ↦ by
    dsimp only [φ]; by_cases h : dist x y ≤ 1
    · have h' : dist y x ≤ 1 := by rwa [dist_comm]
      simp [S_pair, h, h']
    · have h' : ¬ dist y x ≤ 1 := by rwa [dist_comm]
      simp [S_pair, h, h']
  have hφ_meas : Measurable (Function.uncurry φ) := measurable_one.indicator hS_meas
  have hφ_range : IsFiniteRangePotential φ 1 := isFiniteRangePotential_iff.mpr fun x y hgt ↦
    indicator_of_notMem (show (x, y) ∉ S_pair from not_le.mpr hgt) 1
  have hφ_nz : ∃ x y : E₁, φ x y ≠ 0 := ⟨0, 0, by simp [φ, S_pair]⟩
  have huniq : ∀ (β : ℝ≥0) (P₁ P₂ : Measure (PointConfig E₁)),
      IsContinuumGibbsMeasure volume φ (1 / 4) β P₁ →
      IsContinuumGibbsMeasure volume φ (1 / 4) β P₂ → P₁ = P₂ :=
    fun β P₁ P₂ h₁ h₂ ↦ eq_of_isContinuumGibbsMeasure_of_mul_unitBallVolume_lt_one
      hφ_symm hφ_meas zero_le_one hφ_range hbranch h₁ h₂
  have : NullSingletonClass (volume : Measure E₁) :=
    nullSingletonClass_volume_euclidean 1 zero_lt_one
  refine ⟨⟨⟨PointConfig.empty, PointConfig.singleton 0, hne⟩⟩, hbranch, hthresh,
    ⟨φ, hφ_nz, hφ_symm, hφ_meas, hφ_range, huniq,
      ⟨poissonConfigMeasure (1 / 4) volume,
        isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_beta volume φ (1 / 4),
        fun P hP ↦ huniq 0 P _ hP
          (isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_beta volume φ (1 / 4))⟩⟩⟩

end Witness

end ProbabilityTheory
