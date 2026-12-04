module

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical

import PaperLib.Probability.Percolation.PlanarPeierls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.InfinitePi

/-!
# Phase Transition and Dimensional Dichotomy for Poisson–Gilbert Percolation

This module establishes the complete dimensional phase-transition dichotomy for the homogeneous
Poisson–Gilbert connection graph on `EuclideanSpace ℝ (Fin d)`:

1. **One-dimensional non-percolation (`d = 1`)**: using mutually independent empty gap intervals
   of length `2` on both rays, every intensity `z : ℝ≥0` and radius `r : ℝ` satisfies
   `gilbertPercolationProb 1 z r = 0`, hence `unitConnectionThreshold 1 = ⊤`.
2. **Planar edge-box embedding (`2 ≤ d`)**: embedding `Combinatorics.Grid.gridGraphZ2` into the
   first two coordinates of `EuclideanSpace ℝ (Fin d)` at spacing `1 / 2`, we associate pairwise
   disjoint half-open coordinate boxes `edgeBox d e` of half-width `1 / (16 * (d + 1))` and equal
   volume `(1 / (8 * (d + 1))) ^ d` around the midpoint of each grid edge `e`. Any two points in
   boxes of edges sharing a vertex lie within Euclidean distance `5 / 8 ≤ 1`, and any point in a
   box of an edge incident to `(0, 0)` lies within distance `5 / 16 ≤ 1` of the origin.
3. **Deterministic cluster coupling and Poisson–Bernoulli pushforward**: declaring an edge open
   iff `ω.pts ∩ edgeBox d e` is nonempty yields a measurable map `edgeBoxOpenConfig d` pushing
   `poissonConfigMeasure z volume` forward to `gridGraphZ2.bondMeasure (edgeOpenProb d z)` with
   `edgeOpenProb d z = 1 - exp (-z * edgeBoxVolume d)`. Whenever the open bond cluster of `(0, 0)`
   is infinite, `gilbertOriginCluster d 1 ω` is infinite.
4. **Supercritical percolation and dimensional dichotomy**: applying the Peierls contour lower
   bound on `gridGraphZ2` (`bondTheta_gridGraphZ2_ge_of_seven_eighths_le`) gives an explicit
   supercritical threshold `supercriticalIntensity d := 3 * (8 * (d + 1)) ^ d`, proving
   `ENNReal.ofReal (27 / 32) ≤ gilbertPercolationProb d z 1` for all `z ≥ supercriticalIntensity d`,
   `unitConnectionThreshold d ≤ supercriticalIntensity d < ⊤`,
   `unitConnectionThreshold d < ⊤ ↔ 2 ≤ d`, and quantitative `ℝ`-valued bounds including the
   explicit `d = 2` witness `π⁻¹ ≤ (unitConnectionThreshold 2).toReal ≤ 1728`.

## Main declarations

- **One-dimensional non-percolation**: `gilbertPercolationProb_one_dim`,
  `unitConnectionThreshold_one`.
- **Edge-box geometry (`2 ≤ d`)**: `edgeBoxHalfWidth`, `edgeBoxVolume`, `embedGridVertex`,
  `gridEdgeMidpoint`, `edgeBox`, `measurableSet_edgeBox`, `volume_edgeBox`,
  `pairwise_disjoint_edgeBox`, `dist_zero_le_one_of_mem_edgeBox_origin`,
  `dist_le_one_of_mem_edgeBox_shared`.
- **Coupling & Bernoulli pushforward**: `edgeBoxOpenConfig`, `measurable_edgeBoxOpenConfig`,
  `edgeOpenProb`, `map_edgeBoxOpenConfig_poissonConfigMeasure`,
  `gilbertOriginInfEvent_of_bondCluster_infinite`, `bondTheta_le_gilbertPercolationProb`.
- **Supercriticality & dichotomy**: `supercriticalIntensity`,
  `twenty_seven_div_thirty_two_le_gilbertPercolationProb`,
  `unitConnectionThreshold_le_supercriticalIntensity`, `unitConnectionThreshold_ne_top`,
  `unitConnectionThreshold_lt_top`, `unitConnectionThreshold_lt_top_iff`,
  `unitConnectionThreshold_eq_top_iff`, `gilbertPercolationProb_pos_of_unitConnectionThreshold_lt`,
  `gilbertPercolationProb_pos_of_unitConnectionThreshold_lt_mul`,
  `inv_unitBallVolume_le_toReal_unitConnectionThreshold`, `toReal_unitConnectionThreshold_pos`,
  `toReal_unitConnectionThreshold_le_supercriticalIntensity`, `unitBallVolume_two`,
  `unitConnectionThreshold_two_witness`.
-/
public section
noncomputable section

open Bornology Combinatorics.Grid Filter Function MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Shared Poisson void-event independence and 1D non-percolation -/

private lemma measurable_ne_zero_bool : Measurable fun x : ℝ≥0∞ ↦ decide (x ≠ 0) := by
  have h : (fun x : ℝ≥0∞ ↦ decide (x ≠ 0)) = fun x ↦ if x = 0 then false else true := by
    funext x; by_cases hx : x = 0 <;> simp [hx]
  rw [h]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

private lemma poissonConfigMeasure_iInter_nonempty_eq_zero {d : ℕ} [NeZero d] (z : ℝ≥0)
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hAm : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Disjoint on A)) {V : ℝ} (hV : 0 ≤ V)
    (hvol : ∀ k, volume (A k) = ENNReal.ofReal V) :
    poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⋂ k : ℕ, {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | (ω.pts ∩ A k).Nonempty}) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let P := poissonConfigMeasure z (volume : Measure E)
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z (volume : Measure E)
  have hind := hprm.iIndepFun_eval hAm hdisj
  let ev (k : ℕ) : Set (PointConfig E) := {ω | (ω.pts ∩ A k).Nonempty}
  have hev_eq (k : ℕ) : ev k = (fun ω : PointConfig E ↦ ω.toMeasure (A k)) ⁻¹' {0}ᶜ := by
    ext ω
    simp only [ev, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff,
      ω.toMeasure_apply (hAm k), ENat.toENNReal_eq_zero, encard_eq_zero]
    exact nonempty_iff_ne_empty
  let q : ℝ≥0∞ := 1 - ENNReal.expNeg ((z : ℝ≥0∞) * ENNReal.ofReal V)
  have hq_eq (k : ℕ) : P (ev k) = q := by
    rw [show ev k = ({ω : PointConfig E | ω.pts ∩ A k = ∅})ᶜ by
        ext ω; simp [ev, nonempty_iff_ne_empty],
      prob_compl_eq_one_sub (measurableSet_pts_inter_eq_empty (hAm k))]
    dsimp only [P, q]
    rw [poissonConfigMeasure_inter_eq_empty z volume (hAm k), hvol k]
  have hq_lt : q < 1 := by
    have hexp_pos : (0 : ℝ≥0∞) < ENNReal.expNeg ((z : ℝ≥0∞) * ENNReal.ofReal V) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hV, ← ENNReal.coe_mul, ENNReal.expNeg_coe]
      exact ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr (Real.exp_pos _))
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hexp_pos.ne'
  have hle (N : ℕ) : P (⋂ k : ℕ, ev k) ≤ q ^ N := by
    calc P (⋂ k : ℕ, ev k)
      _ ≤ P (⋂ k ∈ Finset.range N, ev k) :=
          measure_mono fun ω hω ↦ mem_biInter fun k _ ↦ mem_iInter.mp hω k
      _ = ∏ k ∈ Finset.range N, P (ev k) :=
          hind.meas_biInter (S := Finset.range N) (s := ev) fun k _ ↦
            ⟨{0}ᶜ, (measurableSet_singleton 0).compl, (hev_eq k).symm⟩
      _ = q ^ N := by simp [hq_eq]
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) hle) bot_le

private def intervalBox1 (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioc a b}

private lemma measurableSet_intervalBox1 (a b : ℝ) : MeasurableSet (intervalBox1 a b) :=
  measurableSet_Ioc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable

private lemma volume_intervalBox1 (a b : ℝ) :
    volume (intervalBox1 a b) = ENNReal.ofReal (b - a) := by
  have hpre : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ⁻¹' intervalBox1 a b =
      univ.pi fun _ : Fin 1 ↦ Ioc a b := by
    ext f; simp [intervalBox1, Fin.forall_fin_one]
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
      (measurableSet_intervalBox1 a b).nullMeasurableSet, hpre, volume_pi, Measure.pi_pi,
    Fin.prod_univ_one, Real.volume_Ioc]

private lemma adj_coord0_abs_le_one {ω : PointConfig (EuclideanSpace ℝ (Fin 1))}
    {x y : (ω.insertPt 0).pts} (hadj : (gilbertConfigGraph 1 (ω.insertPt 0)).Adj x y) :
    |x.1 0 - y.1 0| ≤ 1 := by
  have h1 := ((gilbertConfigGraph_adj_iff 1 (ω.insertPt 0) x y).mp hadj).2
  rw [dist_eq_norm] at h1
  simpa [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (x.1 - y.1) 0).trans h1

private lemma walk_coord_le_of_posGap {ω : PointConfig (EuclideanSpace ℝ (Fin 1))} {a : ℝ}
    (ha : 0 ≤ a) (hgap : ω.pts ∩ intervalBox1 a (a + 2) = ∅) :
    ∀ {u v : (ω.insertPt 0).pts},
      (gilbertConfigGraph 1 (ω.insertPt 0)).Walk u v → u.1 0 ≤ a → v.1 0 ≤ a := by
  intro u v w
  induction w with
  | nil => exact id
  | @cons x y _ hadj _ ih =>
    intro hx; refine ih ?_
    have habs := abs_le.mp (adj_coord0_abs_le_one hadj)
    by_cases hy0 : y.1 = 0
    · simpa [hy0] using ha
    · have hyω : y.1 ∈ ω.pts :=
        (mem_insert_iff.mp (by simpa [PointConfig.pts_insertPt] using y.2)).resolve_left hy0
      by_contra hgt; push Not at hgt
      have hmem : y.1 ∈ ω.pts ∩ intervalBox1 a (a + 2) := ⟨hyω, hgt, by linarith⟩
      rw [hgap] at hmem; exact hmem

private lemma walk_coord_gt_of_negGap {ω : PointConfig (EuclideanSpace ℝ (Fin 1))} {a : ℝ}
    (ha : a < 0) (hgap : ω.pts ∩ intervalBox1 (a - 2) a = ∅) :
    ∀ {u v : (ω.insertPt 0).pts},
      (gilbertConfigGraph 1 (ω.insertPt 0)).Walk u v → a < u.1 0 → a < v.1 0 := by
  intro u v w
  induction w with
  | nil => exact id
  | @cons x y _ hadj _ ih =>
    intro hx; refine ih ?_
    have habs := abs_le.mp (adj_coord0_abs_le_one hadj)
    by_cases hy0 : y.1 = 0
    · simpa [hy0] using ha
    · have hyω : y.1 ∈ ω.pts :=
        (mem_insert_iff.mp (by simpa [PointConfig.pts_insertPt] using y.2)).resolve_left hy0
      by_contra hle; push Not at hle
      have hmem : y.1 ∈ ω.pts ∩ intervalBox1 (a - 2) a := ⟨hyω, by linarith, hle⟩
      rw [hgap] at hmem; exact hmem

/-- **One-dimensional non-percolation**: in `EuclideanSpace ℝ (Fin 1)`, the homogeneous
Poisson–Gilbert percolation probability vanishes for every intensity `z : ℝ≥0` and connection
radius `r : ℝ`. -/
theorem gilbertPercolationProb_one_dim (z : ℝ≥0) (r : ℝ) :
    gilbertPercolationProb 1 z r = 0 := by
  have hone (z' : ℝ≥0) : gilbertPercolationProb 1 z' 1 = 0 := by
    rw [gilbertPercolationProb_def]
    let posGap (k : ℕ) := intervalBox1 (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 3)
    let negGap (k : ℕ) := intervalBox1 (-(2 * (k : ℝ) + 3)) (-(2 * (k : ℝ) + 1))
    have hpos_disj : Pairwise (Disjoint on posGap) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hxi.2, hxj.1]
    have hneg_disj : Pairwise (Disjoint on negGap) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hxi.1, hxj.2]
    let Spos : Set (PointConfig (EuclideanSpace ℝ (Fin 1))) :=
      ⋂ k : ℕ, {ω | (ω.pts ∩ posGap k).Nonempty}
    let Sneg : Set (PointConfig (EuclideanSpace ℝ (Fin 1))) :=
      ⋂ k : ℕ, {ω | (ω.pts ∩ negGap k).Nonempty}
    have hsub : gilbertOriginInfEvent 1 1 ⊆ Spos ∪ Sneg := by
      intro ω hinf; by_contra hnot; rw [mem_union, not_or] at hnot
      have hpos : ∃ k : ℕ, ω.pts ∩ posGap k = ∅ := by
        simpa [Spos, Set.not_nonempty_iff_eq_empty] using hnot.1
      have hneg : ∃ m : ℕ, ω.pts ∩ negGap m = ∅ := by
        simpa [Sneg, Set.not_nonempty_iff_eq_empty] using hnot.2
      obtain ⟨k, hk⟩ := hpos; obtain ⟨m, hm⟩ := hneg
      have hR : gilbertOriginCluster 1 1 ω ⊆
          closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max (2 * (k : ℝ) + 1) (2 * (m : ℝ) + 1)) := by
        intro y hy
        rw [gilbertOriginCluster_def, gilbertClusterFrom_def] at hy
        rcases hy with ⟨_, ⟨w⟩⟩
        have hpos_eq : posGap k = intervalBox1 (2 * (k : ℝ) + 1) ((2 * (k : ℝ) + 1) + 2) := by
          simp only [posGap]; ring_nf
        have hneg_eq : negGap m = intervalBox1 (-(2 * (m : ℝ) + 1) - 2) (-(2 * (m : ℝ) + 1)) := by
          simp only [negGap]; ring_nf
        have hle := walk_coord_le_of_posGap (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)
          (hpos_eq ▸ hk) w (by simp only [Fin.isValue, PiLp.zero_apply]; positivity)
        have hgt := walk_coord_gt_of_negGap (by linarith : -(2 * (m : ℝ) + 1) < 0)
          (hneg_eq ▸ hm) w (by simp only [Fin.isValue, PiLp.zero_apply]; linarith)
        rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
        exact ⟨by linarith [le_max_right (2 * (k : ℝ) + 1) (2 * (m : ℝ) + 1)],
          hle.trans (le_max_left _ _)⟩
      have hfin : (gilbertOriginCluster 1 1 ω).Finite :=
        ((ω.insertPt 0).finite_inter isBounded_closedBall).subset fun y hy ↦
          ⟨gilbertClusterFrom_subset_insertPt 0 1 ω (mem_gilbertOriginCluster_iff.mp hy), hR hy⟩
      exact (mem_gilbertOriginInfEvent_iff.mp hinf) hfin
    have hPpos := poissonConfigMeasure_iInter_nonempty_eq_zero z'
      (fun _ ↦ measurableSet_intervalBox1 _ _) hpos_disj (by norm_num : (0 : ℝ) ≤ 2)
      fun _ ↦ by rw [volume_intervalBox1]; ring_nf
    have hPneg := poissonConfigMeasure_iInter_nonempty_eq_zero z'
      (fun _ ↦ measurableSet_intervalBox1 _ _) hneg_disj (by norm_num : (0 : ℝ) ≤ 2)
      fun _ ↦ by rw [volume_intervalBox1]; ring_nf
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (by rw [hPpos, hPneg, add_zero]))) bot_le
  rcases le_or_gt r 0 with hr | hr
  · exact gilbertPercolationProb_eq_zero_of_nonpos 1 z hr
  · rw [gilbertPercolationProb_scaling z hr]; exact hone _

/-- **One-dimensional critical threshold**: `unitConnectionThreshold 1 = ⊤`. -/
@[simp] theorem unitConnectionThreshold_one : unitConnectionThreshold 1 = ⊤ := by
  rw [unitConnectionThreshold_def, sSup_eq_top]; intro b hb
  exact ⟨b + 1, ⟨(b + 1).toNNReal, ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hb.ne, by simp⟩),
    gilbertPercolationProb_one_dim _ 1⟩, ENNReal.lt_add_right hb.ne one_ne_zero⟩

/-! ### 2. Planar edge-box embedding in `EuclideanSpace ℝ (Fin d)` -/

/-- Half-width `δ_d = 1 / (16 * (d + 1))` of the coordinate boxes around embedded `ℤ²` edge
midpoints in `EuclideanSpace ℝ (Fin d)`. -/
def edgeBoxHalfWidth (d : ℕ) : ℝ := 1 / (16 * ((d : ℝ) + 1))

/-- Definitional expansion of `edgeBoxHalfWidth`. -/
theorem edgeBoxHalfWidth_def (d : ℕ) : edgeBoxHalfWidth d = 1 / (16 * ((d : ℝ) + 1)) := (rfl)

/-- Positivity of `edgeBoxHalfWidth d`. -/
theorem edgeBoxHalfWidth_pos (d : ℕ) : 0 < edgeBoxHalfWidth d := by
  rw [edgeBoxHalfWidth_def]; positivity

/-- `edgeBoxHalfWidth d < 1 / 8`, ensuring pairwise disjointness of adjacent edge boxes. -/
theorem edgeBoxHalfWidth_lt_eighth (d : ℕ) : edgeBoxHalfWidth d < 1 / 8 := by
  rw [edgeBoxHalfWidth_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Volume `(2 * edgeBoxHalfWidth d) ^ d = (1 / (8 * (d + 1))) ^ d` of each edge box in
`EuclideanSpace ℝ (Fin d)`. -/
def edgeBoxVolume (d : ℕ) : ℝ := (2 * edgeBoxHalfWidth d) ^ d

/-- Definitional expansion of `edgeBoxVolume`. -/
theorem edgeBoxVolume_def (d : ℕ) : edgeBoxVolume d = (2 * edgeBoxHalfWidth d) ^ d := (rfl)

/-- Closed-form expression `edgeBoxVolume d = (1 / (8 * (d + 1))) ^ d`. -/
theorem edgeBoxVolume_eq (d : ℕ) : edgeBoxVolume d = (1 / (8 * ((d : ℝ) + 1))) ^ d := by
  rw [edgeBoxVolume_def, edgeBoxHalfWidth_def]; congr 1; field_simp; ring

/-- Positivity of `edgeBoxVolume d`. -/
theorem edgeBoxVolume_pos (d : ℕ) : 0 < edgeBoxVolume d :=
  pow_pos (mul_pos two_pos (edgeBoxHalfWidth_pos d)) d

/-- Coordinate embedding of `ℤ × ℤ` into the first two coordinates of `EuclideanSpace ℝ (Fin d)`
at lattice spacing `1 / 2`. -/
def embedGridVertex (d : ℕ) (u : ℤ × ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if i.1 = 0 then (u.1 : ℝ) / 2 else if i.1 = 1 then (u.2 : ℝ) / 2 else 0

/-- Definitional expansion of `embedGridVertex`. -/
theorem embedGridVertex_def (d : ℕ) (u : ℤ × ℤ) :
    embedGridVertex d u = WithLp.toLp 2 fun i : Fin d ↦
      if i.1 = 0 then (u.1 : ℝ) / 2 else if i.1 = 1 then (u.2 : ℝ) / 2 else 0 := (rfl)

/-- Coordinate evaluation of `embedGridVertex`. -/
@[simp, grind =] theorem embedGridVertex_apply (d : ℕ) (u : ℤ × ℤ) (i : Fin d) :
    embedGridVertex d u i =
      if i.1 = 0 then (u.1 : ℝ) / 2 else if i.1 = 1 then (u.2 : ℝ) / 2 else 0 := (rfl)

/-- The grid origin `(0, 0)` embeds at `0 ∈ EuclideanSpace ℝ (Fin d)`. -/
theorem embedGridVertex_zero (d : ℕ) : embedGridVertex d (0, 0) = 0 := by
  ext i; simp [embedGridVertex_apply]

/-- Midpoint of an undirected edge `e : Sym2 (ℤ × ℤ)` under `embedGridVertex d`. -/
def gridEdgeMidpoint (d : ℕ) (e : Sym2 (ℤ × ℤ)) : EuclideanSpace ℝ (Fin d) :=
  e.lift ⟨fun u v ↦ (1 / 2 : ℝ) • (embedGridVertex d u + embedGridVertex d v),
    fun u v ↦ by dsimp only; rw [add_comm]⟩

/-- Definitional expansion of `gridEdgeMidpoint`. -/
theorem gridEdgeMidpoint_def (d : ℕ) (e : Sym2 (ℤ × ℤ)) :
    gridEdgeMidpoint d e = e.lift
      ⟨fun u v ↦ (1 / 2 : ℝ) • (embedGridVertex d u + embedGridVertex d v),
        fun u v ↦ by dsimp only; rw [add_comm]⟩ := (rfl)

/-- Evaluation of `gridEdgeMidpoint` on an unordered pair `s(u, v)`. -/
@[simp, grind =] theorem gridEdgeMidpoint_mk (d : ℕ) (u v : ℤ × ℤ) :
    gridEdgeMidpoint d s(u, v) = (1 / 2 : ℝ) • (embedGridVertex d u + embedGridVertex d v) := (rfl)

/-- Half-open coordinate box of half-width `edgeBoxHalfWidth d` centered at the embedded midpoint of
an edge `e ∈ gridGraphZ2.edgeSet`. -/
def edgeBox (d : ℕ) (e : gridGraphZ2.edgeSet) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Ioc (gridEdgeMidpoint d e.1 k - edgeBoxHalfWidth d)
    (gridEdgeMidpoint d e.1 k + edgeBoxHalfWidth d)}

/-- Definitional expansion of `edgeBox`. -/
theorem edgeBox_def (d : ℕ) (e : gridGraphZ2.edgeSet) :
    edgeBox d e = {x | ∀ k : Fin d, x k ∈ Ioc (gridEdgeMidpoint d e.1 k - edgeBoxHalfWidth d)
      (gridEdgeMidpoint d e.1 k + edgeBoxHalfWidth d)} := (rfl)

/-- Every edge box `edgeBox d e` is Borel measurable. -/
theorem measurableSet_edgeBox (d : ℕ) (e : gridGraphZ2.edgeSet) :
    MeasurableSet (edgeBox d e) := by
  rw [show edgeBox d e = ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹'
      Ioc (gridEdgeMidpoint d e.1 k - edgeBoxHalfWidth d)
        (gridEdgeMidpoint d e.1 k + edgeBoxHalfWidth d) by ext x; simp [edgeBox_def]]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj k).continuous.measurable

/-- Every edge box `edgeBox d e` has Lebesgue volume `ENNReal.ofReal (edgeBoxVolume d)`. -/
theorem volume_edgeBox (d : ℕ) (e : gridGraphZ2.edgeSet) :
    volume (edgeBox d e) = ENNReal.ofReal (edgeBoxVolume d) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' edgeBox d e =
      univ.pi fun k : Fin d ↦ Ioc (gridEdgeMidpoint d e.1 k - edgeBoxHalfWidth d)
        (gridEdgeMidpoint d e.1 k + edgeBoxHalfWidth d) := by
    ext f; simp [edgeBox_def]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_edgeBox d e).nullMeasurableSet, hpre, volume_pi, Measure.pi_pi]
  have hterm (k : Fin d) :
      volume (Ioc (gridEdgeMidpoint d e.1 k - edgeBoxHalfWidth d)
        (gridEdgeMidpoint d e.1 k + edgeBoxHalfWidth d)) =
      ENNReal.ofReal (2 * edgeBoxHalfWidth d) := by rw [Real.volume_Ioc]; congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (mul_nonneg zero_le_two (edgeBoxHalfWidth_pos d).le),
    edgeBoxVolume_def]

private lemma sym2_eq_of_sum_eq_gridGraphZ2 {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (h1 : gridGraphZ2.Adj u₁ v₁) (h2 : gridGraphZ2.Adj u₂ v₂)
    (hs1 : u₁.1 + v₁.1 = u₂.1 + v₂.1) (hs2 : u₁.2 + v₁.2 = u₂.2 + v₂.2) :
    s(u₁, v₁) = s(u₂, v₂) := by
  rw [gridGraphZ2_adj_iff] at h1 h2
  rcases h1 with ⟨ha1, hb1 | hb1⟩ | ⟨ha1, hb1 | hb1⟩ <;>
    rcases h2 with ⟨ha2, hb2 | hb2⟩ | ⟨ha2, hb2 | hb2⟩ <;>
    first
    | exact False.elim (by omega)
    | (apply Sym2.eq_iff.mpr; left; exact ⟨Prod.ext (by omega) (by omega),
        Prod.ext (by omega) (by omega)⟩)
    | (apply Sym2.eq_iff.mpr; right; exact ⟨Prod.ext (by omega) (by omega),
        Prod.ext (by omega) (by omega)⟩)

private lemma quarter_le_abs_midpoint_diff {a b c e : ℤ} (hne : a + b ≠ c + e) :
    (1 : ℝ) / 4 ≤ |1 / 2 * ((a : ℝ) / 2 + (b : ℝ) / 2) - 1 / 2 * ((c : ℝ) / 2 + (e : ℝ) / 2)| := by
  have hint : (1 : ℝ) ≤ |((a + b - (c + e) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  rw [show (1 / 2 * ((a : ℝ) / 2 + (b : ℝ) / 2) - 1 / 2 * ((c : ℝ) / 2 + (e : ℝ) / 2)) =
      ((a + b - (c + e) : ℤ) : ℝ) / 4 by push_cast; ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- Distinct edges of `gridGraphZ2` have pairwise disjoint coordinate boxes `edgeBox d e` for
every dimension `d ≥ 2`. -/
theorem pairwise_disjoint_edgeBox {d : ℕ} (hd : 2 ≤ d) :
    Pairwise (Disjoint on edgeBox d) := by
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  rw [gridGraphZ2.mem_edgeSet] at he₁ he₂
  have hsum_ne : u₁.1 + v₁.1 ≠ u₂.1 + v₂.1 ∨ u₁.2 + v₁.2 ≠ u₂.2 + v₂.2 := by
    by_contra h; push Not at h
    exact hne (Subtype.ext (sym2_eq_of_sum_eq_gridGraphZ2 he₁ he₂ h.1 h.2))
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hdiff (k : Fin d) :
      |gridEdgeMidpoint d s(u₁, v₁) k - gridEdgeMidpoint d s(u₂, v₂) k| < 1 / 4 := by
    have h1 := hx₁ k; have h2 := hx₂ k; have hδ := edgeBoxHalfWidth_lt_eighth d
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases hsum_ne with hne1 | hne2
  · have hk := hdiff ⟨0, by omega⟩
    simp only [gridEdgeMidpoint_mk, PiLp.smul_apply, PiLp.add_apply, embedGridVertex_apply,
      ↓reduceIte, smul_eq_mul] at hk
    linarith [quarter_le_abs_midpoint_diff hne1]
  · have hk := hdiff ⟨1, by omega⟩
    simp only [gridEdgeMidpoint_mk, PiLp.smul_apply, PiLp.add_apply, embedGridVertex_apply,
      one_ne_zero, ↓reduceIte, smul_eq_mul] at hk
    linarith [quarter_le_abs_midpoint_diff hne2]

private lemma dist_mem_edgeBox_le {d : ℕ} (e : gridGraphZ2.edgeSet)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ edgeBox d e) :
    dist x (gridEdgeMidpoint d e.1) ≤ 1 / 16 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin d, ‖(x - gridEdgeMidpoint d e.1) k‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    calc ∑ k : Fin d, ‖(x - gridEdgeMidpoint d e.1) k‖ ^ 2
      _ ≤ ∑ _k : Fin d, (edgeBoxHalfWidth d) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have h := hx k; nlinarith [h.1, h.2]
      _ = (d : ℝ) * (edgeBoxHalfWidth d) ^ 2 := by simp
      _ ≤ (1 / 16 : ℝ) ^ 2 := by
          rw [edgeBoxHalfWidth_def, div_pow, one_pow, mul_pow, mul_div_assoc',
            div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))

private lemma dist_embedGridVertex_of_adj {d : ℕ} {u v : ℤ × ℤ} (h : gridGraphZ2.Adj u v) :
    dist (embedGridVertex d u) (embedGridVertex d v) ≤ 1 / 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hle : ∑ k : Fin d, ‖(embedGridVertex d u - embedGridVertex d v) k‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    have hcoord (k : Fin d) :
        ‖(embedGridVertex d u - embedGridVertex d v) k‖ ^ 2 =
        (if k.1 = 0 then (((u.1 - v.1 : ℤ) : ℝ) / 2) ^ 2 else 0) +
        (if k.1 = 1 then (((u.2 - v.2 : ℤ) : ℝ) / 2) ^ 2 else 0) := by
      simp only [PiLp.sub_apply, embedGridVertex_apply, Real.norm_eq_abs, sq_abs]
      rcases k with ⟨_ | _ | k, _⟩ <;> simp <;> ring
    simp_rw [hcoord, Finset.sum_add_distrib]
    have h0 : ∑ k : Fin d, (if k.1 = 0 then (((u.1 - v.1 : ℤ) : ℝ) / 2) ^ 2 else 0) ≤
        (((u.1 - v.1 : ℤ) : ℝ) / 2) ^ 2 := by
      by_cases hd0 : 0 < d
      · rw [Finset.sum_eq_single ⟨0, hd0⟩ (fun k _ hk ↦ by
            have : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0); simp [this]) (by simp)]; simp
      · rw [Finset.sum_eq_zero fun k _ ↦ by have := k.2; omega]; positivity
    have h1 : ∑ k : Fin d, (if k.1 = 1 then (((u.2 - v.2 : ℤ) : ℝ) / 2) ^ 2 else 0) ≤
        (((u.2 - v.2 : ℤ) : ℝ) / 2) ^ 2 := by
      by_cases hd1 : 1 < d
      · rw [Finset.sum_eq_single ⟨1, hd1⟩ (fun k _ hk ↦ by
            have : k.1 ≠ 1 := fun h1 ↦ hk (Fin.ext h1); simp [this]) (by simp)]; simp
      · rw [Finset.sum_eq_zero fun k _ ↦ by
            have : k.1 ≠ 1 := by omega
            simp [this]]
        positivity
    refine (add_le_add h0 h1).trans ?_
    rw [gridGraphZ2_adj_iff] at h
    rcases h with ⟨h1', h2' | h2'⟩ | ⟨h2', h1' | h1'⟩ <;> simp [h1', h2'] <;> norm_num
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))

private lemma dist_embedGridVertex_midpoint {d : ℕ} {e : gridGraphZ2.edgeSet} {u : ℤ × ℤ}
    (hu : u ∈ e.1) : dist (embedGridVertex d u) (gridEdgeMidpoint d e.1) ≤ 1 / 4 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  rw [gridGraphZ2.mem_edgeSet] at hs
  have hcalc (x y : ℤ × ℤ) (hadj : gridGraphZ2.Adj x y) :
      dist (embedGridVertex d x) (gridEdgeMidpoint d s(x, y)) ≤ 1 / 4 := by
    have hdiff : embedGridVertex d x - gridEdgeMidpoint d s(x, y) =
        (1 / 2 : ℝ) • (embedGridVertex d x - embedGridVertex d y) := by
      ext k; simp only [gridEdgeMidpoint_mk, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul]; ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← dist_eq_norm]
    linarith [dist_embedGridVertex_of_adj (d := d) hadj]
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact hcalc u b hs
  · change dist (embedGridVertex d u) (gridEdgeMidpoint d s(a, u)) ≤ 1 / 4
    rw [Sym2.eq_swap]; exact hcalc u a hs.symm

/-- Every point inside the edge box of an edge incident to `(0, 0)` lies within distance `1` of
the origin `0 ∈ EuclideanSpace ℝ (Fin d)`. -/
theorem dist_zero_le_one_of_mem_edgeBox_origin {d : ℕ} (e : gridGraphZ2.edgeSet)
    (he : (0, 0) ∈ e.1) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ edgeBox d e) :
    dist (0 : EuclideanSpace ℝ (Fin d)) x ≤ 1 := by
  have h1 := dist_embedGridVertex_midpoint (d := d) he
  rw [embedGridVertex_zero] at h1
  have h2 := dist_mem_edgeBox_le e hx
  rw [dist_comm] at h2
  linarith [dist_triangle (0 : EuclideanSpace ℝ (Fin d)) (gridEdgeMidpoint d e.1) x]

/-- Any two points belonging to edge boxes of edges sharing a vertex `u : ℤ × ℤ` lie within
Euclidean distance `1`. -/
theorem dist_le_one_of_mem_edgeBox_shared {d : ℕ} {e₁ e₂ : gridGraphZ2.edgeSet} {u : ℤ × ℤ}
    (h1 : u ∈ e₁.1) (h2 : u ∈ e₂.1) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ edgeBox d e₁) (hy : y ∈ edgeBox d e₂) :
    dist x y ≤ 1 := by
  have hm1 := dist_mem_edgeBox_le e₁ hx
  have hm2 := dist_mem_edgeBox_le e₂ hy
  have hu1 := dist_embedGridVertex_midpoint (d := d) h1
  have hu2 := dist_embedGridVertex_midpoint (d := d) h2
  rw [dist_comm] at hu1 hm2
  have hmid : dist (gridEdgeMidpoint d e₁.1) (gridEdgeMidpoint d e₂.1) ≤ 1 / 2 :=
    (dist_triangle _ (embedGridVertex d u) _).trans (by linarith)
  linarith [dist_triangle x (gridEdgeMidpoint d e₁.1) y,
    dist_triangle (gridEdgeMidpoint d e₁.1) (gridEdgeMidpoint d e₂.1) y]

/-! ### 3. Deterministic coupling and Poisson-to-Bernoulli pushforward -/

/-- Boolean edge configuration induced by a point configuration `ω`: an edge `e` of `gridGraphZ2`
is open iff `ω` places at least one point inside `edgeBox d e`. -/
def edgeBoxOpenConfig (d : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    gridGraphZ2.edgeSet → Bool := by
  classical
  exact fun e ↦ decide ((ω.pts ∩ edgeBox d e).Nonempty)

/-- Definitional expansion of `edgeBoxOpenConfig`. -/
theorem edgeBoxOpenConfig_def (d : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (e : gridGraphZ2.edgeSet) :
    edgeBoxOpenConfig d ω e = by
      classical exact decide ((ω.pts ∩ edgeBox d e).Nonempty) := (rfl)

/-- An edge `e` is open under `edgeBoxOpenConfig d ω` iff `ω` has a point in `edgeBox d e`. -/
@[simp, grind =] theorem edgeBoxOpenConfig_eq_true_iff (d : ℕ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (e : gridGraphZ2.edgeSet) :
    edgeBoxOpenConfig d ω e = true ↔ (ω.pts ∩ edgeBox d e).Nonempty := by
  classical simp [edgeBoxOpenConfig_def]

/-- An edge `e` is closed under `edgeBoxOpenConfig d ω` iff `ω.pts ∩ edgeBox d e = ∅`. -/
@[simp, grind =] theorem edgeBoxOpenConfig_eq_false_iff (d : ℕ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (e : gridGraphZ2.edgeSet) :
    edgeBoxOpenConfig d ω e = false ↔ ω.pts ∩ edgeBox d e = ∅ := by
  classical simp [edgeBoxOpenConfig_def, Set.not_nonempty_iff_eq_empty]

private lemma edgeBoxOpenConfig_eq_decide_toMeasure (d : ℕ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (e : gridGraphZ2.edgeSet) :
    edgeBoxOpenConfig d ω e = decide (ω.toMeasure (edgeBox d e) ≠ 0) := by
  rw [ω.toMeasure_apply (measurableSet_edgeBox d e)]
  by_cases h : (ω.pts ∩ edgeBox d e).Nonempty
  · have hne : (ω.pts ∩ edgeBox d e).encard.toENNReal ≠ 0 := by
      simp [ENat.toENNReal_eq_zero, encard_eq_zero, h.ne_empty]
    simp [(edgeBoxOpenConfig_eq_true_iff d ω e).mpr h, hne]
  · have heq : ω.pts ∩ edgeBox d e = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [(edgeBoxOpenConfig_eq_false_iff d ω e).mpr heq, heq]

/-- Each coordinate evaluation `ω ↦ edgeBoxOpenConfig d ω e` is measurable. -/
theorem measurable_edgeBoxOpenConfig_eval (d : ℕ) (e : gridGraphZ2.edgeSet) :
    Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ edgeBoxOpenConfig d ω e := by
  rw [show (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ edgeBoxOpenConfig d ω e) =
      (fun x : ℝ≥0∞ ↦ decide (x ≠ 0)) ∘ (fun ω ↦ ω.toMeasure (edgeBox d e)) from
    funext fun ω ↦ edgeBoxOpenConfig_eq_decide_toMeasure d ω e]
  exact measurable_ne_zero_bool.comp
    ((Measure.measurable_coe (measurableSet_edgeBox d e)).comp PointConfig.measurable_toMeasure)

/-- The induced Boolean configuration map `edgeBoxOpenConfig d` is measurable. -/
@[fun_prop] theorem measurable_edgeBoxOpenConfig (d : ℕ) :
    Measurable (edgeBoxOpenConfig d) :=
  measurable_pi_iff.mpr fun e ↦ measurable_edgeBoxOpenConfig_eval d e

private lemma mem_gilbertOriginCluster_of_dist_le_one {d : ℕ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gilbertOriginCluster d 1 ω) (hy : y ∈ ω.pts) (hdist : dist x y ≤ 1) :
    y ∈ gilbertOriginCluster d 1 ω := by
  rw [gilbertOriginCluster_def, gilbertClusterFrom_def] at hx ⊢
  have hy_ins : y ∈ (ω.insertPt 0).pts := by
    rw [PointConfig.pts_insertPt]; exact subset_insert _ _ hy
  rcases hx with ⟨hx_ins, hreach⟩
  refine ⟨hy_ins, hreach.trans ?_⟩
  by_cases hxy : x = y
  · exact (Subtype.ext hxy : (⟨x, hx_ins⟩ : (ω.insertPt 0).pts) = ⟨y, hy_ins⟩) ▸
      SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((gilbertConfigGraph_adj_iff _ _ _ _).mpr
      ⟨fun h ↦ hxy (congrArg Subtype.val h), hdist⟩)

private lemma mem_gilbertOriginCluster_of_walk_to_zero {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    ∀ {u : ℤ × ℤ},
      (gridGraphZ2.bondOpenGraph (edgeBoxOpenConfig d ω)).Walk u (0, 0) →
      ∀ (e : gridGraphZ2.edgeSet), u ∈ e.1 →
        ∀ x ∈ ω.pts ∩ edgeBox d e, x ∈ gilbertOriginCluster d 1 ω
  | _, .nil, e, hu, x, hx =>
    mem_gilbertOriginCluster_of_dist_le_one
      (mem_gilbertOriginCluster_iff.mpr (mem_gilbertClusterFrom_self 0 1 ω)) hx.1
      (dist_zero_le_one_of_mem_edgeBox_origin e hu hx.2)
  | _, .cons hadj rest, e, hu, x, hx => by
    let e₀ : gridGraphZ2.edgeSet := ⟨s(_, _), gridGraphZ2.mem_edgeSet.mpr hadj.1⟩
    obtain ⟨y, hy⟩ := (edgeBoxOpenConfig_eq_true_iff d ω e₀).mp hadj.2
    have hy_cl := mem_gilbertOriginCluster_of_walk_to_zero ω rest e₀ (Sym2.mem_mk_right _ _) y hy
    exact mem_gilbertOriginCluster_of_dist_le_one hy_cl hx.1
      (dist_le_one_of_mem_edgeBox_shared (Sym2.mem_mk_left _ _) hu hy.2 hx.2)

/-- **Deterministic cluster coupling**: if the induced bond percolation cluster of `(0, 0)` on
`gridGraphZ2` is infinite (for `2 ≤ d`), then `gilbertOriginCluster d 1 ω` is infinite. -/
theorem gilbertOriginInfEvent_of_bondCluster_infinite {d : ℕ} (hd : 2 ≤ d)
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hinf : (gridGraphZ2.bondCluster (edgeBoxOpenConfig d ω) (0, 0)).Infinite) :
    ω ∈ gilbertOriginInfEvent d 1 := by
  classical
  let σ := edgeBoxOpenConfig d ω
  let C := gridGraphZ2.bondCluster σ (0, 0)
  have hC_diff : (C \ {(0, 0)}).Infinite := hinf.sdiff (finite_singleton _)
  let Eopen : Set gridGraphZ2.edgeSet :=
    {e | (ω.pts ∩ edgeBox d e).Nonempty ∧
      ∀ x ∈ ω.pts ∩ edgeBox d e, x ∈ gilbertOriginCluster d 1 ω}
  have hE_inf : Eopen.Infinite := by
    intro hfin
    have hsub : C \ {(0, 0)} ⊆ ⋃ e ∈ Eopen, {z : ℤ × ℤ | z ∈ e.1} := by
      intro u hu
      obtain ⟨w⟩ := ((SimpleGraph.mem_bondCluster _ _ _ _).mp hu.1).symm
      cases w with
      | nil => exact absurd (mem_singleton (0, 0)) hu.2
      | @cons _ v _ hadj rest =>
        let e : gridGraphZ2.edgeSet := ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr hadj.1⟩
        exact mem_biUnion ⟨(edgeBoxOpenConfig_eq_true_iff d ω e).mp hadj.2, fun x hx ↦
          mem_gilbertOriginCluster_of_walk_to_zero ω (.cons hadj rest) e
            (Sym2.mem_mk_left u v) x hx⟩ (Sym2.mem_mk_left u v)
    have hfin_edge (e : gridGraphZ2.edgeSet) : ({z : ℤ × ℤ | z ∈ e.1} : Set (ℤ × ℤ)).Finite := by
      rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ a b =>
      exact (Set.Finite.insert a (finite_singleton b)).subset fun z hz ↦ by
        simpa [Sym2.mem_iff] using hz
    exact hC_diff ((hfin.biUnion fun e _ ↦ hfin_edge e).subset hsub)
  let pick (e : Eopen) : EuclideanSpace ℝ (Fin d) := e.2.1.choose
  have hpick_mem (e : Eopen) : pick e ∈ ω.pts ∩ edgeBox d e.1 := e.2.1.choose_spec
  have hpick_inj : Injective pick := fun e₁ e₂ hEq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (pairwise_disjoint_edgeBox hd (fun h ↦ hne (Subtype.ext h)))
      (hpick_mem e₁).2 (hEq ▸ (hpick_mem e₂).2)
  have : Infinite Eopen := hE_inf.to_subtype
  exact mem_gilbertOriginInfEvent_iff.mpr <| (Set.infinite_range_of_injective hpick_inj).mono
    (range_subset_iff.mpr fun e ↦ e.2.2 (pick e) (hpick_mem e))

/-- Edge-open probability `1 - exp (-z * edgeBoxVolume d) ∈ [0, 1]` for an edge box under
`poissonConfigMeasure z volume`. -/
def edgeOpenProb (d : ℕ) (z : ℝ≥0) : unitInterval :=
  ⟨1 - Real.exp (-((z : ℝ) * edgeBoxVolume d)),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg z.coe_nonneg (edgeBoxVolume_pos d).le))),
    by linarith [Real.exp_pos (-((z : ℝ) * edgeBoxVolume d))]⟩

/-- Definitional expansion of the real value of `edgeOpenProb`. -/
theorem coe_edgeOpenProb (d : ℕ) (z : ℝ≥0) :
    (edgeOpenProb d z : ℝ) = 1 - Real.exp (-((z : ℝ) * edgeBoxVolume d)) := (rfl)

private lemma map_eval_edgeBoxOpenConfig {d : ℕ} [NeZero d] (z : ℝ≥0) (e : gridGraphZ2.edgeSet) :
    (poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
        (fun ω ↦ edgeBoxOpenConfig d ω e) =
      bernoulliMeasure true false (edgeOpenProb d z) := by
  let P := poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hm := measurable_edgeBoxOpenConfig_eval d e
  have hvoid : P ((fun ω ↦ edgeBoxOpenConfig d ω e) ⁻¹' {false}) =
      ENNReal.ofReal (Real.exp (-((z : ℝ) * edgeBoxVolume d))) := by
    rw [show (fun ω ↦ edgeBoxOpenConfig d ω e) ⁻¹' {false} =
        {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | ω.pts ∩ edgeBox d e = ∅} by
      ext ω; simp [edgeBoxOpenConfig_eq_false_iff],
      poissonConfigMeasure_inter_eq_empty z volume (measurableSet_edgeBox d e),
      volume_edgeBox d e, ENNReal.ofReal_eq_coe_nnreal (edgeBoxVolume_pos d).le,
      ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
    congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hfalse : (P.map (fun ω ↦ edgeBoxOpenConfig d ω e)) {false} =
      bernoulliMeasure true false (edgeOpenProb d z) {false} := by
    rw [Measure.map_apply hm (measurableSet_singleton false), hvoid,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
      ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
    congr 1; ext; simp [unitInterval.symm, coe_edgeOpenProb]
  have htrue : (P.map (fun ω ↦ edgeBoxOpenConfig d ω e)) {true} =
      bernoulliMeasure true false (edgeOpenProb d z) {true} := by
    have hpre_eq : (fun ω ↦ edgeBoxOpenConfig d ω e) ⁻¹' {true} =
        ((fun ω ↦ edgeBoxOpenConfig d ω e) ⁻¹' {false})ᶜ := by
      ext ω
      simp [edgeBoxOpenConfig_eq_true_iff, edgeBoxOpenConfig_eq_false_iff,
        Set.nonempty_iff_ne_empty]
    rw [Measure.map_apply hm (measurableSet_singleton true), hpre_eq,
      prob_compl_eq_one_sub (hm (measurableSet_singleton false)), hvoid,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
      ← coe_edgeOpenProb d z, ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg _)]
    rfl
  refine Measure.ext fun s _ ↦ ?_
  have hs_cases : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = univ := by
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · right; right; right; ext b; cases b <;> simp [ht, hf]
    · right; left; ext b; cases b <;> simp [ht, hf]
    · right; right; left; ext b; cases b <;> simp [ht, hf]
    · left; ext b; cases b <;> simp [ht, hf]
  rcases hs_cases with rfl | rfl | rfl | rfl
  · simp
  · exact htrue
  · exact hfalse
  · have : IsProbabilityMeasure (P.map (fun ω ↦ edgeBoxOpenConfig d ω e)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    rw [measure_univ, measure_univ]

/-- **Poisson-to-Bernoulli bond pushforward**: for every `2 ≤ d` and `z : ℝ≥0`, pushing
`poissonConfigMeasure z volume` forward along `edgeBoxOpenConfig d` yields the homogeneous
Bernoulli bond percolation measure `gridGraphZ2.bondMeasure (edgeOpenProb d z)`. -/
theorem map_edgeBoxOpenConfig_poissonConfigMeasure {d : ℕ} (hd : 2 ≤ d) (z : ℝ≥0) :
    (poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
        (edgeBoxOpenConfig d) =
      gridGraphZ2.bondMeasure (edgeOpenProb d z) := by
  have : NeZero d := ⟨by omega⟩
  let P := poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hind_raw := hprm.iIndepFun_eval (measurableSet_edgeBox d) (pairwise_disjoint_edgeBox hd)
  have hind : iIndepFun (fun (e : gridGraphZ2.edgeSet) ω ↦ edgeBoxOpenConfig d ω e) P := by
    have hcomp := hind_raw.comp (fun _ x ↦ decide (x ≠ 0)) (fun _ ↦ measurable_ne_zero_bool)
    convert hcomp using 1
    funext e ω
    exact edgeBoxOpenConfig_eq_decide_toMeasure d ω e
  rw [show edgeBoxOpenConfig d = fun ω e ↦ edgeBoxOpenConfig d ω e from rfl,
    hind.map_fun_eq_infinitePi_map (fun e ↦ measurable_edgeBoxOpenConfig_eval d e),
    SimpleGraph.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  congr 1; funext e; exact map_eval_edgeBoxOpenConfig z e

/-- **Comparison with planar bond percolation**: for every `2 ≤ d` and `z : ℝ≥0`,
`ENNReal.ofReal (gridGraphZ2.bondTheta (edgeOpenProb d z) (0, 0))` is bounded above by
`gilbertPercolationProb d z 1`. -/
theorem bondTheta_le_gilbertPercolationProb {d : ℕ} (hd : 2 ≤ d) (z : ℝ≥0) :
    ENNReal.ofReal (gridGraphZ2.bondTheta (edgeOpenProb d z) (0, 0)) ≤
      gilbertPercolationProb d z 1 := by
  rw [SimpleGraph.bondTheta_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← map_edgeBoxOpenConfig_poissonConfigMeasure hd z,
    Measure.map_apply (measurable_edgeBoxOpenConfig d)
      (gridGraphZ2.measurableSet_bondInfClusterEvent (0, 0)),
    gilbertPercolationProb_def]
  exact measure_mono fun ω hω ↦ gilbertOriginInfEvent_of_bondCluster_infinite hd hω

/-! ### 4. Supercritical phase transition and dimensional dichotomy -/

/-- Explicit supercritical intensity upper bound `3 * (8 * (d + 1)) ^ d` for unit-radius
Poisson–Gilbert percolation in `EuclideanSpace ℝ (Fin d)`. -/
def supercriticalIntensity (d : ℕ) : ℝ≥0 := 3 * (8 * (d + 1) : ℝ≥0) ^ d

/-- Definitional expansion of `supercriticalIntensity`. -/
theorem supercriticalIntensity_def (d : ℕ) :
    supercriticalIntensity d = 3 * (8 * (d + 1) : ℝ≥0) ^ d := (rfl)

private lemma supercriticalIntensity_mul_edgeBoxVolume (d : ℕ) :
    (supercriticalIntensity d : ℝ) * edgeBoxVolume d = 3 := by
  rw [supercriticalIntensity_def, edgeBoxVolume_eq]; push_cast
  have hne : (8 * ((d : ℝ) + 1)) ^ d ≠ 0 := by positivity
  rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma seven_eighths_le_edgeOpenProb {d : ℕ} {z : ℝ≥0}
    (hz : supercriticalIntensity d ≤ z) :
    (7 : ℝ) / 8 ≤ (edgeOpenProb d z : ℝ) := by
  rw [coe_edgeOpenProb]
  have h3 : (3 : ℝ) ≤ (z : ℝ) * edgeBoxVolume d := by
    rw [← supercriticalIntensity_mul_edgeBoxVolume d]
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hz) (edgeBoxVolume_pos d).le
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
  have hexp_neg3 : Real.exp (-3) < 1 / 8 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp3
  linarith [Real.exp_le_exp.mpr (neg_le_neg h3)]

/-- **Supercritical percolation density lower bound**: for every `2 ≤ d` and every
`z ≥ supercriticalIntensity d`, the unit-radius Poisson–Gilbert percolation probability satisfies
`ENNReal.ofReal (27 / 32) ≤ gilbertPercolationProb d z 1`. -/
theorem twenty_seven_div_thirty_two_le_gilbertPercolationProb {d : ℕ} (hd : 2 ≤ d) {z : ℝ≥0}
    (hz : supercriticalIntensity d ≤ z) :
    ENNReal.ofReal (27 / 32 : ℝ) ≤ gilbertPercolationProb d z 1 :=
  (ENNReal.ofReal_le_ofReal
    (bondTheta_gridGraphZ2_ge_of_seven_eighths_le (seven_eighths_le_edgeOpenProb hz) (0, 0))).trans
    (bondTheta_le_gilbertPercolationProb hd z)

/-- Strict positivity of `gilbertPercolationProb d z 1` for `2 ≤ d` and
`z ≥ supercriticalIntensity d`. -/
theorem gilbertPercolationProb_pos_of_supercriticalIntensity_le {d : ℕ} (hd : 2 ≤ d) {z : ℝ≥0}
    (hz : supercriticalIntensity d ≤ z) :
    0 < gilbertPercolationProb d z 1 :=
  (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 27 / 32)).trans_le
    (twenty_seven_div_thirty_two_le_gilbertPercolationProb hd hz)

/-- **Explicit finite upper bound on the critical intensity**: for every `2 ≤ d`,
`unitConnectionThreshold d ≤ (supercriticalIntensity d : ℝ≥0∞)`. -/
theorem unitConnectionThreshold_le_supercriticalIntensity {d : ℕ} (hd : 2 ≤ d) :
    unitConnectionThreshold d ≤ (supercriticalIntensity d : ℝ≥0∞) :=
  unitConnectionThreshold_le_of_pos
    (gilbertPercolationProb_pos_of_supercriticalIntensity_le hd le_rfl)

/-- **Finiteness of the critical intensity (`2 ≤ d`)**: `unitConnectionThreshold d ≠ ⊤`. -/
theorem unitConnectionThreshold_ne_top {d : ℕ} (hd : 2 ≤ d) :
    unitConnectionThreshold d ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (unitConnectionThreshold_le_supercriticalIntensity hd)

/-- **Strict finiteness of the critical intensity (`2 ≤ d`)**: `unitConnectionThreshold d < ⊤`. -/
theorem unitConnectionThreshold_lt_top {d : ℕ} (hd : 2 ≤ d) :
    unitConnectionThreshold d < ⊤ :=
  (unitConnectionThreshold_ne_top hd).lt_top

/-- **Dimensional dichotomy (`< ⊤`)**: the Poisson–Gilbert critical intensity in `ℝ^d` is finite
if and only if `2 ≤ d`. -/
theorem unitConnectionThreshold_lt_top_iff (d : ℕ) :
    unitConnectionThreshold d < ⊤ ↔ 2 ≤ d := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_, unitConnectionThreshold_lt_top⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : d ≤ 1) with rfl | rfl <;> simp at hlt

/-- **Dimensional dichotomy (`= ⊤`)**: the Poisson–Gilbert critical intensity in `ℝ^d` equals `⊤`
if and only if `d ≤ 1`. -/
theorem unitConnectionThreshold_eq_top_iff (d : ℕ) :
    unitConnectionThreshold d = ⊤ ↔ d ≤ 1 := by
  constructor
  · intro h; by_contra hgt; exact (unitConnectionThreshold_ne_top (by omega)) h
  · intro h; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> simp

/-- Above `unitConnectionThreshold d`, unit-radius percolation occurs with positive probability. -/
theorem gilbertPercolationProb_pos_of_unitConnectionThreshold_lt {d : ℕ} {z : ℝ≥0}
    (hz : unitConnectionThreshold d < (z : ℝ≥0∞)) :
    0 < gilbertPercolationProb d z 1 := by
  by_contra hnot
  have hzero : gilbertPercolationProb d z 1 = 0 := le_antisymm (not_lt.mp hnot) bot_le
  rw [unitConnectionThreshold_def] at hz
  exact hz.not_ge (le_sSup ⟨z, rfl, hzero⟩)

/-- Scaling corollary: above `unitConnectionThreshold d < (z : ℝ≥0∞) * ENNReal.ofReal (r ^ d)`
(`0 < r`), percolation at radius `r` occurs with positive probability. -/
theorem gilbertPercolationProb_pos_of_unitConnectionThreshold_lt_mul {d : ℕ} {z : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hz : unitConnectionThreshold d < (z : ℝ≥0∞) * ENNReal.ofReal (r ^ d)) :
    0 < gilbertPercolationProb d z r := by
  rw [gilbertPercolationProb_scaling z hr]
  exact gilbertPercolationProb_pos_of_unitConnectionThreshold_lt <| by
    rwa [ENNReal.coe_mul, ← ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hr.le d)]

/-- Exact `ENNReal.ofReal` round-trip of `(unitConnectionThreshold d).toReal` for `2 ≤ d`. -/
theorem ofReal_toReal_unitConnectionThreshold {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal (unitConnectionThreshold d).toReal = unitConnectionThreshold d :=
  ENNReal.ofReal_toReal (unitConnectionThreshold_ne_top hd)

/-- **`ℝ`-valued branching lower bound (`2 ≤ d`)**:
`(unitBallVolume d)⁻¹ ≤ (unitConnectionThreshold d).toReal`. -/
theorem inv_unitBallVolume_le_toReal_unitConnectionThreshold {d : ℕ} (hd : 2 ≤ d) :
    (unitBallVolume d)⁻¹ ≤ (unitConnectionThreshold d).toReal := by
  have h := ENNReal.toReal_mono (unitConnectionThreshold_ne_top hd)
    (inv_unitBallVolume_le_unitConnectionThreshold d)
  rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr (unitBallVolume_pos d).le)] at h

/-- **`ℝ`-valued strict positivity (`2 ≤ d`)**: `0 < (unitConnectionThreshold d).toReal`. -/
theorem toReal_unitConnectionThreshold_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < (unitConnectionThreshold d).toReal :=
  (inv_pos.mpr (unitBallVolume_pos d)).trans_le
    (inv_unitBallVolume_le_toReal_unitConnectionThreshold hd)

/-- **`ℝ`-valued explicit upper bound (`2 ≤ d`)**:
`(unitConnectionThreshold d).toReal ≤ (supercriticalIntensity d : ℝ)`. -/
theorem toReal_unitConnectionThreshold_le_supercriticalIntensity {d : ℕ} (hd : 2 ≤ d) :
    (unitConnectionThreshold d).toReal ≤ (supercriticalIntensity d : ℝ) := by
  have h := ENNReal.toReal_mono ENNReal.coe_ne_top
    (unitConnectionThreshold_le_supercriticalIntensity hd)
  simpa using h

/-! ### 5. Exact planar volume and nontrivial `d = 2` witness -/

/-- The closed unit disk in `EuclideanSpace ℝ (Fin 2)` has area `π`. -/
@[simp, grind =] theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_def, EuclideanSpace.volume_closedBall]
  simp [Fintype.card_fin, Real.sq_sqrt Real.pi_pos.le, Real.Gamma_add_one one_ne_zero,
    Real.pi_pos.le]

/-- Explicit `d = 2` quantitative phase-transition witness:
`π⁻¹ ≤ (unitConnectionThreshold 2).toReal ≤ 1728`, `0 < unitConnectionThreshold 2 < ⊤`, and at
`z = 1728`, `ENNReal.ofReal (27 / 32) ≤ gilbertPercolationProb 2 1728 1`. -/
theorem unitConnectionThreshold_two_witness :
    Real.pi⁻¹ ≤ (unitConnectionThreshold 2).toReal ∧
      (unitConnectionThreshold 2).toReal ≤ 1728 ∧
      0 < (unitConnectionThreshold 2).toReal ∧
      unitConnectionThreshold 2 < ⊤ ∧
      ENNReal.ofReal (27 / 32 : ℝ) ≤ gilbertPercolationProb 2 1728 1 := by
  have hlow := inv_unitBallVolume_le_toReal_unitConnectionThreshold (d := 2) le_rfl
  rw [unitBallVolume_two] at hlow
  have hsup : supercriticalIntensity 2 = 1728 := by rw [supercriticalIntensity_def]; norm_num
  have hhigh := toReal_unitConnectionThreshold_le_supercriticalIntensity (d := 2) le_rfl
  rw [hsup] at hhigh
  exact ⟨hlow, by norm_num at hhigh; exact hhigh,
    toReal_unitConnectionThreshold_pos (d := 2) le_rfl,
    unitConnectionThreshold_lt_top (d := 2) le_rfl,
    twenty_seven_div_thirty_two_le_gilbertPercolationProb (d := 2) le_rfl
      (z := 1728) (by rw [hsup])⟩

end ProbabilityTheory
