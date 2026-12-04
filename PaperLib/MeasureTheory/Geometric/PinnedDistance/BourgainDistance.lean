module

public import PaperLib.MeasureTheory.Geometric.PinnedDistance.Basic

import PaperLib.Analysis.Fourier.DistanceSet.LargeDistances
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bourgain's Distance Set Theorem and Sharpness Witnesses

Proof under standard Lean axioms of Bourgain's planar distance set theorem
(`PaperLib.MeasureTheory.bourgain_planar_distanceSet`) and its arbitrary-dimension generalization
for $d \ge 2$ (`PaperLib.MeasureTheory.bourgain_distanceSet`,
Bourgain–Furstenberg–Katznelson–Weiss–Kolountzakis) for Lebesgue null-measurable subsets
$A \subseteq \mathbb{R}^d$ of positive upper ball set density, derived from
`MeasureTheory.realizesAllLargeDistances_of_hasPositiveUpperBallDensity` via the density and
distance-set bridges in `PaperLib.MeasureTheory.Geometric.PinnedDistance.Basic`, together with
Borel-measurable, `HasPositiveUpperBallSetDensity`, and real upper ball set density
`upperBallSetDensityReal` specializations.

This module also provides a half-line base case for general real normed spaces, a closed
first-quadrant intended-domain witness in $\mathbb{R}^2$, and a planar zero-density sharpness
witness (`PaperLib.MeasureTheory.integerLattice2`) showing the necessity of positive upper ball
set density.

## Main definitions

- `PaperLib.MeasureTheory.quadrant₂`: closed nonnegative first quadrant $[0, \infty)^2$ in
  $\mathbb{R}^2$.
- `PaperLib.MeasureTheory.integerLattice2`: planar integer lattice $\mathbb{Z}^2 \subseteq
  \mathbb{R}^2$.

## Main results

- `PaperLib.MeasureTheory.bourgain_distanceSet`: Bourgain–FKW–Kolountzakis distance set theorem in
  dimension $d \ge 2$ for Lebesgue null-measurable subsets $A \subseteq \mathbb{R}^d$ with
  `0 < upperBallSetDensity volume A`.
- `PaperLib.MeasureTheory.bourgain_planar_distanceSet`: planar ($d = 2$) Bourgain distance set
  theorem for Lebesgue null-measurable subsets $A \subseteq \mathbb{R}^2$ with
  `0 < upperBallSetDensity volume A`.
- `PaperLib.MeasureTheory.bourgain_planar_distanceSet_of_measurableSet`,
  `PaperLib.MeasureTheory.bourgain_planar_distanceSet_of_hasPositiveUpperBallSetDensity`,
  `PaperLib.MeasureTheory.bourgain_planar_distanceSet_of_upperBallSetDensityReal_pos`:
  Borel-measurable, predicate, and real-density forms.
- `PaperLib.MeasureTheory.Ioi_zero_subset_distanceSet_of_ray_subset`: half-line base case yielding
  $(0, \infty) \subseteq D(A)$.
- `PaperLib.MeasureTheory.quadrant₂_def`, `PaperLib.MeasureTheory.mem_quadrant₂`,
  `PaperLib.MeasureTheory.isClosed_quadrant₂`, `PaperLib.MeasureTheory.measurableSet_quadrant₂`,
  `PaperLib.MeasureTheory.upperBallSetDensity_quadrant₂_pos`,
  `PaperLib.MeasureTheory.Ioi_zero_subset_distanceSet_quadrant₂`: planar witness satisfying all
  hypotheses and conclusion of Bourgain's theorem.
- `PaperLib.MeasureTheory.integerLattice2_def`, `PaperLib.MeasureTheory.mem_integerLattice2`,
  `PaperLib.MeasureTheory.countable_integerLattice2`,
  `PaperLib.MeasureTheory.measurableSet_integerLattice2`,
  `PaperLib.MeasureTheory.upperBallSetDensity_integerLattice2`,
  `PaperLib.MeasureTheory.not_exists_Ioi_subset_distanceSet_integerLattice2`: zero-density sharpness
  witness in $\mathbb{R}^2$ via $\mathbb{Z}^2$.

## References

- J. Bourgain, *A Szemerédi type theorem for sets of positive density in $\mathbb{R}^k$*,
  Israel J. Math. **54** (1986), 307–316, `doi:10.1007/bf02764959`.
- H. Furstenberg, Y. Katznelson, and B. Weiss, *Ergodic theory and configurations in sets of
  positive density*, Mathematics of Ramsey Theory (1990), `doi:10.1007/978-3-642-72905-8_13`.
- M. N. Kolountzakis, *Distance sets corresponding to convex bodies*, Geom. Funct. Anal. **14**
  (2004), 734–744, `doi:10.1007/s00039-004-0472-9`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press (1995), `doi:10.1017/cbo9780511623813`,
  ISBN 0-521-46576-1.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, John Wiley & Sons
  (2003), `doi:10.1002/0470013850`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Bourgain's distance set theorem and corollaries -/

/-- **Bourgain–Furstenberg–Katznelson–Weiss–Kolountzakis distance set theorem**: in every dimension
$d \ge 2$, every Lebesgue null-measurable subset $A \subseteq \mathbb{R}^d$ of positive upper ball
set density admits a threshold $l > 0$ such that $(l, \infty) \subseteq D(A)$. -/
theorem bourgain_distanceSet {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_meas : NullMeasurableSet A volume)
    (hA_dens : 0 < upperBallSetDensity volume A) :
    ∃ l : ℝ, 0 < l ∧ Set.Ioi l ⊆ PaperLib.Metric.distanceSet A := by
  obtain ⟨B, hBA, hB_meas, hBAE⟩ := hA_meas.exists_measurable_subset_ae_eq
  have hB_dens : 0 < upperBallSetDensity volume B := by
    have heq : upperBallSetDensity volume B = upperBallSetDensity volume A := by
      rw [upperBallSetDensity_def, upperBallSetDensity_def]
      refine Filter.limsup_congr (Filter.Eventually.of_forall fun R ↦ ?_)
      congr 1
      refine measure_congr ?_
      filter_upwards [hBAE] with x hx
      simp [hx]
    rwa [heq]
  have hB_ball : HasPositiveUpperBallDensity B :=
    HasPositiveUpperBallSetDensity.hasPositiveUpperBallDensity
      (hasPositiveUpperBallSetDensity_iff.mpr hB_dens)
  obtain ⟨l, hl, hsub⟩ :=
    (realizesAllLargeDistances_iff_exists_Ioi_subset B).mp
      (realizesAllLargeDistances_of_hasPositiveUpperBallDensity hd hB_meas hB_ball)
  exact ⟨l, hl, hsub.trans (PaperLib.Metric.distanceSet_mono hBA)⟩

/-- **Bourgain's planar distance set theorem** (Bourgain, *Israel J. Math.* **54** (1986),
307–316): every Lebesgue measurable subset $A \subseteq \mathbb{R}^2$ of positive upper ball
set density admits a threshold $l > 0$ such that $(l, \infty) \subseteq D(A)$. -/
theorem bourgain_planar_distanceSet
    {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA_meas : NullMeasurableSet A volume)
    (hA_dens : 0 < upperBallSetDensity volume A) :
    ∃ l : ℝ, 0 < l ∧ Set.Ioi l ⊆ PaperLib.Metric.distanceSet A :=
  bourgain_distanceSet (by decide : 2 ≤ 2) hA_meas hA_dens

/-- Borel-measurable specialization of Bourgain's planar distance set theorem. -/
theorem bourgain_planar_distanceSet_of_measurableSet
    {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA_meas : MeasurableSet A)
    (hA_dens : 0 < upperBallSetDensity volume A) :
    ∃ l : ℝ, 0 < l ∧ Set.Ioi l ⊆ PaperLib.Metric.distanceSet A :=
  bourgain_planar_distanceSet hA_meas.nullMeasurableSet hA_dens

/-- Predicate form of Bourgain's planar distance set theorem using
`HasPositiveUpperBallSetDensity`. -/
theorem bourgain_planar_distanceSet_of_hasPositiveUpperBallSetDensity
    {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA_meas : NullMeasurableSet A volume)
    (hA_dens : HasPositiveUpperBallSetDensity volume A) :
    ∃ l : ℝ, 0 < l ∧ Set.Ioi l ⊆ PaperLib.Metric.distanceSet A :=
  bourgain_planar_distanceSet hA_meas (hasPositiveUpperBallSetDensity_iff.mp hA_dens)

/-- Real-valued density form of Bourgain's planar distance set theorem using
`upperBallSetDensityReal`. -/
theorem bourgain_planar_distanceSet_of_upperBallSetDensityReal_pos
    {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA_meas : NullMeasurableSet A volume)
    (hA_dens : 0 < upperBallSetDensityReal volume A) :
    ∃ l : ℝ, 0 < l ∧ Set.Ioi l ⊆ PaperLib.Metric.distanceSet A :=
  bourgain_planar_distanceSet hA_meas ((upperBallSetDensityReal_pos_iff volume A).mp hA_dens)

/-! ### Unconditional half-line base case, planar witness, and lattice sharpness -/

/-- Unconditional half-line base case: if a subset `A` of a real normed space contains a half-line
`{x₀ + t • v | t ≥ 0}` with `v ≠ 0`, then `(0, ∞) ⊆ PaperLib.Metric.distanceSet A`. -/
theorem Ioi_zero_subset_distanceSet_of_ray_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} {x₀ v : E}
    (hv : v ≠ 0) (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ A) :
    Set.Ioi (0 : ℝ) ⊆ PaperLib.Metric.distanceSet A := by
  intro r hr
  rw [Set.mem_Ioi] at hr
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [PaperLib.Metric.mem_distanceSet]
  refine ⟨x₀, by simpa using hray 0 le_rfl, x₀ + (r / ‖v‖) • v,
    hray (r / ‖v‖) (div_nonneg hr.le hv_pos.le), ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hv_pos), div_mul_cancel₀ _ hv_pos.ne']

/-- The closed nonnegative first quadrant `[0, ∞)²` in `EuclideanSpace ℝ (Fin 2)`. -/
def quadrant₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Definitional unfolding of `PaperLib.MeasureTheory.quadrant₂`. -/
theorem quadrant₂_def :
    quadrant₂ = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.quadrant₂`. -/
@[grind =]
theorem mem_quadrant₂ {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quadrant₂ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 :=
  Iff.rfl

/-- The closed first quadrant `quadrant₂` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_quadrant₂ : IsClosed quadrant₂ := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
  exact (isClosed_Ici.preimage h0).inter (isClosed_Ici.preimage h1)

/-- The closed first quadrant `quadrant₂` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_quadrant₂ : MeasurableSet quadrant₂ :=
  isClosed_quadrant₂.measurableSet

/-- The closed first quadrant `quadrant₂` has positive upper ball set density with respect to
planar Lebesgue measure. -/
theorem upperBallSetDensity_quadrant₂_pos :
    0 < upperBallSetDensity volume quadrant₂ := by
  have hquarter : (1 / 4 : ℝ≥0∞) ≤ upperBallSetDensity volume quadrant₂ := by
    refine le_upperBallSetDensity_of_frequently volume quadrant₂ ?_
    refine (Filter.eventually_gt_atTop (0 : ℝ)).frequently.mono fun R hR ↦ ?_
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc 0 (R / 2))
    have hS_sub : S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∩ quadrant₂ := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_pi] at hx
      have hx0 : x 0 ∈ Set.Icc 0 (R / 2) := hx 0 trivial
      have hx1 : x 1 ∈ Set.Icc 0 (R / 2) := hx 1 trivial
      refine ⟨?_, hx0.1, hx1.1⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖x‖ ^ 2 < R ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h0 : (x 0) ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (by linarith [hx0.1]) hx0.2
        have h1 : (x 1) ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (by linarith [hx1.1]) hx1.2
        nlinarith [sq_pos_of_pos hR]
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ < Real.sqrt (R ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        _ = R := Real.sqrt_sq hR.le
    have hS_vol : volume S = ENNReal.ofReal ((R / 2) ^ 2) := by
      dsimp only [S]
      rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
        volume_pi_pi]
      simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0 ≤ R / 2)]
    have hpow_pos : 0 < R ^ 2 := sq_pos_of_pos hR
    have h4_eq : ENNReal.ofReal ((R / 2) ^ 2) / ENNReal.ofReal (R ^ 2) = (1 / 4 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_div_of_pos hpow_pos]
      have hval : (R / 2) ^ 2 / R ^ 2 = (1 / 4 : ℝ) := by
        field_simp [hR.ne']
        norm_num
      rw [hval, ENNReal.ofReal_div_of_pos (by norm_num)]
      simp [ENNReal.ofReal_ofNat]
    rw [finrank_euclideanSpace_fin]
    calc (1 / 4 : ℝ≥0∞)
        = volume S / ENNReal.ofReal (R ^ 2) := by rw [hS_vol, h4_eq]
      _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∩ quadrant₂) /
            ENNReal.ofReal (R ^ 2) :=
          ENNReal.div_le_div_right (measure_mono hS_sub) _
  exact lt_of_lt_of_le (ENNReal.div_pos one_ne_zero (by norm_num)) hquarter

/-- Unconditional intended-domain witness: the distance set of `quadrant₂` contains `(0, ∞)`. -/
theorem Ioi_zero_subset_distanceSet_quadrant₂ :
    Set.Ioi (0 : ℝ) ⊆ PaperLib.Metric.distanceSet quadrant₂ := by
  refine Ioi_zero_subset_distanceSet_of_ray_subset (x₀ := 0)
    (v := EuclideanSpace.single 0 1) ?_ fun t ht ↦ ?_
  · intro hv
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hv
    simp at h0
  · rw [mem_quadrant₂]
    simp [ht]

/-- The planar integer lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$. -/
def integerLattice2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ m n : ℤ, x 0 = m ∧ x 1 = n}

/-- Definitional unfolding of `PaperLib.MeasureTheory.integerLattice2`. -/
theorem integerLattice2_def :
    integerLattice2 = {x : EuclideanSpace ℝ (Fin 2) | ∃ m n : ℤ, x 0 = m ∧ x 1 = n} := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.integerLattice2`. -/
@[grind =]
theorem mem_integerLattice2 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ integerLattice2 ↔ ∃ m n : ℤ, x 0 = m ∧ x 1 = n :=
  Iff.rfl

/-- The planar integer lattice `integerLattice2` is countable. -/
theorem countable_integerLattice2 : integerLattice2.Countable := by
  let f : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  have hrange : integerLattice2 = Set.range f := by
    ext x
    constructor
    · rintro ⟨m, n, hm, hn⟩
      refine ⟨(m, n), ?_⟩
      ext i
      fin_cases i
      · simp [f, hm]
      · simp [f, hn]
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, by simp [f], by simp [f]⟩
  rw [hrange]
  exact Set.countable_range f

/-- The planar integer lattice `integerLattice2` is Borel measurable in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_integerLattice2 : MeasurableSet integerLattice2 :=
  countable_integerLattice2.measurableSet

/-- The planar integer lattice `integerLattice2` has zero upper ball set density. -/
theorem upperBallSetDensity_integerLattice2 :
    upperBallSetDensity volume integerLattice2 = 0 := by
  have hvol : volume integerLattice2 = 0 := countable_integerLattice2.measure_zero volume
  rw [upperBallSetDensity_def]
  have hzero : (fun R : ℝ ↦
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∩ integerLattice2) /
        ENNReal.ofReal (R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      fun _ : ℝ ↦ (0 : ℝ≥0∞) := by
    funext R
    rw [measure_mono_null Set.inter_subset_right hvol, ENNReal.zero_div]
  rw [hzero, Filter.limsup_const]

/-- Zero-density sharpness ($d = 2$): the planar integer lattice `integerLattice2` is Borel
measurable with zero upper ball set density, and its distance set contains no open interval
`(l, ∞)`. -/
theorem not_exists_Ioi_subset_distanceSet_integerLattice2 :
    ¬ ∃ l : ℝ, 0 < l ∧ Set.Ioi l ⊆ PaperLib.Metric.distanceSet integerLattice2 := by
  rintro ⟨l, _, hsub⟩
  have hcnt : (Set.Ioi l).Countable :=
    (PaperLib.Set.Countable.distanceSet countable_integerLattice2).mono hsub
  have hzero : volume (Set.Ioi l) = 0 := hcnt.measure_zero volume
  rw [Real.volume_Ioi] at hzero
  exact ENNReal.top_ne_zero hzero

end PaperLib.MeasureTheory
