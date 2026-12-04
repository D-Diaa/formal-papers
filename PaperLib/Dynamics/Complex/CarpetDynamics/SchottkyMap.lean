module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sierpiński Carpets, Relative Schottky Sets, Local Porosity, and Schottky Maps

This module develops foundations under standard Lean axioms for Sierpiński carpets on the Riemann
sphere `OnePoint ℂ`, planar relative Schottky sets, local porosity and its Lebesgue measure-zero
theorem via the Lebesgue density theorem, conformality at accumulation points, and Schottky maps
with their locality principle.

## Main definitions

- `PaperLib.Dynamics.IsSierpinskiCarpet`: Sierpiński carpets on `OnePoint ℂ` (complement of a
  null sequence of open Jordan domains with pairwise disjoint closures).
- `PaperLib.Dynamics.IsRelativeSchottkySet`: planar relative Schottky sets in a domain `D ⊆ ℂ`.
- `PaperLib.Dynamics.IsLocallyPorous`: locally porous subsets of `ℂ`.
- `PaperLib.Dynamics.IsConformalAtAccPt`, `PaperLib.Dynamics.IsSchottkyMap`: conformality at
  accumulation points and Schottky maps on relative Schottky sets.

## Main results

- `PaperLib.Dynamics.IsRelativeSchottkySet.accPt`: every point of a relative Schottky set is an
  accumulation point.
- `PaperLib.Dynamics.volume_eq_zero_of_isLocallyPorous`: every locally porous subset of `ℂ` has
  Lebesgue measure zero, proved unconditionally under standard Lean axioms via
  `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`.
- `PaperLib.Dynamics.IsSchottkyMap.mapsTo`, `PaperLib.Dynamics.IsSchottkyMap.continuousOn`,
  `PaperLib.Dynamics.IsSchottkyMap.isConformalAtAccPt`, `PaperLib.Dynamics.IsSchottkyMap.id`,
  `PaperLib.Dynamics.isSchottkyMap_of_local`: basic mapping properties, conformality, identity map,
  and locality principle for Schottky maps.
- Positive and negative witnesses: `PaperLib.Dynamics.exists_isSierpinskiCarpet`,
  `PaperLib.Dynamics.not_isSierpinskiCarpet_univ`,
  `PaperLib.Dynamics.not_isSierpinskiCarpet_empty`,
  `PaperLib.Dynamics.isRelativeSchottkySet_univ`,
  `PaperLib.Dynamics.not_isRelativeSchottkySet_empty_domain`,
  `PaperLib.Dynamics.not_isRelativeSchottkySet_tangent_disks`,
  `PaperLib.Dynamics.isLocallyPorous_realAxis`, `PaperLib.Dynamics.volume_realAxis_eq_zero`,
  `PaperLib.Dynamics.not_isLocallyPorous_ball`, `PaperLib.Dynamics.isConformalAtAccPt_id`.

## References

- Alan F. Beardon, *Iteration of Rational Functions*, Springer-Verlag, New York, 1991,
  `doi:10.1007/978-1-4612-4422-6`, ISBN `978-0-387-95151-5`.
- John Milnor, *Dynamics in One Complex Variable*, Vieweg, Braunschweig, 2000,
  `doi:10.1007/978-3-663-08092-3`, ISBN `978-3-663-08092-3`.
- Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`, ISBN `978-0-521-46576-2`.
- Mario Bonk, *Uniformization of Sierpiński carpets in the plane*, Invent. Math. (2011),
  `doi:10.1007/s00222-011-0325-8`.
- Mario Bonk, Mikhail Lyubich, and Sergei Merenkov, *Quasisymmetries of Sierpiński carpet Julia
  sets*, Adv. Math. (2016), `doi:10.1016/j.aim.2016.06.007`.
-/

public section

namespace PaperLib.Dynamics

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section Definitions

/-- A subset `S ⊆ OnePoint ℂ` is a *Sierpiński carpet* if it is closed with empty interior and is
the complement of a countable family of open Jordan domains `D k`—each admitting a single
homeomorphism `e : closure (D k) ≃ₜ Metric.closedBall (0 : ℂ) 1` mapping `D k` onto
`Metric.ball (0 : ℂ) 1` (and hence `frontier (D k)` onto `Metric.sphere (0 : ℂ) 1`)—whose closures
are pairwise disjoint and whose spherical chordal diameters tend to `0`. -/
@[expose] def IsSierpinskiCarpet (S : Set (OnePoint ℂ)) : Prop :=
  IsClosed S ∧ interior S = ∅ ∧
    ∃ D : ℕ → Set (OnePoint ℂ),
      (∀ k, IsOpen (D k)) ∧
      (∀ k, ∃ e : ↥(closure (D k)) ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1),
        ∀ x : ↥(closure (D k)), x.1 ∈ D k ↔ (e x : ℂ) ∈ Metric.ball (0 : ℂ) 1) ∧
      Pairwise (fun i j ↦ Disjoint (closure (D i)) (closure (D j))) ∧
      Filter.Tendsto
        (fun k ↦ sSup ((fun p : OnePoint ℂ × OnePoint ℂ ↦
          Complex.sphericalChordalDist p.1 p.2) '' (D k ×ˢ D k)))
        Filter.atTop (nhds 0) ∧
      S = (⋃ k, D k)ᶜ

/-- Characterization of `IsSierpinskiCarpet`. -/
@[grind =]
lemma isSierpinskiCarpet_iff {S : Set (OnePoint ℂ)} :
    IsSierpinskiCarpet S ↔
      IsClosed S ∧ interior S = ∅ ∧
        ∃ D : ℕ → Set (OnePoint ℂ),
          (∀ k, IsOpen (D k)) ∧
          (∀ k, ∃ e : ↥(closure (D k)) ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1),
            ∀ x : ↥(closure (D k)), x.1 ∈ D k ↔ (e x : ℂ) ∈ Metric.ball (0 : ℂ) 1) ∧
          Pairwise (fun i j ↦ Disjoint (closure (D i)) (closure (D j))) ∧
          Filter.Tendsto
            (fun k ↦ sSup ((fun p : OnePoint ℂ × OnePoint ℂ ↦
              Complex.sphericalChordalDist p.1 p.2) '' (D k ×ˢ D k)))
            Filter.atTop (nhds 0) ∧
          S = (⋃ k, D k)ᶜ := Iff.rfl

/-- Every Sierpiński carpet is closed in `OnePoint ℂ`. -/
lemma IsSierpinskiCarpet.isClosed {S : Set (OnePoint ℂ)} (hS : IsSierpinskiCarpet S) :
    IsClosed S := hS.1

/-- Every Sierpiński carpet has empty interior in `OnePoint ℂ`. -/
lemma IsSierpinskiCarpet.interior_eq_empty {S : Set (OnePoint ℂ)} (hS : IsSierpinskiCarpet S) :
    interior S = ∅ := hS.2.1

/-- A subset `S ⊆ ℂ` is a *relative Schottky set* in a domain `D ⊆ ℂ` if `D` is open,
preconnected, and nonempty, and `S = D \ ⋃ p ∈ B, Metric.ball p.1 p.2` for a countable collection
`B` of open disks whose closed balls lie in `D` and are pairwise disjoint. -/
@[expose] def IsRelativeSchottkySet (S D : Set ℂ) : Prop :=
  IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧
    ∃ B : Set (ℂ × ℝ), B.Countable ∧
      (∀ p ∈ B, 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ D) ∧
      B.Pairwise (fun p q ↦ Disjoint (Metric.closedBall p.1 p.2) (Metric.closedBall q.1 q.2)) ∧
      S = D \ ⋃ p ∈ B, Metric.ball p.1 p.2

/-- Characterization of `IsRelativeSchottkySet`. -/
@[grind =]
lemma isRelativeSchottkySet_iff {S D : Set ℂ} :
    IsRelativeSchottkySet S D ↔
      IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧
        ∃ B : Set (ℂ × ℝ), B.Countable ∧
          (∀ p ∈ B, 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ D) ∧
          B.Pairwise
            (fun p q ↦ Disjoint (Metric.closedBall p.1 p.2) (Metric.closedBall q.1 q.2)) ∧
          S = D \ ⋃ p ∈ B, Metric.ball p.1 p.2 := Iff.rfl

/-- The ambient domain of a relative Schottky set is open. -/
lemma IsRelativeSchottkySet.isOpen_domain {S D : Set ℂ} (hS : IsRelativeSchottkySet S D) :
    IsOpen D := hS.1

/-- The ambient domain of a relative Schottky set is preconnected. -/
lemma IsRelativeSchottkySet.isPreconnected_domain {S D : Set ℂ} (hS : IsRelativeSchottkySet S D) :
    IsPreconnected D := hS.2.1

/-- The ambient domain of a relative Schottky set is nonempty. -/
lemma IsRelativeSchottkySet.nonempty_domain {S D : Set ℂ} (hS : IsRelativeSchottkySet S D) :
    D.Nonempty := hS.2.2.1

/-- A relative Schottky set `S` in `D` is contained in `D`. -/
lemma IsRelativeSchottkySet.subset_domain {S D : Set ℂ} (hS : IsRelativeSchottkySet S D) :
    S ⊆ D := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hS
  exact Set.sdiff_subset

/-- Every point of a relative Schottky set `S ⊆ D` is an accumulation point of `S`. -/
theorem IsRelativeSchottkySet.accPt {S D : Set ℂ} (hS : IsRelativeSchottkySet S D)
    {x : ℂ} (hx : x ∈ S) : AccPt x (Filter.principal S) := by
  obtain ⟨hD_open, _, _, B, _, _, hB_disj, rfl⟩ := hS
  rw [accPt_iff_nhds]
  intro V hV
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV (hD_open.mem_nhds hx.1))
  have hB_open_disj :
      B.Pairwise (fun p q ↦ Disjoint (Metric.ball p.1 p.2) (Metric.ball q.1 q.2)) :=
    fun _ hp _ hq hne ↦
      (hB_disj hp hq hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  by_contra hnone
  push Not at hnone
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < δ := by dsimp [r]; linarith
  have hsphere_sub : Metric.sphere x r ⊆ ⋃ p ∈ B, Metric.ball p.1 p.2 := by
    intro y hy
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Metric.mem_sphere.mp hy]
      exact hr_lt
    have hy_ne : y ≠ x := by
      intro heq
      have := Metric.mem_sphere.mp hy
      rw [heq, dist_self] at this
      linarith
    have hy_VD : y ∈ V ∩ D := hδ_sub hy_ball
    have hy_notS : y ∉ D \ ⋃ p ∈ B, Metric.ball p.1 p.2 := fun hyS ↦
      hy_ne (hnone y ⟨hy_VD.1, hyS⟩)
    by_contra hy_notU
    exact hy_notS ⟨hy_VD.2, hy_notU⟩
  have hy0_mem : x + (r : ℂ) ∈ Metric.sphere x r := by
    rw [Metric.mem_sphere, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
  obtain ⟨p, hpB, hyp⟩ := Set.mem_iUnion₂.mp (hsphere_sub hy0_mem)
  have hcov : Metric.sphere x r ⊆
      Metric.ball p.1 p.2 ∪ ⋃ q ∈ B \ {p}, Metric.ball q.1 q.2 := by
    intro z hz
    obtain ⟨q, hqB, hzq⟩ := Set.mem_iUnion₂.mp (hsphere_sub hz)
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hzq)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨q, ⟨hqB, hqp⟩, hzq⟩)
  have hdisj_rest : Disjoint (Metric.ball p.1 p.2) (⋃ q ∈ B \ {p}, Metric.ball q.1 q.2) := by
    rw [Set.disjoint_iUnion₂_right]
    intro q ⟨hqB, hqp⟩
    exact hB_open_disj hpB hqB (Ne.symm hqp)
  have hrank : 1 < Module.rank ℝ ℂ := by
    have h2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    rw [← Module.finrank_eq_rank ℝ ℂ]
    norm_cast
    omega
  have hsphere_sub_p : Metric.sphere x r ⊆ Metric.ball p.1 p.2 :=
    (isPreconnected_sphere hrank x r).subset_left_of_subset_union isOpen_ball
      (isOpen_biUnion fun _ _ ↦ isOpen_ball) hdisj_rest hcov
      ⟨x + (r : ℂ), hy0_mem, hyp⟩
  have hym_mem : x - (r : ℂ) ∈ Metric.sphere x r := by
    rw [Metric.mem_sphere, Complex.dist_eq, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
  have h1 : dist (x + (r : ℂ)) p.1 < p.2 := Metric.mem_ball.mp (hsphere_sub_p hy0_mem)
  have h2 : dist (x - (r : ℂ)) p.1 < p.2 := Metric.mem_ball.mp (hsphere_sub_p hym_mem)
  have hx_ball : x ∈ Metric.ball p.1 p.2 := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hmid : x - p.1 =
        ((1 / 2 : ℝ) : ℂ) * ((x + (r : ℂ) - p.1) + (x - (r : ℂ) - p.1)) := by
      push_cast; ring
    rw [hmid, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(x + (r : ℂ) - p.1) + (x - (r : ℂ) - p.1)‖ ≤
        ‖x + (r : ℂ) - p.1‖ + ‖x - (r : ℂ) - p.1‖ := norm_add_le _ _
    rw [← Complex.dist_eq, ← Complex.dist_eq] at htri
    linarith
  exact hx.2 (Set.mem_iUnion₂.mpr ⟨p, hpB, hx_ball⟩)

/-- A subset `S ⊆ ℂ` is *locally porous* if every `p ∈ S` has an open neighborhood `U` and
constants `r₀ > 0`, `C ≥ 1` such that for every `q ∈ S ∩ U` and every `0 < r ≤ r₀`, there exists
an open disk `B(w, ρ)` disjoint from `S` meeting `B(q, r)` with `r / C ≤ 2 * ρ ≤ C * r`. -/
@[expose] def IsLocallyPorous (S : Set ℂ) : Prop :=
  ∀ p ∈ S, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ ∃ r₀ > 0, ∃ C ≥ 1,
    ∀ q ∈ S ∩ U, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ w : ℂ, ∃ ρ > 0, Disjoint (Metric.ball w ρ) S ∧
        (Metric.ball q r ∩ Metric.ball w ρ).Nonempty ∧
        r / C ≤ 2 * ρ ∧ 2 * ρ ≤ C * r

/-- Characterization of `IsLocallyPorous`. -/
@[grind =]
lemma isLocallyPorous_iff {S : Set ℂ} :
    IsLocallyPorous S ↔
      ∀ p ∈ S, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ ∃ r₀ > 0, ∃ C ≥ 1,
        ∀ q ∈ S ∩ U, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          ∃ w : ℂ, ∃ ρ > 0, Disjoint (Metric.ball w ρ) S ∧
            (Metric.ball q r ∩ Metric.ball w ρ).Nonempty ∧
            r / C ≤ 2 * ρ ∧ 2 * ρ ≤ C * r := Iff.rfl

/-- Every subset of a locally porous set is locally porous. -/
theorem IsLocallyPorous.subset {S T : Set ℂ} (hS : IsLocallyPorous S) (hTS : T ⊆ S) :
    IsLocallyPorous T := by
  intro p hp
  obtain ⟨U, hU, hpU, r₀, hr₀, C, hC, hpor⟩ := hS p (hTS hp)
  refine ⟨U, hU, hpU, r₀, hr₀, C, hC, fun q hq r hr hr₀' ↦ ?_⟩
  obtain ⟨w, ρ, hρ, hdisj, hmeet, hlo, hhi⟩ := hpor q ⟨hTS hq.1, hq.2⟩ r hr hr₀'
  exact ⟨w, ρ, hρ, hdisj.mono_right hTS, hmeet, hlo, hhi⟩

end Definitions

section PorousMeasureZero

private lemma density_ratio_le_of_porous_hole {S : Set ℂ} {q w : ℂ} {r ρ C : ℝ}
    (hr : 0 < r) (hC : 1 ≤ C)
    (hdisj : Disjoint (Metric.ball w ρ) S)
    (hmeet : (Metric.ball q r ∩ Metric.ball w ρ).Nonempty)
    (hlo : r / C ≤ 2 * ρ) (hhi : 2 * ρ ≤ C * r) :
    volume (S ∩ Metric.closedBall q ((C + 1) * r)) /
        volume (Metric.closedBall q ((C + 1) * r)) ≤
      1 - ENNReal.ofReal ((1 / (2 * C * (C + 1))) ^ 2) := by
  set R : ℝ := (C + 1) * r
  have hC1 : 0 < C + 1 := by linarith
  have hR : 0 < R := mul_pos hC1 hr
  have hsub : Metric.ball w ρ ⊆ Metric.closedBall q R := by
    obtain ⟨z₀, hz₀q, hz₀w⟩ := hmeet
    intro z hz
    rw [Metric.mem_closedBall]
    have h1 : dist z w < ρ := Metric.mem_ball.mp hz
    have h2 : dist w z₀ < ρ := by rw [dist_comm]; exact Metric.mem_ball.mp hz₀w
    have h3 : dist z₀ q < r := Metric.mem_ball.mp hz₀q
    linarith [dist_triangle z z₀ q, dist_triangle z w z₀]
  have hSsub : S ∩ Metric.closedBall q R ⊆ Metric.closedBall q R \ Metric.ball w ρ :=
    fun _ ⟨hzS, hzB⟩ ↦ ⟨hzB, fun hzw ↦ hdisj.notMem_of_mem_left hzw hzS⟩
  have hvol_w_fin : volume (Metric.ball w ρ) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hvol_R_pos : volume (Metric.closedBall q R) ≠ 0 := by
    rw [Complex.volume_closedBall]
    exact mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hR).ne')
      (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')
  have hvol_R_fin : volume (Metric.closedBall q R) ≠ ⊤ := by
    rw [Complex.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hmeas_le : volume (S ∩ Metric.closedBall q R) ≤
      volume (Metric.closedBall q R) - volume (Metric.ball w ρ) :=
    (measure_mono hSsub).trans_eq
      (measure_sdiff hsub measurableSet_ball.nullMeasurableSet hvol_w_fin)
  have hdiv_le : volume (S ∩ Metric.closedBall q R) / volume (Metric.closedBall q R) ≤
      1 - volume (Metric.ball w ρ) / volume (Metric.closedBall q R) := by
    calc volume (S ∩ Metric.closedBall q R) / volume (Metric.closedBall q R)
        ≤ (volume (Metric.closedBall q R) - volume (Metric.ball w ρ)) /
            volume (Metric.closedBall q R) := ENNReal.div_le_div_right hmeas_le _
      _ = volume (Metric.closedBall q R) / volume (Metric.closedBall q R) -
            volume (Metric.ball w ρ) / volume (Metric.closedBall q R) :=
        ENNReal.sub_div fun _ _ ↦ hvol_R_pos
      _ = 1 - volume (Metric.ball w ρ) / volume (Metric.closedBall q R) := by
        rw [ENNReal.div_self hvol_R_pos hvol_R_fin]
  have hc_pos : 0 < 1 / (2 * C * (C + 1)) := by positivity
  have hcR_le : (1 / (2 * C * (C + 1))) * R ≤ ρ := by
    have hC0 : (0 : ℝ) < C := by linarith
    have h1 : (1 / (2 * C * (C + 1))) * R = r / (2 * C) := by
      simp only [R]; field_simp [hC0.ne', hC1.ne']
    rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
    have hlo' : r ≤ 2 * ρ * C := (div_le_iff₀ hC0).mp hlo
    linarith
  have hvol_ratio : ENNReal.ofReal ((1 / (2 * C * (C + 1))) ^ 2) ≤
      volume (Metric.ball w ρ) / volume (Metric.closedBall q R) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hvol_R_pos) (Or.inl hvol_R_fin),
      Complex.volume_ball, Complex.volume_closedBall, ← mul_assoc,
      ENNReal.ofReal_pow hc_pos.le, ← mul_pow, ← ENNReal.ofReal_mul hc_pos.le]
    gcongr
  exact hdiv_le.trans (tsub_le_tsub_left hvol_ratio 1)

/-- Every locally porous subset of `ℂ` has Lebesgue measure zero. Proved unconditionally in standard
Lean axioms
from Mathlib's Lebesgue density theorem `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`. -/
theorem volume_eq_zero_of_isLocallyPorous {S : Set ℂ} (hS : IsLocallyPorous S) :
    MeasureTheory.volume S = 0 := by
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℂ) S 1
  have hnot : ∀ q ∈ S,
      ¬ (∀ {ι : Type} {l : Filter ι} (w : ι → ℂ) (δ : ι → ℝ) (_ : Tendsto δ l (𝓝[>] 0))
          (_ : ∀ᶠ j in l, q ∈ Metric.closedBall (w j) (1 * δ j)),
          Tendsto (fun j ↦ volume (S ∩ Metric.closedBall (w j) (δ j)) /
            volume (Metric.closedBall (w j) (δ j))) l (𝓝 1)) := by
    intro q hq hd
    obtain ⟨U, _, hqU, r₀, hr₀, C, hC, hpor⟩ := hS q hq
    have hC1 : 0 < C + 1 := by linarith
    let δ : ℕ → ℝ := fun n ↦ (C + 1) * (r₀ / ((n : ℝ) + 1))
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ mul_pos hC1 (div_pos hr₀ (by positivity))
    have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hδ_pos)
      have h1 : Tendsto (fun n : ℕ ↦ r₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat r₀).comp (tendsto_add_atTop_nat 1)
      simpa [δ] using h1.const_mul (C + 1)
    have hq_mem : ∀ᶠ n in atTop, q ∈ Metric.closedBall q (1 * δ n) :=
      Eventually.of_forall fun n ↦ Metric.mem_closedBall_self (by linarith [hδ_pos n])
    have htend := hd (fun _ ↦ q) δ hδ_tendsto hq_mem
    have hbound : ∀ n : ℕ, volume (S ∩ Metric.closedBall q (δ n)) /
        volume (Metric.closedBall q (δ n)) ≤
          1 - ENNReal.ofReal ((1 / (2 * C * (C + 1))) ^ 2) := by
      intro n
      set r : ℝ := r₀ / ((n : ℝ) + 1)
      have hr_pos : 0 < r := div_pos hr₀ (by positivity)
      have hr_le : r ≤ r₀ := div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨w, ρ, _, hdisj, hmeet, hlo, hhi⟩ := hpor q ⟨hq, hqU⟩ r hr_pos hr_le
      exact density_ratio_le_of_porous_hole hr_pos hC hdisj hmeet hlo hhi
    have h1le : (1 : ℝ≥0∞) ≤ 1 - ENNReal.ofReal ((1 / (2 * C * (C + 1))) ^ 2) :=
      le_of_tendsto htend (Eventually.of_forall hbound)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / (2 * C * (C + 1))) ^ 2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact not_lt_of_ge h1le (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne')
  rw [← Measure.restrict_apply_self (volume : Measure ℂ) S]
  exact measure_mono_null (fun q hq ↦ hnot q hq) (ae_iff.mp hdens)

end PorousMeasureZero

section ConformalAndSchottkyMaps

/-- A map `f : ℂ → ℂ` is *conformal at an accumulation point* `p ∈ S` of `S ⊆ ℂ` if `p ∈ S`,
`p` is an accumulation point of `S`, and `f` has a nonzero complex derivative within `S` at `p`. -/
@[expose] def IsConformalAtAccPt (f : ℂ → ℂ) (S : Set ℂ) (p : ℂ) : Prop :=
  p ∈ S ∧ AccPt p (Filter.principal S) ∧ ∃ a : ℂ, a ≠ 0 ∧ HasDerivWithinAt f a S p

/-- Characterization of `IsConformalAtAccPt`. -/
@[grind =]
lemma isConformalAtAccPt_iff {f : ℂ → ℂ} {S : Set ℂ} {p : ℂ} :
    IsConformalAtAccPt f S p ↔
      p ∈ S ∧ AccPt p (Filter.principal S) ∧ ∃ a : ℂ, a ≠ 0 ∧ HasDerivWithinAt f a S p := Iff.rfl

/-- Extract the membership hypothesis from `IsConformalAtAccPt`. -/
lemma IsConformalAtAccPt.mem {f : ℂ → ℂ} {S : Set ℂ} {p : ℂ}
    (hf : IsConformalAtAccPt f S p) : p ∈ S := hf.1

/-- Extract the accumulation-point hypothesis from `IsConformalAtAccPt`. -/
lemma IsConformalAtAccPt.accPt {f : ℂ → ℂ} {S : Set ℂ} {p : ℂ}
    (hf : IsConformalAtAccPt f S p) : AccPt p (Filter.principal S) := hf.2.1

/-- Extract the nonzero derivative witness from `IsConformalAtAccPt`. -/
lemma IsConformalAtAccPt.exists_hasDerivWithinAt {f : ℂ → ℂ} {S : Set ℂ} {p : ℂ}
    (hf : IsConformalAtAccPt f S p) : ∃ a : ℂ, a ≠ 0 ∧ HasDerivWithinAt f a S p := hf.2.2

private lemma hasDerivWithinAt_unique_of_accPt {f : ℂ → ℂ} {a b : ℂ} {S : Set ℂ} {p : ℂ}
    (hp : AccPt p (Filter.principal S)) (ha : HasDerivWithinAt f a S p)
    (hb : HasDerivWithinAt f b S p) : a = b := by
  have hne : (𝓝[S \ {p}] p).NeBot := by
    rw [accPt_principal_iff_clusterPt] at hp
    simpa [nhdsWithin, ClusterPt, inf_comm] using hp
  exact tendsto_nhds_unique (hasDerivWithinAt_iff_tendsto_slope.mp ha)
    (hasDerivWithinAt_iff_tendsto_slope.mp hb)

/-- A map `f : ℂ → ℂ` is a *Schottky map* from `S ∩ U` into `S'` (for relative Schottky sets
`S ⊆ D`, `S' ⊆ D'` and open `U ⊆ D`) if `f` maps `S ∩ U` into `S'`, is a local homeomorphism
from `S ∩ U` into `S'`, and has a continuous nowhere-vanishing complex derivative within `S ∩ U`
at every point of `S ∩ U`. -/
@[expose] def IsSchottkyMap (f : ℂ → ℂ) (S D S' D' U : Set ℂ) : Prop :=
  IsRelativeSchottkySet S D ∧ IsRelativeSchottkySet S' D' ∧
    IsOpen U ∧ U ⊆ D ∧ Set.MapsTo f (S ∩ U) S' ∧
    (∀ p ∈ S ∩ U, ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∃ W : Set ℂ, IsOpen W ∧
      ∃ e : ↥(S ∩ U ∩ V) ≃ₜ ↥(S' ∩ W), ∀ x, (e x : ℂ) = f x.1) ∧
    ∃ f' : ℂ → ℂ, ContinuousOn f' (S ∩ U) ∧
      ∀ p ∈ S ∩ U, f' p ≠ 0 ∧ HasDerivWithinAt f (f' p) (S ∩ U) p

/-- Characterization of `IsSchottkyMap`. -/
@[grind =]
lemma isSchottkyMap_iff {f : ℂ → ℂ} {S D S' D' U : Set ℂ} :
    IsSchottkyMap f S D S' D' U ↔
      IsRelativeSchottkySet S D ∧ IsRelativeSchottkySet S' D' ∧
        IsOpen U ∧ U ⊆ D ∧ Set.MapsTo f (S ∩ U) S' ∧
        (∀ p ∈ S ∩ U, ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∃ W : Set ℂ, IsOpen W ∧
          ∃ e : ↥(S ∩ U ∩ V) ≃ₜ ↥(S' ∩ W), ∀ x, (e x : ℂ) = f x.1) ∧
        ∃ f' : ℂ → ℂ, ContinuousOn f' (S ∩ U) ∧
          ∀ p ∈ S ∩ U, f' p ≠ 0 ∧ HasDerivWithinAt f (f' p) (S ∩ U) p := Iff.rfl

/-- Every Schottky map maps `S ∩ U` into `S'`. -/
lemma IsSchottkyMap.mapsTo {f : ℂ → ℂ} {S D S' D' U : Set ℂ}
    (hf : IsSchottkyMap f S D S' D' U) : Set.MapsTo f (S ∩ U) S' :=
  hf.2.2.2.2.1

/-- Every Schottky map is continuous on `S ∩ U`. -/
theorem IsSchottkyMap.continuousOn {f : ℂ → ℂ} {S D S' D' U : Set ℂ}
    (hf : IsSchottkyMap f S D S' D' U) : ContinuousOn f (S ∩ U) := by
  obtain ⟨_, _, _, _, _, _, f', _, hf'⟩ := hf
  exact fun p hp ↦ (hf' p hp).2.continuousWithinAt

/-- Every Schottky map on `S ∩ U` is conformal along `S ∩ U` at every point `p ∈ S ∩ U`. -/
theorem IsSchottkyMap.isConformalAtAccPt {f : ℂ → ℂ} {S D S' D' U : Set ℂ}
    (hf : IsSchottkyMap f S D S' D' U) {p : ℂ} (hp : p ∈ S ∩ U) :
    IsConformalAtAccPt f (S ∩ U) p := by
  obtain ⟨hS, _, hU, _, _, _, f', _, hf'⟩ := hf
  refine ⟨hp, ?_, f' p, hf' p hp⟩
  have haccS := hS.accPt hp.1
  rw [accPt_iff_nhds] at haccS ⊢
  intro T hT
  obtain ⟨z, ⟨⟨hzT, hzU⟩, hzS⟩, hzne⟩ := haccS (T ∩ U) (Filter.inter_mem hT (hU.mem_nhds hp.2))
  exact ⟨z, ⟨hzT, hzS, hzU⟩, hzne⟩

/-- The identity map is a Schottky map on `S ∩ U` for any relative Schottky set `S ⊆ D` and any
open subset `U ⊆ D`. -/
theorem IsSchottkyMap.id {S D U : Set ℂ} (hS : IsRelativeSchottkySet S D)
    (hU : IsOpen U) (hUD : U ⊆ D) :
    IsSchottkyMap id S D S D U := by
  refine ⟨hS, hS, hU, hUD, fun _ hx ↦ hx.1, ?_, fun _ ↦ (1 : ℂ), continuousOn_const, ?_⟩
  · intro p hp
    refine ⟨U, hU, hp.2, U, hU, Homeomorph.setCongr (by rw [inter_assoc, inter_self]), fun _ ↦ rfl⟩
  · intro p _
    exact ⟨one_ne_zero, hasDerivWithinAt_id p (S ∩ U)⟩

/-- Locality principle for Schottky maps: if `S ⊆ D` and `S' ⊆ D'` are relative Schottky sets,
`U ⊆ D` is open, and every `p ∈ S ∩ U` admits an open neighborhood `W ⊆ U` on which `f` is a
Schottky map from `S ∩ W` into `S'`, then `f` is a Schottky map from `S ∩ U` into `S'`. -/
theorem isSchottkyMap_of_local {f : ℂ → ℂ} {S D S' D' U : Set ℂ}
    (hS : IsRelativeSchottkySet S D) (hS' : IsRelativeSchottkySet S' D')
    (hU : IsOpen U) (hUD : U ⊆ D)
    (hloc : ∀ p ∈ S ∩ U, ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      IsSchottkyMap f S D S' D' W) :
    IsSchottkyMap f S D S' D' U := by
  classical
  have hmaps : Set.MapsTo f (S ∩ U) S' := by
    intro p hp
    obtain ⟨W, _, hpW, _, hfW⟩ := hloc p hp
    exact hfW.mapsTo ⟨hp.1, hpW⟩
  have hlocHomeo : ∀ p ∈ S ∩ U, ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∃ W : Set ℂ, IsOpen W ∧
      ∃ e : ↥(S ∩ U ∩ V) ≃ₜ ↥(S' ∩ W), ∀ x, (e x : ℂ) = f x.1 := by
    intro p hp
    obtain ⟨W₀, hW₀, hpW₀, hW₀U, hfW₀⟩ := hloc p hp
    obtain ⟨_, _, _, _, _, hloc₀, _⟩ := hfW₀
    obtain ⟨V₁, hV₁, hpV₁, W₁, hW₁, e₁, he₁⟩ := hloc₀ p ⟨hp.1, hpW₀⟩
    refine ⟨W₀ ∩ V₁, hW₀.inter hV₁, ⟨hpW₀, hpV₁⟩, W₁, hW₁, ?_⟩
    have heq : S ∩ U ∩ (W₀ ∩ V₁) = S ∩ W₀ ∩ V₁ := by
      ext z
      exact ⟨fun ⟨⟨hzS, _⟩, hzW₀, hzV₁⟩ ↦ ⟨⟨hzS, hzW₀⟩, hzV₁⟩,
        fun ⟨⟨hzS, hzW₀⟩, hzV₁⟩ ↦ ⟨⟨hzS, hW₀U hzW₀⟩, hzW₀, hzV₁⟩⟩
    exact ⟨(Homeomorph.setCongr heq).trans e₁, fun x ↦ he₁ _⟩
  have hnhds_eq : ∀ {W : Set ℂ} {q : ℂ}, IsOpen W → q ∈ W → W ⊆ U →
      𝓝[S ∩ W] q = 𝓝[S ∩ U] q := by
    intro W q hW hqW hWU
    rw [show S ∩ W = W ∩ (S ∩ U) by
      ext z
      exact ⟨fun ⟨hzS, hzW⟩ ↦ ⟨hzW, hzS, hWU hzW⟩,
        fun ⟨hzW, hzS, _⟩ ↦ ⟨hzS, hzW⟩⟩]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hW.mem_nhds hqW))
  have hderiv_local : ∀ {W : Set ℂ} {q a : ℂ}, IsOpen W → q ∈ W → W ⊆ U →
      (HasDerivWithinAt f a (S ∩ W) q ↔ HasDerivWithinAt f a (S ∩ U) q) := by
    intro W q a hW hqW hWU
    have hnhds := hnhds_eq hW hqW hWU
    exact ⟨fun h ↦ h.mono_of_mem_nhdsWithin (hnhds ▸ self_mem_nhdsWithin),
      fun h ↦ h.mono_of_mem_nhdsWithin (hnhds.symm ▸ self_mem_nhdsWithin)⟩
  have haccU : ∀ {q : ℂ}, q ∈ S ∩ U → AccPt q (Filter.principal (S ∩ U)) := by
    intro q ⟨hqS, hqU⟩
    have haccS := hS.accPt hqS
    rw [accPt_iff_nhds] at haccS ⊢
    intro T hT
    obtain ⟨z, ⟨⟨hzT, hzU⟩, hzS⟩, hzne⟩ := haccS (T ∩ U) (Filter.inter_mem hT (hU.mem_nhds hqU))
    exact ⟨z, ⟨hzT, hzS, hzU⟩, hzne⟩
  choose W_of hW_open hpW hWU hfW using fun p : ↥(S ∩ U) ↦ hloc p.1 p.2
  have hg_ex : ∀ p : ↥(S ∩ U), ∃ g : ℂ → ℂ, ContinuousOn g (S ∩ W_of p) ∧
      ∀ q ∈ S ∩ W_of p, g q ≠ 0 ∧ HasDerivWithinAt f (g q) (S ∩ W_of p) q := by
    intro p
    obtain ⟨_, _, _, _, _, _, g, hg⟩ := hfW p
    exact ⟨g, hg⟩
  choose g_of hg_cont hg_deriv using hg_ex
  let f' : ℂ → ℂ := fun z ↦ if hz : z ∈ S ∩ U then g_of ⟨z, hz⟩ z else 0
  have hf'_eq : ∀ p : ↥(S ∩ U), Set.EqOn f' (g_of p) (S ∩ W_of p) := by
    intro p q hq
    have hqU : q ∈ S ∩ U := ⟨hq.1, hWU p hq.2⟩
    simp only [f', hqU, ↓reduceDIte]
    have hd1 : HasDerivWithinAt f (g_of ⟨q, hqU⟩ q) (S ∩ U) q :=
      (hderiv_local (hW_open ⟨q, hqU⟩) (hpW ⟨q, hqU⟩) (hWU ⟨q, hqU⟩)).mp
        (hg_deriv ⟨q, hqU⟩ q ⟨hq.1, hpW ⟨q, hqU⟩⟩).2
    have hd2 : HasDerivWithinAt f (g_of p q) (S ∩ U) q :=
      (hderiv_local (hW_open p) hq.2 (hWU p)).mp (hg_deriv p q hq).2
    exact hasDerivWithinAt_unique_of_accPt (haccU hqU) hd1 hd2
  refine ⟨hS, hS', hU, hUD, hmaps, hlocHomeo, f', ?_, ?_⟩
  · intro p hp
    have hcont_g : ContinuousWithinAt (g_of ⟨p, hp⟩) (S ∩ W_of ⟨p, hp⟩) p :=
      hg_cont ⟨p, hp⟩ p ⟨hp.1, hpW ⟨p, hp⟩⟩
    have hcont_f' : ContinuousWithinAt f' (S ∩ W_of ⟨p, hp⟩) p :=
      hcont_g.congr (hf'_eq ⟨p, hp⟩) (hf'_eq ⟨p, hp⟩ ⟨hp.1, hpW ⟨p, hp⟩⟩)
    have hnhds := hnhds_eq (hW_open ⟨p, hp⟩) (hpW ⟨p, hp⟩) (hWU ⟨p, hp⟩)
    rwa [ContinuousWithinAt, hnhds] at hcont_f'
  · intro p hp
    have hgp := hg_deriv ⟨p, hp⟩ p ⟨hp.1, hpW ⟨p, hp⟩⟩
    refine ⟨?_, ?_⟩
    · simp only [f', hp, ↓reduceDIte]; exact hgp.1
    · simp only [f', hp, ↓reduceDIte]
      exact (hderiv_local (hW_open ⟨p, hp⟩) (hpW ⟨p, hp⟩) (hWU ⟨p, hp⟩)).mp hgp.2

end ConformalAndSchottkyMaps

section Witnesses

/-- Positive witness: the real axis `{z : ℂ | z.im = 0}` is locally porous. -/
theorem isLocallyPorous_realAxis : IsLocallyPorous {z : ℂ | z.im = 0} := by
  intro p _
  refine ⟨Set.univ, isOpen_univ, trivial, 1, one_pos, 2, by norm_num, ?_⟩
  intro q hq r hr _
  refine ⟨q + ((r / 2 : ℝ) : ℂ) * Complex.I, r / 2, by linarith, ?_, ?_, by linarith, by linarith⟩
  · rw [Set.disjoint_left]
    intro z hzB hzR
    have hqim : q.im = 0 := hq.1
    have hzim : z.im = 0 := hzR
    have hdist : dist z (q + ((r / 2 : ℝ) : ℂ) * Complex.I) < r / 2 := Metric.mem_ball.mp hzB
    have him : |z.im - (q + ((r / 2 : ℝ) : ℂ) * Complex.I).im| ≤
        dist z (q + ((r / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.dist_eq, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, hqim, hzim, zero_add,
      zero_sub, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < r / 2)] at him
    linarith
  · refine ⟨q + ((r / 2 : ℝ) : ℂ) * Complex.I, ?_, Metric.mem_ball_self (by linarith)⟩
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

/-- Concrete application of `volume_eq_zero_of_isLocallyPorous`: the real axis has Lebesgue
measure zero in `ℂ`. -/
theorem volume_realAxis_eq_zero : MeasureTheory.volume {z : ℂ | z.im = 0} = 0 :=
  volume_eq_zero_of_isLocallyPorous isLocallyPorous_realAxis

/-- Negative witness: the open unit disk `Metric.ball (0 : ℂ) 1` is not locally porous. -/
theorem not_isLocallyPorous_ball : ¬ IsLocallyPorous (Metric.ball (0 : ℂ) 1) := by
  intro hpor
  obtain ⟨U, _, h0U, r₀, hr₀, C, hC, h⟩ := hpor 0 (Metric.mem_ball_self one_pos)
  set r : ℝ := min r₀ (1 / (C + 2))
  have hr_pos : 0 < r := lt_min hr₀ (by positivity)
  obtain ⟨w, ρ, hρ, hdisj, ⟨z, hzq, hzw⟩, _, hhi⟩ :=
    h 0 ⟨Metric.mem_ball_self one_pos, h0U⟩ r hr_pos (min_le_left _ _)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball]
    have h1 : dist w z < ρ := by rw [dist_comm]; exact Metric.mem_ball.mp hzw
    have h2 : dist z 0 < r := Metric.mem_ball.mp hzq
    have htri : dist w 0 ≤ dist w z + dist z 0 := dist_triangle w z 0
    have hC2 : (C + 2) * r ≤ 1 := by
      calc (C + 2) * r ≤ (C + 2) * (1 / (C + 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = 1 := by field_simp [show C + 2 ≠ 0 by linarith]
    linarith
  exact hdisj.notMem_of_mem_left (Metric.mem_ball_self hρ) hw_ball

/-- Positive witness: the identity map is conformal at every point `p ∈ S` that is an accumulation
point of `S ⊆ ℂ`. -/
theorem isConformalAtAccPt_id {S : Set ℂ} {p : ℂ} (hpS : p ∈ S)
    (hp : AccPt p (Filter.principal S)) :
    IsConformalAtAccPt id S p :=
  ⟨hpS, hp, 1, one_ne_zero, hasDerivWithinAt_id p S⟩

/-- Positive witness: `Set.univ` is a relative Schottky set in `Set.univ`. -/
theorem isRelativeSchottkySet_univ : IsRelativeSchottkySet (Set.univ : Set ℂ) Set.univ :=
  ⟨isOpen_univ, isPreconnected_univ, Set.univ_nonempty, ∅, countable_empty,
    fun _ hp ↦ False.elim hp, pairwise_empty _, by simp⟩

/-- Negative witness: `∅` is not a relative Schottky set in `∅` (the ambient domain must be
nonempty). -/
theorem not_isRelativeSchottkySet_empty_domain : ¬ IsRelativeSchottkySet (∅ : Set ℂ) ∅ :=
  fun h ↦ h.nonempty_domain.ne_empty rfl

private lemma eq_of_ball_eq_ball {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : Metric.ball c₁ r₁ = Metric.ball c₂ r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  have hle : ∀ {a b : ℂ} {ra rb : ℝ}, 0 < ra → Metric.ball a ra ⊆ Metric.ball b rb →
      dist a b + ra ≤ rb := by
    intro a b ra rb hra hsub
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t : ℝ := ra - min (ra / 2) (ε / 2)
    have ht_pos : 0 < t := by
      have : min (ra / 2) (ε / 2) ≤ ra / 2 := min_le_left _ _
      linarith
    have ht_lt : t < ra := by
      have : 0 < min (ra / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      linarith
    have h_eps : ra - t < ε := by
      have : min (ra / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
      linarith
    by_cases hab : a = b
    · subst hab
      have hw : a + (t : ℂ) ∈ Metric.ball a ra := by
        rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        exact ht_lt
      have hw' := Metric.mem_ball.mp (hsub hw)
      rw [Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le] at hw'
      rw [dist_self, zero_add]
      linarith
    · set d : ℝ := dist a b
      have hd_pos : 0 < d := dist_pos.mpr hab
      set w : ℂ := a + ((t / d : ℝ) : ℂ) * (a - b)
      have hw_dist : dist w a = t := by
        rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg ht_pos.le hd_pos.le), ← Complex.dist_eq]
        change (t / d) * d = t
        exact div_mul_cancel₀ t hd_pos.ne'
      have hw_mem : w ∈ Metric.ball a ra := by
        rw [Metric.mem_ball, hw_dist]
        exact ht_lt
      have hw_b : dist w b = d + t := by
        have hwa : w - b = (((1 + t / d : ℝ) : ℂ)) * (a - b) := by
          simp only [w, Complex.ofReal_add, Complex.ofReal_one]
          ring
        rw [Complex.dist_eq, hwa, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t / d), ← Complex.dist_eq]
        change (1 + t / d) * d = d + t
        rw [add_mul, one_mul, div_mul_cancel₀ t hd_pos.ne']
      have hw' := Metric.mem_ball.mp (hsub hw_mem)
      rw [hw_b] at hw'
      linarith
  have h1 : dist c₁ c₂ + r₁ ≤ r₂ := hle hr₁ h.subset
  have h2 : dist c₂ c₁ + r₂ ≤ r₁ := hle hr₂ h.symm.subset
  rw [dist_comm] at h2
  have hdist : dist c₁ c₂ = 0 := le_antisymm (by linarith) dist_nonneg
  exact ⟨dist_eq_zero.mp hdist, by linarith⟩

/-- Negative witness: two tangent open disks in `ℂ` (whose open balls are disjoint but whose
closed balls intersect at `0`) do not form a relative Schottky set in `Set.univ`. -/
theorem not_isRelativeSchottkySet_tangent_disks :
    ¬ IsRelativeSchottkySet (Set.univ \ (Metric.ball (-1 : ℂ) 1 ∪ Metric.ball (1 : ℂ) 1))
      Set.univ := by
  rintro ⟨_, _, _, B, _, hB_pos, hB_disj, hS⟩
  have hunion : Metric.ball (-1 : ℂ) 1 ∪ Metric.ball (1 : ℂ) 1 =
      ⋃ p ∈ B, Metric.ball p.1 p.2 := by
    ext z
    have hz : (z ∉ Set.univ \ (Metric.ball (-1 : ℂ) 1 ∪ Metric.ball (1 : ℂ) 1)) ↔
        (z ∉ Set.univ \ ⋃ p ∈ B, Metric.ball p.1 p.2) := by
      rw [hS]
    simpa only [Set.mem_sdiff, Set.mem_univ, true_and, not_not] using hz
  have hdisj_balls : Disjoint (Metric.ball (-1 : ℂ) 1) (Metric.ball (1 : ℂ) 1) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 : dist z (-1 : ℂ) < 1 := Metric.mem_ball.mp hz1
    have h2 : dist z (1 : ℂ) < 1 := Metric.mem_ball.mp hz2
    have h12 : dist (-1 : ℂ) (1 : ℂ) = 2 := by
      rw [Complex.dist_eq]
      norm_num
    have htri := dist_triangle (-1 : ℂ) z 1
    rw [dist_comm (-1 : ℂ) z] at htri
    linarith
  have hB_open_disj :
      B.Pairwise (fun p q ↦ Disjoint (Metric.ball p.1 p.2) (Metric.ball q.1 q.2)) :=
    fun _ hp _ hq hne ↦
      (hB_disj hp hq hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hmem1 : (-1 : ℂ) ∈ ⋃ p ∈ B, Metric.ball p.1 p.2 :=
    hunion ▸ Or.inl (Metric.mem_ball_self one_pos)
  have hmem2 : (1 : ℂ) ∈ ⋃ p ∈ B, Metric.ball p.1 p.2 :=
    hunion ▸ Or.inr (Metric.mem_ball_self one_pos)
  obtain ⟨p₁, hp₁B, hp₁_mem⟩ := Set.mem_iUnion₂.mp hmem1
  obtain ⟨p₂, hp₂B, hp₂_mem⟩ := Set.mem_iUnion₂.mp hmem2
  have hidentify : ∀ c : ℂ, c = -1 ∨ c = 1 → ∀ p ∈ B, c ∈ Metric.ball p.1 p.2 →
      p = (c, 1) := by
    intro c hc p hpB hcp
    have hsub1 : Metric.ball p.1 p.2 ⊆ Metric.ball c 1 := by
      have hcov : Metric.ball p.1 p.2 ⊆ Metric.ball (-1 : ℂ) 1 ∪ Metric.ball (1 : ℂ) 1 := by
        rw [hunion]
        exact fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨p, hpB, hz⟩
      rcases hc with rfl | rfl
      · exact isPreconnected_ball.subset_left_of_subset_union isOpen_ball isOpen_ball
          hdisj_balls hcov ⟨-1, hcp, Metric.mem_ball_self one_pos⟩
      · exact isPreconnected_ball.subset_right_of_subset_union isOpen_ball isOpen_ball
          hdisj_balls hcov ⟨1, hcp, Metric.mem_ball_self one_pos⟩
    have hsub2 : Metric.ball c 1 ⊆ Metric.ball p.1 p.2 := by
      have hcov : Metric.ball c 1 ⊆
          Metric.ball p.1 p.2 ∪ ⋃ q ∈ B \ {p}, Metric.ball q.1 q.2 := by
        intro z hz
        have hzu : z ∈ ⋃ q ∈ B, Metric.ball q.1 q.2 := by
          rw [← hunion]
          rcases hc with rfl | rfl
          · exact Or.inl hz
          · exact Or.inr hz
        obtain ⟨q, hqB, hzq⟩ := Set.mem_iUnion₂.mp hzu
        by_cases hqp : q = p
        · exact Or.inl (hqp ▸ hzq)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨q, ⟨hqB, hqp⟩, hzq⟩)
      have hdisj_rest : Disjoint (Metric.ball p.1 p.2) (⋃ q ∈ B \ {p}, Metric.ball q.1 q.2) := by
        rw [Set.disjoint_iUnion₂_right]
        intro q ⟨hqB, hqp⟩
        exact hB_open_disj hpB hqB (Ne.symm hqp)
      exact isPreconnected_ball.subset_left_of_subset_union isOpen_ball
        (isOpen_biUnion fun _ _ ↦ isOpen_ball) hdisj_rest hcov
        ⟨c, Metric.mem_ball_self one_pos, hcp⟩
    obtain ⟨hc_eq, hr_eq⟩ := eq_of_ball_eq_ball (hB_pos p hpB).1 one_pos
      (Subset.antisymm hsub1 hsub2)
    exact Prod.ext hc_eq hr_eq
  have hp₁_eq : p₁ = ((-1 : ℂ), (1 : ℝ)) := hidentify (-1) (Or.inl rfl) p₁ hp₁B hp₁_mem
  have hp₂_eq : p₂ = ((1 : ℂ), (1 : ℝ)) := hidentify 1 (Or.inr rfl) p₂ hp₂B hp₂_mem
  have hne : p₁ ≠ p₂ := by
    rw [hp₁_eq, hp₂_eq]
    intro h
    have h' : (-1 : ℂ) = 1 := congrArg Prod.fst h
    norm_num at h'
  have h0_1 : (0 : ℂ) ∈ Metric.closedBall p₁.1 p₁.2 := by
    rw [hp₁_eq, Metric.mem_closedBall, Complex.dist_eq]
    norm_num
  have h0_2 : (0 : ℂ) ∈ Metric.closedBall p₂.1 p₂.2 := by
    rw [hp₂_eq, Metric.mem_closedBall, Complex.dist_eq]
    norm_num
  exact (hB_disj hp₁B hp₂B hne).notMem_of_mem_left h0_1 h0_2

/-- Negative witness: `Set.univ : Set (OnePoint ℂ)` is not a Sierpiński carpet since its interior
is nonempty. -/
theorem not_isSierpinskiCarpet_univ : ¬ IsSierpinskiCarpet (Set.univ : Set (OnePoint ℂ)) := by
  intro h
  have hint := h.interior_eq_empty
  rw [interior_univ] at hint
  exact Set.univ_nonempty.ne_empty hint

/-- Negative witness: `∅ : Set (OnePoint ℂ)` is not a Sierpiński carpet (its complement
`OnePoint ℂ` is connected and cannot be partitioned into pairwise disjoint nonempty open disks). -/
theorem not_isSierpinskiCarpet_empty : ¬ IsSierpinskiCarpet (∅ : Set (OnePoint ℂ)) := by
  rintro ⟨_, _, D, hopen, hdisk, hdisj, _, hempty⟩
  have hunion : (⋃ k, D k) = Set.univ := by
    rw [← compl_compl (⋃ k, D k), ← hempty, compl_empty]
  have hne : ∀ k, (D k).Nonempty := fun k ↦ by
    obtain ⟨e, he⟩ := hdisk k
    let x := e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    refine ⟨x.1, (he x).mpr ?_⟩
    simp [x]
  have hdisj0 : Disjoint (D 0) (⋃ k : {k : ℕ // k ≠ 0}, D k.1) := by
    rw [Set.disjoint_iUnion_right]
    intro ⟨k, hk⟩
    exact (hdisj hk.symm).mono subset_closure subset_closure
  have hcov : (Set.univ : Set (OnePoint ℂ)) ⊆ D 0 ∪ ⋃ k : {k : ℕ // k ≠ 0}, D k.1 := by
    intro x _
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hunion.symm ▸ trivial : x ∈ ⋃ k, D k)
    by_cases h0 : k = 0
    · exact Or.inl (h0 ▸ hk)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, h0⟩, hk⟩)
  have hmeet := isPreconnected_univ (D 0) (⋃ k : {k : ℕ // k ≠ 0}, D k.1)
    (hopen 0) (isOpen_iUnion fun k ↦ hopen k.1) hcov
    (by obtain ⟨x, hx⟩ := hne 0; exact ⟨x, trivial, hx⟩)
    (by obtain ⟨x, hx⟩ := hne 1; exact ⟨x, trivial, Set.mem_iUnion.mpr ⟨⟨1, one_ne_zero⟩, hx⟩⟩)
  obtain ⟨x, _, hx0, hxrest⟩ := hmeet
  exact hdisj0.notMem_of_mem_left hx0 hxrest

private noncomputable def affineNormHomeo (c : ℂ) {r : ℝ} (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  (Homeomorph.subRight c).trans (Homeomorph.mulLeft₀ ((r : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')))

private lemma affineNormHomeo_image_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    affineNormHomeo c hr '' Metric.ball c r = Metric.ball (0 : ℂ) 1 := by
  ext w
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ‖((r : ℂ)⁻¹) * (z - c)‖ < 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, ← Complex.dist_eq]
    exact (inv_mul_lt_one₀ hr).mpr hz
  · intro hw
    refine ⟨c + (r : ℂ) * w, ?_, ?_⟩
    · rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      linarith [mul_lt_mul_of_pos_left hw hr]
    · change ((r : ℂ)⁻¹) * (c + (r : ℂ) * w - c) = w
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

private lemma affineNormHomeo_image_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    affineNormHomeo c hr '' Metric.closedBall c r = Metric.closedBall (0 : ℂ) 1 := by
  ext w
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ‖((r : ℂ)⁻¹) * (z - c)‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, ← Complex.dist_eq]
    exact (inv_mul_le_one₀ hr).mpr hz
  · intro hw
    refine ⟨c + (r : ℂ) * w, ?_, ?_⟩
    · rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      linarith [mul_le_mul_of_nonneg_left hw hr.le]
    · change ((r : ℂ)⁻¹) * (c + (r : ℂ) * w - c) = w
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

private lemma exists_disjoint_closedBall_step (a : ℕ → ℂ) (n : ℕ) (L : List (ℂ × ℝ)) :
    ∃ p : ℂ × ℝ,
      0 < p.2 ∧ p.2 ≤ 1 / ((n : ℝ) + 1) ∧
      (∀ q ∈ L, Disjoint (Metric.closedBall p.1 p.2) (Metric.closedBall q.1 q.2)) ∧
      ((Metric.ball (a (Nat.unpair n).1) (1 / (((Nat.unpair n).2 : ℝ) + 1)) \
          ⋃ q ∈ L, Metric.closedBall q.1 q.2).Nonempty →
        p.1 ∈ Metric.ball (a (Nat.unpair n).1) (1 / (((Nat.unpair n).2 : ℝ) + 1))) := by
  set F : Set ℂ := ⋃ q ∈ L, Metric.closedBall q.1 q.2
  have hF_compact : IsCompact F :=
    L.finite_toSet.isCompact_biUnion fun q _ ↦ isCompact_closedBall q.1 q.2
  set B : Set ℂ := Metric.ball (a (Nat.unpair n).1) (1 / (((Nat.unpair n).2 : ℝ) + 1))
  have hpick : ∀ c : ℂ, c ∉ F → ∃ r : ℝ, 0 < r ∧ r ≤ 1 / ((n : ℝ) + 1) ∧
      ∀ q ∈ L, Disjoint (Metric.closedBall c r) (Metric.closedBall q.1 q.2) := by
    intro c hcF
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hF_compact.isClosed.isOpen_compl c hcF
    refine ⟨min (δ / 2) (1 / ((n : ℝ) + 1)), lt_min (by linarith) (by positivity),
      min_le_right _ _, fun q hq ↦ Set.disjoint_left.mpr fun z hz hzq ↦ ?_⟩
    exact hsub (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) hz)
      (Set.mem_iUnion₂.mpr ⟨q, hq, hzq⟩)
  by_cases hU : (B \ F).Nonempty
  · obtain ⟨c, hcB, hcF⟩ := hU
    obtain ⟨r, hr, hrle, hdisj⟩ := hpick c hcF
    exact ⟨(c, r), hr, hrle, hdisj, fun _ ↦ hcB⟩
  · obtain ⟨R, hR⟩ := hF_compact.isBounded.subset_closedBall (0 : ℂ)
    set c : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hcF : c ∉ F := fun hc ↦ by
      have hdist : dist c 0 ≤ R := Metric.mem_closedBall.mp (hR hc)
      rw [dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hdist
      linarith [le_max_left R 0]
    obtain ⟨r, hr, hrle, hdisj⟩ := hpick c hcF
    exact ⟨(c, r), hr, hrle, hdisj, fun hne ↦ False.elim (hU hne)⟩

private lemma sphericalChordalDist_coe_le_two_mul (w₁ w₂ : ℂ) :
    Complex.sphericalChordalDist (w₁ : OnePoint ℂ) (w₂ : OnePoint ℂ) ≤ 2 * ‖w₁ - w₂‖ := by
  rw [Complex.sphericalChordalDist_apply, Subtype.dist_eq, OnePoint.coe_homeomorphSphere,
    OnePoint.coe_homeomorphSphere, EuclideanSpace.dist_eq]
  have hs₁ : 0 < 1 + Complex.normSq w₁ := by linarith [Complex.normSq_nonneg w₁]
  have hs₂ : 0 < 1 + Complex.normSq w₂ := by linarith [Complex.normSq_nonneg w₂]
  have hsum : ∑ i : Fin 3, dist ((WithLp.toLp 2 (OnePoint.sphereCoords (w₁ : OnePoint ℂ))) i)
      ((WithLp.toLp 2 (OnePoint.sphereCoords (w₂ : OnePoint ℂ))) i) ^ 2 =
      4 * ‖w₁ - w₂‖ ^ 2 / ((1 + Complex.normSq w₁) * (1 + Complex.normSq w₂)) := by
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, OnePoint.sphereCoords_coe,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdiff : ‖w₁ - w₂‖ ^ 2 = (w₁.re - w₂.re) ^ 2 + (w₁.im - w₂.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hdiff]
    have hns₁ : Complex.normSq w₁ = w₁.re * w₁.re + w₁.im * w₁.im := rfl
    have hns₂ : Complex.normSq w₂ = w₂.re * w₂.re + w₂.im * w₂.im := rfl
    rw [hns₁] at hs₁ ⊢; rw [hns₂] at hs₂ ⊢
    field_simp [hs₁.ne', hs₂.ne']; ring
  rw [hsum]
  have hprod_ge : 1 ≤ (1 + Complex.normSq w₁) * (1 + Complex.normSq w₂) := by
    nlinarith [Complex.normSq_nonneg w₁, Complex.normSq_nonneg w₂]
  have hle : 4 * ‖w₁ - w₂‖ ^ 2 / ((1 + Complex.normSq w₁) * (1 + Complex.normSq w₂)) ≤
      (2 * ‖w₁ - w₂‖) ^ 2 := by
    have := div_le_div_of_nonneg_left (a := 4 * ‖w₁ - w₂‖ ^ 2) (by positivity) one_pos hprod_ge
    linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

/-- Positive witness: there exists a Sierpiński carpet in `OnePoint ℂ`, constructed via a greedy
dense packing of pairwise disjoint closed round disks with radii tending to `0`. -/
theorem exists_isSierpinskiCarpet : ∃ S : Set (OnePoint ℂ), IsSierpinskiCarpet S := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq ℂ
  let step : ℕ → List (ℂ × ℝ) → ℂ × ℝ :=
    fun n L ↦ Classical.choose (exists_disjoint_closedBall_step a n L)
  have hstep := fun n L ↦ Classical.choose_spec (exists_disjoint_closedBall_step a n L)
  let pack : ℕ → List (ℂ × ℝ) := Nat.rec [] fun n L ↦ step n L :: L
  let disk : ℕ → ℂ × ℝ := fun n ↦ step n (pack n)
  have hdisk_mem : ∀ k n, k < n → disk k ∈ pack n := by
    intro k n; induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero k)
    | succ m ih =>
      intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_self
  have hpack_mem : ∀ n q, q ∈ pack n → ∃ k < n, q = disk k := by
    intro n; induction n with
    | zero => intro q hq; cases hq
    | succ m ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htail
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := ih q htail
        exact ⟨k, hk.trans (Nat.lt_succ_self m), rfl⟩
  have hpos : ∀ k, 0 < (disk k).2 := fun k ↦ (hstep k (pack k)).1
  have hrad : ∀ k, (disk k).2 ≤ 1 / ((k : ℝ) + 1) := fun k ↦ (hstep k (pack k)).2.1
  have hpair : Pairwise (fun i j ↦
      Disjoint (Metric.closedBall (disk i).1 (disk i).2)
        (Metric.closedBall (disk j).1 (disk j).2)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ((hstep j (pack j)).2.2.1 (disk i) (hdisk_mem i j hlt)).symm
    · exact (hstep i (pack i)).2.2.1 (disk j) (hdisk_mem j i hgt)
  have hdense_C : Dense (⋃ k, Metric.ball (disk k).1 (disk k).2) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    have hε2 : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) two_pos, one_mul]
      have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      linarith
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp ha x (ε / 2) (by linarith)
    set n : ℕ := Nat.pair j m
    have hunp : Nat.unpair n = (j, m) := Nat.unpair_pair j m
    set B : Set ℂ := Metric.ball (a j) (1 / ((m : ℝ) + 1))
    have hBn : Metric.ball (a (Nat.unpair n).1) (1 / (((Nat.unpair n).2 : ℝ) + 1)) = B := by
      simp [B, hunp]
    have hBsub : B ⊆ Metric.ball x ε := fun z hz ↦ by
      rw [Metric.mem_ball] at hz ⊢
      have htri : dist z x ≤ dist z (a j) + dist (a j) x := dist_triangle z (a j) x
      rw [dist_comm (a j) x] at htri
      linarith
    have hB_meet : (B ∩ ⋃ k, Metric.ball (disk k).1 (disk k).2).Nonempty := by
      by_cases hU : (B \ ⋃ q ∈ pack n, Metric.closedBall q.1 q.2).Nonempty
      · have hcB : (disk n).1 ∈ B := hBn ▸ (hstep n (pack n)).2.2.2 (hBn.symm ▸ hU)
        exact ⟨(disk n).1, hcB, Set.mem_iUnion.mpr ⟨n, Metric.mem_ball_self (hpos n)⟩⟩
      · have hB_in_F : B ⊆ ⋃ q ∈ ({q | q ∈ pack n} : Set (ℂ × ℝ)), Metric.closedBall q.1 q.2 :=
          fun z hz ↦ by by_contra hnot; exact hU ⟨z, hz, hnot⟩
        have hF_eq : (⋃ q ∈ ({q | q ∈ pack n} : Set (ℂ × ℝ)), Metric.closedBall q.1 q.2) =
            closure (⋃ q ∈ ({q | q ∈ pack n} : Set (ℂ × ℝ)), Metric.ball q.1 q.2) := by
          rw [(pack n).finite_toSet.closure_biUnion]
          exact Set.iUnion₂_congr fun q hq ↦ by
            obtain ⟨k, _, rfl⟩ := hpack_mem n q hq
            exact (closure_ball (disk k).1 (hpos k).ne').symm
        have ha_mem : a j ∈ closure (⋃ q ∈ ({q | q ∈ pack n} : Set (ℂ × ℝ)), Metric.ball q.1 q.2) :=
          hF_eq ▸ hB_in_F (Metric.mem_ball_self (by positivity))
        obtain ⟨z, hzB, hzU⟩ := mem_closure_iff.mp ha_mem B isOpen_ball
          (Metric.mem_ball_self (by positivity))
        obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hzU
        obtain ⟨k, _, rfl⟩ := hpack_mem n q hq
        exact ⟨z, hzB, Set.mem_iUnion.mpr ⟨k, hzq⟩⟩
    obtain ⟨z, hzB, hzU⟩ := hB_meet
    exact ⟨z, hBsub hzB, hzU⟩
  let D : ℕ → Set (OnePoint ℂ) :=
    fun k ↦ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (disk k).1 (disk k).2
  have hD_open : ∀ k, IsOpen (D k) := fun k ↦
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hD_closure : ∀ k, closure (D k) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (disk k).1 (disk k).2 := fun k ↦
    Subset.antisymm
      (closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall (disk k).1 (disk k).2).image OnePoint.continuous_coe).isClosed)
      (by
        rw [← closure_ball (disk k).1 (hpos k).ne']
        exact image_closure_subset_closure_image OnePoint.continuous_coe)
  have hD_dense : Dense (⋃ k, D k) := by
    have heq : (⋃ k, D k) = ((↑) : ℂ → OnePoint ℂ) '' (⋃ k, Metric.ball (disk k).1 (disk k).2) := by
      simp [D, Set.image_iUnion]
    rw [heq]
    exact OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe hdense_C
  refine ⟨(⋃ k, D k)ᶜ, (isOpen_iUnion hD_open).isClosed_compl, ?_, D, hD_open, ?_, ?_, ?_, rfl⟩
  · rw [interior_compl, hD_dense.closure_eq, compl_univ]
  · intro k
    let e1 : ↥(Metric.closedBall (disk k).1 (disk k).2) ≃ₜ
        ↥(((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (disk k).1 (disk k).2) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _
    let e2 := (affineNormHomeo (disk k).1 (hpos k)).image (Metric.closedBall (disk k).1 (disk k).2)
    let e : ↥(closure (D k)) ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1) :=
      (Homeomorph.setCongr (hD_closure k)).trans
        (e1.symm.trans (e2.trans (Homeomorph.setCongr
          (affineNormHomeo_image_closedBall (disk k).1 (hpos k)))))
    refine ⟨e, fun x ↦ ?_⟩
    have hx_mem : x.1 ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (disk k).1 (disk k).2 :=
      hD_closure k ▸ x.2
    obtain ⟨z, hz_cl, hzx⟩ := hx_mem
    have he_val : (e x : ℂ) = affineNormHomeo (disk k).1 (hpos k) z := by
      have he1 : e1.symm ⟨x.1, hD_closure k ▸ x.2⟩ = ⟨z, hz_cl⟩ :=
        e1.symm_apply_eq.mpr (Subtype.ext hzx.symm)
      change (e2 (e1.symm ⟨x.1, hD_closure k ▸ x.2⟩) : ℂ) = _
      rw [he1]
      rfl
    rw [← hzx, he_val, ← affineNormHomeo_image_ball (disk k).1 (hpos k)]
    simp only [D, OnePoint.coe_injective.mem_set_image,
      (affineNormHomeo (disk k).1 (hpos k)).injective.mem_set_image]
  · intro i j hij
    rw [hD_closure i, hD_closure j]
    exact Set.disjoint_image_of_injective OnePoint.coe_injective (hpair hij)
  · refine squeeze_zero (g := fun k : ℕ ↦ (4 : ℝ) / ((k : ℝ) + 1)) (fun k ↦ ?_) (fun k ↦ ?_) ?_
    · refine Real.sSup_nonneg ?_
      rintro _ ⟨⟨p, q⟩, _, rfl⟩
      exact Complex.sphericalChordalDist_nonneg p q
    · refine Real.sSup_le ?_ (by positivity : (0 : ℝ) ≤ 4 / ((k : ℝ) + 1))
      rintro _ ⟨⟨p, q⟩, ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩
      dsimp only
      have h1 := sphericalChordalDist_coe_le_two_mul z w
      have h2 : ‖z - w‖ < 2 * (disk k).2 := by
        rw [← Complex.dist_eq]
        have hz' : dist z (disk k).1 < (disk k).2 := Metric.mem_ball.mp hz
        have hw' : dist (disk k).1 w < (disk k).2 := by rw [dist_comm]; exact Metric.mem_ball.mp hw
        linarith [dist_triangle z (disk k).1 w]
      have h3 : 4 * (disk k).2 ≤ 4 / ((k : ℝ) + 1) := by
        have h4 : (4 : ℝ) * (1 / ((k : ℝ) + 1)) = 4 / ((k : ℝ) + 1) := by ring
        linarith [hrad k]
      linarith
    · simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp (tendsto_add_atTop_nat 1)

end Witnesses

end PaperLib.Dynamics
