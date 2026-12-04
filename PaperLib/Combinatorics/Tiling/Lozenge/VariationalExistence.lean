module

public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension

import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTensionConcavity
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Existence of Continuum Entropy Maximizers for Planar Lozenge Tilings

This module proves the existence half of the continuum Cohn–Kenyon–Propp / De Silva–Savin
variational principle for planar lozenge-tiling height functions under standard Lean axioms:

1. **Local gauge characterization and closure of admissible extensions**: proves via Rademacher's
   theorem, Tonelli's theorem, and one-dimensional absolute-continuity FTC that `IsAdmissibleHeight`
   is equivalent on open domains to local `asymmetricSlopeGauge` control, deducing closure of
   `admissibleExtensions R h` under pointwise limits, `min`, `max`, and convex combinations.
2. **Upper semicontinuity and existence**: proves via box-averaged gradients, Jensen's inequality,
   Fubini's theorem, the Lebesgue differentiation theorem, and the Arzelà–Ascoli theorem that
   `lozengeEntropy R` attains its maximum on `admissibleExtensions R h`.

## Main results

- `PaperLib.Combinatorics.Tiling.Lozenge.exists_entropy_maximizer`: existence of an entropy
  maximizer in `admissibleExtensions R h` on any nonempty bounded open domain `R ⊆ ℝ × ℝ`.
- `PaperLib.Combinatorics.Tiling.Lozenge.min_mem_admissibleExtensions`,
  `PaperLib.Combinatorics.Tiling.Lozenge.max_mem_admissibleExtensions`,
  `PaperLib.Combinatorics.Tiling.Lozenge.convex_comb_isAdmissibleHeight`: lattice and convexity
  closure of admissible height functions.
- `PaperLib.Combinatorics.Tiling.Lozenge.eq_sub_of_ae_gradientPair_eq_ball`: local constancy of
  differences of Lipschitz height functions with a.e. equal gradients.

## References

- H. Cohn, R. Kenyon, and J. Propp, *A variational principle for domino tilings*, J. Amer. Math.
  Soc. 14 (2001), no. 2, 297–346, Section 2, DOI `10.1090/S0894-0347-00-00355-6`.
- D. De Silva and O. Savin, *Minimizers of convex functionals arising in random surfaces*, Duke
  Math. J. 151 (2010), no. 3, 487–532, Proposition 4.5, DOI `10.1215/00127094-2010-004`.
-/

public section

namespace PaperLib.Combinatorics.Tiling.Lozenge

open Combinatorics.LozengeTiling Filter MeasureTheory Real Set Topology

/-! ### 1. Local Gauge Characterization and Closure Properties of Admissible Extensions -/

/-- A function satisfying the triangular-norm bound on `closure R` is `2`-Lipschitz there. -/
lemma lipschitzOnWith_of_tri_bound {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hTri : ∀ u ∈ closure R, ∀ v ∈ closure R, |H u - H v| ≤ triangularRealNorm (u - v)) :
    LipschitzOnWith 2 H (closure R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact_mod_cast (hTri u hu v hv).trans (triangularRealNorm_le_two_mul_norm (u - v))

private lemma volume_prod_isAddHaarMeasure :
    (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- By Rademacher's theorem, a `2`-Lipschitz function on `closure R` is differentiable a.e. on an
open set `R`, with a.e. strongly measurable gradient bounded in norm by `2`. -/
lemma ae_diff_meas_bound_gradientPair {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hLip : LipschitzOnWith 2 H (closure R)) :
    (∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ H u) ∧
      AEStronglyMeasurable (gradientPair H) (volume.restrict R) ∧
      ∀ᵐ u ∂(volume.restrict R), ‖gradientPair H u‖ ≤ 2 := by
  have := volume_prod_isAddHaarMeasure
  obtain ⟨H', hH'_lip, hH'_eq⟩ := hLip.extend_real
  have hev_eq : ∀ u ∈ R, H =ᶠ[𝓝 u] H' := fun u hu ↦
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hu) fun v hv ↦ hH'_eq (subset_closure hv)
  have hdiff : ∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ H u := by
    refine (ae_restrict_iff' hopen.measurableSet).mpr ?_
    filter_upwards [hH'_lip.ae_differentiableAt_of_real (μ := volume)] with u hu huR
    exact (hev_eq u huR).differentiableAt_iff.mpr hu
  let dq : ℕ → (ℝ × ℝ) → ℝ × ℝ := fun n u ↦
    (((n : ℝ) + 1) * (H' (u + (((n : ℝ) + 1)⁻¹, 0)) - H' u),
      ((n : ℝ) + 1) * (H' (u + (0, ((n : ℝ) + 1)⁻¹)) - H' u))
  have hdq_meas : ∀ n, AEStronglyMeasurable (dq n) (volume.restrict R) := by
    intro n
    have hc : Continuous (dq n) := Continuous.prodMk
      (continuous_const.mul ((hH'_lip.continuous.comp
        (continuous_id.add continuous_const)).sub hH'_lip.continuous))
      (continuous_const.mul ((hH'_lip.continuous.comp
        (continuous_id.add continuous_const)).sub hH'_lip.continuous))
    exact hc.aestronglyMeasurable
  have hdq_bound : ∀ n u, ‖dq n u‖ ≤ 2 := by
    intro n u
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : |((n : ℝ) + 1) * (H' (u + (((n : ℝ) + 1)⁻¹, 0)) - H' u)| ≤ 2 := by
      have hl := hH'_lip.dist_le_mul (u + (((n : ℝ) + 1)⁻¹, 0)) u
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hl
      have hnorm : ‖((((n : ℝ) + 1)⁻¹ : ℝ), (0 : ℝ))‖ = ((n : ℝ) + 1)⁻¹ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          abs_of_pos (inv_pos.mpr hn), max_eq_left (inv_nonneg.mpr hn.le)]
      rw [hnorm, NNReal.coe_ofNat] at hl
      rw [abs_mul, abs_of_pos hn]
      have hmul := mul_le_mul_of_nonneg_left hl hn.le
      have hcancel : ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)⁻¹) = 2 := by field_simp [hn.ne']
      linarith
    have h2 : |((n : ℝ) + 1) * (H' (u + (0, ((n : ℝ) + 1)⁻¹)) - H' u)| ≤ 2 := by
      have hl := hH'_lip.dist_le_mul (u + (0, ((n : ℝ) + 1)⁻¹)) u
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hl
      have hnorm : ‖((0 : ℝ), (((n : ℝ) + 1)⁻¹ : ℝ))‖ = ((n : ℝ) + 1)⁻¹ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          abs_of_pos (inv_pos.mpr hn), max_eq_right (inv_nonneg.mpr hn.le)]
      rw [hnorm, NNReal.coe_ofNat] at hl
      rw [abs_mul, abs_of_pos hn]
      have hmul := mul_le_mul_of_nonneg_left hl hn.le
      have hcancel : ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)⁻¹) = 2 := by field_simp [hn.ne']
      linarith
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le h1 h2
  have hdq_tendsto : ∀ᵐ u ∂(volume.restrict R), Tendsto (fun n ↦ dq n u) atTop
      (𝓝 (gradientPair H u)) := by
    refine (ae_restrict_iff' hopen.measurableSet).mpr ?_
    filter_upwards [hH'_lip.ae_differentiableAt_of_real (μ := volume)] with u hu huR
    have hfd_eq : fderiv ℝ H u = fderiv ℝ H' u := (hev_eq u huR).fderiv_eq
    have hlim_dir : ∀ v : ℝ × ℝ,
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (H' (u + ((n : ℝ) + 1)⁻¹ • v) - H' u))
          atTop (𝓝 (fderiv ℝ H' u v)) := by
      intro v
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
      have ht : Tendsto (fun t : ℝ ↦ t⁻¹ • (H' (u + t • v) - H' u))
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ H' u v)) := by
        have hid0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        refine hu.hasFDerivAt.hasFDerivWithinAt.lim (s := Set.univ)
          (by simpa using hid0.smul_const v)
          (Eventually.of_forall fun _ ↦ trivial) ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
        rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      have hcomp := ht.comp hinv
      exact hcomp.congr fun n ↦ by simp only [Function.comp_apply, smul_eq_mul, inv_inv]
    have h1 := hlim_dir (1, 0)
    have h2 := hlim_dir (0, 1)
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h1 h2
    rw [gradientPair_def, hfd_eq]
    exact h1.prodMk_nhds h2
  refine ⟨hdiff, aestronglyMeasurable_of_tendsto_ae atTop hdq_meas hdq_tendsto, ?_⟩
  filter_upwards [hdq_tendsto] with u hu
  exact le_of_tendsto hu.norm (Eventually.of_forall fun n ↦ hdq_bound n u)

/-- The surface tension composed with the gradient of a `2`-Lipschitz function on `closure R` is
integrable over any bounded open set `R ⊆ ℝ × ℝ`. -/
lemma integrableOn_lozengeSurfaceTension_gradientPair {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    (hbdd : Bornology.IsBounded R) {H : (ℝ × ℝ) → ℝ} (hLip : LipschitzOnWith 2 H (closure R)) :
    IntegrableOn (fun z ↦ lozengeSurfaceTension (gradientPair H z)) R volume := by
  have : IsFiniteMeasure (volume.restrict R) := ⟨by simp [hbdd.measure_lt_top]⟩
  have hmeas := (ae_diff_meas_bound_gradientPair hopen hLip).2.1
  refine Integrable.of_bound (continuous_lozengeSurfaceTension.comp_aestronglyMeasurable hmeas)
    (lozengeSurfaceTension (2 / 3, -1 / 3)) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (lozengeSurfaceTension_nonneg _)]
  exact lozengeSurfaceTension_le_barycenter _

private lemma ae_segment_of_ae_restrict {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    {P : (ℝ × ℝ) → Prop} (hP : ∀ᵐ z ∂(volume.restrict R), P z) (v d : ℝ × ℝ) :
    ∀ᵐ w ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      v + w + t • d ∈ R → P (v + w + t • d) := by
  have := volume_prod_isAddHaarMeasure
  let N : Set (ℝ × ℝ) := {z | z ∈ R ∧ ¬ P z}
  have hN_zero : volume N = 0 := by
    have h := (ae_restrict_iff' hR).mp hP
    rw [ae_iff] at h
    convert h using 2
    ext z; simp [N]
  let N₀ := toMeasurable volume N
  have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable volume N
  have hN₀_sub : N ⊆ N₀ := subset_toMeasurable volume N
  have hN₀_zero : volume N₀ = 0 := by rwa [measure_toMeasurable]
  let E : Set ((ℝ × ℝ) × ℝ) := {p | v + p.1 + p.2 • d ∈ N₀}
  have hE_meas : MeasurableSet E := by
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ v + p.1 + p.2 • d) :=
      (continuous_const.add continuous_fst).add (continuous_snd.smul continuous_const)
    exact hN₀_meas.preimage hc.measurable
  have hE_zero : (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) E = 0 := by
    rw [Measure.prod_apply_symm hE_meas]
    have hsec : ∀ t : ℝ, volume ((fun w : ℝ × ℝ ↦ (w, t)) ⁻¹' E) = 0 := by
      intro t
      have heq : (fun w : ℝ × ℝ ↦ (w, t)) ⁻¹' E =
          (fun w : ℝ × ℝ ↦ w + (v + t • d)) ⁻¹' N₀ := by
        ext w
        simp only [mem_preimage, E, mem_ofPred_eq]
        rw [show v + w + t • d = w + (v + t • d) by abel]
      rw [heq, measure_preimage_add_right, hN₀_zero]
    simp [hsec]
  have hprod_ae : ∀ᵐ p ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))), p ∉ E :=
    ae_iff.mpr (by simpa using hE_zero)
  filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with w hw
  filter_upwards [hw] with t ht hmem
  by_contra hnot
  exact ht (hN₀_sub ⟨hmem, hnot⟩)

private lemma exists_vanishing_shift_of_ae {Q : (ℝ × ℝ) → Prop} {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ᵐ w ∂(volume : Measure (ℝ × ℝ)), Q w) :
    ∃ w : ℕ → ℝ × ℝ, (∀ n, w n ∈ Metric.ball (0 : ℝ × ℝ) δ ∧ Q (w n)) ∧
      Tendsto w atTop (𝓝 (0 : ℝ × ℝ)) := by
  have hex : ∀ n : ℕ, ∃ w ∈ Metric.ball (0 : ℝ × ℝ) (min δ (((n : ℝ) + 1)⁻¹)), Q w := by
    intro n
    have hr_pos : 0 < min δ (((n : ℝ) + 1)⁻¹) := lt_min hδ (by positivity)
    have hvol_pos : volume (Metric.ball (0 : ℝ × ℝ) (min δ (((n : ℝ) + 1)⁻¹))) ≠ 0 :=
      Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr_pos)
    by_contra hnot
    have hsub : Metric.ball (0 : ℝ × ℝ) (min δ (((n : ℝ) + 1)⁻¹)) ⊆ {w | ¬ Q w} :=
      fun w hw hqw ↦ hnot ⟨w, hw, hqw⟩
    exact hvol_pos (measure_mono_null hsub (ae_iff.mp hQ))
  choose w hw_ball hw_q using hex
  refine ⟨w, fun n ↦ ⟨Metric.ball_subset_ball (min_le_left _ _) (hw_ball n), hw_q n⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : ‖w n‖ < ((n : ℝ) + 1)⁻¹ := by
    have := Metric.mem_ball.mp (hw_ball n)
    rw [dist_zero_right] at this
    exact this.trans_le (min_le_right _ _)
  rw [dist_zero_right]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ε⁻¹ < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact hlt.trans ((inv_lt_comm₀ hε hn_pos).mp h1)

private lemma ball_shift_segment_mem {c u v : ℝ × ℝ} {r : ℝ}
    (hu : u ∈ Metric.ball c r) (hv : v ∈ Metric.ball c r) :
    let δ := min (r - dist u c) (r - dist v c)
    0 < δ ∧ ∀ w ∈ Metric.ball (0 : ℝ × ℝ) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      v + w + t • (u - v) ∈ Metric.ball c r := by
  intro δ
  refine ⟨lt_min (sub_pos.mpr hu) (sub_pos.mpr hv), fun w hw t ht ↦ ?_⟩
  rw [Metric.mem_ball] at hw ⊢
  rw [dist_zero_right] at hw
  have hconv : v + t • (u - v) = (1 - t) • v + t • u := by module
  have hdist1 : dist (v + w + t • (u - v)) (v + t • (u - v)) = ‖w‖ := by
    rw [dist_eq_norm, show v + w + t • (u - v) - (v + t • (u - v)) = w by abel]
  have hdist2 : dist ((1 - t) • v + t • u) c ≤ (1 - t) * dist v c + t * dist u c := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (1 - t) • v + t • u - c = (1 - t) • (v - c) + t • (u - c) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
  have hle1 : dist v c ≤ r - δ := by linarith [min_le_right (r - dist u c) (r - dist v c)]
  have hle2 : dist u c ≤ r - δ := by linarith [min_le_left (r - dist u c) (r - dist v c)]
  calc dist (v + w + t • (u - v)) c
      ≤ dist (v + w + t • (u - v)) (v + t • (u - v)) + dist (v + t • (u - v)) c :=
        dist_triangle _ _ _
    _ ≤ ‖w‖ + ((1 - t) * dist v c + t * dist u c) := by rw [hdist1, hconv]; linarith
    _ ≤ ‖w‖ + ((1 - t) * (r - δ) + t * (r - δ)) := by nlinarith [ht.1, ht.2]
    _ < r := by linarith

private lemma segment_lipschitzOnWith {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hLip : LipschitzOnWith 2 H (closure R)) {v d w : ℝ × ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, v + w + t • d ∈ R) :
    LipschitzOnWith (2 * ‖d‖₊) (fun t : ℝ ↦ H (v + w + t • d)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  have hl := hLip.dist_le_mul (v + w + t₁ • d) (subset_closure (hseg t₁ ht₁))
    (v + w + t₂ • d) (subset_closure (hseg t₂ ht₂))
  rw [dist_eq_norm (v + w + t₁ • d),
    show v + w + t₁ • d - (v + w + t₂ • d) = (t₁ - t₂) • d by module,
    norm_smul, Real.norm_eq_abs, ← Real.dist_eq] at hl
  simpa [mul_assoc, mul_left_comm, mul_comm] using hl

private lemma segment_deriv_eq_dot {H : (ℝ × ℝ) → ℝ} {v d w : ℝ × ℝ} {t : ℝ}
    (hdt : DifferentiableAt ℝ H (v + w + t • d)) :
    deriv (fun s : ℝ ↦ H (v + w + s • d)) t =
      (gradientPair H (v + w + t • d)).1 * d.1 + (gradientPair H (v + w + t • d)).2 * d.2 := by
  have hγ_d : HasDerivAt (fun s : ℝ ↦ v + w + s • d) d t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ v + w + s • d) ((1 : ℝ) • d) t :=
      ((hasDerivAt_id' t).smul_const d).const_add (v + w)
    rwa [one_smul] at h1
  have hg_d : HasDerivAt (fun s : ℝ ↦ H (v + w + s • d)) (fderiv ℝ H (v + w + t • d) d) t :=
    hdt.hasFDerivAt.comp_hasDerivAt t hγ_d
  rw [hg_d.deriv]
  have hd_eq : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => arg 2; rw [hd_eq]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [gradientPair_fst, gradientPair_snd]
  ring

private lemma segment_integral_eq_sub {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hLip : LipschitzOnWith 2 H (closure R)) {v d w : ℝ × ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, v + w + t • d ∈ R)
    (hdiff : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      DifferentiableAt ℝ H (v + w + t • d)) :
    H (v + w + d) - H (v + w) =
      ∫ t in (0 : ℝ)..1,
        ((gradientPair H (v + w + t • d)).1 * d.1 +
          (gradientPair H (v + w + t • d)).2 * d.2) := by
  have hftc :=
    (segment_lipschitzOnWith hLip hseg).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  simp only [zero_smul, add_zero, one_smul] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdiff] with t ht hmem
  rw [uIoc_of_le zero_le_one] at hmem
  exact segment_deriv_eq_dot (ht ⟨hmem.1.le, hmem.2⟩)

private lemma local_asymmetricSlopeGauge_of_isAdmissibleHeight {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hAdm : IsAdmissibleHeight R H) {c : ℝ × ℝ} {r : ℝ}
    (hB : Metric.ball c r ⊆ R) {u v : ℝ × ℝ}
    (hu : u ∈ Metric.ball c r) (hv : v ∈ Metric.ball c r) :
    H u - H v ≤ asymmetricSlopeGauge (u - v) := by
  have hLip := lipschitzOnWith_of_tri_bound hAdm.1
  have hP := (ae_diff_meas_bound_gradientPair hopen hLip).1.and hAdm.2
  obtain ⟨hδ_pos, hseg_in⟩ := ball_shift_segment_mem hu hv
  obtain ⟨w, hw_prop, hw_lim⟩ :=
    exists_vanishing_shift_of_ae hδ_pos (ae_segment_of_ae_restrict hopen.measurableSet hP v (u - v))
  have hw_le : ∀ n, H (u + w n) - H (v + w n) ≤ asymmetricSlopeGauge (u - v) := by
    intro n
    have hseg_w : ∀ t ∈ Icc (0 : ℝ) 1, v + w n + t • (u - v) ∈ R := fun t ht ↦
      hB (hseg_in (w n) (hw_prop n).1 t ht)
    have hwt := (hw_prop n).2
    have hdiff_w : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        DifferentiableAt ℝ H (v + w n + t • (u - v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hwt] with t ht h1
      exact (h1 (hseg_w t ht)).1
    have hsub := segment_integral_eq_sub hLip hseg_w hdiff_w
    have huv : v + w n + (u - v) = u + w n := by abel
    rw [huv] at hsub
    rw [hsub]
    have hle_icc : (fun t ↦ (gradientPair H (v + w n + t • (u - v))).1 * (u - v).1 +
          (gradientPair H (v + w n + t • (u - v))).2 * (u - v).2)
        ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun _ ↦ asymmetricSlopeGauge (u - v) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hwt] with t ht h1
      exact inner_le_asymmetricSlopeGauge (h1 (hseg_w t ht)).2 (u - v)
    have hint_g : IntervalIntegrable (fun t ↦
        (gradientPair H (v + w n + t • (u - v))).1 * (u - v).1 +
          (gradientPair H (v + w n + t • (u - v))).2 * (u - v).2) volume 0 1 := by
      refine (segment_lipschitzOnWith hLip
        hseg_w).absolutelyContinuousOnInterval.intervalIntegrable_deriv.congr_ae ?_
      rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [hdiff_w] with t ht
      exact segment_deriv_eq_dot ht
    calc ∫ t in (0 : ℝ)..1,
          ((gradientPair H (v + w n + t • (u - v))).1 * (u - v).1 +
            (gradientPair H (v + w n + t • (u - v))).2 * (u - v).2)
        ≤ ∫ _t in (0 : ℝ)..1, asymmetricSlopeGauge (u - v) :=
          intervalIntegral.integral_mono_ae_restrict zero_le_one hint_g
            intervalIntegrable_const hle_icc
      _ = asymmetricSlopeGauge (u - v) := by simp
  have hcont_u : ContinuousAt H u :=
    hLip.continuousOn.continuousAt (Filter.mem_of_superset (hopen.mem_nhds (hB hu)) subset_closure)
  have hcont_v : ContinuousAt H v :=
    hLip.continuousOn.continuousAt (Filter.mem_of_superset (hopen.mem_nhds (hB hv)) subset_closure)
  have hlim : Tendsto (fun n ↦ H (u + w n) - H (v + w n)) atTop (𝓝 (H u - H v)) :=
    (hcont_u.tendsto.comp (by simpa using tendsto_const_nhds.add hw_lim)).sub
      (hcont_v.tendsto.comp (by simpa using tendsto_const_nhds.add hw_lim))
  exact le_of_tendsto hlim (Eventually.of_forall hw_le)

private lemma isAdmissibleHeight_of_local_asymmetricSlopeGauge {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H : (ℝ × ℝ) → ℝ}
    (hTri : ∀ u ∈ closure R, ∀ v ∈ closure R, |H u - H v| ≤ triangularRealNorm (u - v))
    (hLoc : ∀ c r, Metric.ball c r ⊆ R → ∀ u ∈ Metric.ball c r, ∀ v ∈ Metric.ball c r,
      H u - H v ≤ asymmetricSlopeGauge (u - v)) :
    IsAdmissibleHeight R H := by
  have hLip := lipschitzOnWith_of_tri_bound hTri
  refine ⟨hTri, ?_⟩
  filter_upwards [ae_restrict_mem hopen.measurableSet,
    (ae_diff_meas_bound_gradientPair hopen hLip).1] with u huR hdiff
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen u huR
  have hdir : ∀ d : ℝ × ℝ, fderiv ℝ H u d ≤ asymmetricSlopeGauge d := by
    intro d
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (H (u + t • d) - H u))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ H u d)) := by
      have hid0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      refine hdiff.hasFDerivAt.hasFDerivWithinAt.lim (s := Set.univ)
        (by simpa using hid0.smul_const d)
        (Eventually.of_forall fun _ ↦ trivial) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    refine le_of_tendsto htend ?_
    have hball_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u + t • d ∈ Metric.ball u r := by
      have hc : Continuous (fun t : ℝ ↦ u + t • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : Tendsto (fun t : ℝ ↦ u + t • d) (𝓝 (0 : ℝ)) (𝓝 u) := by
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact (h0.mono_left nhdsWithin_le_nhds).eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
    filter_upwards [self_mem_nhdsWithin, hball_ev] with t (ht0 : 0 < t) hmem
    have hstep := hLoc u r hr_sub (u + t • d) hmem u (Metric.mem_ball_self hr_pos)
    rw [add_sub_cancel_left] at hstep
    have hscale : asymmetricSlopeGauge (t • d) = asymmetricSlopeGauge d * t := by
      rw [asymmetricSlopeGauge_def, asymmetricSlopeGauge_def, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, smul_eq_mul, show t * d.1 - t * d.2 = (d.1 - d.2) * t by ring,
        mul_comm t d.1, max_mul_of_nonneg _ _ ht0.le, zero_mul, max_mul_of_nonneg _ _ ht0.le]
    rw [smul_eq_mul]
    exact (inv_mul_le_iff₀ ht0).mpr (by rw [mul_comm]; exact hstep.trans_eq hscale)
  have hx_pos := hdir (1, 0)
  have hx_neg := hdir (-1, 0)
  have hs_pos := hdir (0, 1)
  have hs_neg := hdir (0, -1)
  have hxs_neg := hdir (-1, -1)
  simp only [asymmetricSlopeGauge_def] at hx_pos hx_neg hs_pos hs_neg hxs_neg
  have hneg10 : (-1, (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  have hneg01 : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hneg11 : ((-1 : ℝ), (-1 : ℝ)) = -((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hneg10, map_neg] at hx_neg
  rw [hneg01, map_neg] at hs_neg
  rw [hneg11, map_sub, map_neg] at hxs_neg
  norm_num at hx_pos hx_neg hs_pos hs_neg hxs_neg
  rw [mem_closedSlopeTriangle, gradientPair_fst, gradientPair_snd]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma admissibleExtensions_closed_pointwise {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {h : (ℝ × ℝ) → ℝ} {Hseq : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ}
    (hmem : ∀ n, Hseq n ∈ admissibleExtensions R h)
    (hlim : ∀ u ∈ closure R, Tendsto (fun n ↦ Hseq n u) atTop (𝓝 (H u))) :
    H ∈ admissibleExtensions R h := by
  refine ⟨isAdmissibleHeight_of_local_asymmetricSlopeGauge hopen ?_ ?_, ?_⟩
  · intro u hu v hv
    exact le_of_tendsto ((hlim u hu).sub (hlim v hv)).abs
      (Eventually.of_forall fun n ↦ (hmem n).1.1 u hu v hv)
  · intro c r hB u hu v hv
    exact le_of_tendsto ((hlim u (subset_closure (hB hu))).sub (hlim v (subset_closure (hB hv))))
      (Eventually.of_forall fun n ↦
        local_asymmetricSlopeGauge_of_isAdmissibleHeight hopen (hmem n).1 hB hu hv)
  · intro w hw
    have hconst : Tendsto (fun n ↦ Hseq n w) atTop (𝓝 (h w)) := by
      simp_rw [fun n ↦ (hmem n).2 w hw]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hlim w hw.1) hconst

/-- Pointwise minimum preserves `IsAdmissibleHeight R` on any open set `R`. -/
lemma min_isAdmissibleHeight {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H₁ H₂ : (ℝ × ℝ) → ℝ} (h₁ : IsAdmissibleHeight R H₁) (h₂ : IsAdmissibleHeight R H₂) :
    IsAdmissibleHeight R (fun u ↦ min (H₁ u) (H₂ u)) := by
  refine isAdmissibleHeight_of_local_asymmetricSlopeGauge hopen ?_ ?_
  · intro u hu v hv
    have b1 := abs_le.mp (h₁.1 u hu v hv)
    have b2 := abs_le.mp (h₂.1 u hu v hv)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · simp only [min_def]; split_ifs <;> linarith
    · simp only [min_def]; split_ifs <;> linarith
  · intro c r hB u hu v hv
    have b1 := local_asymmetricSlopeGauge_of_isAdmissibleHeight hopen h₁ hB hu hv
    have b2 := local_asymmetricSlopeGauge_of_isAdmissibleHeight hopen h₂ hB hu hv
    simp only [min_def]; split_ifs <;> linarith

/-- Pointwise minimum preserves `admissibleExtensions R h` on any open set `R`. -/
lemma min_mem_admissibleExtensions {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h) :
    (fun u ↦ min (H₁ u) (H₂ u)) ∈ admissibleExtensions R h :=
  ⟨min_isAdmissibleHeight hopen h₁.1 h₂.1, fun w hw ↦ by simp [h₁.2 w hw, h₂.2 w hw]⟩

/-- Pointwise maximum preserves `IsAdmissibleHeight R` on any open set `R`. -/
lemma max_isAdmissibleHeight {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H₁ H₂ : (ℝ × ℝ) → ℝ} (h₁ : IsAdmissibleHeight R H₁) (h₂ : IsAdmissibleHeight R H₂) :
    IsAdmissibleHeight R (fun u ↦ max (H₁ u) (H₂ u)) := by
  refine isAdmissibleHeight_of_local_asymmetricSlopeGauge hopen ?_ ?_
  · intro u hu v hv
    have b1 := abs_le.mp (h₁.1 u hu v hv)
    have b2 := abs_le.mp (h₂.1 u hu v hv)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · simp only [max_def]; split_ifs <;> linarith
    · simp only [max_def]; split_ifs <;> linarith
  · intro c r hB u hu v hv
    have b1 := local_asymmetricSlopeGauge_of_isAdmissibleHeight hopen h₁ hB hu hv
    have b2 := local_asymmetricSlopeGauge_of_isAdmissibleHeight hopen h₂ hB hu hv
    simp only [max_def]; split_ifs <;> linarith

/-- Pointwise maximum preserves `admissibleExtensions R h` on any open set `R`. -/
lemma max_mem_admissibleExtensions {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h) :
    (fun u ↦ max (H₁ u) (H₂ u)) ∈ admissibleExtensions R h :=
  ⟨max_isAdmissibleHeight hopen h₁.1 h₂.1, fun w hw ↦ by simp [h₁.2 w hw, h₂.2 w hw]⟩

/-- Convex combinations preserve `IsAdmissibleHeight R` on any open set `R`. -/
lemma convex_comb_isAdmissibleHeight {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H₁ H₂ : (ℝ × ℝ) → ℝ} (h₁ : IsAdmissibleHeight R H₁) (h₂ : IsAdmissibleHeight R H₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsAdmissibleHeight R (fun u ↦ a * H₁ u + b * H₂ u) := by
  refine isAdmissibleHeight_of_local_asymmetricSlopeGauge hopen ?_ ?_
  · intro u hu v hv
    have b1 := abs_le.mp (h₁.1 u hu v hv)
    have b2 := abs_le.mp (h₂.1 u hu v hv)
    rw [abs_le]
    constructor <;> nlinarith
  · intro c r hB u hu v hv
    have b1 := local_asymmetricSlopeGauge_of_isAdmissibleHeight hopen h₁ hB hu hv
    have b2 := local_asymmetricSlopeGauge_of_isAdmissibleHeight hopen h₂ hB hu hv
    have hmul1 := mul_le_mul_of_nonneg_left b1 ha
    have hmul2 := mul_le_mul_of_nonneg_left b2 hb
    have hsum : (a + b) * asymmetricSlopeGauge (u - v) = asymmetricSlopeGauge (u - v) := by
      rw [hab, one_mul]
    linarith

/-- Two `2`-Lipschitz functions on `closure U` whose gradients agree a.e. on an open set `U` have
constant difference on every ball contained in `U`. -/
lemma eq_sub_of_ae_gradientPair_eq_ball {U : Set (ℝ × ℝ)} (hopen : IsOpen U)
    {H₁ H₂ : (ℝ × ℝ) → ℝ} (hLip₁ : LipschitzOnWith 2 H₁ (closure U))
    (hLip₂ : LipschitzOnWith 2 H₂ (closure U))
    (heq : ∀ᵐ z ∂(volume.restrict U), gradientPair H₁ z = gradientPair H₂ z)
    {c : ℝ × ℝ} {r : ℝ} (hB : Metric.ball c r ⊆ U) {u v : ℝ × ℝ}
    (hu : u ∈ Metric.ball c r) (hv : v ∈ Metric.ball c r) :
    H₁ u - H₁ v = H₂ u - H₂ v := by
  have hP := (ae_diff_meas_bound_gradientPair hopen hLip₁).1.and
    ((ae_diff_meas_bound_gradientPair hopen hLip₂).1.and heq)
  obtain ⟨hδ_pos, hseg_in⟩ := ball_shift_segment_mem hu hv
  obtain ⟨w, hw_prop, hw_lim⟩ :=
    exists_vanishing_shift_of_ae hδ_pos (ae_segment_of_ae_restrict hopen.measurableSet hP v (u - v))
  have hw_eq : ∀ n, H₁ (u + w n) - H₁ (v + w n) = H₂ (u + w n) - H₂ (v + w n) := by
    intro n
    have hseg_w : ∀ t ∈ Icc (0 : ℝ) 1, v + w n + t • (u - v) ∈ U := fun t ht ↦
      hB (hseg_in (w n) (hw_prop n).1 t ht)
    have hwt := (hw_prop n).2
    have hsub1 := segment_integral_eq_sub hLip₁ hseg_w (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hwt] with t ht h1
      exact (h1 (hseg_w t ht)).1)
    have hsub2 := segment_integral_eq_sub hLip₂ hseg_w (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hwt] with t ht h1
      exact (h1 (hseg_w t ht)).2.1)
    have huv : v + w n + (u - v) = u + w n := by abel
    rw [huv] at hsub1 hsub2
    rw [hsub1, hsub2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hwt] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    rw [(ht ⟨hmem.1.le, hmem.2⟩ (hseg_w t ⟨hmem.1.le, hmem.2⟩)).2.2]
  have hlim1 : Tendsto (fun n ↦ H₁ (u + w n) - H₁ (v + w n)) atTop (𝓝 (H₁ u - H₁ v)) := by
    have hc_u : ContinuousAt H₁ u := hLip₁.continuousOn.continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds (hB hu)) subset_closure)
    have hc_v : ContinuousAt H₁ v := hLip₁.continuousOn.continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds (hB hv)) subset_closure)
    exact (hc_u.tendsto.comp (by simpa using tendsto_const_nhds.add hw_lim)).sub
      (hc_v.tendsto.comp (by simpa using tendsto_const_nhds.add hw_lim))
  have hlim2 : Tendsto (fun n ↦ H₂ (u + w n) - H₂ (v + w n)) atTop (𝓝 (H₂ u - H₂ v)) := by
    have hc_u : ContinuousAt H₂ u := hLip₂.continuousOn.continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds (hB hu)) subset_closure)
    have hc_v : ContinuousAt H₂ v := hLip₂.continuousOn.continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds (hB hv)) subset_closure)
    exact (hc_u.tendsto.comp (by simpa using tendsto_const_nhds.add hw_lim)).sub
      (hc_v.tendsto.comp (by simpa using tendsto_const_nhds.add hw_lim))
  exact tendsto_nhds_unique (hlim1.congr fun n ↦ hw_eq n) hlim2

/-! ### 3. Upper Semicontinuity and Existence of Entropy Maximizers -/

private noncomputable def boxAvgGrad (r : ℝ) (H : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  ((4 * r ^ 2)⁻¹ * ∫ y in (-r)..r, (H (u.1 + r, u.2 + y) - H (u.1 - r, u.2 + y)),
   (4 * r ^ 2)⁻¹ * ∫ x in (-r)..r, (H (u.1 + x, u.2 + r) - H (u.1 + x, u.2 - r)))

private def innerRegion (R : Set (ℝ × ℝ)) (r : ℝ) : Set (ℝ × ℝ) :=
  {u | Metric.closedBall u r ⊆ R}

private lemma isOpen_innerRegion {R : Set (ℝ × ℝ)} (hopen : IsOpen R) (r : ℝ) :
    IsOpen (innerRegion R r) := by
  rw [Metric.isOpen_iff]
  intro u hu
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall u r).exists_thickening_subset_open hopen hu
  refine ⟨δ, hδ, fun v hv z hz ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨z - (v - u), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    simpa [show z - (v - u) - u = z - v by abel] using hz
  · rw [Metric.mem_ball] at hv
    rw [dist_eq_norm, show z - (z - (v - u)) = v - u by abel, ← dist_eq_norm]
    exact hv

private lemma innerRegion_subset {R : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 ≤ r) :
    innerRegion R r ⊆ R :=
  fun _ hu ↦ hu (Metric.mem_closedBall_self hr)

private lemma closedBall_eq_prod_Icc (u : ℝ × ℝ) (r : ℝ) :
    Metric.closedBall u r = Icc (u.1 - r) (u.1 + r) ×ˢ Icc (u.2 - r) (u.2 + r) := by
  ext ⟨x, y⟩
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, mem_prod,
    mem_Icc]
  constructor <;> intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> constructor <;> constructor <;> linarith

/-- The Lebesgue measure of a closed `ℓ^∞` ball of radius `r > 0` in `ℝ × ℝ` is `4 r^2`. -/
lemma volume_closedBall_prod (u : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall u r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [closedBall_eq_prod_Icc, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

private lemma volume_real_closedBall_prod (u : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.closedBall u r)).toReal = 4 * r ^ 2 := by
  rw [volume_closedBall_prod u hr, ENNReal.toReal_ofReal (by positivity)]

private lemma boxAvgGrad_eq_setAverage {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hLip : LipschitzOnWith 2 H (closure R))
    {u : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hB : Metric.closedBall u r ⊆ R) :
    boxAvgGrad r H u = ⨍ z in Metric.closedBall u r, gradientPair H z ∂volume := by
  have hdiff_meas := ae_diff_meas_bound_gradientPair hopen hLip
  have hfin : volume (Metric.closedBall u r) < ⊤ := by
    rw [volume_closedBall_prod u hr]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall u r)) := ⟨by simpa using hfin⟩
  have hint : IntegrableOn (gradientPair H) (Metric.closedBall u r) volume := by
    refine Integrable.of_bound (hdiff_meas.2.1.mono_set hB) 2 ?_
    exact ae_restrict_of_ae_restrict_of_subset hB hdiff_meas.2.2
  have hdiff_B : ∀ᵐ z ∂(volume.restrict (Metric.closedBall u r)), DifferentiableAt ℝ H z :=
    ae_restrict_of_ae_restrict_of_subset hB hdiff_meas.1
  rw [setAverage_eq, Measure.real, volume_real_closedBall_prod u hr]
  have hfst_int : (∫ z in Metric.closedBall u r, gradientPair H z).1 =
      ∫ z in Metric.closedBall u r, (gradientPair H z).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint).symm
  have hsnd_int : (∫ z in Metric.closedBall u r, gradientPair H z).2 =
      ∫ z in Metric.closedBall u r, (gradientPair H z).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint).symm
  have hI1 : Icc (u.1 - r) (u.1 + r) ×ˢ Icc (u.2 - r) (u.2 + r) = Metric.closedBall u r :=
    (closedBall_eq_prod_Icc u r).symm
  have hint1 : Integrable (fun z : ℝ × ℝ ↦ (gradientPair H z).1)
      ((volume.restrict (Icc (u.1 - r) (u.1 + r))).prod
        (volume.restrict (Icc (u.2 - r) (u.2 + r)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, hI1]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hint
  have hint2 : Integrable (fun z : ℝ × ℝ ↦ (gradientPair H z).2)
      ((volume.restrict (Icc (u.1 - r) (u.1 + r))).prod
        (volume.restrict (Icc (u.2 - r) (u.2 + r)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, hI1]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hint
  have hdiff_prod : ∀ᵐ z ∂((volume.restrict (Icc (u.1 - r) (u.1 + r))).prod
      (volume.restrict (Icc (u.2 - r) (u.2 + r)))), DifferentiableAt ℝ H z := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, hI1]
  ext
  · simp only [boxAvgGrad, Prod.smul_fst, smul_eq_mul, hfst_int]
    congr 1
    rw [closedBall_eq_prod_Icc, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ hint1]
    have hdiff_swap : ∀ᵐ y ∂(volume.restrict (Icc (u.2 - r) (u.2 + r))),
        ∀ᵐ x ∂(volume.restrict (Icc (u.1 - r) (u.1 + r))), DifferentiableAt ℝ H (x, y) := by
      have h1 : ∀ᵐ z ∂((volume.restrict (Icc (u.2 - r) (u.2 + r))).prod
          (volume.restrict (Icc (u.1 - r) (u.1 + r)))), DifferentiableAt ℝ H (z.2, z.1) :=
        (Measure.measurePreserving_swap).quasiMeasurePreserving.ae hdiff_prod
      exact Measure.ae_ae_of_ae_prod h1
    have hinner : ∀ᵐ y ∂(volume.restrict (Icc (u.2 - r) (u.2 + r))),
        (∫ x in Icc (u.1 - r) (u.1 + r), (gradientPair H (x, y)).1) =
          H (u.1 + r, y) - H (u.1 - r, y) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hdiff_swap] with y hy hdy
      have hlip_x : LipschitzOnWith 2 (fun x : ℝ ↦ H (x, y)) (uIcc (u.1 - r) (u.1 + r)) := by
        rw [uIcc_of_le (by linarith)]
        refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
        have h1 := hLip.dist_le_mul (x₁, y) (subset_closure (hB (by rw [← hI1]; exact ⟨hx₁, hy⟩)))
          (x₂, y) (subset_closure (hB (by rw [← hI1]; exact ⟨hx₂, hy⟩)))
        simpa [Prod.dist_eq] using h1
      have hftc := hlip_x.absolutelyContinuousOnInterval.integral_deriv_eq_sub
      rw [← hftc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by linarith)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdy] with x hx hmem
      rw [uIoc_of_le (by linarith)] at hmem
      have hdx := hx ⟨hmem.1.le, hmem.2⟩
      have hγ : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
      have hd : HasDerivAt (fun s : ℝ ↦ H (s, y)) (fderiv ℝ H (x, y) ((1 : ℝ), (0 : ℝ))) x :=
        hdx.hasFDerivAt.comp_hasDerivAt x hγ
      rw [hd.deriv, gradientPair_fst]
    rw [integral_congr_ae hinner, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun y ↦ H (u.1 + r, y) - H (u.1 - r, y)) u.2]
    congr 1
  · simp only [boxAvgGrad, Prod.smul_snd, smul_eq_mul, hsnd_int]
    congr 1
    rw [closedBall_eq_prod_Icc, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod _ hint2]
    have hinner : ∀ᵐ x ∂(volume.restrict (Icc (u.1 - r) (u.1 + r))),
        (∫ y in Icc (u.2 - r) (u.2 + r), (gradientPair H (x, y)).2) =
          H (x, u.2 + r) - H (x, u.2 - r) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        Measure.ae_ae_of_ae_prod hdiff_prod] with x hx hdx
      have hlip_y : LipschitzOnWith 2 (fun y : ℝ ↦ H (x, y)) (uIcc (u.2 - r) (u.2 + r)) := by
        rw [uIcc_of_le (by linarith)]
        refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
        have h1 := hLip.dist_le_mul (x, y₁) (subset_closure (hB (by rw [← hI1]; exact ⟨hx, hy₁⟩)))
          (x, y₂) (subset_closure (hB (by rw [← hI1]; exact ⟨hx, hy₂⟩)))
        simpa [Prod.dist_eq] using h1
      have hftc := hlip_y.absolutelyContinuousOnInterval.integral_deriv_eq_sub
      rw [← hftc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by linarith)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdx] with y hy hmem
      rw [uIoc_of_le (by linarith)] at hmem
      have hdy := hy ⟨hmem.1.le, hmem.2⟩
      have hγ : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
      have hd : HasDerivAt (fun s : ℝ ↦ H (x, s)) (fderiv ℝ H (x, y) ((0 : ℝ), (1 : ℝ))) y :=
        hdy.hasFDerivAt.comp_hasDerivAt y hγ
      rw [hd.deriv, gradientPair_snd]
    rw [integral_congr_ae hinner, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun x ↦ H (x, u.2 + r) - H (x, u.2 - r)) u.1]
    congr 1

private lemma continuousOn_boxAvgGrad {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hLip : LipschitzOnWith 2 H (closure R)) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (boxAvgGrad r H) (innerRegion R r) := by
  let r' : NNReal := ⟨r, hr.le⟩
  have hlip_box : LipschitzOnWith (2 / r') (boxAvgGrad r H) (innerRegion R r) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hmem_x : ∀ y ∈ Icc (-r) r,
        (u.1 + r, u.2 + y) ∈ closure R ∧ (v.1 + r, v.2 + y) ∈ closure R ∧
        (u.1 - r, u.2 + y) ∈ closure R ∧ (v.1 - r, v.2 + y) ∈ closure R := by
      intro y hy
      have hball : ∀ p : ℝ × ℝ, p ∈ innerRegion R r →
          (p.1 + r, p.2 + y) ∈ closure R ∧ (p.1 - r, p.2 + y) ∈ closure R := by
        intro p hp
        refine ⟨subset_closure (hp ?_), subset_closure (hp ?_)⟩ <;>
          rw [closedBall_eq_prod_Icc] <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      exact ⟨(hball u hu).1, (hball v hv).1, (hball u hu).2, (hball v hv).2⟩
    have hmem_y : ∀ x ∈ Icc (-r) r,
        (u.1 + x, u.2 + r) ∈ closure R ∧ (v.1 + x, v.2 + r) ∈ closure R ∧
        (u.1 + x, u.2 - r) ∈ closure R ∧ (v.1 + x, v.2 - r) ∈ closure R := by
      intro x hx
      have hball : ∀ p : ℝ × ℝ, p ∈ innerRegion R r →
          (p.1 + x, p.2 + r) ∈ closure R ∧ (p.1 + x, p.2 - r) ∈ closure R := by
        intro p hp
        refine ⟨subset_closure (hp ?_), subset_closure (hp ?_)⟩ <;>
          rw [closedBall_eq_prod_Icc] <;>
          exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
      exact ⟨(hball u hu).1, (hball v hv).1, (hball u hu).2, (hball v hv).2⟩
    have hint_diff1 : ∀ p ∈ innerRegion R r,
        IntervalIntegrable (fun y ↦ H (p.1 + r, p.2 + y) - H (p.1 - r, p.2 + y)) volume (-r) r := by
      intro p hp
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      have hc1 : ContinuousOn (fun y : ℝ ↦ (p.1 + r, p.2 + y)) (Icc (-r) r) :=
        (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
      have hc2 : ContinuousOn (fun y : ℝ ↦ (p.1 - r, p.2 + y)) (Icc (-r) r) :=
        (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
      refine (hLip.continuousOn.comp hc1 fun y hy ↦ subset_closure (hp ?_)).sub
        (hLip.continuousOn.comp hc2 fun y hy ↦ subset_closure (hp ?_)) <;>
        rw [closedBall_eq_prod_Icc] <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hint_diff2 : ∀ p ∈ innerRegion R r,
        IntervalIntegrable (fun x ↦ H (p.1 + x, p.2 + r) - H (p.1 + x, p.2 - r)) volume (-r) r := by
      intro p hp
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      have hc1 : ContinuousOn (fun x : ℝ ↦ (p.1 + x, p.2 + r)) (Icc (-r) r) :=
        ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
      have hc2 : ContinuousOn (fun x : ℝ ↦ (p.1 + x, p.2 - r)) (Icc (-r) r) :=
        ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
      refine (hLip.continuousOn.comp hc1 fun x hx ↦ subset_closure (hp ?_)).sub
        (hLip.continuousOn.comp hc2 fun x hx ↦ subset_closure (hp ?_)) <;>
        rw [closedBall_eq_prod_Icc] <;>
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
    have h1 : |(boxAvgGrad r H u).1 - (boxAvgGrad r H v).1| ≤ (2 / r) * dist u v := by
      dsimp only [boxAvgGrad]
      rw [← mul_sub, ← intervalIntegral.integral_sub (hint_diff1 u hu) (hint_diff1 v hv),
        abs_mul, abs_of_pos (by positivity : 0 < (4 * r ^ 2)⁻¹)]
      have hbd : |∫ y in (-r)..r,
          ((H (u.1 + r, u.2 + y) - H (u.1 - r, u.2 + y)) -
            (H (v.1 + r, v.2 + y) - H (v.1 - r, v.2 + y)))| ≤
          (4 * dist u v) * (2 * r) := by
        rw [← Real.norm_eq_abs]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * dist u v)
          (f := fun y ↦ (H (u.1 + r, u.2 + y) - H (u.1 - r, u.2 + y)) -
            (H (v.1 + r, v.2 + y) - H (v.1 - r, v.2 + y)))
          (a := -r) (b := r) fun y hy ↦ ?_
        · simpa [show r - (-r) = 2 * r by ring, abs_of_pos (by linarith : 0 < 2 * r)] using h
        · rw [uIoc_of_le (by linarith)] at hy
          obtain ⟨hm1, hm2, hm3, hm4⟩ := hmem_x y ⟨hy.1.le, hy.2⟩
          have hl1 := hLip.dist_le_mul _ hm1 _ hm2
          have hl2 := hLip.dist_le_mul _ hm3 _ hm4
          have hd1 : dist (u.1 + r, u.2 + y) (v.1 + r, v.2 + y) = dist u v := by
            simp [Prod.dist_eq, Real.dist_eq]
          have hd2 : dist (u.1 - r, u.2 + y) (v.1 - r, v.2 + y) = dist u v := by
            simp [Prod.dist_eq, Real.dist_eq]
          rw [hd1, Real.dist_eq] at hl1
          rw [hd2, Real.dist_eq] at hl2
          rw [Real.norm_eq_abs, show (H (u.1 + r, u.2 + y) - H (u.1 - r, u.2 + y)) -
              (H (v.1 + r, v.2 + y) - H (v.1 - r, v.2 + y)) =
              (H (u.1 + r, u.2 + y) - H (v.1 + r, v.2 + y)) -
              (H (u.1 - r, u.2 + y) - H (v.1 - r, v.2 + y)) by ring]
          exact (abs_sub _ _).trans (by norm_num at hl1 hl2; linarith)
      have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (4 * r ^ 2)⁻¹)
      have heq : (4 * r ^ 2)⁻¹ * (4 * dist u v * (2 * r)) = (2 / r) * dist u v := by
        field_simp [hr.ne']
      linarith
    have h2 : |(boxAvgGrad r H u).2 - (boxAvgGrad r H v).2| ≤ (2 / r) * dist u v := by
      dsimp only [boxAvgGrad]
      rw [← mul_sub, ← intervalIntegral.integral_sub (hint_diff2 u hu) (hint_diff2 v hv),
        abs_mul, abs_of_pos (by positivity : 0 < (4 * r ^ 2)⁻¹)]
      have hbd : |∫ x in (-r)..r,
          ((H (u.1 + x, u.2 + r) - H (u.1 + x, u.2 - r)) -
            (H (v.1 + x, v.2 + r) - H (v.1 + x, v.2 - r)))| ≤
          (4 * dist u v) * (2 * r) := by
        rw [← Real.norm_eq_abs]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * dist u v)
          (f := fun x ↦ (H (u.1 + x, u.2 + r) - H (u.1 + x, u.2 - r)) -
            (H (v.1 + x, v.2 + r) - H (v.1 + x, v.2 - r)))
          (a := -r) (b := r) fun x hx ↦ ?_
        · simpa [show r - (-r) = 2 * r by ring, abs_of_pos (by linarith : 0 < 2 * r)] using h
        · rw [uIoc_of_le (by linarith)] at hx
          obtain ⟨hm1, hm2, hm3, hm4⟩ := hmem_y x ⟨hx.1.le, hx.2⟩
          have hl1 := hLip.dist_le_mul _ hm1 _ hm2
          have hl2 := hLip.dist_le_mul _ hm3 _ hm4
          have hd1 : dist (u.1 + x, u.2 + r) (v.1 + x, v.2 + r) = dist u v := by
            simp [Prod.dist_eq, Real.dist_eq]
          have hd2 : dist (u.1 + x, u.2 - r) (v.1 + x, v.2 - r) = dist u v := by
            simp [Prod.dist_eq, Real.dist_eq]
          rw [hd1, Real.dist_eq] at hl1
          rw [hd2, Real.dist_eq] at hl2
          rw [Real.norm_eq_abs, show (H (u.1 + x, u.2 + r) - H (u.1 + x, u.2 - r)) -
              (H (v.1 + x, v.2 + r) - H (v.1 + x, v.2 - r)) =
              (H (u.1 + x, u.2 + r) - H (v.1 + x, v.2 + r)) -
              (H (u.1 + x, u.2 - r) - H (v.1 + x, v.2 - r)) by ring]
          exact (abs_sub _ _).trans (by norm_num at hl1 hl2; linarith)
      have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (4 * r ^ 2)⁻¹)
      have heq : (4 * r ^ 2)⁻¹ * (4 * dist u v * (2 * r)) = (2 / r) * dist u v := by
        field_simp [hr.ne']
      linarith
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hcoe : ((2 / r' : NNReal) : ℝ) = 2 / r := by rw [NNReal.coe_div]; simp [r']; rfl
    rw [hcoe]
    exact max_le h1 h2
  exact hlip_box.continuousOn

private lemma integral_le_integral_boxAvgGrad {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    (hbdd : Bornology.IsBounded R) {H : (ℝ × ℝ) → ℝ} (hAdm : IsAdmissibleHeight R H)
    {r : ℝ} (hr : 0 < r) :
    ∫ v in innerRegion R (2 * r), lozengeSurfaceTension (gradientPair H v) ∂volume ≤
      ∫ u in innerRegion R r, lozengeSurfaceTension (boxAvgGrad r H u) ∂volume := by
  have := volume_prod_isAddHaarMeasure
  have hLip := lipschitzOnWith_of_tri_bound hAdm.1
  let f : (ℝ × ℝ) → ℝ := fun z ↦ lozengeSurfaceTension (gradientPair H z)
  have hf_int : IntegrableOn f R volume :=
    integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip
  have hRr_open : IsOpen (innerRegion R r) := isOpen_innerRegion hopen r
  have hR2r_open : IsOpen (innerRegion R (2 * r)) := isOpen_innerRegion hopen (2 * r)
  have hRr_sub : innerRegion R r ⊆ R := innerRegion_subset hr.le
  have hfin_Rr : volume (innerRegion R r) < ⊤ :=
    (measure_mono hRr_sub).trans_lt hbdd.measure_lt_top
  have hfin_B0 : volume (Metric.closedBall (0 : ℝ × ℝ) r) < ⊤ := by
    rw [volume_closedBall_prod 0 hr]; exact ENNReal.ofReal_lt_top
  have hprod_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (p.1 + p.2))
      ((volume.restrict (innerRegion R r)).prod
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r))) := by
    have : IsFiniteMeasure ((volume.restrict (innerRegion R r)).prod
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r))) := by
      have : IsFiniteMeasure (volume.restrict (innerRegion R r)) := ⟨by simpa using hfin_Rr⟩
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r)) :=
        ⟨by simpa using hfin_B0⟩
      infer_instance
    have hmeas_sum : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (p.1 + p.2))
        ((volume.restrict (innerRegion R r)).prod
          (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r))) := by
      have hmeas_f : AEStronglyMeasurable (R.indicator f) volume :=
        ((integrable_indicator_iff hopen.measurableSet).mpr hf_int).aestronglyMeasurable
      have hqm : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1 + p.2)
          (volume.prod volume) volume := by
        have hmp : MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1 + p.2, p.2))
            (volume.prod volume) (volume.prod volume) := by
          have hφ_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1 + p.2, p.2)) :=
            (continuous_fst.add continuous_snd).prodMk continuous_snd |>.measurable
          refine ⟨hφ_meas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
          rw [Measure.map_apply hφ_meas (hs.prod ht),
            Measure.prod_apply_symm (hφ_meas (hs.prod ht))]
          have hsec : ∀ y : ℝ × ℝ, volume ((fun x ↦ (x, y)) ⁻¹'
              ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1 + p.2, p.2)) ⁻¹' (s ×ˢ t))) =
              t.indicator (fun _ ↦ volume s) y := by
            intro y
            by_cases hy : y ∈ t
            · rw [indicator_of_mem hy]
              have : (fun x ↦ (x, y)) ⁻¹'
                  ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1 + p.2, p.2)) ⁻¹' (s ×ˢ t)) =
                  (fun x ↦ x + y) ⁻¹' s := by ext x; simp [hy]
              rw [this, measure_preimage_add_right]
            · rw [indicator_of_notMem hy]
              have : (fun x ↦ (x, y)) ⁻¹'
                  ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1 + p.2, p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
                ext x; simp [hy]
              rw [this, measure_empty]
          simp [hsec, lintegral_indicator ht]
        exact (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
          hmp.quasiMeasurePreserving
      have h1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ R.indicator f (p.1 + p.2))
          ((volume.restrict (innerRegion R r)).prod
            (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r))) := by
        rw [Measure.prod_restrict]
        exact (hmeas_f.comp_quasiMeasurePreserving hqm).mono_measure Measure.restrict_le_self
      refine h1.congr ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (hRr_open.measurableSet.prod
        Metric.isClosed_closedBall.measurableSet)] with p hp
      have hmem : p.1 + p.2 ∈ R := by
        apply hp.1
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
      simp [hmem]
    refine Integrable.of_bound hmeas_sum (lozengeSurfaceTension (2 / 3, -1 / 3)) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (lozengeSurfaceTension_nonneg _)]
    exact lozengeSurfaceTension_le_barycenter _
  have hjensen : ∀ u ∈ innerRegion R r,
      (4 * r ^ 2)⁻¹ * ∫ w in Metric.closedBall (0 : ℝ × ℝ) r, f (u + w) ∂volume ≤
        lozengeSurfaceTension (boxAvgGrad r H u) := by
    intro u hu
    have hshift : ∫ w in Metric.closedBall (0 : ℝ × ℝ) r, f (u + w) ∂volume =
        ∫ y in Metric.closedBall u r, f y ∂volume := by
      rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
        ← integral_indicator Metric.isClosed_closedBall.measurableSet,
        ← integral_add_left_eq_self (fun y ↦ (Metric.closedBall u r).indicator f y) u]
      congr 1; ext w
      by_cases hw : w ∈ Metric.closedBall (0 : ℝ × ℝ) r
      · have hwu : u + w ∈ Metric.closedBall u r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        simp [hw, hwu]
      · have hwu : u + w ∉ Metric.closedBall u r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        simp [hw, hwu]
    rw [hshift, boxAvgGrad_eq_setAverage hopen hLip hr hu]
    have havg : (4 * r ^ 2)⁻¹ * ∫ y in Metric.closedBall u r, f y ∂volume =
        ⨍ y in Metric.closedBall u r, f y ∂volume := by
      rw [setAverage_eq, Measure.real, volume_real_closedBall_prod u hr, smul_eq_mul]
    rw [havg]
    have hvol_ne0 : volume (Metric.closedBall u r) ≠ 0 := by
      rw [volume_closedBall_prod u hr]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hvol_netop : volume (Metric.closedBall u r) ≠ ⊤ := by
      rw [volume_closedBall_prod u hr]; exact ENNReal.ofReal_ne_top
    have hint_g : IntegrableOn (gradientPair H) (Metric.closedBall u r) volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall u r)) :=
        ⟨by simpa using hvol_netop.lt_top⟩
      refine Integrable.of_bound
        ((ae_diff_meas_bound_gradientPair hopen hLip).2.1.mono_set hu) 2 ?_
      exact ae_restrict_of_ae_restrict_of_subset hu (ae_diff_meas_bound_gradientPair hopen hLip).2.2
    exact concaveOn_lozengeSurfaceTension.le_map_set_average
      continuous_lozengeSurfaceTension.continuousOn isClosed_closedSlopeTriangle
      hvol_ne0 hvol_netop (ae_restrict_of_ae_restrict_of_subset hu hAdm.2) hint_g
      (hf_int.mono_set hu)
  have hint_lhs : IntegrableOn
      (fun u ↦ (4 * r ^ 2)⁻¹ * ∫ w in Metric.closedBall (0 : ℝ × ℝ) r, f (u + w) ∂volume)
      (innerRegion R r) volume :=
    hprod_int.integral_prod_left.const_mul _
  have hint_rhs : IntegrableOn (fun u ↦ lozengeSurfaceTension (boxAvgGrad r H u))
      (innerRegion R r) volume := by
    have : IsFiniteMeasure (volume.restrict (innerRegion R r)) := ⟨by simpa using hfin_Rr⟩
    refine Integrable.of_bound
      ((continuous_lozengeSurfaceTension.continuousOn.comp
        (continuousOn_boxAvgGrad hLip hr) (mapsTo_univ _ _)).aestronglyMeasurable
        hRr_open.measurableSet) (lozengeSurfaceTension (2 / 3, -1 / 3)) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (lozengeSurfaceTension_nonneg _)]
    exact lozengeSurfaceTension_le_barycenter _
  have hstep1 : ∫ u in innerRegion R r,
        ((4 * r ^ 2)⁻¹ * ∫ w in Metric.closedBall (0 : ℝ × ℝ) r, f (u + w) ∂volume) ∂volume ≤
      ∫ u in innerRegion R r, lozengeSurfaceTension (boxAvgGrad r H u) ∂volume :=
    setIntegral_mono_on hint_lhs hint_rhs hRr_open.measurableSet hjensen
  have hstep2 : ∫ v in innerRegion R (2 * r), f v ∂volume ≤
      ∫ u in innerRegion R r,
        ((4 * r ^ 2)⁻¹ * ∫ w in Metric.closedBall (0 : ℝ × ℝ) r, f (u + w) ∂volume) ∂volume := by
    rw [integral_const_mul, ← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
    have hinner : ∀ w ∈ Metric.closedBall (0 : ℝ × ℝ) r,
        ∫ v in innerRegion R (2 * r), f v ∂volume ≤
          ∫ u in innerRegion R r, f (u + w) ∂volume := by
      intro w hw
      have hshift_u : ∫ u in innerRegion R r, f (u + w) ∂volume =
          ∫ v in (· + w) '' innerRegion R r, f v ∂volume := by
        have himg_open : IsOpen ((· + w) '' innerRegion R r) :=
          (Homeomorph.addRight w).isOpenMap _ hRr_open
        rw [← integral_indicator hRr_open.measurableSet,
          ← integral_indicator himg_open.measurableSet,
          ← integral_add_right_eq_self (fun v ↦ ((· + w) '' innerRegion R r).indicator f v) w]
        congr 1; ext u
        by_cases hu : u ∈ innerRegion R r
        · simp [hu]
        · simp [hu]
      rw [hshift_u]
      have hsub1 : innerRegion R (2 * r) ⊆ (· + w) '' innerRegion R r := by
        intro v hv
        refine ⟨v - w, ?_, sub_add_cancel v w⟩
        intro z hz
        apply hv
        rw [Metric.mem_closedBall] at hw hz ⊢
        rw [dist_zero_right] at hw
        calc dist z v ≤ dist z (v - w) + dist (v - w) v := dist_triangle _ _ _
          _ = dist z (v - w) + ‖w‖ := by
            rw [dist_eq_norm (v - w) v, show v - w - v = -w by abel, norm_neg]
          _ ≤ r + r := add_le_add hz hw
          _ = 2 * r := by ring
      have hsub2 : (· + w) '' innerRegion R r ⊆ R := by
        rintro _ ⟨u, hu, rfl⟩
        apply hu
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
      exact setIntegral_mono_set (hf_int.mono_set hsub2)
        (Eventually.of_forall fun z ↦ lozengeSurfaceTension_nonneg _)
        (Eventually.of_forall hsub1)
    have hconst_int : IntegrableOn (fun _ : ℝ × ℝ ↦ ∫ v in innerRegion R (2 * r), f v ∂volume)
        (Metric.closedBall (0 : ℝ × ℝ) r) volume :=
      integrableOn_const (hs := hfin_B0.ne)
    have hmono := setIntegral_mono_on hconst_int hprod_int.integral_prod_right
      Metric.isClosed_closedBall.measurableSet hinner
    rw [setIntegral_const, Measure.real, volume_real_closedBall_prod 0 hr, smul_eq_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (4 * r ^ 2)⁻¹)
    have hcancel : (4 * r ^ 2)⁻¹ * (4 * r ^ 2 * ∫ v in innerRegion R (2 * r), f v ∂volume) =
        ∫ v in innerRegion R (2 * r), f v ∂volume := by
      field_simp [hr.ne']
    linarith
  exact hstep2.trans hstep1

private lemma upper_semicontinuous_lozengeEntropy {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    (hbdd : Bornology.IsBounded R) {H : ℕ → (ℝ × ℝ) → ℝ} {H_star : (ℝ × ℝ) → ℝ}
    (hAdm : ∀ n, IsAdmissibleHeight R (H n)) (hAdm_star : IsAdmissibleHeight R H_star)
    (hlim : ∀ u ∈ closure R, Tendsto (fun n ↦ H n u) atTop (𝓝 (H_star u)))
    {L : ℝ} (hL : Tendsto (fun n ↦ lozengeEntropy R (H n)) atTop (𝓝 L)) :
    L ≤ lozengeEntropy R H_star := by
  have hLip_star := lipschitzOnWith_of_tri_bound hAdm_star.1
  have hfin_R : volume R < ⊤ := hbdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict R) := ⟨by simpa using hfin_R⟩
  set M := lozengeSurfaceTension (2 / 3, -1 / 3)
  have hM_nonneg : 0 ≤ M := lozengeSurfaceTension_nonneg _
  have hstep_r : ∀ r : ℝ, 0 < r →
      L ≤ (∫ u in innerRegion R r, lozengeSurfaceTension (boxAvgGrad r H_star u) ∂volume) +
        M * volume.real (R \ innerRegion R (2 * r)) := by
    intro r hr
    have hR2r_open : IsOpen (innerRegion R (2 * r)) := isOpen_innerRegion hopen (2 * r)
    have hRr_open : IsOpen (innerRegion R r) := isOpen_innerRegion hopen r
    have hRr_sub : innerRegion R r ⊆ R := innerRegion_subset hr.le
    have hR2r_sub : innerRegion R (2 * r) ⊆ R := innerRegion_subset (by linarith)
    have hfin_Rr : volume (innerRegion R r) < ⊤ := (measure_mono hRr_sub).trans_lt hfin_R
    have hfin_diff : volume (R \ innerRegion R (2 * r)) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt hfin_R
    have hn_bound : ∀ n, lozengeEntropy R (H n) ≤
        (∫ u in innerRegion R r, lozengeSurfaceTension (boxAvgGrad r (H n) u) ∂volume) +
        M * volume.real (R \ innerRegion R (2 * r)) := by
      intro n
      have hLip_n := lipschitzOnWith_of_tri_bound (hAdm n).1
      have hf_int := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip_n
      have hsplit : lozengeEntropy R (H n) =
          (∫ v in innerRegion R (2 * r), lozengeSurfaceTension (gradientPair (H n) v) ∂volume) +
          (∫ v in R \ innerRegion R (2 * r),
            lozengeSurfaceTension (gradientPair (H n) v) ∂volume) := by
        rw [lozengeEntropy_def, ← setIntegral_union disjoint_sdiff_self_right
          (hopen.measurableSet.diff hR2r_open.measurableSet)
          (hf_int.mono_set hR2r_sub) (hf_int.mono_set sdiff_subset),
          union_sdiff_cancel hR2r_sub]
      have htail : ∫ v in R \ innerRegion R (2 * r),
            lozengeSurfaceTension (gradientPair (H n) v) ∂volume ≤
          M * volume.real (R \ innerRegion R (2 * r)) := by
        have h1 : ∫ v in R \ innerRegion R (2 * r),
              lozengeSurfaceTension (gradientPair (H n) v) ∂volume ≤
            ∫ _v in R \ innerRegion R (2 * r), M ∂volume :=
          setIntegral_mono_on (hf_int.mono_set sdiff_subset)
            (integrableOn_const (hs := hfin_diff.ne))
            (hopen.measurableSet.diff hR2r_open.measurableSet) fun _ _ ↦
              lozengeSurfaceTension_le_barycenter _
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
      linarith [integral_le_integral_boxAvgGrad hopen hbdd (hAdm n) hr]
    have hpt_box : ∀ u ∈ innerRegion R r,
        Tendsto (fun n ↦ boxAvgGrad r (H n) u) atTop (𝓝 (boxAvgGrad r H_star u)) := by
      intro u hu
      have hfin_Ioc : volume (Ioc (-r) r) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have h1 : Tendsto (fun n ↦ ∫ y in (-r)..r,
            (H n (u.1 + r, u.2 + y) - H n (u.1 - r, u.2 + y))) atTop
          (𝓝 (∫ y in (-r)..r, (H_star (u.1 + r, u.2 + y) - H_star (u.1 - r, u.2 + y)))) := by
        simp_rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 * r : ℝ)) ?_
          (integrableOn_const (hs := hfin_Ioc.ne)) ?_ ?_
        · intro n
          have hLip_n := lipschitzOnWith_of_tri_bound (hAdm n).1
          have hc1 : ContinuousOn (fun y : ℝ ↦ (u.1 + r, u.2 + y)) (Icc (-r) r) :=
            (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
          have hc2 : ContinuousOn (fun y : ℝ ↦ (u.1 - r, u.2 + y)) (Icc (-r) r) :=
            (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
          have hc : ContinuousOn (fun y ↦ H n (u.1 + r, u.2 + y) - H n (u.1 - r, u.2 + y))
              (Icc (-r) r) :=
            (hLip_n.continuousOn.comp hc1 fun y hy ↦ subset_closure (hu (by
              rw [closedBall_eq_prod_Icc]
              exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩))).sub
            (hLip_n.continuousOn.comp hc2 fun y hy ↦ subset_closure (hu (by
              rw [closedBall_eq_prod_Icc]
              exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)))
          exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hLip_n := lipschitzOnWith_of_tri_bound (hAdm n).1
          have hm1 : (u.1 + r, u.2 + y) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩))
          have hm2 : (u.1 - r, u.2 + y) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩))
          have hl := hLip_n.dist_le_mul _ hm1 _ hm2
          have hd : dist (u.1 + r, u.2 + y) (u.1 - r, u.2 + y) = 2 * r := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
              show u.1 + r - (u.1 - r) = 2 * r by ring, abs_of_pos (by linarith : 0 < 2 * r),
              max_eq_left (by linarith)]
          rw [hd, Real.dist_eq] at hl
          rw [Real.norm_eq_abs]; norm_num at hl; linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hm1 : (u.1 + r, u.2 + y) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩))
          have hm2 : (u.1 - r, u.2 + y) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩))
          exact (hlim _ hm1).sub (hlim _ hm2)
      have h2 : Tendsto (fun n ↦ ∫ x in (-r)..r,
            (H n (u.1 + x, u.2 + r) - H n (u.1 + x, u.2 - r))) atTop
          (𝓝 (∫ x in (-r)..r, (H_star (u.1 + x, u.2 + r) - H_star (u.1 + x, u.2 - r)))) := by
        simp_rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 * r : ℝ)) ?_
          (integrableOn_const (hs := hfin_Ioc.ne)) ?_ ?_
        · intro n
          have hLip_n := lipschitzOnWith_of_tri_bound (hAdm n).1
          have hc1 : ContinuousOn (fun x : ℝ ↦ (u.1 + x, u.2 + r)) (Icc (-r) r) :=
            ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
          have hc2 : ContinuousOn (fun x : ℝ ↦ (u.1 + x, u.2 - r)) (Icc (-r) r) :=
            ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
          have hc : ContinuousOn (fun x ↦ H n (u.1 + x, u.2 + r) - H n (u.1 + x, u.2 - r))
              (Icc (-r) r) :=
            (hLip_n.continuousOn.comp hc1 fun x hx ↦ subset_closure (hu (by
              rw [closedBall_eq_prod_Icc]
              exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩))).sub
            (hLip_n.continuousOn.comp hc2 fun x hx ↦ subset_closure (hu (by
              rw [closedBall_eq_prod_Icc]
              exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩)))
          exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hLip_n := lipschitzOnWith_of_tri_bound (hAdm n).1
          have hm1 : (u.1 + x, u.2 + r) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩))
          have hm2 : (u.1 + x, u.2 - r) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩))
          have hl := hLip_n.dist_le_mul _ hm1 _ hm2
          have hd : dist (u.1 + x, u.2 + r) (u.1 + x, u.2 - r) = 2 * r := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
              show u.2 + r - (u.2 - r) = 2 * r by ring, abs_of_pos (by linarith : 0 < 2 * r),
              max_eq_right (by linarith)]
          rw [hd, Real.dist_eq] at hl
          rw [Real.norm_eq_abs]; norm_num at hl; linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hm1 : (u.1 + x, u.2 + r) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩))
          have hm2 : (u.1 + x, u.2 - r) ∈ closure R := subset_closure (hu (by
            rw [closedBall_eq_prod_Icc]
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩))
          exact (hlim _ hm1).sub (hlim _ hm2)
      exact (tendsto_const_nhds.mul h1).prodMk_nhds (tendsto_const_nhds.mul h2)
    have hlim_int : Tendsto (fun n ↦
          ∫ u in innerRegion R r, lozengeSurfaceTension (boxAvgGrad r (H n) u) ∂volume)
        atTop (𝓝 (∫ u in innerRegion R r,
          lozengeSurfaceTension (boxAvgGrad r H_star u) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_
        (integrableOn_const (hs := hfin_Rr.ne)) ?_ ?_
      · intro n
        exact (continuous_lozengeSurfaceTension.continuousOn.comp
          (continuousOn_boxAvgGrad (lipschitzOnWith_of_tri_bound (hAdm n).1) hr)
          (mapsTo_univ _ _)).aestronglyMeasurable hRr_open.measurableSet
      · intro n
        filter_upwards with u
        rw [Real.norm_of_nonneg (lozengeSurfaceTension_nonneg _)]
        exact lozengeSurfaceTension_le_barycenter _
      · filter_upwards [ae_restrict_mem hRr_open.measurableSet] with u hu
        exact (continuous_lozengeSurfaceTension.tendsto _).comp (hpt_box u hu)
    exact le_of_tendsto_of_tendsto hL (hlim_int.add tendsto_const_nhds)
      (Eventually.of_forall hn_bound)
  -- Now let r_m = (m + 1)⁻¹ → 0⁺ and apply Lebesgue differentiation + Dominated Convergence
  let rseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hrseq_pos : ∀ m, 0 < rseq m := fun m ↦ by dsimp only [rseq]; positivity
  have hrseq_lim : Tendsto rseq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hrseq_pos)
  let g : (ℝ × ℝ) → ℝ × ℝ := R.indicator (gradientPair H_star)
  have hg_loc : LocallyIntegrable g volume := by
    have hg_int : Integrable g volume := by
      rw [integrable_indicator_iff hopen.measurableSet]
      refine Integrable.of_bound (ae_diff_meas_bound_gradientPair hopen hLip_star).2.1 2
        (ae_diff_meas_bound_gradientPair hopen hLip_star).2.2
    exact hg_int.locallyIntegrable
  have hdiff_ae := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hg_loc 1
  have hlim_main : Tendsto (fun m ↦
        ∫ u in innerRegion R (rseq m),
          lozengeSurfaceTension (boxAvgGrad (rseq m) H_star u) ∂volume)
      atTop (𝓝 (lozengeEntropy R H_star)) := by
    have heq_ind : ∀ m,
        (∫ u in innerRegion R (rseq m),
          lozengeSurfaceTension (boxAvgGrad (rseq m) H_star u) ∂volume) =
        ∫ u in R, (innerRegion R (rseq m)).indicator
          (fun u ↦ lozengeSurfaceTension (boxAvgGrad (rseq m) H_star u)) u ∂volume := by
      intro m
      rw [setIntegral_indicator (isOpen_innerRegion hopen (rseq m)).measurableSet,
        inter_eq_right.mpr (innerRegion_subset (hrseq_pos m).le)]
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_
      (integrableOn_const (hs := hfin_R.ne)) ?_ ?_
    · intro m
      have hmeas_m : AEStronglyMeasurable
          (fun u ↦ lozengeSurfaceTension (boxAvgGrad (rseq m) H_star u))
          (volume.restrict (innerRegion R (rseq m))) :=
        (continuous_lozengeSurfaceTension.continuousOn.comp
          (continuousOn_boxAvgGrad hLip_star (hrseq_pos m))
          (mapsTo_univ _ _)).aestronglyMeasurable (isOpen_innerRegion hopen (rseq m)).measurableSet
      rw [← Measure.restrict_restrict_of_subset (innerRegion_subset (hrseq_pos m).le)] at hmeas_m
      exact (aestronglyMeasurable_indicator_iff
        (isOpen_innerRegion hopen (rseq m)).measurableSet).mpr hmeas_m
    · intro m
      filter_upwards with u
      by_cases hu : u ∈ innerRegion R (rseq m)
      · simp only [indicator_of_mem hu, Real.norm_of_nonneg (lozengeSurfaceTension_nonneg _)]
        exact lozengeSurfaceTension_le_barycenter _
      · simp [indicator_of_notMem hu, hM_nonneg]
    · filter_upwards [ae_restrict_mem hopen.measurableSet,
        ae_restrict_of_ae hdiff_ae] with u huR havg_u
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u huR
      have hev_in : ∀ᶠ m in atTop, u ∈ innerRegion R (rseq m) := by
        filter_upwards [(hrseq_lim.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)]
          with m (hm : rseq m < ε)
        exact (Metric.closedBall_subset_ball hm).trans hball
      have hlim_g : Tendsto (fun m ↦ ⨍ y in Metric.closedBall u (rseq m), g y ∂volume)
          atTop (𝓝 (gradientPair H_star u)) := by
        have h1 := havg_u (fun _ ↦ u) rseq hrseq_lim
          (Eventually.of_forall fun m ↦ Metric.mem_closedBall_self (by linarith [hrseq_pos m]))
        simpa [g, indicator_of_mem huR] using h1
      have hev_eq : (fun m ↦ (innerRegion R (rseq m)).indicator
            (fun u ↦ lozengeSurfaceTension (boxAvgGrad (rseq m) H_star u)) u) =ᶠ[atTop]
          fun m ↦ lozengeSurfaceTension (⨍ y in Metric.closedBall u (rseq m), g y ∂volume) := by
        filter_upwards [hev_in] with m hm
        simp only [indicator_of_mem hm]
        rw [boxAvgGrad_eq_setAverage hopen hLip_star (hrseq_pos m) hm]
        congr 1
        refine setAverage_congr_fun Metric.isClosed_closedBall.measurableSet ?_
        filter_upwards with y hy
        simp [g, indicator_of_mem (hm hy)]
      exact ((continuous_lozengeSurfaceTension.tendsto _).comp hlim_g).congr' hev_eq.symm
  have hlim_tail : Tendsto (fun m ↦ M * volume.real (R \ innerRegion R (2 * rseq m)))
      atTop (𝓝 0) := by
    have hvol0 : Tendsto (fun m ↦ volume.real (R \ innerRegion R (2 * rseq m))) atTop (𝓝 0) := by
      have heq_v : ∀ m, volume.real (R \ innerRegion R (2 * rseq m)) =
          ∫ u in R, (R \ innerRegion R (2 * rseq m)).indicator (fun _ ↦ (1 : ℝ)) u ∂volume := by
        intro m
        rw [setIntegral_indicator
          (hopen.measurableSet.diff (isOpen_innerRegion hopen (2 * rseq m)).measurableSet),
          inter_eq_right.mpr sdiff_subset, setIntegral_const, smul_eq_mul, mul_one]
      simp_rw [heq_v]
      have h0 : (0 : ℝ) = ∫ _u in R, (0 : ℝ) ∂volume := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
        (integrableOn_const (hs := hfin_R.ne)) ?_ ?_
      · intro m
        exact aestronglyMeasurable_const.indicator
          (hopen.measurableSet.diff (isOpen_innerRegion hopen (2 * rseq m)).measurableSet)
      · intro m
        filter_upwards with u
        by_cases hu : u ∈ R \ innerRegion R (2 * rseq m)
        · simp [indicator_of_mem hu]
        · simp [indicator_of_notMem hu]
      · filter_upwards [ae_restrict_mem hopen.measurableSet] with u huR
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u huR
        have hev_in : ∀ᶠ m in atTop, u ∈ innerRegion R (2 * rseq m) := by
          have h2lim : Tendsto (fun m ↦ 2 * rseq m) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (hrseq_lim.mono_right nhdsWithin_le_nhds)
          filter_upwards [h2lim.eventually (Iio_mem_nhds hε)] with m (hm : 2 * rseq m < ε)
          exact (Metric.closedBall_subset_ball hm).trans hball
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_in] with m hm
        simp [indicator_of_notMem (show u ∉ R \ innerRegion R (2 * rseq m) from fun h ↦ h.2 hm)]
    simpa using tendsto_const_nhds.mul hvol0
  have hlim_rhs : Tendsto (fun m ↦
        (∫ u in innerRegion R (rseq m),
          lozengeSurfaceTension (boxAvgGrad (rseq m) H_star u) ∂volume) +
        M * volume.real (R \ innerRegion R (2 * rseq m)))
      atTop (𝓝 (lozengeEntropy R H_star)) := by
    simpa using hlim_main.add hlim_tail
  exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun m ↦ hstep_r (rseq m) (hrseq_pos m))

/-- Every nonempty bounded open subset of `ℝ × ℝ` has nonempty topological frontier. -/
lemma frontier_nonempty_of_isOpen_isBounded_nonempty {R : Set (ℝ × ℝ)}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne : R.Nonempty) :
    (frontier R).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hcl : IsClosed R := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxR
    have hx_fr : x ∈ frontier R := ⟨hx, fun hxint ↦ hxR (interior_subset hxint)⟩
    rw [h] at hx_fr
    exact hx_fr
  have hclopen : IsClopen R := ⟨hcl, hopen⟩
  rcases isClopen_iff.mp hclopen with rfl | rfl
  · exact hne.ne_empty rfl
  · obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
    have hmem := hC (mem_univ (|C| + 1, (0 : ℝ)))
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_zero, abs_of_pos (by positivity)] at hmem
    have : |C| + 1 ≤ C := (le_max_left _ _).trans hmem
    linarith [le_abs_self C]

/-- **Existence of an Entropy Maximizer** (Cohn–Kenyon–Propp 2001, Section 2; De Silva–Savin 2010):
on any nonempty bounded open domain `R ⊆ ℝ × ℝ` with nonempty admissible class, `lozengeEntropy R`
attains its maximum on `admissibleExtensions R h`. -/
theorem exists_entropy_maximizer (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hne_adm : (admissibleExtensions R h).Nonempty) :
    ∃ H_star ∈ admissibleExtensions R h,
      ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star := by
  let S : Set ℝ := lozengeEntropy R '' admissibleExtensions R h
  have hS_ne : S.Nonempty := hne_adm.image _
  have hS_bdd : BddAbove S := by
    refine ⟨lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real R, ?_⟩
    rintro _ ⟨H, hH, rfl⟩
    have hLip := lipschitzOnWith_of_tri_bound hH.1.1
    have hf_int := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip
    have h1 : lozengeEntropy R H ≤ ∫ _u in R, lozengeSurfaceTension (2 / 3, -1 / 3) ∂volume :=
      setIntegral_mono_on hf_int (integrableOn_const (hs := hbdd.measure_lt_top.ne))
        hopen.measurableSet fun _ _ ↦ lozengeSurfaceTension_le_barycenter _
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
  let L := sSup S
  have hex_seq : ∀ n : ℕ, ∃ H ∈ admissibleExtensions R h,
      L - ((n : ℝ) + 1)⁻¹ < lozengeEntropy R H := by
    intro n
    have hlt : L - ((n : ℝ) + 1)⁻¹ < L := by
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    obtain ⟨y, ⟨H, hH, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨H, hH, hy⟩
  choose H hH_adm hH_gt using hex_seq
  have hH_ent_lim : Tendsto (fun n ↦ lozengeEntropy R (H n)) atTop (𝓝 L) := by
    have hlow : Tendsto (fun n : ℕ ↦ L - ((n : ℝ) + 1)⁻¹) atTop (𝓝 L) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := L)).sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ (hH_gt n).le) (fun n ↦ le_csSup hS_bdd ⟨H n, hH_adm n, rfl⟩)
  obtain ⟨w₀, hw₀⟩ := frontier_nonempty_of_isOpen_isBounded_nonempty hopen hbdd hne_R
  obtain ⟨D, hD⟩ := hbdd.closure.subset_closedBall w₀
  let K := closure R
  have : CompactSpace K := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
  let sI : Set ℝ := Icc (h w₀ - 2 * D) (h w₀ + 2 * D)
  let A : Set (BoundedContinuousFunction K ℝ) :=
    {f | (∀ x : K, f x ∈ sI) ∧ ∀ x y : K, |f x - f y| ≤ 2 * dist x y}
  have hA_closed : IsClosed A := by
    have h1 : IsClosed {f : BoundedContinuousFunction K ℝ | ∀ x : K, f x ∈ sI} := by
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_eval_const x)
    have h2 : IsClosed
        {f : BoundedContinuousFunction K ℝ | ∀ x y : K, |f x - f y| ≤ 2 * dist x y} := by
      simp_rw [ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
      exact isClosed_le
        ((continuous_eval_const x).sub (continuous_eval_const y)).abs continuous_const
    exact h1.inter h2
  have hA_equi : Equicontinuous (fun (f : A) ↦ (f : K → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy f ↦ ?_⟩
    rw [Real.dist_eq]
    have hle := f.2.2 x y
    rw [dist_comm] at hy
    linarith
  have hA_compact : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ sI isCompact_Icc A hA_closed
      (fun f x hf ↦ hf.1 x) hA_equi
  let fseq : ℕ → BoundedContinuousFunction K ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ H n x.1,
        (lipschitzOnWith_of_tri_bound (hH_adm n).1.1).continuousOn.domRestrict⟩
  have hfseq_mem : ∀ n, fseq n ∈ A := by
    intro n
    have hLip_n := lipschitzOnWith_of_tri_bound (hH_adm n).1.1
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hl := hLip_n.dist_le_mul x.1 x.2 w₀ (frontier_subset_closure hw₀)
      rw [Real.dist_eq, (hH_adm n).2 w₀ hw₀] at hl
      have hd : dist x.1 w₀ ≤ D := Metric.mem_closedBall.mp (hD x.2)
      norm_num at hl
      have habs : |H n x.1 - h w₀| ≤ 2 * D := hl.trans (by linarith)
      have hval : fseq n x = H n x.1 := rfl
      rw [hval]
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    · have hl := hLip_n.dist_le_mul x.1 x.2 y.1 y.2
      rw [Real.dist_eq] at hl
      have hx : fseq n x = H n x.1 := rfl
      have hy : fseq n y = H n y.1 := rfl
      rw [hx, hy]
      simpa [Subtype.dist_eq] using hl
  obtain ⟨f_star, hf_star_mem, φ, hφ_mono, hφ_lim⟩ := hA_compact.tendsto_subseq hfseq_mem
  let H_star : (ℝ × ℝ) → ℝ := Function.extend (Subtype.val : K → ℝ × ℝ) f_star (fun _ ↦ 0)
  have hpt_lim : ∀ u ∈ closure R, Tendsto (fun k ↦ H (φ k) u) atTop (𝓝 (H_star u)) := by
    intro u hu
    have heval := (continuous_eval_const (⟨u, hu⟩ : K)).tendsto f_star |>.comp hφ_lim
    have hval : H_star u = f_star ⟨u, hu⟩ :=
      Subtype.val_injective.extend_apply f_star (fun _ ↦ 0) ⟨u, hu⟩
    have hfn : (fun k ↦ (fseq (φ k)) ⟨u, hu⟩) = fun k ↦ H (φ k) u := rfl
    simpa [Function.comp_def, hval, hfn] using heval
  have hH_star_adm : H_star ∈ admissibleExtensions R h :=
    admissibleExtensions_closed_pointwise hopen (fun k ↦ hH_adm (φ k)) hpt_lim
  have hL_le : L ≤ lozengeEntropy R H_star :=
    upper_semicontinuous_lozengeEntropy hopen hbdd (fun k ↦ (hH_adm (φ k)).1) hH_star_adm.1
      hpt_lim (hH_ent_lim.comp hφ_mono.tendsto_atTop)
  exact ⟨H_star, hH_star_adm, fun G hG ↦ (le_csSup hS_bdd ⟨G, hG, rfl⟩).trans hL_le⟩

end PaperLib.Combinatorics.Tiling.Lozenge
