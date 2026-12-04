/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Topology.MetricSpace.Lipschitz
import PaperLib.Analysis.SobolevSymmetrization.CoareaDistribution
import PaperLib.Analysis.SobolevSymmetrization.CoareaRadialProfile
import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Basic
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.QuantitativeIsoperimetric
import TauCeti.Analysis.BoundedVariation.Ball
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spherical Superlevel Families under Pólya–Szegő Equality

This module establishes the geometric rigidity step for equality in the Pólya–Szegő inequality
for nonnegative functions in `W^{1,p}_0(Ω)` (`1 < p < ∞`, `n ≥ 2`):

## Main results

* `PaperLib.SobolevSymmetrization.exists_ae_eq_ball_of_perimeter_eq_ball`: De Giorgi's
  ball-rigidity theorem in `ℝⁿ` (`n ≥ 2`), derived from the quantitative isoperimetric inequality
  `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_toReal` and the zero-asymmetry
  characterization `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_eq_zero_iff`.
* `PaperLib.SobolevSymmetrization.exists_spherical_superlevel_family_of_polyaSzego_eq`: under
  Pólya–Szegő equality and vanishing interior flat-gradient measure for `u*`, every
  nondegenerate superlevel set `{u > v(r)}` (`r ∈ (rM, Rpos)`) agrees a.e. with a Euclidean ball
  `B(c(r), r)` whose center curve `c` is `1`-Lipschitz on `(rM, Rpos)`, while the radial profile
  `v` has negative derivative a.e. and controls the Dirichlet `p`-energy.
* `PaperLib.SobolevSymmetrization.indicator_ae_eq_schwarzSymmetrization_of_const_center`: countable
  rational superlevel reconstruction showing that if the balls share a constant center `c₀`, then
  the zero extension of `u` agrees a.e. with the `c₀`-translate of `u*`.

## References

* J. E. Brothers and W. P. Ziemer, *Minimal rearrangements of Sobolev functions*, J. Reine Angew.
  Math. **384** (1988), 153–179.
* N. Fusco, F. Maggi, and A. Pratelli, *The sharp quantitative isoperimetric inequality*, Ann. of
  Math. **168** (2008), 941–980.
-/

open scoped ENNReal Topology
open MeasureTheory Set Filter TopologicalSpace Bornology Metric TauCeti
  PaperLib.Geometry.MeasureTheory

noncomputable section

public section

namespace PaperLib.SobolevSymmetrization

/-! ### Section 1: De Giorgi Ball Rigidity -/

/-- **De Giorgi ball rigidity (`n ≥ 2`)**: a finite-measure null-measurable set in `ℝⁿ` whose
Lebesgue measure and distributional perimeter match those of a Euclidean ball of radius `r` agrees
a.e. with a translate `Metric.ball c r`. -/
theorem exists_ae_eq_ball_of_perimeter_eq_ball {n : ℕ} (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : NullMeasurableSet s volume)
    (hpos : 0 < volume s) (hfin : volume s ≠ ∞) {r : ℝ}
    (hvol : volume s = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hper : perimeter volume ⊤ s =
      perimeter volume ⊤ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) :
    ∃ c : EuclideanSpace ℝ (Fin n), s =ᵐ[volume] Metric.ball c r := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn0 : 0 < n := by omega
  have hne : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hfinrank : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hr : 0 < r := by
    by_contra hle
    push Not at hle
    have hball : Metric.ball (0 : E) r = ∅ := Metric.ball_eq_empty.2 hle
    rw [hball, measure_empty] at hvol
    exact hpos.ne' hvol
  have hω_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hvol_ball : volume (Metric.ball (0 : E) r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : E) 1) := by
    simpa [hfinrank] using
      (Measure.addHaar_ball_of_pos (μ := (volume : Measure E)) (x := (0 : E)) hr)
  have hvol_real : volume.real s = r ^ n * volume.real (Metric.ball (0 : E) 1) := by
    rw [Measure.real_def, hvol, hvol_ball, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le n), Measure.real_def]
  have hsymm_r : symmetrizedRadius volume s = r := by
    rw [symmetrizedRadius_def, hfinrank, ite_eq_right_iff.2 (fun h ↦ absurd h hn0.ne'),
      hvol_real, mul_div_cancel_right₀ _ hω_pos.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn0.ne'), Real.rpow_one]
  have hper_ball : perimeter volume ⊤ (Metric.ball (0 : E) r) =
      (n : ℝ≥0∞) * ENNReal.ofReal (r ^ (n - 1)) * volume (Metric.ball (0 : E) 1) := by
    simpa [hfinrank] using (perimeter_ball (μ := (volume : Measure E)) (c := (0 : E)) hr)
  have hP_ne_top : perimeter volume ⊤ s ≠ ⊤ := by
    rw [hper, hper_ball]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne
  have hP_toReal : (perimeter volume ⊤ s).toReal =
      (n : ℝ) * r ^ (n - 1) * volume.real (Metric.ball (0 : E) 1) := by
    rw [hper, hper_ball, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), Measure.real_def]
  have hn_real_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  have hpref_eq : (n : ℝ) * volume.real (Metric.ball (0 : E) 1) ^ ((n : ℝ)⁻¹) *
      volume.real s ^ (((n : ℝ) - 1) / (n : ℝ)) = (perimeter volume ⊤ s).toReal := by
    rw [hvol_real, hP_toReal,
      Real.mul_rpow (pow_nonneg hr.le n) hω_pos.le,
      ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le,
      mul_div_cancel₀ _ hn_real_ne]
    have hexp_r : r ^ ((n : ℝ) - 1) = r ^ (n - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hexp_ω : volume.real (Metric.ball (0 : E) 1) ^ ((n : ℝ)⁻¹) *
        volume.real (Metric.ball (0 : E) 1) ^ (((n : ℝ) - 1) / (n : ℝ)) =
        volume.real (Metric.ball (0 : E) 1) := by
      rw [← Real.rpow_add hω_pos]
      have hsum : (n : ℝ)⁻¹ + ((n : ℝ) - 1) / (n : ℝ) = 1 := by
        field_simp [hn_real_ne]
        ring
      rw [hsum, Real.rpow_one]
    rw [hexp_r]
    calc
      (n : ℝ) * volume.real (Metric.ball (0 : E) 1) ^ ((n : ℝ)⁻¹) *
          (r ^ (n - 1) * volume.real (Metric.ball (0 : E) 1) ^ (((n : ℝ) - 1) / (n : ℝ)))
        = (n : ℝ) * r ^ (n - 1) *
            (volume.real (Metric.ball (0 : E) 1) ^ ((n : ℝ)⁻¹) *
              volume.real (Metric.ball (0 : E) 1) ^ (((n : ℝ) - 1) / (n : ℝ))) := by ring
      _ = (n : ℝ) * r ^ (n - 1) * volume.real (Metric.ball (0 : E) 1) := by rw [hexp_ω]
  have hfmp := quantitativeIsoperimetricFMP_toReal hn hs hfin hP_ne_top
  rw [hpref_eq] at hfmp
  have hP_pos : 0 < (perimeter volume ⊤ s).toReal := by
    rw [hP_toReal]
    positivity
  have h1_le : 1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n ≤ 1 := by
    nlinarith
  have hdiv_nonpos : fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n ≤ 0 := by linarith
  have hsq_nonpos : fraenkelAsymmetry volume s ^ 2 ≤ 0 := by
    have hc := fmpIsoperimetricConst_pos hn
    exact (div_nonpos_iff.1 hdiv_nonpos).elim (fun h ↦ absurd h.2 hc.not_ge) (fun h ↦ h.1)
  have hα_zero : fraenkelAsymmetry volume s = 0 := by
    nlinarith [sq_nonneg (fraenkelAsymmetry volume s)]
  obtain ⟨c, hc⟩ := (fraenkelAsymmetry_eq_zero_iff volume hs hpos hfin).1 hα_zero
  exact ⟨c, by rwa [hsymm_r] at hc⟩

/-! ### Section 2: Geometric and Measure-Theoretic Helpers -/

private lemma norm_sub_le_sub_of_ball_ae_subset {n : ℕ} (hn : 0 < n)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.ball c₁ r₁ ≤ᵐ[volume] Metric.ball c₂ r₂) :
    ‖c₁ - c₂‖ ≤ r₂ - r₁ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hclosed : Metric.ball c₁ r₁ ⊆ Metric.closedBall c₂ r₂ := by
    have hopen : IsOpen (Metric.ball c₁ r₁ \ Metric.closedBall c₂ r₂) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hnull : volume (Metric.ball c₁ r₁ \ Metric.closedBall c₂ r₂) = 0 := by
      refine measure_mono_null ?_ (ae_subset.1 hsub)
      exact sdiff_subset_sdiff_right Metric.ball_subset_closedBall
    have hempty : Metric.ball c₁ r₁ \ Metric.closedBall c₂ r₂ = ∅ :=
      (hopen.measure_eq_zero_iff (μ := (volume : Measure E))).1 hnull
    exact sdiff_eq_empty.1 hempty
  by_cases hcc : c₁ = c₂
  · subst hcc
    simp only [sub_self, norm_zero, sub_nonneg]
    by_contra hlt
    push Not at hlt
    let e : E := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
    set t : ℝ := (max 0 r₂ + r₁) / 2 with ht
    have hmax_nn : 0 ≤ max 0 r₂ := le_max_left _ _
    have hmax_lt : max 0 r₂ < r₁ := max_lt hr₁ hlt
    have hr₂_le : r₂ ≤ max 0 r₂ := le_max_right _ _
    have ht_pos : 0 < t := by linarith [ht]
    have ht_lt : t < r₁ := by linarith [ht]
    have hr₂_lt : r₂ < t := by linarith [ht]
    have hx_mem : c₁ + t • e ∈ Metric.ball c₁ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he, mul_one]
      exact ht_lt
    have hx_cl : c₁ + t • e ∈ Metric.closedBall c₁ r₂ := hclosed hx_mem
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, he, mul_one] at hx_cl
    linarith
  · have hv_pos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hcc)
    by_contra hlt
    push Not at hlt
    set δ : ℝ := min (r₁ / 2) ((‖c₁ - c₂‖ + r₁ - r₂) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set t : ℝ := r₁ - δ with ht
    have hδ_le1 : δ ≤ r₁ / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ (‖c₁ - c₂‖ + r₁ - r₂) / 2 := min_le_right _ _
    have ht_pos : 0 < t := by linarith [ht]
    have ht_lt : t < r₁ := by linarith [ht]
    have hx_mem : c₁ + (t / ‖c₁ - c₂‖) • (c₁ - c₂) ∈ Metric.ball c₁ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos ht_pos hv_pos), div_mul_cancel₀ _ hv_pos.ne']
      exact ht_lt
    have hx_cl : c₁ + (t / ‖c₁ - c₂‖) • (c₁ - c₂) ∈ Metric.closedBall c₂ r₂ := hclosed hx_mem
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_cl
    have hdiff : c₁ + (t / ‖c₁ - c₂‖) • (c₁ - c₂) - c₂ =
        (1 + t / ‖c₁ - c₂‖) • (c₁ - c₂) := by
      rw [add_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (add_pos one_pos (div_pos ht_pos hv_pos)),
      add_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne'] at hx_cl
    linarith [ht]

private lemma exists_pos_ofReal_lt {M : ℝ≥0∞} (hM : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t < M := by
  rcases eq_or_ne M ⊤ with rfl | htop
  · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
  · have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM.ne' htop
    refine ⟨M.toReal / 2, half_pos hM_pos, ?_⟩
    calc
      ENNReal.ofReal (M.toReal / 2) < ENNReal.ofReal M.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hM_pos).2 (half_lt_self hM_pos)
      _ = M := ENNReal.ofReal_toReal htop

private lemma ball_subset_iUnion_ball_of_tendsto {E : Type*} [PseudoMetricSpace E]
    {c : ℕ → E} {c₀ : E} {a : ℕ → ℝ} {r : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) (ha : Tendsto a atTop (𝓝 r)) :
    Metric.ball c₀ r ⊆ ⋃ k : ℕ, Metric.ball (c k) (a k) := by
  intro x hx
  rw [Metric.mem_ball] at hx
  have hdist : Tendsto (fun k ↦ dist x (c k)) atTop (𝓝 (dist x c₀)) :=
    tendsto_const_nhds.dist hc
  have hlt : ∀ᶠ k in atTop, dist x (c k) < a k :=
    (ha.sub hdist).eventually (Ioi_mem_nhds (sub_pos.2 hx)) |>.mono fun k hk ↦ by
      have : 0 < a k - dist x (c k) := hk
      linarith
  obtain ⟨k, hk⟩ := hlt.exists
  exact Set.mem_iUnion.2 ⟨k, hk⟩

private lemma iInter_ball_subset_closedBall_of_tendsto {E : Type*} [PseudoMetricSpace E]
    {c : ℕ → E} {c₀ : E} {b : ℕ → ℝ} {r : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) (hb : Tendsto b atTop (𝓝 r)) :
    (⋂ k : ℕ, Metric.ball (c k) (b k)) ⊆ Metric.closedBall c₀ r := by
  intro x hx
  rw [Metric.mem_closedBall]
  have hdist : Tendsto (fun k ↦ dist x (c k)) atTop (𝓝 (dist x c₀)) :=
    tendsto_const_nhds.dist hc
  exact le_of_tendsto_of_tendsto hdist hb (Eventually.of_forall fun k ↦
    le_of_lt (Set.mem_iInter.1 hx k))

private lemma volume_ball_ae_eq_closedBall {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (Metric.ball c r : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] Metric.closedBall c r := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ae_eq_set.2 ⟨measure_mono_null (sdiff_eq_empty.2 Metric.ball_subset_closedBall).subset
    measure_empty, ?_⟩
  rw [Metric.closedBall_sdiff_ball]
  exact Measure.addHaar_sphere (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) c r

private lemma setOf_lt_indicator_eq {E : Type*} {s : Set E} {g : E → ℝ} {t : ℝ} (ht : 0 < t) :
    {x : E | t < s.indicator g x} = {x ∈ s | t < g x} := by
  ext x
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx, ht.not_gt]

private lemma essSup_ofReal_schwarzSymmetrization_eq {n : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p)) :
    essSup (fun x ↦ ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
      W1p volume (symmetrizedBallOpens volume Ω) p) x))
      (volume.restrict (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n)))) =
    essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  have huStar_nn : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs p) := by
    simpa [Ωs, coe_symmetrizedBallOpens] using W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
  have h1 : (fun x ↦ ENNReal.ofReal (W1p.value (uStar : W1p volume Ωs p) x)) =ᵐ[
      volume.restrict (Ωs : Set E)] (fun x ↦ ‖W1p.value (uStar : W1p volume Ωs p) x‖ₑ) := by
    filter_upwards [huStar_nn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  have h2 : (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y)) =ᵐ[
      volume.restrict (Ω : Set E)] (fun y ↦ ‖W1p.value (u : W1p volume Ω p) y‖ₑ) := by
    filter_upwards [hu_nn] with y hy
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
  rw [essSup_congr_ae h1, essSup_congr_ae h2]
  have heLp := W1p0.eLpNorm_value_schwarzSymmetrization hΩ hp1 hp_top u ⊤
  rw [← coe_symmetrizedBallOpens volume Ω] at heLp
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm] at heLp
  exact heLp

private lemma measure_superlevel_schwarzSymmetrization_eq {n : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    {t : ℝ} (ht : 0 ≤ t) :
    volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < W1p.value (u : W1p volume Ω p) x} =
    volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      t < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x} := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  have huStar_nn : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs p) := by
    simpa [Ωs, coe_symmetrizedBallOpens] using W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
  have hdist := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u ht
  rw [distributionFun_restrict_eq_of_nonneg huStar_nn t,
    distributionFun_restrict_eq_of_nonneg hu_nn t] at hdist
  have hfin1 : volume {x ∈ (Ω : Set E) | t < W1p.value (u : W1p volume Ω p) x} ≠ ∞ :=
    ne_top_of_le_ne_top hΩ.measure_lt_top.ne (measure_mono (sep_subset _ _))
  have hfin2 : volume {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x} ≠ ∞ :=
    ne_top_of_le_ne_top (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top.ne
      (measure_mono (sep_subset _ _))
  rw [Measure.real_def, Measure.real_def] at hdist
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).1 hdist.symm

/-! ### Section 3: Radial Profile Interval and Lipschitz Extension Helpers -/

private lemma exists_radialProfile_strict_interval {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    (hpos_vol : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hM_pos : 0 < essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0) :
    ∃ (rM Rpos : ℝ) (v g' : ℝ → ℝ),
      0 ≤ rM ∧ rM < Rpos ∧
      Rpos ≤ symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ContinuousOn v (Ioi 0) ∧ AntitoneOn v (Ioi 0) ∧ StrictAntiOn v (Ioo rM Rpos) ∧
      (∀ r ∈ Ioo rM Rpos, 0 < v r ∧
        ENNReal.ofReal (v r) <
          essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ t : ℝ, 0 < t →
        ENNReal.ofReal t <
          essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        ∃ r ∈ Ioo rM Rpos, v r = t) ∧
      (∀ᵐ r ∂volume.restrict (Ioo rM Rpos), HasDerivAt v (g' r) r ∧ g' r < 0) ∧
      IntegrableOn (fun r ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioo rM Rpos) volume ∧
      (∀ r ∈ Ioo rM Rpos,
        {x : EuclideanSpace ℝ (Fin n) |
          v r < (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
              W1p volume (symmetrizedBallOpens volume Ω) p)) x} =ᵐ[volume]
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ∧
      ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) =
        (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ∫ r in Ioo rM Rpos, r ^ (n - 1) * |g' r| ^ p.toReal) := by
  let E := EuclideanSpace ℝ (Fin n)
  let R := symmetrizedRadius volume (Ω : Set E)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let M := essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
    (volume.restrict (Ω : Set E))
  have hn0 : 0 < n := by omega
  have hne : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hfin_vol : volume (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  have hR_pos : 0 < R := symmetrizedRadius_pos volume hpos_vol hfin_vol
  have hΩs_ball : (Ωs : Set E) = Metric.ball (0 : E) R := by
    rw [coe_symmetrizedBallOpens,
      TauCeti.symmetrizedBall_eq_ball_symmetrizedRadius volume hfin_vol]
  obtain ⟨v, g', _hv_meas, hg'_meas, hv_cont, hv_anti, hv_nn, hv_zero, huStar_v, hgrad_ae,
      hg'_pow_int, hg'_prop⟩ :=
    radialProfile_continuous_and_gradient_ae hn0 hp1 hp_top hΩ u hR_pos
  have hessSup_v :
      essSup (fun x : E ↦ ENNReal.ofReal (v ‖x‖))
        (volume.restrict (Metric.ball (0 : E) R)) = M := by
    have h1 := essSup_ofReal_schwarzSymmetrization_eq hp1 hp_top hΩ u hu_nn
    have hrest : volume.restrict (Ωs : Set E) = volume.restrict (Metric.ball (0 : E) R) := by
      rw [hΩs_ball]
    have huStar_v' :
        (fun x : E ↦ ENNReal.ofReal (v ‖x‖)) =ᵐ[volume.restrict (Metric.ball (0 : E) R)]
        (fun x ↦ ENNReal.ofReal (W1p.value (uStar : W1p volume Ωs p) x)) :=
      huStar_v.symm.mono fun _ hx ↦ congrArg ENNReal.ofReal hx
    rw [essSup_congr_ae huStar_v', ← hrest]
    exact h1
  have hv_le_M : ∀ r ∈ Ioo 0 R, ENNReal.ofReal (v r) ≤ M := by
    intro r hr
    by_contra hgt
    push Not at hgt
    have hsub : Metric.ball (0 : E) r \ {(0 : E)} ⊆
        {x ∈ Metric.ball (0 : E) R | M < ENNReal.ofReal (v ‖x‖)} := by
      intro x hx
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx.2
      have hnorm_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
      refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt.trans hr.2, ?_⟩
      exact hgt.trans_le (ENNReal.ofReal_le_ofReal (hv_anti hnorm_pos hr.1 hnorm_lt.le))
    have hpos_set : 0 < volume (Metric.ball (0 : E) r \ {(0 : E)}) := by
      rw [measure_sdiff_null (measure_singleton (0 : E))]
      exact measure_ball_pos volume (0 : E) hr.1
    have hnull_set :
        volume {x ∈ Metric.ball (0 : E) R | M < ENNReal.ofReal (v ‖x‖)} = 0 := by
      have hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E) R), ENNReal.ofReal (v ‖x‖) ≤ M := by
        rw [← hessSup_v]
        exact ae_le_essSup
      rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae
      convert hae using 2
      ext x
      simp only [not_imp, not_le]
    exact hpos_set.ne' (measure_mono_null hsub hnull_set)
  have hexists_gt : ∀ t : ℝ, ENNReal.ofReal t < M → ∃ r ∈ Ioo 0 R, t < v r := by
    intro t ht
    have hpos_set : 0 < (volume.restrict (Metric.ball (0 : E) R))
        {x : E | ENNReal.ofReal t < ENNReal.ofReal (v ‖x‖)} := by
      by_contra h0
      push Not at h0
      have hzero : (volume.restrict (Metric.ball (0 : E) R))
          {x : E | ENNReal.ofReal t < ENNReal.ofReal (v ‖x‖)} = 0 := le_antisymm h0 bot_le
      have hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E) R),
          ENNReal.ofReal (v ‖x‖) ≤ ENNReal.ofReal t := by
        rw [ae_iff]
        convert hzero using 2
        ext x
        simp only [not_le]
      have hle : M ≤ ENNReal.ofReal t := by
        rw [← hessSup_v]
        exact essSup_le_of_ae_le _ hae
      exact ht.not_ge hle
    rw [Measure.restrict_apply' measurableSet_ball] at hpos_set
    have hdiff_pos : 0 < volume (({x : E | ENNReal.ofReal t < ENNReal.ofReal (v ‖x‖)} ∩
        Metric.ball (0 : E) R) \ {(0 : E)}) := by
      rwa [measure_sdiff_null (measure_singleton (0 : E))]
    obtain ⟨x, ⟨hxt, hxB⟩, hx0⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hnorm_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hxB
    refine ⟨‖x‖, ⟨hnorm_pos, hnorm_lt⟩, ?_⟩
    by_contra hle
    push Not at hle
    exact hxt.not_ge (ENNReal.ofReal_le_ofReal hle)
  -- Define Rpos and rM.
  let Spos : Set ℝ := {r ∈ Ioo 0 R | 0 < v r}
  have hSpos_ne : Spos.Nonempty := by
    obtain ⟨r₀, hr₀, hv₀⟩ := hexists_gt 0 (by simpa using hM_pos)
    exact ⟨r₀, hr₀, hv₀⟩
  have hSpos_bdd : BddAbove Spos := ⟨R, fun _ hr ↦ hr.1.2.le⟩
  let Rpos : ℝ := sSup Spos
  have hRpos_pos : 0 < Rpos := by
    obtain ⟨r₀, hr₀⟩ := hSpos_ne
    exact hr₀.1.1.trans_le (le_csSup hSpos_bdd hr₀)
  have hRpos_le : Rpos ≤ R := csSup_le hSpos_ne fun _ hr ↦ hr.1.2.le
  have hv_pos_Ioo : ∀ r ∈ Ioo 0 Rpos, 0 < v r := by
    intro r hr
    obtain ⟨r', hr'S, hrr'⟩ := exists_lt_of_lt_csSup hSpos_ne hr.2
    exact hr'S.2.trans_le (hv_anti hr.1 hr'S.1.1 hrr'.le)
  have hv_Rpos : v Rpos = 0 := by
    rcases eq_or_lt_of_le hRpos_le with hEq | hLt
    · rw [hEq]
      exact hv_zero R le_rfl
    · have hzero_right : ∀ r ∈ Ioo Rpos R, v r = 0 := by
        intro r hr
        have hnot : r ∉ Spos := fun h ↦ hr.1.not_ge (le_csSup hSpos_bdd h)
        have hle : v r ≤ 0 := by
          by_contra hpos
          push Not at hpos
          exact hnot ⟨⟨hRpos_pos.trans hr.1, hr.2⟩, hpos⟩
        exact le_antisymm hle (hv_nn r)
      have hcont_at : ContinuousAt v Rpos := hv_cont.continuousAt (Ioi_mem_nhds hRpos_pos)
      have htend0 : Tendsto v (𝓝[>] Rpos) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hLt] with r hr
          exact (hzero_right r hr).symm)
      exact tendsto_nhds_unique (hcont_at.tendsto.mono_left nhdsWithin_le_nhds) htend0
  have hv_eq_zero_ge : ∀ r, Rpos ≤ r → v r = 0 := fun r hr ↦
    le_antisymm ((hv_anti hRpos_pos (hRpos_pos.trans_le hr) hr).trans_eq hv_Rpos) (hv_nn r)
  let Slt : Set ℝ := {r ∈ Ioo 0 Rpos | ENNReal.ofReal (v r) < M}
  obtain ⟨t₀, ht₀_pos, ht₀_lt⟩ := exists_pos_ofReal_lt hM_pos
  have hcont_Rpos : ContinuousAt v Rpos := hv_cont.continuousAt (Ioi_mem_nhds hRpos_pos)
  have hev_lt : ∀ᶠ r in 𝓝[<] Rpos, v r < t₀ :=
    (hcont_Rpos.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [hv_Rpos]; exact ht₀_pos))
  obtain ⟨a₀, ha₀_lt, ha₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev_lt
  have ha₀_lt' : a₀ < Rpos := mem_Iio.1 ha₀_lt
  let r₁ : ℝ := max (Rpos / 2) ((a₀ + Rpos) / 2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (half_pos hRpos_pos) (le_max_left _ _)
  have hr₁_lt : r₁ < Rpos := max_lt (half_lt_self hRpos_pos) (by linarith)
  have hr₁_mem : r₁ ∈ Slt := by
    refine ⟨⟨hr₁_pos, hr₁_lt⟩, ?_⟩
    have ha₀_r₁ : a₀ < r₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hv_lt : v r₁ < t₀ := ha₀_sub ⟨ha₀_r₁, hr₁_lt⟩
    exact (ENNReal.ofReal_le_ofReal hv_lt.le).trans_lt ht₀_lt
  have hSlt_ne : Slt.Nonempty := ⟨r₁, hr₁_mem⟩
  have hSlt_bdd : BddBelow Slt := ⟨0, fun _ hr ↦ hr.1.1.le⟩
  let rM : ℝ := sInf Slt
  have hrM_nn : 0 ≤ rM := le_csInf hSlt_ne fun _ hr ↦ hr.1.1.le
  have hrM_lt : rM < Rpos := (csInf_le hSlt_bdd hr₁_mem).trans_lt hr₁_lt
  have hv_Ioo_bounds : ∀ r ∈ Ioo rM Rpos, 0 < v r ∧ ENNReal.ofReal (v r) < M := by
    intro r hr
    refine ⟨hv_pos_Ioo r ⟨hrM_nn.trans_lt hr.1, hr.2⟩, ?_⟩
    obtain ⟨r', hr'S, hr'r⟩ := exists_lt_of_csInf_lt hSlt_ne hr.1
    exact (ENNReal.ofReal_le_ofReal (hv_anti hr'S.1.1 (hrM_nn.trans_lt hr.1) hr'r.le)).trans_lt
      hr'S.2
  have hv_eq_M_on_left : ∀ r ∈ Ioo 0 rM, ENNReal.ofReal (v r) = M := by
    intro r hr
    refine le_antisymm (hv_le_M r ⟨hr.1, hr.2.trans (hrM_lt.trans_le hRpos_le)⟩) ?_
    by_contra hlt
    push Not at hlt
    exact hr.2.not_ge (csInf_le hSlt_bdd ⟨⟨hr.1, hr.2.trans hrM_lt⟩, hlt⟩)
  have hv_rM_eq_M : 0 < rM → ENNReal.ofReal (v rM) = M := by
    intro hrM_pos
    have hM_ne_top : M ≠ ⊤ := by
      have hmid := hv_eq_M_on_left (rM / 2) ⟨half_pos hrM_pos, half_lt_self hrM_pos⟩
      rw [← hmid]
      exact ENNReal.ofReal_ne_top
    have hconst : ∀ r ∈ Ioo 0 rM, v r = M.toReal := fun r hr ↦ by
      have := congrArg ENNReal.toReal (hv_eq_M_on_left r hr)
      rwa [ENNReal.toReal_ofReal (hv_nn r)] at this
    have hcont_rM : ContinuousAt v rM := hv_cont.continuousAt (Ioi_mem_nhds hrM_pos)
    have htend : Tendsto v (𝓝[<] rM) (𝓝 M.toReal) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT hrM_pos] with r hr
        exact (hconst r hr).symm)
    have hvrM : v rM = M.toReal :=
      tendsto_nhds_unique (hcont_rM.tendsto.mono_left nhdsWithin_le_nhds) htend
    rw [hvrM, ENNReal.ofReal_toReal hM_ne_top]
  -- Surjectivity of v on (rM, Rpos) onto (0, M).
  have hv_surj : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < M → ∃ r ∈ Ioo rM Rpos, v r = t := by
    intro t ht_pos ht_lt
    have hex_left : ∃ a ∈ Ioo rM Rpos, t < v a := by
      obtain ⟨r₀, hr₀, htr₀⟩ := hexists_gt t ht_lt
      have hr₀_lt_Rpos : r₀ < Rpos := by
        by_contra hge
        push Not at hge
        rw [hv_eq_zero_ge r₀ hge] at htr₀
        linarith
      by_cases hgt : rM < r₀
      · exact ⟨r₀, ⟨hgt, hr₀_lt_Rpos⟩, htr₀⟩
      · push Not at hgt
        have hrM_pos : 0 < rM := hr₀.1.trans_le hgt
        have htrM : t < v rM := by
          have hEq := hv_rM_eq_M hrM_pos
          by_contra hle
          push Not at hle
          exact ht_lt.not_ge (hEq ▸ ENNReal.ofReal_le_ofReal hle)
        have hcont_rM : ContinuousAt v rM := hv_cont.continuousAt (Ioi_mem_nhds hrM_pos)
        have hev : ∀ᶠ r in 𝓝[>] rM, t < v r :=
          (hcont_rM.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds htrM)
        obtain ⟨a, ha_gt, ha_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT hrM_lt)).exists
        exact ⟨a, ha_Ioo, ha_gt⟩
    obtain ⟨a, ha_mem, ha_gt⟩ := hex_left
    have hev_b : ∀ᶠ r in 𝓝[<] Rpos, v r < t :=
      (hcont_Rpos.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by rw [hv_Rpos]; exact ht_pos))
    obtain ⟨b, hb_v, hb_Ioo⟩ := (hev_b.and (Ioo_mem_nhdsLT ha_mem.2)).exists
    have hIcc_sub : Icc a b ⊆ Ioi 0 := fun r hr ↦ hrM_nn.trans_lt (ha_mem.1.trans_le hr.1)
    obtain ⟨r, hr_Icc, hvr⟩ :=
      intermediate_value_Icc' hb_Ioo.1.le (hv_cont.mono hIcc_sub) ⟨hb_v.le, ha_gt.le⟩
    exact ⟨r, ⟨ha_mem.1.trans_le hr_Icc.1, hr_Icc.2.trans_lt hb_Ioo.2⟩, hvr⟩
  -- HasDerivAt v (g' r) r and g' r < 0 a.e. on (rM, Rpos).
  have hderiv_nonpos :
      ∀ᵐ r ∂volume.restrict (Ioo rM Rpos), HasDerivAt v (g' r) r ∧ g' r ≤ 0 := by
    let a : ℕ → ℝ := fun k ↦ rM + (Rpos - rM) / ((k : ℝ) + 2)
    have hUnion : Ioo rM Rpos = ⋃ k : ℕ, Ioo (a k) Rpos := by
      ext r
      simp only [Set.mem_Ioo, Set.mem_iUnion]
      constructor
      · intro hr
        obtain ⟨k, hk⟩ := exists_nat_gt ((Rpos - rM) / (r - rM))
        refine ⟨k, ?_, hr.2⟩
        have hdiv : (Rpos - rM) / ((k : ℝ) + 2) < r - rM := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : Rpos - rM < (k : ℝ) * (r - rM) := (div_lt_iff₀ (sub_pos.2 hr.1)).1 hk
          nlinarith [sub_pos.2 hr.1]
        dsimp only [a]
        linarith
      · rintro ⟨k, hk1, hk2⟩
        have hpos : 0 < (Rpos - rM) / ((k : ℝ) + 2) := div_pos (sub_pos.2 hrM_lt) (by positivity)
        dsimp only [a] at hk1
        exact ⟨by linarith, hk2⟩
    rw [hUnion, ae_restrict_iUnion_iff]
    intro k
    have hpos : 0 < (Rpos - rM) / ((k : ℝ) + 2) := div_pos (sub_pos.2 hrM_lt) (by positivity)
    have hlt_diff : (Rpos - rM) / ((k : ℝ) + 2) < Rpos - rM :=
      div_lt_self (sub_pos.2 hrM_lt) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hak_pos : 0 < a k := by dsimp only [a]; linarith
    have hak_lt_Rpos : a k < Rpos := by dsimp only [a]; linarith
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hRpos_le)
      (hg'_prop (a k) hak_pos (hak_lt_Rpos.trans_le hRpos_le)).2.2
  have hderiv_neg :
      ∀ᵐ r ∂volume.restrict (Ioo rM Rpos), HasDerivAt v (g' r) r ∧ g' r < 0 := by
    let Z : Set ℝ := {r ∈ Ioo rM Rpos | g' r = 0}
    have hZ_meas : MeasurableSet Z :=
      measurableSet_Ioo.inter (hg'_meas (measurableSet_singleton 0))
    have hZ_sub_Ioo0R : Z ⊆ Ioo 0 R := fun r hr ↦
      ⟨hrM_nn.trans_lt hr.1.1, hr.1.2.trans_le hRpos_le⟩
    have hZ_null : volume Z = 0 := by
      let A : Set E := {x : E | ‖x‖ ∈ Z}
      have hA_meas : MeasurableSet A := continuous_norm.measurable hZ_meas
      have hA_sub_ball : A ⊆ Metric.ball (0 : E) R := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hZ_sub_Ioo0R hx).2
      have hA_null : volume A = 0 := by
        let F : Set E := {x ∈ (Ωs : Set E) |
          W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
          0 < W1p.value (uStar : W1p volume Ωs p) x ∧
          ENNReal.ofReal (W1p.value (uStar : W1p volume Ωs p) x) < M}
        have hA_ae_sub : A ≤ᵐ[volume] F := by
          have hv_ae := (ae_restrict_iff' measurableSet_ball).1 huStar_v
          have hg_ae := (ae_restrict_iff' measurableSet_ball).1 hgrad_ae
          filter_upwards [hv_ae, hg_ae] with x hxv hxg hxA
          have hxB : x ∈ Metric.ball (0 : E) R := hA_sub_ball hxA
          have hbounds := hv_Ioo_bounds ‖x‖ hxA.1
          refine ⟨hΩs_ball.symm ▸ hxB, ?_, ?_, ?_⟩
          · rw [hxg hxB, hxA.2, zero_div, zero_smul]
          · rw [hxv hxB]; exact hbounds.1
          · rw [hxv hxB]; exact hbounds.2
        exact measure_mono_null_ae hA_ae_sub hflat
      have hint_zero : ∫ x in Metric.ball (0 : E) R, Z.indicator (fun _ ↦ (1 : ℝ)) ‖x‖ = 0 := by
        have hcongr : (fun x : E ↦ Z.indicator (fun _ ↦ (1 : ℝ)) ‖x‖) =
            A.indicator (fun _ ↦ (1 : ℝ)) := by
          ext x; by_cases hx : ‖x‖ ∈ Z <;> simp [A, hx]
        rw [hcongr, setIntegral_indicator hA_meas, inter_eq_right.2 hA_sub_ball, setIntegral_const,
          Measure.real_def, hA_null, ENNReal.toReal_zero, zero_smul]
      rw [setIntegral_fun_norm_ball hn0 R (Z.indicator (fun _ ↦ (1 : ℝ)))] at hint_zero
      have hω_pos : 0 < (n : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal :=
        mul_pos (Nat.cast_pos.2 hn0)
          (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne)
      have hrad_zero : ∫ r in Ioc 0 R, r ^ (n - 1) * Z.indicator (fun _ ↦ (1 : ℝ)) r = 0 :=
        (mul_eq_zero.1 hint_zero).resolve_left hω_pos.ne'
      have hZ_int_zero : ∫ r in Z, r ^ (n - 1) = 0 := by
        have hrew : (fun r : ℝ ↦ r ^ (n - 1) * Z.indicator (fun _ ↦ (1 : ℝ)) r) =
            Z.indicator (fun r : ℝ ↦ r ^ (n - 1)) := by
          ext r; by_cases hr : r ∈ Z <;> simp [hr]
        rw [hrew, setIntegral_indicator hZ_meas,
          inter_eq_right.2 (hZ_sub_Ioo0R.trans Ioo_subset_Ioc_self)] at hrad_zero
        exact hrad_zero
      have hpow_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1)) Z volume :=
        ((continuous_pow (n - 1)).continuousOn.integrableOn_Icc (a := 0) (b := R)).mono_set
          (hZ_sub_Ioo0R.trans Ioo_subset_Icc_self)
      have hpow_nn : 0 ≤ᵐ[volume.restrict Z] (fun r : ℝ ↦ r ^ (n - 1)) := by
        filter_upwards [ae_restrict_mem hZ_meas] with r hr
        exact pow_nonneg (hZ_sub_Ioo0R hr).1.le _
      have hpow_ae0 : (fun r : ℝ ↦ r ^ (n - 1)) =ᵐ[volume.restrict Z] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hpow_nn hpow_int).1 hZ_int_zero
      have hfalse : ∀ᵐ r ∂volume.restrict Z, False := by
        filter_upwards [ae_restrict_mem hZ_meas, hpow_ae0] with r hr hr0
        exact (pow_pos (hZ_sub_Ioo0R hr).1 (n - 1)).ne' hr0
      rw [ae_iff] at hfalse
      simpa [Measure.restrict_apply' hZ_meas] using hfalse
    have hg'_ne0 : ∀ᵐ r ∂volume.restrict (Ioo rM Rpos), g' r ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
      convert hZ_null using 2
      ext r
      simp [Z, and_assoc]
    filter_upwards [hderiv_nonpos, hg'_ne0] with r hr hne0
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hne0⟩
  -- Deduce StrictAntiOn v (Ioo rM Rpos).
  have hv_strictAnti : StrictAntiOn v (Ioo rM Rpos) := by
    intro a ha b hb hab
    have hle : v b ≤ v a := hv_anti (hrM_nn.trans_lt ha.1) (hrM_nn.trans_lt hb.1) hab.le
    refine lt_of_le_of_ne hle ?_
    intro heq_v
    obtain ⟨hg'_int, hftc, _⟩ := hg'_prop a (hrM_nn.trans_lt ha.1) (ha.2.trans_le hRpos_le)
    have hint_eq : ∫ r in a..b, g' r = 0 := by
      rw [hftc a ⟨le_rfl, (ha.2.trans_le hRpos_le).le⟩ b ⟨hab.le, hb.2.le.trans hRpos_le⟩,
        heq_v, sub_self]
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hint_eq
    have hneg_ae : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 < -g' r := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.1.le hb.2.le)
        hderiv_neg] with r hr
      exact neg_pos.2 hr.2
    have hneg_int : IntegrableOn (fun r ↦ -g' r) (Ioo a b) volume :=
      (hg'_int.mono_set (Ioo_subset_Ioo le_rfl (by linarith [hb.2, hRpos_le]))).neg
    have hae0 : (fun r ↦ -g' r) =ᵐ[volume.restrict (Ioo a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hneg_ae.mono fun _ h ↦ h.le) hneg_int).1
        (by rw [integral_neg, hint_eq, neg_zero])
    have hfalse : ∀ᵐ r ∂volume.restrict (Ioo a b), False := by
      filter_upwards [hneg_ae, hae0] with r hr hr0
      exact hr.ne' hr0
    rw [ae_iff] at hfalse
    have hvol0 : volume (Ioo a b) = 0 := by
      simpa [Measure.restrict_apply' measurableSet_Ioo] using hfalse
    rw [Real.volume_Ioo] at hvol0
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' hvol0
  -- Superlevel sets of uStar are balls B(0, r) a.e. for every r ∈ (rM, Rpos).
  have huStar_ball : ∀ r ∈ Ioo rM Rpos,
      {x : E | v r < (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs p)) x} =ᵐ[volume]
        Metric.ball (0 : E) r := by
    intro r hr
    have hvr_pos : 0 < v r := (hv_Ioo_bounds r hr).1
    have hvr_ltM : ENNReal.ofReal (v r) < M := (hv_Ioo_bounds r hr).2
    have hv_ae := (ae_restrict_iff' measurableSet_ball).1 huStar_v
    have hne0 : ∀ᵐ x : E ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : E))
    filter_upwards [hv_ae, hne0] with x hxv hx0
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hxB : x ∈ Metric.ball (0 : E) R
    · have hxΩs : x ∈ (Ωs : Set E) := hΩs_ball.symm ▸ hxB
      rw [Set.indicator_of_mem hxΩs, hxv hxB]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        exact hlt.not_ge (hv_anti (hrM_nn.trans_lt hr.1) (norm_pos_iff.2 hx0) hge)
      · intro hlt
        by_cases hgt : rM < ‖x‖
        · exact hv_strictAnti ⟨hgt, hlt.trans hr.2⟩ hr hlt
        · push Not at hgt
          have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
          have hvx_M : ENNReal.ofReal (v ‖x‖) = M := by
            rcases eq_or_lt_of_le hgt with hEq | hLt
            · rw [hEq]; exact hv_rM_eq_M (hnorm_pos.trans_eq hEq)
            · exact hv_eq_M_on_left ‖x‖ ⟨hnorm_pos, hLt⟩
          by_contra hle
          push Not at hle
          exact hvr_ltM.not_ge (hvx_M ▸ ENNReal.ofReal_le_ofReal hle)
    · have hxΩs : x ∉ (Ωs : Set E) := by rwa [hΩs_ball]
      rw [Set.indicator_of_notMem hxΩs]
      constructor
      · intro hlt; exact absurd hlt hvr_pos.not_gt
      · intro hlt
        have hmem : x ∈ Metric.ball (0 : E) R := by
          rw [Metric.mem_ball, dist_zero_right]
          exact hlt.trans (hr.2.trans_le hRpos_le)
        exact absurd hmem hxB
  -- Integrability and radial energy identity on (rM, Rpos).
  have hpow_int_Ioo : IntegrableOn (fun r ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioo rM Rpos) volume :=
    hg'_pow_int.mono_set (fun _ hr ↦ hrM_nn.trans_lt hr.1)
  have henergy_uStar :
      (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal) =
        (n : ℝ) * volume.real (Metric.ball (0 : E) 1) *
          ∫ r in Ioo rM Rpos, r ^ (n - 1) * |g' r| ^ p.toReal := by
    rw [setIntegral_congr_set (by rw [hΩs_ball])]
    have hcongr : ∫ x in Metric.ball (0 : E) R,
        ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal =
        ∫ x in Metric.ball (0 : E) R, |g' ‖x‖| ^ p.toReal := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      have hae0 : ∀ᵐ x : E ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : E))
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hgrad_ae, hae0] with x hxg hx0 hxB
      rw [hxg hxB, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.2 hx0),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx0)]
    rw [hcongr, setIntegral_fun_norm_ball hn0 R (fun r ↦ |g' r| ^ p.toReal),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, Measure.real_def]
    have hpr0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
    have hzero_left : ∀ᵐ r ∂volume.restrict (Ioo 0 rM), g' r = 0 := by
      rcases eq_or_lt_of_le hrM_nn with hEq | hrM_pos
      · rw [← hEq, Ioo_self, Measure.restrict_empty, ae_zero]
        exact eventually_bot
      · have hv_const : ∀ r ∈ Ioo 0 rM, v r = M.toReal := fun r hr ↦ by
          have := congrArg ENNReal.toReal (hv_eq_M_on_left r hr)
          rwa [ENNReal.toReal_ofReal (hv_nn r)] at this
        have hUnion : Ioo 0 rM = ⋃ k : ℕ, Ioo (rM / ((k : ℝ) + 2)) rM := by
          ext r
          simp only [Set.mem_Ioo, Set.mem_iUnion]
          constructor
          · intro hr
            obtain ⟨k, hk⟩ := exists_nat_gt (rM / r)
            refine ⟨k, ?_, hr.2⟩
            rw [div_lt_iff₀ (by positivity)]
            have h1 : rM < (k : ℝ) * r := (div_lt_iff₀ hr.1).1 hk
            nlinarith [hr.1]
          · rintro ⟨k, hk1, hk2⟩
            exact ⟨lt_trans (div_pos hrM_pos (by positivity)) hk1, hk2⟩
        rw [hUnion, ae_restrict_iUnion_iff]
        intro k
        have hak_pos : 0 < rM / ((k : ℝ) + 2) := div_pos hrM_pos (by positivity)
        have hak_lt_rM : rM / ((k : ℝ) + 2) < rM :=
          div_lt_self hrM_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hderiv := ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right (hrM_lt.le.trans hRpos_le))
          (hg'_prop (rM / ((k : ℝ) + 2)) hak_pos (hak_lt_rM.trans (hrM_lt.trans_le hRpos_le))).2.2
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv] with r hr hdr
        have hconst_deriv : HasDerivAt v 0 r := by
          refine (hasDerivAt_const r M.toReal).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hak_pos.trans hr.1, hr.2⟩] with s hs
          exact hv_const s hs
        exact hdr.1.unique hconst_deriv
    have hzero_right : ∀ᵐ r ∂volume.restrict (Ioo Rpos R), g' r = 0 := by
      rcases eq_or_lt_of_le hRpos_le with hEq | hLt
      · rw [hEq, Ioo_self, Measure.restrict_empty, ae_zero]
        exact eventually_bot
      · have hderiv := (hg'_prop Rpos hRpos_pos hLt).2.2
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv] with r hr hdr
        have hconst_deriv : HasDerivAt v 0 r := by
          refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
          exact hv_eq_zero_ge s hs.1.le
        exact hdr.1.unique hconst_deriv
    have hdiff_zero :
        ∀ᵐ r ∂volume.restrict (Ioo 0 R \ Ioo rM Rpos),
          r ^ (n - 1) * |g' r| ^ p.toReal = 0 := by
      have hsub : Ioo 0 R \ Ioo rM Rpos ⊆ Ioo 0 rM ∪ Ioo Rpos R ∪ {rM} ∪ {Rpos} := by
        intro r ⟨⟨hr0, hrR⟩, hnot⟩
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl (Or.inl ⟨hr0, hlt⟩))
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact Or.inr rfl
          · exact Or.inl (Or.inl (Or.inr ⟨hgt, hrR⟩))
      refine ae_restrict_of_ae_restrict_of_subset hsub ?_
      rw [ae_restrict_union_iff, ae_restrict_union_iff, ae_restrict_union_iff]
      refine ⟨⟨⟨hzero_left.mono fun r hr ↦ by rw [hr, abs_zero, Real.zero_rpow hpr0.ne', mul_zero],
        hzero_right.mono fun r hr ↦ by rw [hr, abs_zero, Real.zero_rpow hpr0.ne', mul_zero]⟩,
        ?_⟩, ?_⟩
      · rw [Measure.restrict_eq_zero.2 (measure_singleton rM), ae_zero]; exact eventually_bot
      · rw [Measure.restrict_eq_zero.2 (measure_singleton Rpos), ae_zero]; exact eventually_bot
    have hint_eq : ∫ r in Ioo 0 R, r ^ (n - 1) * |g' r| ^ p.toReal =
        ∫ r in Ioo rM Rpos, r ^ (n - 1) * |g' r| ^ p.toReal := by
      have hsub : Ioo rM Rpos ⊆ Ioo 0 R := Ioo_subset_Ioo hrM_nn hRpos_le
      rw [← union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Ioo.diff measurableSet_Ioo) hpow_int_Ioo
        (hg'_pow_int.mono_set (sdiff_subset.trans Ioo_subset_Ioi_self))]
      rw [integral_eq_zero_of_ae hdiff_zero, add_zero]
    rw [hint_eq]
  exact ⟨rM, Rpos, v, g', hrM_nn, hrM_lt, hRpos_le, hv_cont, hv_anti, hv_strictAnti,
    hv_Ioo_bounds, hv_surj, hderiv_neg, hpow_int_Ioo, huStar_ball, henergy_uStar⟩

private lemma exists_lipschitz_center_curve_of_dense_balls {n : ℕ} (hn : 0 < n)
    {rM Rpos : ℝ} (hrM_nn : 0 ≤ rM) {v : ℝ → ℝ} (hv_anti : AntitoneOn v (Ioi 0))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set ℝ}
    (hS_sub : S ⊆ Ioo rM Rpos)
    (hS_ball : ∀ r ∈ S, ∃ c₀ : EuclideanSpace ℝ (Fin n),
      {x : EuclideanSpace ℝ (Fin n) | v r < f x} =ᵐ[volume] Metric.ball c₀ r)
    (hS_dense : ∀ ρ₁ ρ₂ : ℝ, rM ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ Rpos → ∃ r ∈ Ioo ρ₁ ρ₂, r ∈ S) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin n),
      LipschitzOnWith 1 c (Ioo rM Rpos) ∧
      ∀ r ∈ Ioo rM Rpos,
        {x : EuclideanSpace ℝ (Fin n) | v r < f x} =ᵐ[volume] Metric.ball (c r) r := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let cS : ℝ → E := fun r ↦
    if h : ∃ c₀ : E, {x : E | v r < f x} =ᵐ[volume] Metric.ball c₀ r then h.choose else 0
  have hcS_ball : ∀ r ∈ S, {x : E | v r < f x} =ᵐ[volume] Metric.ball (cS r) r := by
    intro r hr
    dsimp only [cS]
    rw [dite_eq_left (hS_ball r hr)]
    exact (hS_ball r hr).choose_spec
  have hcS_lip : LipschitzOnWith 1 cS S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro r₁ hr₁ r₂ hr₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
    have haux : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → ‖cS a - cS b‖ ≤ b - a := by
      intro a ha b hb hab
      have hsub_sup : {x : E | v a < f x} ≤ᵐ[volume] {x : E | v b < f x} :=
        Eventually.of_forall fun x hx ↦
          (hv_anti (hrM_nn.trans_lt (hS_sub ha).1) (hrM_nn.trans_lt (hS_sub hb).1) hab).trans_lt hx
      have hsub_ball : Metric.ball (cS a) a ≤ᵐ[volume] Metric.ball (cS b) b :=
        (hcS_ball a ha).symm.subset.trans (hsub_sup.trans (hcS_ball b hb).subset)
      exact norm_sub_le_sub_of_ball_ae_subset hn (hrM_nn.trans_lt (hS_sub ha).1) hsub_ball
    rcases le_total r₁ r₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
      exact haux r₁ hr₁ r₂ hr₂ hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle), norm_sub_rev]
      exact haux r₂ hr₂ r₁ hr₁ hle
  let c : ℝ → E := fun r ↦ limUnder (𝓝[S] r) cS
  have hneBot_S : ∀ r ∈ Ioo rM Rpos, (𝓝[S] r).NeBot := by
    intro r hr
    rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]
    intro ε hε
    have hlt : r < min Rpos (r + ε) := lt_min hr.2 (by linarith)
    obtain ⟨s, hs_Ioo, hs_S⟩ := hS_dense r (min Rpos (r + ε)) hr.1.le hlt (min_le_left _ _)
    refine ⟨s, hs_S, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs_Ioo.1.le), neg_sub]
    have : s < r + ε := hs_Ioo.2.trans_le (min_le_right _ _)
    linarith
  have hc_tendsto : ∀ r ∈ Ioo rM Rpos, Tendsto cS (𝓝[S] r) (𝓝 (c r)) := by
    intro r hr
    have hnb : (𝓝[S] r).NeBot := hneBot_S r hr
    have hcauchy_out : Cauchy (map cS (𝓝[S] r)) := by
      rw [Metric.cauchy_iff]
      refine ⟨hnb.map cS, fun ε hε ↦ ?_⟩
      refine ⟨cS '' (S ∩ Metric.ball r (ε / 2)), ?_, ?_⟩
      · exact image_mem_map (inter_mem_nhdsWithin S (Metric.ball_mem_nhds r (half_pos hε)))
      · rintro _ ⟨x, ⟨hxS, hxB⟩, rfl⟩ _ ⟨y, ⟨hyS, hyB⟩, rfl⟩
        have hlip := lipschitzOnWith_iff_dist_le_mul.1 hcS_lip x hxS y hyS
        simp only [NNReal.coe_one, one_mul] at hlip
        have hxy : dist x y < ε := by
          calc
            dist x y ≤ dist x r + dist r y := dist_triangle x r y
            _ = dist x r + dist y r := by rw [dist_comm r y]
            _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.1 hxB) (Metric.mem_ball.1 hyB)
            _ = ε := add_halves ε
        exact hlip.trans_lt hxy
    obtain ⟨y, hy⟩ := CompleteSpace.complete hcauchy_out
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  have hex_seq_below : ∀ r ∈ Ioo rM Rpos,
      ∃ a : ℕ → ℝ, (∀ k, a k ∈ S) ∧ (∀ k, a k < r) ∧ Tendsto a atTop (𝓝 r) := by
    intro r hr
    have hstep : ∀ k : ℕ, ∃ y ∈ Ioo (max rM (r - 1 / ((k : ℝ) + 1))) r, y ∈ S := by
      intro k
      have hlt : max rM (r - 1 / ((k : ℝ) + 1)) < r :=
        max_lt hr.1 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      exact hS_dense _ r (le_max_left _ _) hlt hr.2.le
    choose a ha_Ioo ha_S using hstep
    refine ⟨a, ha_S, fun k ↦ (ha_Ioo k).2, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ ↦ r - 1 / ((k : ℝ) + 1)) (h := fun _ ↦ r) (f := a) ?_ tendsto_const_nhds
      (fun k ↦ (le_max_right _ _).trans (ha_Ioo k).1.le) (fun k ↦ (ha_Ioo k).2.le)
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hex_seq_above : ∀ r ∈ Ioo rM Rpos,
      ∃ b : ℕ → ℝ, (∀ k, b k ∈ S) ∧ (∀ k, r < b k) ∧ Tendsto b atTop (𝓝 r) := by
    intro r hr
    have hstep : ∀ k : ℕ, ∃ y ∈ Ioo r (min Rpos (r + 1 / ((k : ℝ) + 1))), y ∈ S := by
      intro k
      have hlt : r < min Rpos (r + 1 / ((k : ℝ) + 1)) :=
        lt_min hr.2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      exact hS_dense r _ hr.1.le hlt (min_le_left _ _)
    choose b hb_Ioo hb_S using hstep
    refine ⟨b, hb_S, fun k ↦ (hb_Ioo k).1, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ ↦ r) (h := fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) (f := b) tendsto_const_nhds ?_
      (fun k ↦ (hb_Ioo k).1.le) (fun k ↦ (hb_Ioo k).2.le.trans (min_le_right _ _))
    simpa only [add_zero] using
      (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨c, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro r₁ hr₁ r₂ hr₂
    simp only [NNReal.coe_one, one_mul]
    obtain ⟨a, ha_S, _, ha_tend⟩ := hex_seq_below r₁ hr₁
    obtain ⟨b, hb_S, _, hb_tend⟩ := hex_seq_below r₂ hr₂
    have hca : Tendsto (fun k ↦ cS (a k)) atTop (𝓝 (c r₁)) :=
      (hc_tendsto r₁ hr₁).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ha_tend (Eventually.of_forall ha_S))
    have hcb : Tendsto (fun k ↦ cS (b k)) atTop (𝓝 (c r₂)) :=
      (hc_tendsto r₂ hr₂).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hb_tend (Eventually.of_forall hb_S))
    refine le_of_tendsto_of_tendsto (hca.dist hcb) (ha_tend.dist hb_tend)
      (Eventually.of_forall fun k ↦ ?_)
    have h := lipschitzOnWith_iff_dist_le_mul.1 hcS_lip (a k) (ha_S k) (b k) (hb_S k)
    simpa only [NNReal.coe_one, one_mul] using h
  · intro r hr
    obtain ⟨a, ha_S, ha_lt, ha_tend⟩ := hex_seq_below r hr
    obtain ⟨b, hb_S, hb_gt, hb_tend⟩ := hex_seq_above r hr
    have hca : Tendsto (fun k ↦ cS (a k)) atTop (𝓝 (c r)) :=
      (hc_tendsto r hr).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ha_tend (Eventually.of_forall ha_S))
    have hcb : Tendsto (fun k ↦ cS (b k)) atTop (𝓝 (c r)) :=
      (hc_tendsto r hr).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hb_tend (Eventually.of_forall hb_S))
    have hlow : ∀ k, Metric.ball (cS (a k)) (a k) ≤ᵐ[volume] {x : E | v r < f x} := fun k ↦ by
      have hsub : {x : E | v (a k) < f x} ≤ᵐ[volume] {x : E | v r < f x} :=
        Eventually.of_forall fun x hx ↦
          (hv_anti (hrM_nn.trans_lt (hS_sub (ha_S k)).1)
            (hrM_nn.trans_lt hr.1) (ha_lt k).le).trans_lt hx
      exact (hcS_ball (a k) (ha_S k)).symm.subset.trans hsub
    have hhigh : ∀ k, {x : E | v r < f x} ≤ᵐ[volume] Metric.ball (cS (b k)) (b k) := fun k ↦ by
      have hsub : {x : E | v r < f x} ≤ᵐ[volume] {x : E | v (b k) < f x} :=
        Eventually.of_forall fun x hx ↦
          (hv_anti (hrM_nn.trans_lt hr.1)
            (hrM_nn.trans_lt (hS_sub (hb_S k)).1) (hb_gt k).le).trans_lt hx
      exact hsub.trans (hcS_ball (b k) (hb_S k)).subset
    have hball_le : Metric.ball (c r) r ≤ᵐ[volume] {x : E | v r < f x} := by
      have hU : (⋃ k : ℕ, Metric.ball (cS (a k)) (a k)) ≤ᵐ[volume] {x : E | v r < f x} := by
        rw [ae_subset, Set.iUnion_sdiff]
        exact measure_iUnion_null fun k ↦ ae_subset.1 (hlow k)
      have hsub : Metric.ball (c r) r ≤ᵐ[volume] (⋃ k : ℕ, Metric.ball (cS (a k)) (a k)) :=
        Eventually.of_forall (ball_subset_iUnion_ball_of_tendsto hca ha_tend)
      exact hsub.trans hU
    have hle_cl : {x : E | v r < f x} ≤ᵐ[volume] Metric.closedBall (c r) r := by
      have hI : {x : E | v r < f x} ≤ᵐ[volume] (⋂ k : ℕ, Metric.ball (cS (b k)) (b k)) := by
        rw [ae_subset, Set.sdiff_iInter]
        exact measure_iUnion_null fun k ↦ ae_subset.1 (hhigh k)
      have hsub : (⋂ k : ℕ, Metric.ball (cS (b k)) (b k)) ≤ᵐ[volume] Metric.closedBall (c r) r :=
        Eventually.of_forall (iInter_ball_subset_closedBall_of_tendsto hcb hb_tend)
      exact hI.trans hsub
    exact (hball_le.antisymm
      (hle_cl.trans (volume_ball_ae_eq_closedBall hn (c r) r).symm.subset)).symm

private lemma exists_mem_Ioo_ae_eq_ball_of_polyaSzego_eq {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    (heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal)
    {rM Rpos : ℝ} (hrM_nn : 0 ≤ rM) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ioi 0))
    (hv_strictAnti : StrictAntiOn v (Ioo rM Rpos))
    (hv_pos : ∀ r ∈ Ioo rM Rpos, 0 < v r)
    (huStar_ball : ∀ r ∈ Ioo rM Rpos,
      {x : EuclideanSpace ℝ (Fin n) |
        v r < (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p)) x} =ᵐ[volume]
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : rM ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ ≤ Rpos) :
    ∃ r ∈ Ioo ρ₁ ρ₂, r ∈ Ioo rM Rpos ∧
      ∃ c₀ : EuclideanSpace ℝ (Fin n),
        {x : EuclideanSpace ℝ (Fin n) |
          v r < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₀ r := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let f : E → ℝ := (Ω : Set E).indicator (W1p.value (u : W1p volume Ω p))
  set a : ℝ := (2 * ρ₁ + ρ₂) / 3 with ha_def
  set b : ℝ := (ρ₁ + 2 * ρ₂) / 3 with hb_def
  have ha_mem : a ∈ Ioo rM Rpos := ⟨by linarith [ha_def], by linarith [ha_def]⟩
  have hb_mem : b ∈ Ioo rM Rpos := ⟨by linarith [hb_def], by linarith [hb_def]⟩
  have hab : a < b := by linarith [ha_def, hb_def]
  have hv_ba : v b < v a := hv_strictAnti ha_mem hb_mem hab
  have hvb_pos : 0 < v b := hv_pos b hb_mem
  have hIoo_sub : Ioo (v b) (v a) ⊆ Ioi (0 : ℝ) := fun _ ht ↦ hvb_pos.trans ht.1
  have hper_ae := ae_perimeter_eq_perimeter_schwarzSymmetrization_of_polyaSzego_eq
    hp1 hp_top hΩ u heq
  have hper_sub := ae_restrict_of_ae_restrict_of_subset hIoo_sub hper_ae
  have hne_Ioo : ∃ t ∈ Ioo (v b) (v a),
      perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω p) x|} =
      perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x} := by
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo (v b) (v a)),
        t ∈ Ioo (v b) (v a) ∧
        perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω p) x|} =
        perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x} :=
      (ae_restrict_mem measurableSet_Ioo).and hper_sub
    have hne_meas : volume.restrict (Ioo (v b) (v a)) ≠ 0 := by
      intro h0
      have hvol : volume (Ioo (v b) (v a)) = 0 := by
        have h := congrArg (fun μ : Measure ℝ ↦ μ (Ioo (v b) (v a))) h0
        rw [Measure.restrict_apply' measurableSet_Ioo, inter_self, FunLike.coe_zero,
          Pi.zero_apply] at h
        exact h
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
      exact hv_ba.not_ge hvol
    have : NeBot (ae (volume.restrict (Ioo (v b) (v a)))) := ae_neBot.2 hne_meas
    exact h1.exists
  obtain ⟨t, ht_Ioo, ht_per⟩ := hne_Ioo
  have ht_pos : 0 < t := hvb_pos.trans ht_Ioo.1
  have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun r hr ↦ hrM_nn.trans_lt (ha_mem.1.trans_le hr.1)
  obtain ⟨r, hr_Icc, hvr⟩ :=
    intermediate_value_Icc' hab.le (hv_cont.mono hIcc_sub) ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
  have hr_Ioo_ab : r ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hr_Icc.1 ?_, lt_of_le_of_ne hr_Icc.2 ?_⟩
    · intro hEq; rw [hEq, hvr] at ht_Ioo; exact ht_Ioo.2.ne rfl
    · intro hEq; rw [← hEq, hvr] at ht_Ioo; exact ht_Ioo.1.ne rfl
  have hr_mem : r ∈ Ioo rM Rpos := ⟨ha_mem.1.trans hr_Ioo_ab.1, hr_Ioo_ab.2.trans hb_mem.2⟩
  have hr_Ioo_ρ : r ∈ Ioo ρ₁ ρ₂ :=
    ⟨by linarith [hr_Ioo_ab.1, ha_def], by linarith [hr_Ioo_ab.2, hb_def]⟩
  have hvr_pos : 0 < v r := hvr ▸ ht_pos
  have hset_u : {x : E | v r < f x} =
      {x ∈ (Ω : Set E) | v r < W1p.value (u : W1p volume Ω p) x} := setOf_lt_indicator_eq hvr_pos
  have hset_uStar :
      {x : E | v r < (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs p)) x} =
      {x ∈ (Ωs : Set E) | v r < W1p.value (uStar : W1p volume Ωs p) x} :=
    setOf_lt_indicator_eq hvr_pos
  have hs_null : NullMeasurableSet {x : E | v r < f x} volume := by
    have hf_aem : AEMeasurable f volume :=
      (aemeasurable_indicator_iff Ω.isOpen.measurableSet).2
        (Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω p))).aemeasurable
    exact nullMeasurableSet_lt aemeasurable_const hf_aem
  have hs_vol : volume {x : E | v r < f x} = volume (Metric.ball (0 : E) r) := by
    rw [hset_u, measure_superlevel_schwarzSymmetrization_eq hp1 hp_top hΩ u hu_nn hvr_pos.le,
      ← hset_uStar, measure_congr (huStar_ball r hr_mem)]
  have hs_pos : 0 < volume {x : E | v r < f x} := by
    rw [hs_vol]
    exact measure_ball_pos volume (0 : E) (hrM_nn.trans_lt hr_mem.1)
  have hs_fin : volume {x : E | v r < f x} ≠ ∞ := by
    rw [hs_vol]
    exact measure_ball_lt_top.ne
  have hs_per : perimeter volume ⊤ {x : E | v r < f x} =
      perimeter volume ⊤ (Metric.ball (0 : E) r) := by
    have hae_abs := ae_eq_set_lt_abs_of_nonneg hu_nn (v r)
    rw [hset_u, perimeter_congr_ae (ae_restrict_of_ae hae_abs), hvr, ht_per, ← hvr, ← hset_uStar,
      perimeter_congr_ae (ae_restrict_of_ae (huStar_ball r hr_mem))]
  obtain ⟨c₀, hc₀⟩ :=
    exists_ae_eq_ball_of_perimeter_eq_ball hn hs_null hs_pos hs_fin hs_vol hs_per
  exact ⟨r, hr_Ioo_ρ, hr_mem, c₀, hc₀⟩

/-! ### Section 4: Spherical Superlevel Family under Pólya–Szegő Equality -/

/-- **Spherical superlevel family under Pólya–Szegő equality (`n ≥ 2`, `1 < p < ∞`)**: if `u ≥ 0`
in `W^{1,p}_0(Ω)` attains equality in the Pólya–Szegő inequality and the interior flat-gradient
set of `u*` has Lebesgue measure zero, then there exist `0 ≤ rM < Rpos ≤ R`, a continuous
radial profile `v` with negative a.e. derivative `g'` on `(rM, Rpos)`, and a `1`-Lipschitz
center curve `c` on `(rM, Rpos)` such that every superlevel set `{u > v(r)}` (`r ∈ (rM, Rpos)`)
equals `B(c(r), r)` a.e. and `{u* > v(r)} = B(0, r)` a.e., with Dirichlet `p`-energy controlled
by the radial integral on `(rM, Rpos)`. -/
theorem exists_spherical_superlevel_family_of_polyaSzego_eq {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    (hpos_vol : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hM_pos : 0 < essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0)
    (heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    ∃ (rM Rpos : ℝ) (v g' : ℝ → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin n)),
      0 ≤ rM ∧ rM < Rpos ∧
      Rpos ≤ symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ContinuousOn v (Ioi 0) ∧ AntitoneOn v (Ioo rM Rpos) ∧
      (∀ r ∈ Ioo rM Rpos, 0 < v r ∧
        ENNReal.ofReal (v r) <
          essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ t : ℝ, 0 < t →
        ENNReal.ofReal t <
          essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        ∃ r ∈ Ioo rM Rpos, v r = t) ∧
      (∀ᵐ r ∂volume.restrict (Ioo rM Rpos), HasDerivAt v (g' r) r ∧ g' r < 0) ∧
      IntegrableOn (fun r ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioo rM Rpos) volume ∧
      LipschitzOnWith 1 c (Ioo rM Rpos) ∧
      (∀ r ∈ Ioo rM Rpos,
        {x : EuclideanSpace ℝ (Fin n) |
          v r < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball (c r) r) ∧
      (∀ r ∈ Ioo rM Rpos,
        {x : EuclideanSpace ℝ (Fin n) |
          v r < (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
              W1p volume (symmetrizedBallOpens volume Ω) p)) x} =ᵐ[volume]
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ∧
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) ≤
        (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ∫ r in Ioo rM Rpos, r ^ (n - 1) * |g' r| ^ p.toReal) := by
  have hn0 : 0 < n := by omega
  obtain ⟨rM, Rpos, v, g', hrM_nn, hrM_lt, hRpos_le, hv_cont, hv_anti, hv_strictAnti,
      hv_Ioo_bounds, hv_surj, hderiv_neg, hpow_int_Ioo, huStar_ball, henergy_uStar⟩ :=
    exists_radialProfile_strict_interval hn hp1 hp_top hΩ u hu_nn hpos_vol hM_pos hflat
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω p))
  let S : Set ℝ :=
    {r ∈ Ioo rM Rpos | ∃ c₀ : EuclideanSpace ℝ (Fin n), {x | v r < f x} =ᵐ[volume] Metric.ball c₀ r}
  have hS_dense : ∀ ρ₁ ρ₂ : ℝ, rM ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ Rpos → ∃ r ∈ Ioo ρ₁ ρ₂, r ∈ S :=
    fun ρ₁ ρ₂ hρ₁ hρ₁₂ hρ₂ ↦
      exists_mem_Ioo_ae_eq_ball_of_polyaSzego_eq hn hp1 hp_top hΩ u hu_nn heq hrM_nn hv_cont
        hv_strictAnti (fun r hr ↦ (hv_Ioo_bounds r hr).1) huStar_ball hρ₁ hρ₁₂ hρ₂
  obtain ⟨c, hc_lip, hu_ball⟩ :=
    exists_lipschitz_center_curve_of_dense_balls (S := S) hn0 hrM_nn hv_anti (fun _ hr ↦ hr.1)
      (fun _ hr ↦ hr.2) hS_dense
  exact ⟨rM, Rpos, v, g', c, hrM_nn, hrM_lt, hRpos_le, hv_cont,
    hv_anti.mono (fun _ hr ↦ hrM_nn.trans_lt hr.1), hv_Ioo_bounds, hv_surj,
    hderiv_neg, hpow_int_Ioo, hc_lip, hu_ball, huStar_ball, (heq.trans henergy_uStar).le⟩

/-! ### Section 5: Countable Rational Superlevel Reconstruction -/

/-- **Countable rational superlevel reconstruction**: if the superlevel sets of `u ≥ 0` on `Ω`
agree a.e. with balls `B(c₀, r)` of constant center `c₀`, matching the origin-centered balls
`B(0, r)` of `u*` across a dense family of values `v(r)` exhausting `(0, essSup u)`, then the
zero extension of `u` agrees a.e. with the `c₀`-translate of the zero extension of `u*`. -/
theorem indicator_ae_eq_schwarzSymmetrization_of_const_center {n : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    {rM Rpos : ℝ} {v : ℝ → ℝ} {c₀ : EuclideanSpace ℝ (Fin n)}
    (hsurj : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t <
        essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      ∃ r ∈ Ioo rM Rpos, v r = t)
    (hu_ball : ∀ r ∈ Ioo rM Rpos,
      {x : EuclideanSpace ℝ (Fin n) |
        v r < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₀ r)
    (huStar_ball : ∀ r ∈ Ioo rM Rpos,
      {x : EuclideanSpace ℝ (Fin n) |
        v r < (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p)) x} =ᵐ[volume]
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :
    ∀ᵐ x ∂volume,
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω p)) x =
      (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p)) (x + (-c₀)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let f : E → ℝ := (Ω : Set E).indicator (W1p.value (u : W1p volume Ω p))
  let g₀ : E → ℝ := (Ωs : Set E).indicator (W1p.value (uStar : W1p volume Ωs p))
  let g : E → ℝ := fun x ↦ g₀ (x + (-c₀))
  let M := essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
    (volume.restrict (Ω : Set E))
  have hmp : MeasurePreserving (fun x : E ↦ x + (-c₀)) volume volume :=
    measurePreserving_add_right volume (-c₀)
  have hf_nn : ∀ᵐ x : E ∂volume, 0 ≤ f x := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hu_nn] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simpa [f, hxΩ] using hx hxΩ
    · simp [f, hxΩ]
  have hg₀_nn : ∀ᵐ y : E ∂volume, 0 ≤ g₀ y := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs p) := by
      simpa [Ωs, coe_symmetrizedBallOpens] using
        W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    filter_upwards [(ae_restrict_iff' Ωs.isOpen.measurableSet).1 hnn] with y hy
    by_cases hyΩ : y ∈ (Ωs : Set E)
    · simpa [g₀, hyΩ] using hy hyΩ
    · simp [g₀, hyΩ]
  have hg_nn : ∀ᵐ x : E ∂volume, 0 ≤ g x :=
    hmp.quasiMeasurePreserving.ae hg₀_nn
  have hrat_ae : ∀ q : ℚ, 0 < q →
      ∀ᵐ x : E ∂volume, ((q : ℝ) < f x ↔ (q : ℝ) < g x) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    suffices hset : {x : E | (q : ℝ) < f x} =ᵐ[volume] {x : E | (q : ℝ) < g x} by
      filter_upwards [hset] with x hx
      exact hx
    by_cases hqM : ENNReal.ofReal (q : ℝ) < M
    · obtain ⟨r, hr, hvr⟩ := hsurj (q : ℝ) hq_pos hqM
      have hf_eq : {x : E | (q : ℝ) < f x} =ᵐ[volume] Metric.ball c₀ r := by
        simpa [f, hvr] using hu_ball r hr
      have hg_eq : {x : E | (q : ℝ) < g x} =ᵐ[volume] Metric.ball c₀ r := by
        have hpre : {x : E | (q : ℝ) < g x} =
            (fun x : E ↦ x + (-c₀)) ⁻¹' {y : E | v r < g₀ y} := by
          ext x; simp [g, hvr]
        have hball_pre : (fun x : E ↦ x + (-c₀)) ⁻¹' Metric.ball (0 : E) r = Metric.ball c₀ r := by
          ext x
          simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
        rw [hpre, ← hball_pre]
        exact hmp.quasiMeasurePreserving.preimage_ae_eq (huStar_ball r hr)
      exact hf_eq.trans hg_eq.symm
    · push Not at hqM
      have hf_null : volume {x : E | (q : ℝ) < f x} = 0 := by
        rw [setOf_lt_indicator_eq hq_pos]
        have hae : ∀ᵐ y ∂volume.restrict (Ω : Set E),
            ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y) ≤ M := ae_le_essSup
        rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff] at hae
        refine measure_mono_null (fun x hx ↦ ?_) hae
        simp only [not_imp, not_le]
        refine ⟨hx.1, hqM.trans_lt ?_⟩
        exact (ENNReal.ofReal_lt_ofReal_iff (hq_pos.trans hx.2)).2 hx.2
      have hg_null : volume {x : E | (q : ℝ) < g x} = 0 := by
        have hvol₀ : volume {y : E | (q : ℝ) < g₀ y} = 0 := by
          rw [setOf_lt_indicator_eq hq_pos,
            ← measure_superlevel_schwarzSymmetrization_eq hp1 hp_top hΩ u hu_nn hq_pos.le,
            ← setOf_lt_indicator_eq hq_pos]
          exact hf_null
        have hpre : {x : E | (q : ℝ) < g x} =
            (fun x : E ↦ x + (-c₀)) ⁻¹' {y : E | (q : ℝ) < g₀ y} := rfl
        rw [hpre]
        exact hmp.quasiMeasurePreserving.preimage_null hvol₀
      exact (ae_eq_empty.2 hf_null).trans (ae_eq_empty.2 hg_null).symm
  have hall_q : ∀ᵐ x : E ∂volume,
      ∀ q : {q : ℚ // 0 < q}, ((q.1 : ℝ) < f x ↔ (q.1 : ℝ) < g x) :=
    ae_all_iff.2 fun q ↦ hrat_ae q.1 q.2
  filter_upwards [hf_nn, hg_nn, hall_q] with x hfx hgx hq_iff
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_pos : (0 : ℚ) < q := by
      exact_mod_cast hgx.trans_lt hq1
    exact ((hq_iff ⟨q, hq_pos⟩).1 hq2).not_ge hq1.le
  · by_contra hlt
    push Not at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_pos : (0 : ℚ) < q := by
      exact_mod_cast hfx.trans_lt hq1
    exact ((hq_iff ⟨q, hq_pos⟩).2 hq2).not_ge hq1.le

end PaperLib.SobolevSymmetrization

end
