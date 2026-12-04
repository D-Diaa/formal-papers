module

public import PaperLib.Analysis.FractionalSobolev.HyperplaneAntisymmetric
public import PaperLib.Analysis.FractionalSobolev.PointwiseC11
public import PaperLib.Analysis.FractionalSobolev.Torsion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Kneser Collar Volume Bound, Ball Torsion Barrier, and Quantitative Nonlocal Hopf Lemmas

This module provides the analytical building blocks for the quantitative stability of the nonlocal
parallel-surface torsion problem (`(-Δ)^s u = 1` in `Ω = G + B_R(0)`, `0 < s < 1`, `n ≥ 1`):

1. **Kneser collar volume bound** (`PaperLib.FractionalSobolev.volume_add_ball_le_rpow_mul`,
   `PaperLib.FractionalSobolev.volume_add_ball_sdiff_le`): via the nearest-point contraction to
   `closure G` and `n`-dimensional Hausdorff measure scaling (`Kneser 1955`).
2. **Pointwise minimum principle & ball torsion lower bound**
   (`PaperLib.FractionalSobolev.nonneg_of_fracLaplacianPointwise_nonneg`,
   `PaperLib.FractionalSobolev.ball_torsion_lower_bound`,
   `PaperLib.FractionalSobolev.parallel_interior_lower_bound`).
3. **Smooth compactly supported `C³` antisymmetric barriers and linear-in-distance `(-Δ)^s` bounds**
   (`PaperLib.FractionalSobolev.nearBarrier`, `PaperLib.FractionalSobolev.farBarrier`,
   `PaperLib.FractionalSobolev.exists_nearBarrier_fracLap_bound`,
   `PaperLib.FractionalSobolev.exists_farBarrier_fracLap_bound`).
4. **Quantitative antisymmetric nonlocal Hopf lower bound**
   (`PaperLib.FractionalSobolev.antisymm_hopf_lower_bound`).

## Main declarations

* `PaperLib.FractionalSobolev.volume_add_ball_le_rpow_mul`
* `PaperLib.FractionalSobolev.volume_add_ball_sdiff_le`
* `PaperLib.FractionalSobolev.nonneg_of_fracLaplacianPointwise_nonneg`
* `PaperLib.FractionalSobolev.ball_torsion_lower_bound`
* `PaperLib.FractionalSobolev.parallel_interior_lower_bound`
* `PaperLib.FractionalSobolev.unitBump4`
* `PaperLib.FractionalSobolev.scaledBump4`
* `PaperLib.FractionalSobolev.nearBarrier`
* `PaperLib.FractionalSobolev.farBarrier`
* `PaperLib.FractionalSobolev.exists_nearBarrier_fracLap_bound`
* `PaperLib.FractionalSobolev.exists_farBarrier_fracLap_bound`
* `PaperLib.FractionalSobolev.antisymm_hopf_lower_bound`

## References

* G. Ciraolo, S. Dipierro, G. Poggesi, L. Pollastro, and E. Valdinoci, *Symmetry and quantitative
  stability for the parallel surface fractional torsion problem*, Trans. Amer. Math. Soc. **376**
  (2023), no. 5, 3515–3540, https://doi.org/10.1090/tran/8813.
* M. Kneser, *Über den Rand von Parallelkörpern*, Math. Nachr. **13** (1955), 251–258.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev Topology
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped NNReal ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.FractionalSobolev

section KneserCollar

/-- **Kneser parallel-body volume scaling bound**: for any nonempty bounded open set `G ⊆ ℝⁿ` and
`0 < r₁ ≤ r₂`, the parallel neighborhoods `G + B_r(0)` satisfy
`vol(G + B_{r₂}(0)) ≤ (r₂ / r₁)^n * vol(G + B_{r₁}(0))`. -/
theorem volume_add_ball_le_rpow_mul {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    volume.real (G + ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ≤
      (r₂ / r₁) ^ n * volume.real (G + ball (0 : EuclideanSpace ℝ (Fin n)) r₁) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  set U₁ : Set (EuclideanSpace ℝ (Fin n)) := G + ball (0 : EuclideanSpace ℝ (Fin n)) r₁
  set U₂ : Set (EuclideanSpace ℝ (Fin n)) := G + ball (0 : EuclideanSpace ℝ (Fin n)) r₂
  have hcl_cpt : IsCompact (closure G) := hG_bdd.isCompact_closure
  have hcl_ne : (closure G).Nonempty := hG_ne.closure
  have hex_proj : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ p ∈ closure G, ∀ y ∈ closure G, ‖x - p‖ ≤ ‖x - y‖ := fun x ↦ by
    obtain ⟨p, hp, hmin⟩ := hcl_cpt.exists_isMinOn hcl_ne
      ((continuous_const.sub continuous_id).norm.continuousOn)
    exact ⟨p, hp, fun y hy ↦ hmin hy⟩
  choose p hp_mem hp_min using hex_proj
  set t : ℝ := r₁ / r₂
  have ht_pos : 0 < t := div_pos hr₁ hr₂
  have ht_le : t ≤ 1 := (div_le_one hr₂).mpr hr₁₂
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ p x + t • (x - p x)
  have hΦ_maps : MapsTo Φ U₂ U₁ := by
    intro x hx
    rcases Set.mem_add.mp hx with ⟨g, hgG, b, hb, rfl⟩
    have hdist_le : ‖g + b - p (g + b)‖ < r₂ := by
      calc ‖g + b - p (g + b)‖ ≤ ‖g + b - g‖ := hp_min (g + b) g (subset_closure hgG)
        _ = ‖b‖ := by rw [add_sub_cancel_left]
        _ < r₂ := by simpa [mem_ball_zero_iff] using hb
    have hΦp : ‖Φ (g + b) - p (g + b)‖ < r₁ := by
      dsimp only [Φ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖g + b - p (g + b)‖ < t * r₂ := mul_lt_mul_of_pos_left hdist_le ht_pos
        _ = r₁ := div_mul_cancel₀ r₁ hr₂.ne'
    obtain ⟨g', hg'G, hg'dist⟩ := Metric.mem_closure_iff.mp (hp_mem (g + b))
      (r₁ - ‖Φ (g + b) - p (g + b)‖) (sub_pos.mpr hΦp)
    refine Set.mem_add.mpr ⟨g', hg'G, Φ (g + b) - g', ?_, add_sub_cancel g' (Φ (g + b))⟩
    rw [mem_ball_zero_iff]
    calc ‖Φ (g + b) - g'‖
        = ‖(Φ (g + b) - p (g + b)) + (p (g + b) - g')‖ := by abel_nf
      _ ≤ ‖Φ (g + b) - p (g + b)‖ + ‖p (g + b) - g'‖ := norm_add_le _ _
      _ < ‖Φ (g + b) - p (g + b)‖ + (r₁ - ‖Φ (g + b) - p (g + b)‖) := by
          rw [dist_eq_norm] at hg'dist; linarith
      _ = r₁ := by ring
  have hΦ_exp : ∀ x y : EuclideanSpace ℝ (Fin n), t * ‖x - y‖ ≤ ‖Φ x - Φ y‖ := by
    intro x y
    set u := x - p x
    set v := y - p y
    set w := p x - p y
    have h1 : ‖u‖ ^ 2 ≤ ‖u + w‖ ^ 2 := by
      have hle := hp_min x (p y) (hp_mem y)
      have hxw : x - p y = u + w := by dsimp only [u, w]; abel
      rw [hxw] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h2 : ‖v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
      have hle := hp_min y (p x) (hp_mem x)
      have hyw : y - p x = v - w := by dsimp only [v, w]; abel
      rw [hyw] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hwu : -(‖w‖ ^ 2) ≤ 2 * ⟪w, u⟫ := by
      have heq := norm_add_sq_real u w
      rw [heq, real_inner_comm] at h1; linarith
    have hwv : -(‖w‖ ^ 2) ≤ -(2 * ⟪w, v⟫) := by
      have heq := norm_sub_sq_real v w
      rw [heq, real_inner_comm] at h2; linarith
    have hxy : x - y = w + (u - v) := by dsimp only [u, v, w]; abel
    have hΦxy : Φ x - Φ y = w + t • (u - v) := by
      dsimp only [Φ, u, v, w]; simp only [smul_sub]; abel
    have hdiff : 0 ≤ ‖Φ x - Φ y‖ ^ 2 - (t * ‖x - y‖) ^ 2 := by
      rw [hΦxy, hxy, mul_pow, norm_add_sq_real w (t • (u - v)), norm_add_sq_real w (u - v),
        norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        real_inner_smul_right, inner_sub_right w u v]
      have hcalc : (‖w‖ ^ 2 + 2 * (t * (⟪w, u⟫ - ⟪w, v⟫)) + t ^ 2 * ‖u - v‖ ^ 2) -
          t ^ 2 * (‖w‖ ^ 2 + 2 * (⟪w, u⟫ - ⟪w, v⟫) + ‖u - v‖ ^ 2) =
          (1 - t) * ((1 + t) * ‖w‖ ^ 2 + t * (2 * ⟪w, u⟫ + -(2 * ⟪w, v⟫))) := by ring
      rw [hcalc]
      have hbr : (1 - t) * ‖w‖ ^ 2 ≤ (1 + t) * ‖w‖ ^ 2 + t * (2 * ⟪w, u⟫ + -(2 * ⟪w, v⟫)) := by
        nlinarith [hwu, hwv, ht_pos]
      have hnn : 0 ≤ (1 - t) * ((1 - t) * ‖w‖ ^ 2) := by
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
        positivity
      nlinarith [sub_nonneg.mpr ht_le]
    nlinarith [norm_nonneg (Φ x - Φ y), norm_nonneg (x - y), ht_pos]
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
    have h0 := hΦ_exp x y
    rw [hxy, sub_self, norm_zero] at h0
    have hn : ‖x - y‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 ht_pos) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := Function.invFun Φ
  have hΨΦ : ∀ x, Ψ (Φ x) = x := Function.leftInverse_invFun hΦ_inj
  have hΨ_img : Ψ '' (Φ '' U₂) = U₂ := by
    rw [← Set.image_comp]; simp [hΨΦ]
  let K : ℝ≥0 := ⟨r₂ / r₁, (div_pos hr₂ hr₁).le⟩
  have hΨ_lip : LipschitzOnWith K Ψ (Φ '' U₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rcases ha with ⟨x, _, rfl⟩
    rcases hb with ⟨y, _, rfl⟩
    rw [hΨΦ, hΨΦ, dist_eq_norm, dist_eq_norm]
    have h1 := hΦ_exp x y
    change ‖x - y‖ ≤ (r₂ / r₁) * ‖Φ x - Φ y‖
    have htinv : t⁻¹ = r₂ / r₁ := inv_div r₁ r₂
    rw [← htinv, ← div_eq_inv_mul, le_div_iff₀ ht_pos, mul_comm]
    exact h1
  have hH_le : μH[(n : ℝ)] U₂ ≤ (K : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] U₁ := by
    calc μH[(n : ℝ)] U₂
        = μH[(n : ℝ)] (Ψ '' (Φ '' U₂)) := by rw [hΨ_img]
      _ ≤ (K : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] (Φ '' U₂) :=
          hΨ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg n)
      _ ≤ (K : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] U₁ := by
          gcongr; exact hΦ_maps.image_subset
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hhaar : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
    have h := isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin n))
    rwa [hfin] at h
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := μH[(n : ℝ)]
  have heq_meas : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  set c : ℝ≥0 := Measure.addHaarScalarFactor μ volume
  have hc_pos : (c : ℝ≥0∞) ≠ 0 := by
    intro hc0
    have hc0' : c = 0 := ENNReal.coe_eq_zero.mp hc0
    have h0 : μ = 0 := by rw [heq_meas, hc0', zero_smul]
    exact hhaar.toIsOpenPosMeasure.open_pos _ isOpen_univ univ_nonempty (by simp [μ, h0])
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  change μ U₂ ≤ (K : ℝ≥0∞) ^ (n : ℝ) * μ U₁ at hH_le
  rw [heq_meas, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, mul_left_comm] at hH_le
  have hvol_le : volume U₂ ≤ (K : ℝ≥0∞) ^ (n : ℝ) * volume U₁ :=
    (ENNReal.mul_le_mul_iff_right hc_pos hc_top).mp hH_le
  have hU₁_fin : volume U₁ ≠ ⊤ := (hG_bdd.add isBounded_ball).measure_lt_top.ne
  have hK_fin : (K : ℝ≥0∞) ^ (n : ℝ) ≠ ⊤ := by
    rw [ENNReal.rpow_natCast]
    exact ENNReal.pow_ne_top ENNReal.coe_ne_top
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hK_fin hU₁_fin) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.rpow_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal] at htoReal
  exact htoReal

/-- **Kneser collar volume difference bound**: for nonempty bounded open `G ⊆ ℝⁿ` and `0 < ρ < R`,
`vol((G + B_R(0)) \ (G + B_{R - ρ}(0))) ≤ (n / R) * vol(G + B_R(0)) * ρ`. -/
theorem volume_add_ball_sdiff_le {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) {R ρ : ℝ} (hρ₀ : 0 < ρ) (hρR : ρ < R) :
    volume.real ((G + ball (0 : EuclideanSpace ℝ (Fin n)) R) \
        (G + ball (0 : EuclideanSpace ℝ (Fin n)) (R - ρ))) ≤
      ((n : ℝ) / R) * volume.real (G + ball (0 : EuclideanSpace ℝ (Fin n)) R) * ρ := by
  have hR : 0 < R := lt_trans hρ₀ hρR
  have hr₁ : 0 < R - ρ := sub_pos.mpr hρR
  set U₁ : Set (EuclideanSpace ℝ (Fin n)) := G + ball (0 : EuclideanSpace ℝ (Fin n)) (R - ρ)
  set U₂ : Set (EuclideanSpace ℝ (Fin n)) := G + ball (0 : EuclideanSpace ℝ (Fin n)) R
  have hsub : U₁ ⊆ U₂ := Set.add_subset_add_left (ball_subset_ball (by linarith))
  have hU₁_meas : MeasurableSet U₁ := (hG_open.add_right).measurableSet
  have hU₂_fin : volume U₂ ≠ ⊤ := (hG_bdd.add isBounded_ball).measure_lt_top.ne
  have hsdiff : volume.real (U₂ \ U₁) = volume.real U₂ - volume.real U₁ :=
    measureReal_sdiff hsub hU₁_meas hU₂_fin
  have hkneser := volume_add_ball_le_rpow_mul hG_ne hG_bdd hr₁ (by linarith : R - ρ ≤ R)
  have hmul : ((R - ρ) / R) ^ n * volume.real U₂ ≤ volume.real U₁ := by
    have hpow : ((R - ρ) / R) ^ n * (R / (R - ρ)) ^ n = 1 := by
      rw [← mul_pow, show (R - ρ) / R * (R / (R - ρ)) = 1 by field_simp [hR.ne', hr₁.ne'],
        one_pow]
    have h1 := mul_le_mul_of_nonneg_left hkneser (pow_nonneg (div_pos hr₁ hR).le n)
    rw [← mul_assoc, hpow, one_mul] at h1
    exact h1
  have hbern : 1 - (n : ℝ) * (ρ / R) ≤ (1 - ρ / R) ^ n := by
    have hle : (-2 : ℝ) ≤ -(ρ / R) := by
      have : ρ / R ≤ 1 := (div_le_one hR).mpr hρR.le
      linarith
    have hb := one_add_mul_le_pow hle n
    rw [show 1 + (-(ρ / R)) = 1 - ρ / R by ring,
      show 1 + (n : ℝ) * (-(ρ / R)) = 1 - (n : ℝ) * (ρ / R) by ring] at hb
    exact hb
  have hratio : (R - ρ) / R = 1 - ρ / R := by field_simp [hR.ne']
  rw [hratio] at hmul
  have hvol_nn : 0 ≤ volume.real U₂ := ENNReal.toReal_nonneg
  have hsub_le : (1 - (n : ℝ) * (ρ / R)) * volume.real U₂ ≤ volume.real U₁ :=
    le_trans (mul_le_mul_of_nonneg_right hbern hvol_nn) hmul
  rw [hsdiff]
  have hring : ((n : ℝ) / R) * volume.real U₂ * ρ = (n : ℝ) * (ρ / R) * volume.real U₂ := by ring
  linarith

end KneserCollar

section MinimumPrincipleAndTorsion

/-- Every continuous function vanishing outside a bounded set belongs to `MemWeightedLs s`. -/
theorem memWeightedLs_of_continuous_zero_outside_bounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs₀ : 0 < s) {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) {u : E → ℝ}
    (hu_cont : Continuous u) (hu_ext : ∀ x ∉ Ω, u x = 0) :
    MemWeightedLs s u := by
  obtain ⟨M, hM⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hu_cont.continuousOn
  refine MemWeightedLs.of_bounded hs₀ hu_cont.aestronglyMeasurable (C := max M 0)
    (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · have h1 : |u x| ≤ M := by simpa [Real.norm_eq_abs] using hM x (subset_closure hx)
    exact h1.trans (le_max_left M 0)
  · rw [hu_ext x hx, abs_zero]; exact le_max_right M 0

/-- **Pointwise minimum principle for `(-Δ)^s`** on a bounded set `U ⊆ ℝⁿ` (`n ≥ 1`,
`0 < s < 1`): if `w` is continuous on `ℝⁿ`, locally `C^{1,1}` on `U`, in `L_s`, nonnegative on
`Uᶜ`, and `(-Δ)^s w ≥ 0` on `U`, then `w ≥ 0` everywhere. -/
theorem nonneg_of_fracLaplacianPointwise_nonneg {n : ℕ} [NeZero n] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_bdd : Bornology.IsBounded U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : Continuous w)
    (hw_c11 : IsLocC11On w U) (hw_ls : MemWeightedLs s w)
    (hw_ext : ∀ x ∉ U, 0 ≤ w x)
    (hw_lap : ∀ x ∈ U, 0 ≤ fracLaplacianPointwise s w x) :
    ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ w x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x₁, hx₁_neg⟩ := hneg
  have hx₁U : x₁ ∈ U := by_contra fun hnot ↦ not_lt.mpr (hw_ext x₁ hnot) hx₁_neg
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hU_bdd.isCompact_closure.exists_isMinOn
    ⟨x₁, subset_closure hx₁U⟩ hw_cont.continuousOn
  have hx₀_neg : w x₀ < 0 := lt_of_le_of_lt (hx₀_min (subset_closure hx₁U)) hx₁_neg
  have hx₀U : x₀ ∈ U := by_contra fun hnot ↦ not_lt.mpr (hw_ext x₀ hnot) hx₀_neg
  have hglobal_min : ∀ y : EuclideanSpace ℝ (Fin n), w x₀ ≤ w y := fun y ↦ by
    by_cases hy : y ∈ U
    · exact hx₀_min (subset_closure hy)
    · exact hx₀_neg.le.trans (hw_ext y hy)
  have hlap_le : fracLaplacianPointwise s w x₀ ≤ 0 :=
    fracLaplacianPointwise_nonpos_of_le hs₀ hs₁ hglobal_min
  have hlap_eq : fracLaplacianPointwise s w x₀ = 0 :=
    le_antisymm hlap_le (hw_lap x₀ hx₀U)
  have hint := integrable_second_diff_of_isLocC11On hs₀ hs₁ hw_c11 hw_ls hx₀U
  have hae := ae_eq_of_fracLaplacianPointwise_eq_zero_of_le hs₀ hs₁ hint hglobal_min hlap_eq
  obtain ⟨R, hUR⟩ := hU_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let z : EuclideanSpace ℝ (Fin n) := (max R 0 + 2) • EuclideanSpace.single 0 1
  have hball_compl : ball z 1 ⊆ Uᶜ := fun y hy hyU ↦ by
    have hyR : ‖y‖ < R := by simpa [mem_ball_zero_iff] using hUR hyU
    have hyz : ‖y - z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
    have hz_norm : ‖z‖ = max R 0 + 2 := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single,
        Real.norm_eq_abs, abs_one, mul_one]
    have htri := norm_sub_norm_le z y
    rw [norm_sub_rev] at htri
    linarith [le_max_left R 0]
  have hpos_meas : (0 : ℝ≥0∞) < volume (ball z 1) := measure_ball_pos volume z zero_lt_one
  have hae_neg : ∀ᵐ y ∂(volume.restrict (ball z 1)), w y = w x₀ := ae_restrict_of_ae hae
  have hae_nn : ∀ᵐ y ∂(volume.restrict (ball z 1)), 0 ≤ w y :=
    (ae_restrict_iff' isOpen_ball.measurableSet).mpr
      (.of_forall fun y hy ↦ hw_ext y (hball_compl hy))
  have hne_bot : (ae (volume.restrict (ball z 1))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact hpos_meas.ne'
  obtain ⟨y, hy_eq, hy_nn⟩ := (hae_neg.and hae_nn).exists
  linarith

/-- **Ball torsion comparison lower bound**: if `ball z R ⊆ Ω` and `u` solves `(-Δ)^s u = 1` in
`Ω` with `u > 0` in `Ω` and `u = 0` outside `Ω`, then
`(ballTorsionConst n s)⁻¹ * (max (R² - ‖x - z‖²) 0)^s ≤ u x` everywhere. -/
theorem ball_torsion_lower_bound {n : ℕ} (hn : 1 ≤ n) {s R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {z : EuclideanSpace ℝ (Fin n)} (hball : ball z R ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_ext : ∀ x ∉ Ω, u x = 0)
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hu_lap : ∀ x ∈ Ω, fracLaplacianPointwise s u x = 1) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      (MeasureTheory.ballTorsionConst n s)⁻¹ * (max (R ^ 2 - ‖x - z‖ ^ 2) 0) ^ s ≤ u x := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
    simp at this
  have hc_pos : 0 < MeasureTheory.ballTorsionConst n s :=
    MeasureTheory.ballTorsionConst_pos hn hs₀ hs₁
  let b : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (MeasureTheory.ballTorsionConst n s)⁻¹ * (max (R ^ 2 - ‖x - z‖ ^ 2) 0) ^ s
  have hrel : b = fun y ↦ ((MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ (2 * s)) *
      MeasureTheory.ballTorsion s (R⁻¹ • (y - z)) := by
    ext y
    dsimp only [b]
    rw [MeasureTheory.ballTorsion_def]
    have h1 : 1 - ‖R⁻¹ • (y - z)‖ ^ 2 = R ^ (-2 : ℝ) * (R ^ 2 - ‖y - z‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow,
        Real.rpow_neg hR.le, Real.rpow_two]
      field_simp [hR.ne']
    have hmax : max (1 - ‖R⁻¹ • (y - z)‖ ^ 2) 0 =
        R ^ (-2 : ℝ) * max (R ^ 2 - ‖y - z‖ ^ 2) 0 := by
      rw [h1, mul_max_of_nonneg _ _ (by positivity), mul_zero]
    rw [hmax, Real.mul_rpow (by positivity) (le_max_right _ _),
      ← Real.rpow_mul hR.le, mul_assoc]
    have hexp : R ^ (2 * s) * (R ^ ((-2 : ℝ) * s) * (max (R ^ 2 - ‖y - z‖ ^ 2) 0) ^ s) =
        (max (R ^ 2 - ‖y - z‖ ^ 2) 0) ^ s := by
      rw [← mul_assoc, ← Real.rpow_add hR, show 2 * s + (-2 : ℝ) * s = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [hexp]
  have hb_cont : Continuous b := by
    rw [hrel]
    exact continuous_const.mul ((MeasureTheory.continuous_ballTorsion hs₀.le).comp
      ((continuous_id.sub continuous_const).const_smul R⁻¹))
  have hb_ext : ∀ x ∉ ball z R, b x = 0 := fun x hx ↦ by
    rw [mem_ball_iff_norm, not_lt] at hx
    have hsq : R ^ 2 ≤ ‖x - z‖ ^ 2 :=
      pow_le_pow_left₀ hR.le hx 2
    dsimp only [b]
    rw [max_eq_right (by linarith), Real.zero_rpow hs₀.ne', mul_zero]
  have hb_cd : ContDiffOn ℝ 2 b (ball z R) := by
    have hcd_raw : ContDiffOn ℝ 2
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (MeasureTheory.ballTorsionConst n s)⁻¹ * (R ^ 2 - ‖x - z‖ ^ 2) ^ s) (ball z R) := by
      refine contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne ?_ fun x hx ↦ ?_)
      · have hsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - z‖ ^ 2) :=
          (contDiff_id.sub contDiff_const).norm_sq ℝ
        exact contDiffOn_const.sub hsq.contDiffOn
      · rw [mem_ball_iff_norm] at hx
        have hlt : ‖x - z‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
        linarith
    refine hcd_raw.congr fun x hx ↦ ?_
    rw [mem_ball_iff_norm] at hx
    have hlt : ‖x - z‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
    dsimp only [b]
    rw [max_eq_left (by linarith)]
  have hb_lap : ∀ x ∈ ball z R, fracLaplacianPointwise s b x = 1 := fun x hx ↦ by
    rw [hrel, fracLaplacianPointwise_const_mul]
    have hres := MeasureTheory.fracLaplacianPointwise_ballTorsion_rescaled hs₀ hs₁ hR z hx
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    rw [hres, hfin]
    have hRpow : R ^ (2 * s) * R ^ (-(2 * s)) = 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    calc (MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ (2 * s) *
          (R ^ (-2 * s) * MeasureTheory.ballTorsionConst n s)
        = ((MeasureTheory.ballTorsionConst n s)⁻¹ * MeasureTheory.ballTorsionConst n s) *
          (R ^ (2 * s) * R ^ (-(2 * s))) := by
            rw [show (-2 : ℝ) * s = -(2 * s) by ring]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hc_pos.ne', hRpow, one_mul]
  have hu_c11 : IsLocC11On u (ball z R) :=
    (IsLocC11On.of_contDiffOn_two hΩ_open hu_cd).mono isOpen_ball hball
  have hb_c11 : IsLocC11On b (ball z R) := IsLocC11On.of_contDiffOn_two isOpen_ball hb_cd
  have hu_ls : MemWeightedLs s u :=
    memWeightedLs_of_continuous_zero_outside_bounded hs₀ hΩ_bdd hu_cont hu_ext
  have hb_ls : MemWeightedLs s b :=
    memWeightedLs_of_continuous_zero_outside_bounded hs₀ isBounded_ball hb_cont hb_ext
  have hw_nn : ∀ x, 0 ≤ (u - b) x :=
    nonneg_of_fracLaplacianPointwise_nonneg hs₀ hs₁ isBounded_ball
      (hu_cont.sub hb_cont) (hu_c11.sub hb_c11) (hu_ls.sub hb_ls)
      (fun x hx ↦ by
        simp only [Pi.sub_apply, hb_ext x hx, sub_zero]
        by_cases hxΩ : x ∈ Ω
        · exact (hu_pos x hxΩ).le
        · rw [hu_ext x hxΩ])
      (fun x hx ↦ by
        rw [fracLaplacianPointwise_sub
          (integrable_second_diff_of_isLocC11On hs₀ hs₁ hu_c11 hu_ls hx)
          (integrable_second_diff_of_isLocC11On hs₀ hs₁ hb_c11 hb_ls hx),
          hu_lap x (hball hx), hb_lap x hx, sub_self])
  intro x
  have h := hw_nn x
  simp only [Pi.sub_apply] at h
  linarith

/-- **Uniform interior torsion lower bound on `G + B_{R - ρ}(0)`**: for `0 < ρ < R`, every
`x ∈ G + ball 0 (R - ρ)` satisfies `u x ≥ (ballTorsionConst n s)⁻¹ * R ^ s * ρ ^ s`. -/
theorem parallel_interior_lower_bound {n : ℕ} (hn : 1 ≤ n) {s R ρ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hρ₀ : 0 < ρ) (hρR : ρ < R)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    (hG_bdd : Bornology.IsBounded G)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hu_cd : ContDiffOn ℝ 2 u (G + ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hu_ext : ∀ x ∉ G + ball (0 : EuclideanSpace ℝ (Fin n)) R, u x = 0)
    (hu_pos : ∀ x ∈ G + ball (0 : EuclideanSpace ℝ (Fin n)) R, 0 < u x)
    (hu_lap : ∀ x ∈ G + ball (0 : EuclideanSpace ℝ (Fin n)) R,
      fracLaplacianPointwise s u x = 1) :
    ∀ x ∈ G + ball (0 : EuclideanSpace ℝ (Fin n)) (R - ρ),
      (MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ s * ρ ^ s ≤ u x := by
  have hR : 0 < R := lt_trans hρ₀ hρR
  intro x hx
  rcases Set.mem_add.mp hx with ⟨g, hgG, b, hb, rfl⟩
  have hball_sub : ball g R ⊆ G + ball (0 : EuclideanSpace ℝ (Fin n)) R := fun y hy ↦ by
    refine Set.mem_add.mpr ⟨g, hgG, y - g, ?_, add_sub_cancel g y⟩
    rw [mem_ball_zero_iff]
    rwa [mem_ball, dist_eq_norm] at hy
  have hcmp := ball_torsion_lower_bound hn hs₀ hs₁ hR hG_open.add_right
    (hG_bdd.add isBounded_ball) hball_sub hu_cont hu_cd hu_ext hu_pos hu_lap (g + b)
  rw [add_sub_cancel_left] at hcmp
  rw [mem_ball_zero_iff] at hb
  have hsq : R * ρ ≤ R ^ 2 - ‖b‖ ^ 2 := by
    have hb2 : ‖b‖ ^ 2 ≤ (R - ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb.le 2
    nlinarith [sq_nonneg ρ]
  have hc_pos : 0 < MeasureTheory.ballTorsionConst n s :=
    MeasureTheory.ballTorsionConst_pos hn hs₀ hs₁
  calc (MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ s * ρ ^ s
      = (MeasureTheory.ballTorsionConst n s)⁻¹ * (R * ρ) ^ s := by
          rw [Real.mul_rpow hR.le hρ₀.le, mul_assoc]
    _ ≤ (MeasureTheory.ballTorsionConst n s)⁻¹ * (max (R ^ 2 - ‖b‖ ^ 2) 0) ^ s := by
          gcongr
          exact hsq.trans (le_max_left _ _)
    _ ≤ u (g + b) := hcmp

end MinimumPrincipleAndTorsion

section SmoothBarriers

/-- Fourth-power positive part `t ↦ (max t 0)^4`, which is globally `C³` on `ℝ`. -/
def posPartPow4 (t : ℝ) : ℝ := (max t 0) ^ 4

private lemma hasDerivAt_posPartPow_succ (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ (k + 1)) ((k + 1 : ℝ) * (max t 0) ^ k) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ (max x 0) ^ (k + 1)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      rw [max_eq_right hx.le, zero_pow (Nat.succ_ne_zero k)]
    rw [max_eq_right hlt.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hdom : ∀ x : ℝ, x ≠ 0 →
        ‖x⁻¹ • ((max (0 + x) 0) ^ (k + 1) - (max (0 : ℝ) 0) ^ (k + 1))‖ ≤ |x| ^ k := fun x hx ↦ by
      rw [zero_add, max_self, zero_pow (Nat.succ_ne_zero k), sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
      have hmax : |max x 0| ≤ |x| := by
        rcases le_total x 0 with hle | hle
        · rw [max_eq_right hle, abs_zero]; exact abs_nonneg x
        · rw [max_eq_left hle]
      calc |x|⁻¹ * |max x 0| ^ (k + 1)
          ≤ |x|⁻¹ * |x| ^ (k + 1) := by gcongr
        _ = |x| ^ k := by
            rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hx).ne', one_mul]
    have hzero : Tendsto (fun x : ℝ ↦ |x| ^ k) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ |x| ^ k) := continuous_abs.pow k
      have h0 := hc.tendsto 0
      rw [abs_zero, zero_pow (by omega)] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hdom x hx
  · have hev : (fun x : ℝ ↦ (max x 0) ^ (k + 1)) =ᶠ[𝓝 t] fun x : ℝ ↦ x ^ (k + 1) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      rw [max_eq_left hx.le]
    rw [max_eq_left hgt.le]
    simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (k + 1) t).congr_of_eventuallyEq hev

private lemma contDiff_posPartPow4 : ContDiff ℝ 3 posPartPow4 := by
  have hd1 : ∀ t : ℝ, HasDerivAt posPartPow4 (4 * (max t 0) ^ 3) t := fun t ↦ by
    change HasDerivAt (fun x : ℝ ↦ (max x 0) ^ (3 + 1)) (4 * (max t 0) ^ 3) t
    have h := hasDerivAt_posPartPow_succ 3 (by omega) t
    exact h.congr_deriv (by ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 4 * (max x 0) ^ 3)
      (12 * (max t 0) ^ 2) t := fun t ↦ by
    have h := (hasDerivAt_posPartPow_succ 2 (by omega) t).const_mul 4
    exact h.congr_deriv (by ring)
  have hd3 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 12 * (max x 0) ^ 2) (24 * max t 0) t := fun t ↦ by
    have h := (hasDerivAt_posPartPow_succ 1 (by omega) t).const_mul 12
    exact h.congr_deriv (by ring)
  have hc3 : ContDiff ℝ 0 (fun t : ℝ ↦ 24 * max t 0) :=
    contDiff_zero.mpr (continuous_const.mul (continuous_id.max continuous_const))
  have hc2 : ContDiff ℝ 1 (fun t : ℝ ↦ 12 * (max t 0) ^ 2) :=
    (contDiff_succ_iff_deriv (n := 0)).mpr ⟨fun t ↦ (hd3 t).differentiableAt, fun h ↦ by simp at h,
      by simpa only [show deriv (fun t : ℝ ↦ 12 * (max t 0) ^ 2) = fun t ↦ 24 * max t 0 from
        funext fun t ↦ (hd3 t).deriv] using hc3⟩
  have hc1 : ContDiff ℝ 2 (fun t : ℝ ↦ 4 * (max t 0) ^ 3) :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t ↦ (hd2 t).differentiableAt, fun h ↦ by simp at h,
      by simpa only [show deriv (fun t : ℝ ↦ 4 * (max t 0) ^ 3) = fun t ↦ 12 * (max t 0) ^ 2 from
        funext fun t ↦ (hd2 t).deriv] using hc2⟩
  exact (contDiff_succ_iff_deriv (n := 2)).mpr
    ⟨fun t ↦ (hd1 t).differentiableAt, fun h ↦ by simp at h, by
      simpa only [show deriv posPartPow4 = fun t ↦ 4 * (max t 0) ^ 3 from
        funext fun t ↦ (hd1 t).deriv] using hc1⟩

/-- Compactly supported radial `C³` unit bump `y ↦ (max (1 - ‖y‖²) 0)^4` on `ℝⁿ`. -/
def unitBump4 {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  posPartPow4 (1 - ‖y‖ ^ 2)

/-- `unitBump4` is globally `C³` on `ℝⁿ`. -/
theorem contDiff_unitBump4 {n : ℕ} : ContDiff ℝ 3 (unitBump4 (n := n)) :=
  contDiff_posPartPow4.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))

/-- `unitBump4 y = 0` whenever `1 ≤ ‖y‖`. -/
theorem unitBump4_eq_zero_of_one_le {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : 1 ≤ ‖y‖) :
    unitBump4 y = 0 := by
  have hsq : 1 ≤ ‖y‖ ^ 2 := by nlinarith
  simp [unitBump4, posPartPow4, max_eq_right (by linarith : 1 - ‖y‖ ^ 2 ≤ 0)]

/-- `unitBump4 0 = 1`. -/
theorem unitBump4_zero {n : ℕ} : unitBump4 (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  simp [unitBump4, posPartPow4]

/-- `unitBump4 y ≥ 0` everywhere. -/
theorem unitBump4_nonneg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ unitBump4 y := by
  dsimp only [unitBump4, posPartPow4]; positivity

/-- `unitBump4 y > 0` on `ball 0 1`. -/
theorem unitBump4_pos_of_lt_one {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    0 < unitBump4 y := by
  have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  dsimp only [unitBump4, posPartPow4]
  rw [max_eq_left (by linarith)]
  positivity

/-- Rescaled `C³` radial bump centered at `z` with radius `r`. -/
def scaledBump4 {n : ℕ} (r : ℝ) (z x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  unitBump4 (r⁻¹ • (x - z))

/-- `scaledBump4 r z` is globally `C³`. -/
theorem contDiff_scaledBump4 {n : ℕ} (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 3 (scaledBump4 r z) :=
  contDiff_unitBump4.comp (contDiff_const_smul r⁻¹ |>.comp (contDiff_id.sub contDiff_const))

/-- `scaledBump4 r z x = 0` for `x ∉ ball z r`. -/
theorem scaledBump4_eq_zero_of_not_mem_ball {n : ℕ} {r : ℝ} (hr : 0 < r)
    {z x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ ball z r) :
    scaledBump4 r z x = 0 := by
  rw [mem_ball, dist_eq_norm, not_lt] at hx
  refine unitBump4_eq_zero_of_one_le ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, ← div_eq_inv_mul]
  exact (one_le_div hr).mpr hx

/-- Pointwise unfolding of `scaledBump4`. -/
theorem scaledBump4_apply {n : ℕ} (r : ℝ) (z x : EuclideanSpace ℝ (Fin n)) :
    scaledBump4 r z x = (max (1 - ‖r⁻¹ • (x - z)‖ ^ 2) 0) ^ 4 := by rfl

/-- `scaledBump4 r z z = 1`. -/
@[simp]
theorem scaledBump4_self {n : ℕ} (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    scaledBump4 r z z = 1 := by
  simp [scaledBump4, unitBump4_zero]

/-- Antisymmetric near-hyperplane barrier `(lam - x 0) * scaledBump4 r z_bar x` (for
`z_bar 0 = lam`). -/
def nearBarrier {n : ℕ} [NeZero n] (r lam : ℝ) (z_bar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (lam - x 0) * scaledBump4 r z_bar x

/-- Pointwise unfolding of `nearBarrier`. -/
theorem nearBarrier_apply {n : ℕ} [NeZero n] (r lam : ℝ) (z_bar x : EuclideanSpace ℝ (Fin n)) :
    nearBarrier r lam z_bar x = (lam - x 0) * scaledBump4 r z_bar x := by rfl

/-- `nearBarrier r lam z_bar` is globally `C³`. -/
theorem contDiff_nearBarrier {n : ℕ} [NeZero n] (r lam : ℝ) (z_bar : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 3 (nearBarrier r lam z_bar) :=
  (contDiff_const.sub (EuclideanSpace.proj (0 : Fin n)).contDiff).mul
    (contDiff_scaledBump4 r z_bar)

/-- Antisymmetric far-from-hyperplane barrier `scaledBump4 r z x - scaledBump4 r z^λ x`. -/
def farBarrier {n : ℕ} [NeZero n] (r lam : ℝ) (z x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  scaledBump4 r z x - scaledBump4 r (hyperplaneReflect lam z) x

/-- Pointwise unfolding of `farBarrier`. -/
theorem farBarrier_apply {n : ℕ} [NeZero n] (r lam : ℝ) (z x : EuclideanSpace ℝ (Fin n)) :
    farBarrier r lam z x = scaledBump4 r z x - scaledBump4 r (hyperplaneReflect lam z) x := by rfl

/-- `farBarrier r lam z` is globally `C³`. -/
theorem contDiff_farBarrier {n : ℕ} [NeZero n] (r lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 3 (farBarrier r lam z) :=
  (contDiff_scaledBump4 r z).sub (contDiff_scaledBump4 r (hyperplaneReflect lam z))

/-- Antisymmetry of `nearBarrier` when `z_bar 0 = lam`. -/
theorem nearBarrier_antisymm {n : ℕ} [NeZero n] (r lam : ℝ) {z_bar : EuclideanSpace ℝ (Fin n)}
    (hz : z_bar 0 = lam) (x : EuclideanSpace ℝ (Fin n)) :
    nearBarrier r lam z_bar (hyperplaneReflect lam x) = -nearBarrier r lam z_bar x := by
  dsimp only [nearBarrier, scaledBump4, unitBump4]
  have hz_fix : hyperplaneReflect lam z_bar = z_bar := by
    ext i; rw [hyperplaneReflect_apply]; split_ifs with h
    · subst h; rw [hz]; ring
    · rfl
  have hnorm : ‖r⁻¹ • (hyperplaneReflect lam x - z_bar)‖ = ‖r⁻¹ • (x - z_bar)‖ := by
    rw [norm_smul, norm_smul]
    congr 1
    calc ‖hyperplaneReflect lam x - z_bar‖
        = ‖hyperplaneReflect lam x - hyperplaneReflect lam z_bar‖ := by rw [hz_fix]
      _ = dist (hyperplaneReflectEquiv lam x) (hyperplaneReflectEquiv lam z_bar) := by
          rw [dist_eq_norm, hyperplaneReflectEquiv_apply, hyperplaneReflectEquiv_apply]
      _ = dist x z_bar := (hyperplaneReflectEquiv lam).dist_eq x z_bar
      _ = ‖x - z_bar‖ := dist_eq_norm x z_bar
  rw [hnorm, hyperplaneReflect_apply]
  simp only [↓reduceIte]
  ring

/-- Antisymmetry of `farBarrier`. -/
theorem farBarrier_antisymm {n : ℕ} [NeZero n] (r lam : ℝ) (z x : EuclideanSpace ℝ (Fin n)) :
    farBarrier r lam z (hyperplaneReflect lam x) = -farBarrier r lam z x := by
  have hsym : ∀ a b : EuclideanSpace ℝ (Fin n),
      scaledBump4 r a (hyperplaneReflect lam b) = scaledBump4 r (hyperplaneReflect lam a) b := by
    intro a b
    dsimp only [scaledBump4, unitBump4]
    have hnorm : ‖r⁻¹ • (hyperplaneReflect lam b - a)‖ =
        ‖r⁻¹ • (b - hyperplaneReflect lam a)‖ := by
      rw [norm_smul, norm_smul]
      congr 1
      calc ‖hyperplaneReflect lam b - a‖
          = dist (hyperplaneReflectEquiv lam b) (hyperplaneReflectEquiv lam
              (hyperplaneReflect lam a)) := by
            rw [hyperplaneReflectEquiv_apply, hyperplaneReflectEquiv_apply,
              hyperplaneReflect_involutive, dist_eq_norm]
        _ = ‖b - hyperplaneReflect lam a‖ := by
            rw [(hyperplaneReflectEquiv lam).dist_eq, dist_eq_norm]
    rw [hnorm]
  dsimp only [farBarrier]
  rw [hsym, hsym, hyperplaneReflect_involutive]
  ring

private lemma exists_deriv_bounds_of_contDiff_zero_outside_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {R : ℝ}
    (hφ_cd : ContDiff ℝ 3 φ) (hφ_zero : ∀ y, R ≤ ‖y‖ → φ y = 0) :
    ∃ M₁ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₃ ∧
      (∀ y, ‖fderiv ℝ φ y‖ ≤ M₁) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y‖ ≤ M₃) := by
  have hR : 0 ≤ max R 0 + 1 := by positivity
  set K : Set E := closedBall (0 : E) (max R 0 + 1)
  have hK_cpt : IsCompact K := isCompact_closedBall 0 _
  have hc1 : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv (by norm_num)
  have hc2 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ_cd.fderiv_right (m := 2) (by norm_num)
  have hc3 : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) :=
    (hc2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨B₁, hB₁⟩ := hK_cpt.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨B₃, hB₃⟩ := hK_cpt.exists_bound_of_continuousOn hc3.continuousOn
  have hzero_out : ∀ y, max R 0 + 1 < ‖y‖ →
      fderiv ℝ φ y = 0 ∧ fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y = 0 := fun y hy ↦ by
    have hU : IsOpen {z : E | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hyU : y ∈ {z : E | R < ‖z‖} := lt_of_le_of_lt (by linarith [le_max_left R 0]) hy
    have hf0 : ∀ z ∈ {z : E | R < ‖z‖}, φ z = 0 := fun z hz ↦ hφ_zero z (le_of_lt hz)
    have hd1 : ∀ z ∈ {z : E | R < ‖z‖}, fderiv ℝ φ z = 0 := fun z hz ↦ by
      have hev : φ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hf0 w hw
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]
    have hd2 : ∀ z ∈ {z : E | R < ‖z‖}, fderiv ℝ (fderiv ℝ φ) z = 0 := fun z hz ↦ by
      have hev : fderiv ℝ φ =ᶠ[𝓝 z] fun _ ↦ (0 : E →L[ℝ] ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hd1 w hw
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) z).fderiv]
    have hd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y = 0 := by
      have hev : fderiv ℝ (fderiv ℝ φ) =ᶠ[𝓝 y] fun _ ↦ (0 : E →L[ℝ] E →L[ℝ] ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hyU) fun w hw ↦ hd2 w hw
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : E →L[ℝ] E →L[ℝ] ℝ) y).fderiv]
    exact ⟨hd1 y hyU, hd3⟩
  refine ⟨max B₁ 0, max B₃ 0, le_max_right _ _, le_max_right _ _, fun y ↦ ?_, fun y ↦ ?_⟩
  · by_cases hy : y ∈ K
    · exact (hB₁ y hy).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hy
      rw [(hzero_out y hy).1, norm_zero]; exact le_max_right _ _
  · by_cases hy : y ∈ K
    · exact (hB₃ y hy).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hy
      rw [(hzero_out y hy).2, norm_zero]; exact le_max_right _ _

private lemma abs_second_diff_sub_le_of_c3 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hφ_cd : ContDiff ℝ 3 φ) (hbd3 : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y‖ ≤ M₃)
    (x x_bar h : E) :
    |(φ (x + h) + φ (x - h) - 2 * φ x) -
        (φ (x_bar + h) + φ (x_bar - h) - 2 * φ x_bar)| ≤
      2 * M₃ * ‖x - x_bar‖ * ‖h‖ ^ 2 := by
  set w : E := x - x_bar
  have hd1 : Differentiable ℝ φ := hφ_cd.differentiable (by norm_num)
  have hcd2 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ_cd.fderiv_right (m := 2) (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ φ) := hcd2.differentiable (by norm_num)
  have hcd3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := hcd2.fderiv_right (m := 1) (by norm_num)
  have hd3 : Differentiable ℝ (fderiv ℝ (fderiv ℝ φ)) := hcd3.differentiable (by norm_num)
  let ψ₁ : E → ℝ := fun y ↦ fderiv ℝ φ y w
  have hψ₁_fd : ∀ y, HasFDerivAt ψ₁
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) y)) y := fun y ↦
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y (hd2 y).hasFDerivAt
  let ψ₂ : E → ℝ := fun y ↦ fderiv ℝ ψ₁ y h
  have hψ₂_eq : ψ₂ = fun y ↦ (fderiv ℝ (fderiv ℝ φ) y h) w := by
    ext y; simp [ψ₂, (hψ₁_fd y).fderiv]
  have hψ₂_fd : ∀ y, HasFDerivAt ψ₂
      (((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h)).comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y)) y := fun y ↦ by
    rw [hψ₂_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h).hasFDerivAt.comp y (hd3 y).hasFDerivAt))
  have hψ₂_norm : ∀ y, ‖fderiv ℝ ψ₂ y‖ ≤ M₃ * ‖w‖ * ‖h‖ := fun y ↦ by
    rw [(hψ₂_fd y).fderiv]
    calc ‖((ContinuousLinearMap.apply ℝ ℝ w).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h)).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y)‖
        ≤ ‖(ContinuousLinearMap.apply ℝ ℝ w).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h)‖ *
            ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖ContinuousLinearMap.apply ℝ ℝ w‖ *
            ‖ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h‖) * M₃ := by
          gcongr
          · exact ContinuousLinearMap.opNorm_comp_le _ _
          · exact hbd3 y
      _ ≤ (‖w‖ * ‖h‖) * M₃ := by
          gcongr
          · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun L ↦ by
              simpa [mul_comm] using L.le_opNorm w
          · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun L ↦ by
              simpa [mul_comm] using L.le_opNorm h
      _ = M₃ * ‖w‖ * ‖h‖ := by ring
  have hψ₁_sec : ∀ p : E, |ψ₁ (p + h) + ψ₁ (p - h) - 2 * ψ₁ p| ≤ 2 * M₃ * ‖w‖ * ‖h‖ ^ 2 := by
    intro p
    let q : ℝ → ℝ := fun u ↦ ψ₁ (p + u • h) + ψ₁ (p - u • h) - 2 * ψ₁ p
    let q' : ℝ → ℝ := fun u ↦ ψ₂ (p + u • h) - ψ₂ (p - u • h)
    have hq_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q' u) (Icc 0 1) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ p + τ • h) h u := by
        simpa using ((hasDerivAt_id u).smul_const h).const_add p
      have h2 : HasDerivAt (fun τ : ℝ ↦ p - τ • h) (-h) u := by
        simpa using ((hasDerivAt_id u).smul_const h).const_sub p
      have hf1 := ((hψ₁_fd (p + u • h)).differentiableAt.hasFDerivAt).comp_hasDerivAt u h1
      have hf2 := ((hψ₁_fd (p - u • h)).differentiableAt.hasFDerivAt).comp_hasDerivAt u h2
      refine ((hf1.add hf2).sub_const (2 * ψ₁ p)).hasDerivWithinAt.congr_deriv ?_
      simp [q', ψ₂, map_neg, sub_eq_add_neg]
    have hq_bd : ∀ u ∈ Icc (0 : ℝ) 1, ‖q' u‖ ≤ 2 * M₃ * ‖w‖ * ‖h‖ ^ 2 := fun u hu ↦ by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hψ₂_fd y).differentiableAt) (fun y _ ↦ hψ₂_norm y)
        (mem_univ (p - u • h)) (mem_univ (p + u • h))
      have hdist : ‖(p + u • h) - (p - u • h)‖ ≤ 2 * ‖h‖ := by
        have heq : (p + u • h) - (p - u • h) = (2 * u) • h := by
          calc (p + u • h) - (p - u • h) = u • h + u • h := by abel
            _ = (2 * u) • h := by rw [← add_smul]; ring_nf
        rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hu.1])]
        nlinarith [hu.2, norm_nonneg h]
      calc ‖q' u‖ ≤ M₃ * ‖w‖ * ‖h‖ * ‖(p + u • h) - (p - u • h)‖ := hmvt
        _ ≤ M₃ * ‖w‖ * ‖h‖ * (2 * ‖h‖) := by gcongr
        _ = 2 * M₃ * ‖w‖ * ‖h‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hq_d hq_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hq0 : q 0 = 0 := by simp [q]; ring
    have hq1 : q 1 = ψ₁ (p + h) + ψ₁ (p - h) - 2 * ψ₁ p := by simp [q]
    rw [hq1, hq0, sub_zero, Real.norm_eq_abs] at hmvt
    simpa using hmvt
  let g : ℝ → ℝ := fun t ↦
    φ (x_bar + t • w + h) + φ (x_bar + t • w - h) - 2 * φ (x_bar + t • w)
  let g' : ℝ → ℝ := fun t ↦
    ψ₁ (x_bar + t • w + h) + ψ₁ (x_bar + t • w - h) - 2 * ψ₁ (x_bar + t • w)
  have hg_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := fun t _ ↦ by
    have h0 : HasDerivAt (fun τ : ℝ ↦ x_bar + τ • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x_bar
    have h1 : HasDerivAt (fun τ : ℝ ↦ x_bar + τ • w + h) w t := h0.add_const h
    have h2 : HasDerivAt (fun τ : ℝ ↦ x_bar + τ • w - h) w t := h0.sub_const h
    have hf0 := (hd1 (x_bar + t • w)).hasFDerivAt.comp_hasDerivAt t h0
    have hf1 := (hd1 (x_bar + t • w + h)).hasFDerivAt.comp_hasDerivAt t h1
    have hf2 := (hd1 (x_bar + t • w - h)).hasFDerivAt.comp_hasDerivAt t h2
    exact ((hf1.add hf2).sub (hf0.const_mul 2)).hasDerivWithinAt
  have hg_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M₃ * ‖w‖ * ‖h‖ ^ 2 := fun t _ ↦ by
    simpa only [Real.norm_eq_abs, g'] using hψ₁_sec (x_bar + t • w)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_d hg_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = φ (x_bar + h) + φ (x_bar - h) - 2 * φ x_bar := by simp [g]
  have hg1 : g 1 = φ (x + h) + φ (x - h) - 2 * φ x := by
    simp only [g, one_smul, w, add_sub_cancel]
  rw [hg1, hg0, Real.norm_eq_abs] at hmvt
  simpa using hmvt

/-- **Linear-in-distance bound for `(-Δ)^s` of antisymmetric `C³` functions**: for any `n ≥ 1`
and `0 < s < 1`, there is a constant `C_lip > 0` (depending only on `n, s`) such that every
`φ ∈ C³(ℝⁿ) ∩ L_s` antisymmetric across `{x 0 = lam}` with global derivative bounds `M₁, M₃`
satisfies `|(-Δ)^s φ(x)| ≤ C_lip * (M₁ + M₃) * |lam - x 0|`. -/
theorem exists_fracLaplacian_lip_const {n : ℕ} [NeZero n] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ (lam M₁ M₃ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        0 ≤ M₁ → 0 ≤ M₃ →
        (∀ y, φ (hyperplaneReflect lam y) = -φ y) →
        ContDiff ℝ 3 φ →
        MemWeightedLs s φ →
        (∀ y, ‖fderiv ℝ φ y‖ ≤ M₁) →
        (∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y‖ ≤ M₃) →
        ∀ x : EuclideanSpace ℝ (Fin n),
          |fracLaplacianPointwise s φ x| ≤ C_lip * (M₁ + M₃) * |lam - x 0| := by
  set α : ℝ := (n : ℝ) + 2 * s
  set c : ℝ := MeasureTheory.fractionalKernelConst n (2 * s)
  have hc_pos : 0 < c := MeasureTheory.fractionalKernelConst_pos n (by linarith) (by linarith)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hint_in : IntegrableOn (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ (2 - α))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
    refine TauCeti.integrableOn_norm_rpow_ball (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (s := 2 - α) ?_
    rw [hfin]; dsimp only [α]; linarith
  have hint_out : IntegrableOn (fun h : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖h‖ ^ α)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume := by
    have h := integrableOn_exterior_fracKernel hs₀ isOpen_ball
      (memWeightedLs_const (E := EuclideanSpace ℝ (Fin n)) hs₀ 1)
      (mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin n))) zero_lt_one)
    refine h.congr_fun (fun h _ ↦ ?_) isOpen_ball.isClosed_compl.measurableSet
    simp only [hfin, α, zero_sub, norm_neg]
  set I_in : ℝ := ∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖h‖ ^ (2 - α)
  set I_out : ℝ := ∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, 1 / ‖h‖ ^ α
  have hI_in_nn : 0 ≤ I_in := setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have hI_out_nn : 0 ≤ I_out := setIntegral_nonneg isOpen_ball.isClosed_compl.measurableSet
    fun _ _ ↦ div_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨(c / 2) * (4 * I_out + 2 * I_in) + 1, by positivity, ?_⟩
  intro lam M₁ M₃ φ hM₁ hM₃ hanti hcd hls hbd1 hbd3 x
  let x_bar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Function.update x.ofLp 0 lam)
  have hx_bar0 : x_bar 0 = lam := by simp [x_bar]
  have hx_bar_fix : hyperplaneReflect lam x_bar = x_bar := by
    ext i; rw [hyperplaneReflect_apply]; split_ifs with h
    · subst h; rw [hx_bar0]; ring
    · rfl
  have hnorm_sub : ‖x - x_bar‖ = |lam - x 0| := by
    have hsq : ‖x - x_bar‖ ^ 2 = (lam - x 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [x_bar, Real.norm_eq_abs, abs_sub_comm]
      · intro i _ hi
        simp [x_bar, Function.update_of_ne hi]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [← sq_abs (lam - x 0)] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hlap_zero : fracLaplacianPointwise s φ x_bar = 0 := by
    have hcomp : φ ∘ hyperplaneReflectEquiv lam = -φ := by
      ext y; simp [hyperplaneReflectEquiv_apply, hanti y]
    have heq := fracLaplacianPointwise_comp_isometryEquiv (hyperplaneReflectEquiv lam) s φ x_bar
    rw [hcomp, fracLaplacianPointwise_neg, hyperplaneReflectEquiv_apply, hx_bar_fix] at heq
    linarith
  have hc11 : IsLocC11On φ Set.univ :=
    IsLocC11On.of_contDiffOn_two isOpen_univ (hcd.of_le (by norm_num)).contDiffOn
  have hix := integrable_second_diff_of_isLocC11On hs₀ hs₁ hc11 hls (mem_univ x)
  have hixb := integrable_second_diff_of_isLocC11On hs₀ hs₁ hc11 hls (mem_univ x_bar)
  set Fx : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun h ↦ (φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ α
  set Fb : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun h ↦ (φ (x_bar + h) + φ (x_bar - h) - 2 * φ x_bar) / ‖h‖ ^ α
  have hix' : Integrable Fx volume := by simpa [Fx, α, hfin] using hix
  have hixb' : Integrable Fb volume := by simpa [Fb, α, hfin] using hixb
  have hsub_eq : fracLaplacianPointwise s φ x =
      -(c / 2) * ∫ h : EuclideanSpace ℝ (Fin n), (Fx h - Fb h) := by
    have h1 := sub_zero (fracLaplacianPointwise s φ x)
    rw [← hlap_zero] at h1
    rw [← h1, fracLaplacianPointwise_def, fracLaplacianPointwise_def, hfin, ← mul_sub]
    congr 1
    exact (integral_sub hix' hixb').symm
  have hdiff_int : Integrable (fun h ↦ Fx h - Fb h) volume := hix'.sub hixb'
  have hsplit : ∫ h, (Fx h - Fb h) =
      (∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (Fx h - Fb h)) +
        ∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, (Fx h - Fb h) := by
    rw [← setIntegral_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      setIntegral_union disjoint_compl_right isOpen_ball.isClosed_compl.measurableSet
        hdiff_int.integrableOn hdiff_int.integrableOn]
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin n), |φ a - φ b| ≤ M₁ * ‖a - b‖ := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hcd.differentiable (by norm_num)) y)
        (fun y _ ↦ hbd1 y) (mem_univ b) (mem_univ a)
  have hbd_in : |∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (Fx h - Fb h)| ≤
      (2 * M₃ * ‖x - x_bar‖) * I_in := by
    calc |∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (Fx h - Fb h)|
        ≤ ∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1, |Fx h - Fb h| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (ball 0 1)) (fun h ↦ Fx h - Fb h)
      _ ≤ ∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            (2 * M₃ * ‖x - x_bar‖) * ‖h‖ ^ (2 - α) := by
          refine setIntegral_mono_on hdiff_int.integrableOn.abs
            (hint_in.const_mul _) isOpen_ball.measurableSet fun h _ ↦ ?_
          dsimp only [Fx, Fb]
          rw [← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) α)]
          by_cases h0 : h = 0
          · subst h0
            have hαp : 0 < α := by dsimp only [α]; positivity
            simp only [norm_zero, Real.zero_rpow hαp.ne', div_zero]; positivity
          · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
            have hsec := abs_second_diff_sub_le_of_c3 hM₃ hcd hbd3 x x_bar h
            calc |(φ (x + h) + φ (x - h) - 2 * φ x) -
                    (φ (x_bar + h) + φ (x_bar - h) - 2 * φ x_bar)| / ‖h‖ ^ α
                ≤ (2 * M₃ * ‖x - x_bar‖ * ‖h‖ ^ 2) / ‖h‖ ^ α := by gcongr
              _ = (2 * M₃ * ‖x - x_bar‖) * (‖h‖ ^ (2 : ℝ) / ‖h‖ ^ α) := by rw [Real.rpow_two]; ring
              _ = (2 * M₃ * ‖x - x_bar‖) * ‖h‖ ^ (2 - α) := by rw [← Real.rpow_sub hnp]
      _ = (2 * M₃ * ‖x - x_bar‖) * I_in := integral_const_mul _ _
  have hbd_out : |∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, (Fx h - Fb h)| ≤
      (4 * M₁ * ‖x - x_bar‖) * I_out := by
    calc |∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, (Fx h - Fb h)|
        ≤ ∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, |Fx h - Fb h| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (ball 0 1)ᶜ) (fun h ↦ Fx h - Fb h)
      _ ≤ ∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
            (4 * M₁ * ‖x - x_bar‖) * (1 / ‖h‖ ^ α) := by
          refine setIntegral_mono_on hdiff_int.integrableOn.abs
            (hint_out.const_mul _) isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ ?_
          dsimp only [Fx, Fb]
          rw [← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) α)]
          have hnum : |(φ (x + h) + φ (x - h) - 2 * φ x) -
              (φ (x_bar + h) + φ (x_bar - h) - 2 * φ x_bar)| ≤ 4 * M₁ * ‖x - x_bar‖ := by
            have h1 := hlip (x + h) (x_bar + h)
            have h2 := hlip (x - h) (x_bar - h)
            have h3 := hlip x x_bar
            rw [add_sub_add_right_eq_sub] at h1
            rw [sub_sub_sub_cancel_right] at h2
            have hid : (φ (x + h) + φ (x - h) - 2 * φ x) -
                (φ (x_bar + h) + φ (x_bar - h) - 2 * φ x_bar) =
                (φ (x + h) - φ (x_bar + h)) + (φ (x - h) - φ (x_bar - h)) -
                  2 * (φ x - φ x_bar) := by ring
            rw [hid]
            calc |(φ (x + h) - φ (x_bar + h)) + (φ (x - h) - φ (x_bar - h)) -
                    2 * (φ x - φ x_bar)|
                ≤ |(φ (x + h) - φ (x_bar + h)) + (φ (x - h) - φ (x_bar - h))| +
                    |2 * (φ x - φ x_bar)| := abs_sub _ _
              _ ≤ (|φ (x + h) - φ (x_bar + h)| + |φ (x - h) - φ (x_bar - h)|) +
                    2 * |φ x - φ x_bar| := by
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                  gcongr; exact abs_add_le _ _
              _ ≤ (M₁ * ‖x - x_bar‖ + M₁ * ‖x - x_bar‖) + 2 * (M₁ * ‖x - x_bar‖) := by linarith
              _ = 4 * M₁ * ‖x - x_bar‖ := by ring
          calc |(φ (x + h) + φ (x - h) - 2 * φ x) -
                  (φ (x_bar + h) + φ (x_bar - h) - 2 * φ x_bar)| / ‖h‖ ^ α
              ≤ (4 * M₁ * ‖x - x_bar‖) / ‖h‖ ^ α := by gcongr
            _ = (4 * M₁ * ‖x - x_bar‖) * (1 / ‖h‖ ^ α) := by ring
      _ = (4 * M₁ * ‖x - x_bar‖) * I_out := integral_const_mul _ _
  rw [hsub_eq, hsplit, abs_mul, abs_neg, abs_of_pos (half_pos hc_pos)]
  have hsum : |(∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (Fx h - Fb h)) +
      ∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, (Fx h - Fb h)| ≤
      (4 * I_out + 2 * I_in) * (M₁ + M₃) * ‖x - x_bar‖ := by
    have htri := abs_add_le (∫ h in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (Fx h - Fb h))
      (∫ h in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, (Fx h - Fb h))
    have h1 : 2 * M₃ * ‖x - x_bar‖ * I_in ≤ 2 * (M₁ + M₃) * ‖x - x_bar‖ * I_in := by
      have : 0 ≤ 2 * ‖x - x_bar‖ * I_in := by positivity
      nlinarith
    have h2 : 4 * M₁ * ‖x - x_bar‖ * I_out ≤ 4 * (M₁ + M₃) * ‖x - x_bar‖ * I_out := by
      have : 0 ≤ 4 * ‖x - x_bar‖ * I_out := by positivity
      nlinarith
    linarith
  rw [hnorm_sub] at hsum
  have hfinal := mul_le_mul_of_nonneg_left hsum (half_pos hc_pos).le
  have hextra : 0 ≤ (M₁ + M₃) * |lam - x 0| := by positivity
  linarith

/-- **Uniform `(-Δ)^s` linear-in-distance bound for `nearBarrier r lam z_bar`**: for `n ≥ 1`,
`0 < s < 1`, and `r > 0`, there exists `C_n > 0` (independent of `lam` and `z_bar`) such that
`|(-Δ)^s (nearBarrier r lam z_bar) x| ≤ C_n * |lam - x 0|` whenever `z_bar 0 = lam`. -/
theorem exists_nearBarrier_fracLap_bound {n : ℕ} [NeZero n] {s r : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r) :
    ∃ C_n : ℝ, 0 < C_n ∧
      ∀ (lam : ℝ) (z_bar : EuclideanSpace ℝ (Fin n)), z_bar 0 = lam →
        ∀ x : EuclideanSpace ℝ (Fin n),
          |fracLaplacianPointwise s (nearBarrier r lam z_bar) x| ≤ C_n * |lam - x 0| := by
  obtain ⟨C_lip, hC_lip, hlip_thm⟩ := exists_fracLaplacian_lip_const (n := n) hs₀ hs₁
  let base : EuclideanSpace ℝ (Fin n) → ℝ := nearBarrier 1 0 0
  have hbase_cd : ContDiff ℝ 3 base :=
    (contDiff_const.sub (EuclideanSpace.proj (0 : Fin n)).contDiff).mul (contDiff_scaledBump4 1 0)
  have hbase_zero : ∀ y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖y‖ → base y = 0 := fun y hy ↦ by
    dsimp only [base, nearBarrier, scaledBump4]
    rw [inv_one, one_smul, sub_zero, unitBump4_eq_zero_of_one_le hy, mul_zero]
  obtain ⟨M₁, M₃, hM₁, hM₃, hbd1, hbd3⟩ :=
    exists_deriv_bounds_of_contDiff_zero_outside_ball hbase_cd hbase_zero
  have hbase_ls : MemWeightedLs s base :=
    memWeightedLs_of_continuous_zero_outside_bounded hs₀
      (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)) hbase_cd.continuous
      fun y hy ↦ hbase_zero y (not_lt.mp (by rwa [mem_ball_zero_iff] at hy))
  have hbase_anti : ∀ y, base (hyperplaneReflect 0 y) = -base y :=
    nearBarrier_antisymm 1 0 (by simp)
  have hbase_bd : ∀ y, |fracLaplacianPointwise s base y| ≤ C_lip * (M₁ + M₃) * |0 - y 0| :=
    hlip_thm 0 M₁ M₃ base hM₁ hM₃ hbase_anti hbase_cd hbase_ls hbd1 hbd3
  refine ⟨C_lip * (M₁ + M₃) * r ^ (-2 * s) + 1, by positivity, fun lam z_bar hz x ↦ ?_⟩
  have hrel : nearBarrier r lam z_bar =
      fun y ↦ r * (fun w ↦ base (r⁻¹ • w)) (y - z_bar) := by
    ext y
    dsimp only [nearBarrier, base, scaledBump4]
    simp only [inv_one, one_smul, sub_zero, zero_sub, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, hz]
    have hmul : r * -(r⁻¹ * (y 0 - lam)) = lam - y 0 := by field_simp [hr.ne']; ring
    rw [← mul_assoc, hmul]
  have hlap_eq : fracLaplacianPointwise s (nearBarrier r lam z_bar) x =
      r * (r ^ (-2 * s) * fracLaplacianPointwise s base (r⁻¹ • (x - z_bar))) := by
    calc fracLaplacianPointwise s (nearBarrier r lam z_bar) x
        = fracLaplacianPointwise s (fun y ↦ r * (fun w ↦ base (r⁻¹ • w)) (y - z_bar)) x :=
          congrArg (fun f ↦ fracLaplacianPointwise s f x) hrel
      _ = r * fracLaplacianPointwise s (fun y ↦ (fun w ↦ base (r⁻¹ • w)) (y - z_bar)) x :=
          fracLaplacianPointwise_const_mul s r _ x
      _ = r * fracLaplacianPointwise s (fun w ↦ base (r⁻¹ • w)) (x - z_bar) := by
          congr 1
          exact fracLaplacianPointwise_comp_sub_right s (fun w ↦ base (r⁻¹ • w)) z_bar x
      _ = r * (r ^ (-2 * s) * fracLaplacianPointwise s base (r⁻¹ • (x - z_bar))) := by
          rw [fracLaplacianPointwise_comp_inv_smul s hr base (x - z_bar)]
  rw [hlap_eq]
  have hbase_x := hbase_bd (r⁻¹ • (x - z_bar))
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hz, zero_sub, abs_neg, abs_mul,
    abs_of_pos (inv_pos.mpr hr)] at hbase_x
  rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  calc r * (r ^ (-2 * s) * |fracLaplacianPointwise s base (r⁻¹ • (x - z_bar))|)
      ≤ r * (r ^ (-2 * s) * (C_lip * (M₁ + M₃) * (r⁻¹ * |x 0 - lam|))) := by gcongr
    _ = C_lip * (M₁ + M₃) * r ^ (-2 * s) * |lam - x 0| := by
        rw [abs_sub_comm]; field_simp [hr.ne']
    _ ≤ (C_lip * (M₁ + M₃) * r ^ (-2 * s) + 1) * |lam - x 0| := by
        nlinarith [abs_nonneg (lam - x 0)]

/-- **Uniform `(-Δ)^s` linear-in-distance bound for `farBarrier r lam z`**: for `n ≥ 1`,
`0 < s < 1`, and `r > 0`, there exists `C_f > 0` (independent of `lam` and `z`) such that
`|(-Δ)^s (farBarrier r lam z) x| ≤ C_f * |lam - x 0|`. -/
theorem exists_farBarrier_fracLap_bound {n : ℕ} [NeZero n] {s r : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r) :
    ∃ C_f : ℝ, 0 < C_f ∧
      ∀ (lam : ℝ) (z x : EuclideanSpace ℝ (Fin n)),
        |fracLaplacianPointwise s (farBarrier r lam z) x| ≤ C_f * |lam - x 0| := by
  obtain ⟨C_lip, hC_lip, hlip_thm⟩ := exists_fracLaplacian_lip_const (n := n) hs₀ hs₁
  let b0 : EuclideanSpace ℝ (Fin n) → ℝ := scaledBump4 r 0
  have hb0_cd : ContDiff ℝ 3 b0 := contDiff_scaledBump4 r 0
  have hb0_zero : ∀ y : EuclideanSpace ℝ (Fin n), r ≤ ‖y‖ → b0 y = 0 := fun y hy ↦
    scaledBump4_eq_zero_of_not_mem_ball hr (by simpa [mem_ball_zero_iff, not_lt] using hy)
  obtain ⟨M₁, M₃, hM₁, hM₃, hbd1, hbd3⟩ :=
    exists_deriv_bounds_of_contDiff_zero_outside_ball hb0_cd hb0_zero
  have hshift_fd1 : ∀ (a y : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (scaledBump4 r a) y = fderiv ℝ b0 (y - a) := fun a y ↦ by
    have hfun : scaledBump4 r a = fun w ↦ b0 (w - a) := by
      ext w; simp [b0, scaledBump4]
    rw [hfun, fderiv_comp_sub a]
  have hshift_fd3 : ∀ (a y : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledBump4 r a))) y =
        fderiv ℝ (fderiv ℝ (fderiv ℝ b0)) (y - a) := fun a y ↦ by
    have h1 : fderiv ℝ (scaledBump4 r a) = fun w ↦ fderiv ℝ b0 (w - a) :=
      funext (hshift_fd1 a)
    have h2 : fderiv ℝ (fderiv ℝ (scaledBump4 r a)) =
        fun w ↦ fderiv ℝ (fderiv ℝ b0) (w - a) := by
      ext w; rw [h1, fderiv_comp_sub a]
    rw [h2, fderiv_comp_sub a]
  refine ⟨C_lip * (2 * M₁ + 2 * M₃) + 1, by positivity, fun lam z x ↦ ?_⟩
  let z' : EuclideanSpace ℝ (Fin n) := hyperplaneReflect lam z
  have hcd_f : ContDiff ℝ 3 (farBarrier r lam z) :=
    (contDiff_scaledBump4 r z).sub (contDiff_scaledBump4 r z')
  have hls_f : MemWeightedLs s (farBarrier r lam z) := by
    refine memWeightedLs_of_continuous_zero_outside_bounded hs₀
      (isBounded_ball.union isBounded_ball : Bornology.IsBounded (ball z r ∪ ball z' r))
      hcd_f.continuous fun y hy ↦ ?_
    rw [mem_union, not_or] at hy
    simp [farBarrier, z', scaledBump4_eq_zero_of_not_mem_ball hr hy.1,
      scaledBump4_eq_zero_of_not_mem_ball hr hy.2]
  have hbd1_f : ∀ y, ‖fderiv ℝ (farBarrier r lam z) y‖ ≤ 2 * M₁ := fun y ↦ by
    have hf : fderiv ℝ (farBarrier r lam z) y =
        fderiv ℝ (scaledBump4 r z) y - fderiv ℝ (scaledBump4 r z') y :=
      fderiv_sub ((contDiff_scaledBump4 r z).differentiable (by norm_num) y)
        ((contDiff_scaledBump4 r z').differentiable (by norm_num) y)
    rw [hf, hshift_fd1 z y, hshift_fd1 z' y]
    calc ‖fderiv ℝ b0 (y - z) - fderiv ℝ b0 (y - z')‖
        ≤ ‖fderiv ℝ b0 (y - z)‖ + ‖fderiv ℝ b0 (y - z')‖ := norm_sub_le _ _
      _ ≤ M₁ + M₁ := add_le_add (hbd1 _) (hbd1 _)
      _ = 2 * M₁ := by ring
  have hbd3_f : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (farBarrier r lam z))) y‖ ≤ 2 * M₃ := fun y ↦ by
    have hf1 : fderiv ℝ (farBarrier r lam z) =
        fun w ↦ fderiv ℝ (scaledBump4 r z) w - fderiv ℝ (scaledBump4 r z') w := funext fun w ↦
      fderiv_sub ((contDiff_scaledBump4 r z).differentiable (by norm_num) w)
        ((contDiff_scaledBump4 r z').differentiable (by norm_num) w)
    have hf2 : fderiv ℝ (fderiv ℝ (farBarrier r lam z)) =
        fun w ↦ fderiv ℝ (fderiv ℝ (scaledBump4 r z)) w -
          fderiv ℝ (fderiv ℝ (scaledBump4 r z')) w := funext fun w ↦ by
      rw [hf1]
      exact fderiv_sub
        (((contDiff_scaledBump4 r z).fderiv_right (m := 2) (by norm_num)).differentiable
          (by norm_num) w)
        (((contDiff_scaledBump4 r z').fderiv_right (m := 2) (by norm_num)).differentiable
          (by norm_num) w)
    have hf3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (farBarrier r lam z))) y =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledBump4 r z))) y -
          fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledBump4 r z'))) y := by
      rw [hf2]
      exact fderiv_sub
        ((((contDiff_scaledBump4 r z).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiable (by norm_num) y)
        ((((contDiff_scaledBump4 r z').fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiable (by norm_num) y)
    rw [hf3, hshift_fd3 z y, hshift_fd3 z' y]
    calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ b0)) (y - z) -
            fderiv ℝ (fderiv ℝ (fderiv ℝ b0)) (y - z')‖
        ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ b0)) (y - z)‖ +
            ‖fderiv ℝ (fderiv ℝ (fderiv ℝ b0)) (y - z')‖ := norm_sub_le _ _
      _ ≤ M₃ + M₃ := add_le_add (hbd3 _) (hbd3 _)
      _ = 2 * M₃ := by ring
  have h1 := hlip_thm lam (2 * M₁) (2 * M₃) (farBarrier r lam z) (by linarith) (by linarith)
    (farBarrier_antisymm r lam z) hcd_f hls_f hbd1_f hbd3_f x
  nlinarith [abs_nonneg (lam - x 0)]

end SmoothBarriers

section QuantitativeHopf

private lemma inv_rpow_sub_inv_rpow_ge {p a b B : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hab : a < b) (hbB : b ≤ B) :
    p * B ^ (-p - 1) * (b - a) ≤ a ^ (-p) - b ^ (-p) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-p)
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-p) (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (-p * t ^ (-p - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hab hf_cont hf_deriv
  have hξ_pos : 0 < ξ := lt_trans ha hξ.1
  have hξ_le : ξ ≤ B := hξ.2.le.trans hbB
  have hpow_le : B ^ (-p - 1) ≤ ξ ^ (-p - 1) := by
    have hpos : 0 < ξ ^ (p + 1) := Real.rpow_pos_of_pos hξ_pos (p + 1)
    have h1' : ξ ^ (p + 1) ≤ B ^ (p + 1) :=
      Real.rpow_le_rpow hξ_pos.le hξ_le (by linarith)
    rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg (lt_of_lt_of_le hξ_pos hξ_le).le,
      Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ hpos h1'
  have hdiff : f a - f b = p * ξ ^ (-p - 1) * (b - a) := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hmul := (eq_div_iff hba).mp hslope
    dsimp only [f] at hmul ⊢
    linarith
  rw [show a ^ (-p) - b ^ (-p) = f a - f b from rfl, hdiff]
  have hba_nn : 0 ≤ b - a := (sub_pos.mpr hab).le
  gcongr

/-- **Quantitative antisymmetric nonlocal Hopf lower bound**: for `n ≥ 1`, `0 < s < 1`, bounded
open `Ω` (`diam Ω ≤ D_max`), and `u` solving `(-Δ)^s u = 1` in `Ω` (`u = 0` outside `Ω`, `u ≥ 0`),
if the cap `Ω ∩ {x 0 < lam}` reflects into `Ω`, `φ` is an antisymmetric barrier vanishing on
`{x 0 < lam} \ Ω` with `|(-Δ)^s φ(x)| ≤ C_φ * (lam - x 0)`, and `v = u ∘ R_λ - u ≥ c₀` on a
measurable set `D ⊆ {x 0 < lam} \ Ω` whose reflection lies in `Ω`, then
`(c_{n,2s} * (n + 2s) / (D_max ^ (n + 2s + 2) * C_φ)) * c₀ * (∫_{D} (lam - y 0)) * φ x ≤ v x`
for every `x ∈ leftHalfSpace n lam`. -/
theorem antisymm_hopf_lower_bound {n : ℕ} [NeZero n] {s D_max C_φ c₀ lam : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hD_max : 0 < D_max) (hC_φ : 0 < C_φ) (hc₀ : 0 < c₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_diam : Metric.diam Ω ≤ D_max)
    (hfold : ∀ x ∈ Ω ∩ leftHalfSpace n lam, hyperplaneReflect lam x ∈ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_ext : ∀ x ∉ Ω, u x = 0)
    (hu_nn : ∀ x, 0 ≤ u x)
    (hu_lap : ∀ x ∈ Ω, fracLaplacianPointwise s u x = 1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    (hφ_c11 : IsLocC11On φ Set.univ) (hφ_ls : MemWeightedLs s φ)
    (hφ_anti : ∀ y, φ (hyperplaneReflect lam y) = -φ y)
    (hφ_supp : ∀ y ∈ leftHalfSpace n lam, y ∉ Ω → φ y = 0)
    (hφ_lap : ∀ x ∈ leftHalfSpace n lam,
      |fracLaplacianPointwise s φ x| ≤ C_φ * (lam - x 0))
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_meas : MeasurableSet D)
    (hD_left : D ⊆ leftHalfSpace n lam) (hD_out : ∀ y ∈ D, y ∉ Ω)
    (hD_refl : ∀ y ∈ D, hyperplaneReflect lam y ∈ Ω)
    (hD_ge : ∀ y ∈ D, c₀ ≤ u (hyperplaneReflect lam y) - u y) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (hyperplaneReflect lam y) - u y
    let eps : ℝ :=
      (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
        (D_max ^ ((n : ℝ) + 2 * s + 2) * C_φ)) *
        c₀ * (∫ y in D, (lam - y 0))
    ∀ x ∈ leftHalfSpace n lam, eps * φ x ≤ v x := by
  intro v eps
  set capL : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ leftHalfSpace n lam
  have hcap_open : IsOpen capL := hΩ_open.inter (isOpen_leftHalfSpace lam)
  have hcap_bdd : Bornology.IsBounded capL := hΩ_bdd.subset inter_subset_left
  have hv_eq : v = u ∘ hyperplaneReflectEquiv lam - u := by
    ext y; simp [v, hyperplaneReflectEquiv_apply]
  have hv_anti : ∀ y, v (hyperplaneReflect lam y) = -v y := fun y ↦ by
    dsimp only [v]; rw [hyperplaneReflect_involutive]; ring
  have hv_cont : Continuous v := by
    rw [hv_eq]
    exact (hu_cont.comp (hyperplaneReflectEquiv lam).continuous).sub hu_cont
  have hu_ls : MemWeightedLs s u :=
    memWeightedLs_of_continuous_zero_outside_bounded hs₀ hΩ_bdd hu_cont hu_ext
  have hur_ext : ∀ y ∉ (hyperplaneReflectEquiv lam) ⁻¹' Ω,
      (u ∘ hyperplaneReflectEquiv lam) y = 0 := fun y hy ↦ hu_ext _ hy
  have hur_bdd : Bornology.IsBounded ((hyperplaneReflectEquiv lam) ⁻¹' Ω) := by
    have hpre : (hyperplaneReflectEquiv lam) ⁻¹' Ω = hyperplaneReflectEquiv lam '' Ω := by
      ext y
      constructor
      · intro hy
        refine ⟨hyperplaneReflect lam y, ?_, ?_⟩
        · simpa only [mem_preimage, hyperplaneReflectEquiv_apply] using hy
        · rw [hyperplaneReflectEquiv_apply, hyperplaneReflect_involutive]
      · rintro ⟨z, hz, rfl⟩
        rw [mem_preimage, hyperplaneReflectEquiv_apply, hyperplaneReflectEquiv_apply,
          hyperplaneReflect_involutive]
        exact hz
    rw [hpre]
    exact (hyperplaneReflectEquiv lam).isometry.lipschitzWith.isBounded_image hΩ_bdd
  have hur_ls : MemWeightedLs s (u ∘ hyperplaneReflectEquiv lam) :=
    memWeightedLs_of_continuous_zero_outside_bounded hs₀ hur_bdd
      (hu_cont.comp (hyperplaneReflectEquiv lam).continuous) hur_ext
  have hv_ls : MemWeightedLs s v := hv_eq ▸ hur_ls.sub hu_ls
  have hu_c11 : IsLocC11On u Ω := IsLocC11On.of_contDiffOn_two hΩ_open hu_cd
  have hur_c11 : IsLocC11On (u ∘ hyperplaneReflectEquiv lam) capL :=
    (hu_c11.comp_isometryEquiv (hyperplaneReflectEquiv lam)).mono hcap_open fun x hx ↦ by
      rw [mem_preimage, hyperplaneReflectEquiv_apply]; exact hfold x hx
  have hv_c11 : IsLocC11On v capL :=
    hv_eq ▸ hur_c11.sub (hu_c11.mono hcap_open inter_subset_left)
  have hv_lap : ∀ x ∈ capL, fracLaplacianPointwise s v x = 0 := fun x hx ↦ by
    have h1 := integrable_second_diff_of_isLocC11On hs₀ hs₁ hur_c11 hur_ls hx
    have h2 := integrable_second_diff_of_isLocC11On hs₀ hs₁
      (hu_c11.mono hcap_open inter_subset_left) hu_ls hx
    rw [hv_eq, fracLaplacianPointwise_sub h1 h2,
      fracLaplacianPointwise_comp_isometryEquiv (hyperplaneReflectEquiv lam),
      hyperplaneReflectEquiv_apply, hu_lap _ (hfold x hx), hu_lap _ hx.1, sub_self]
  set I_D : ℝ := ∫ y in D, (lam - y 0)
  have hI_D_nn : 0 ≤ I_D := setIntegral_nonneg hD_meas fun y hy ↦
    sub_nonneg.mpr ((mem_leftHalfSpace_iff lam y).mp (hD_left hy)).le
  have hD_bdd : Bornology.IsBounded D :=
    hur_bdd.subset fun y hy ↦ by
      rw [mem_preimage, hyperplaneReflectEquiv_apply]; exact hD_refl y hy
  have hD_int_wt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ lam - y 0) D volume := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ lam - y 0) :=
      continuous_const.sub (EuclideanSpace.proj (0 : Fin n)).continuous
    exact (hcont.continuousOn.integrableOn_compact hD_bdd.isCompact_closure).mono_set
      subset_closure
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v y - eps * φ y
  have hW_anti : ∀ y, W (hyperplaneReflect lam y) = -W y := fun y ↦ by
    dsimp only [W]; rw [hv_anti, hφ_anti]; ring
  have hW_cont : Continuous W := hv_cont.sub (continuous_const.mul hφ_cont)
  have hW_c11 : IsLocC11On W capL :=
    hv_c11.sub ((hφ_c11.mono hcap_open (subset_univ _)).const_mul eps)
  have hW_ls : MemWeightedLs s W := hv_ls.sub (hφ_ls.smul eps)
  have hW_out_nn : ∀ y ∈ leftHalfSpace n lam, y ∉ Ω → 0 ≤ W y := fun y hy hyΩ ↦ by
    dsimp only [W, v]
    rw [hu_ext y hyΩ, hφ_supp y hy hyΩ, mul_zero, sub_zero, sub_zero]
    exact hu_nn _
  have hW_nn : ∀ x ∈ leftHalfSpace n lam, 0 ≤ W x := by
    by_contra hneg
    push Not at hneg
    obtain ⟨x₁, hx₁_left, hx₁_neg⟩ := hneg
    have hx₁_cap : x₁ ∈ capL :=
      ⟨by_contra fun hnot ↦ not_lt.mpr (hW_out_nn x₁ hx₁_left hnot) hx₁_neg, hx₁_left⟩
    obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hcap_bdd.isCompact_closure.exists_isMinOn
      ⟨x₁, subset_closure hx₁_cap⟩ hW_cont.continuousOn
    have hx₀_neg : W x₀ < 0 := lt_of_le_of_lt (hx₀_min (subset_closure hx₁_cap)) hx₁_neg
    have hx₀_le : x₀ 0 ≤ lam := by
      have hsub : closure capL ⊆ {y : EuclideanSpace ℝ (Fin n) | y 0 ≤ lam} :=
        closure_minimal (fun y hy ↦ ((mem_leftHalfSpace_iff lam y).mp hy.2).le)
          (isClosed_le (EuclideanSpace.proj (0 : Fin n)).continuous continuous_const)
      exact hsub hx₀_cl
    have hx₀_left : x₀ ∈ leftHalfSpace n lam := by
      rcases lt_or_eq_of_le hx₀_le with hlt | heq
      · exact (mem_leftHalfSpace_iff lam x₀).mpr hlt
      · exfalso
        have hfix : hyperplaneReflect lam x₀ = x₀ := by
          ext i; rw [hyperplaneReflect_apply]; split_ifs with h
          · subst h; rw [heq]; ring
          · rfl
        have h0 : W x₀ = -W x₀ := by simpa [hfix] using hW_anti x₀
        linarith
    have hx₀_lt : x₀ 0 < lam := (mem_leftHalfSpace_iff lam x₀).mp hx₀_left
    have hx₀_cap : x₀ ∈ capL :=
      ⟨by_contra fun hnot ↦ not_lt.mpr (hW_out_nn x₀ hx₀_left hnot) hx₀_neg, hx₀_left⟩
    have hglobal_min : ∀ y ∈ leftHalfSpace n lam, W x₀ ≤ W y := fun y hy ↦ by
      by_cases hyΩ : y ∈ Ω
      · exact hx₀_min (subset_closure ⟨hyΩ, hy⟩)
      · exact hx₀_neg.le.trans (hW_out_nn y hy hyΩ)
    have hW_lap_eq : fracLaplacianPointwise s W x₀ = -eps * fracLaplacianPointwise s φ x₀ := by
      have h1 := integrable_second_diff_of_isLocC11On hs₀ hs₁ hv_c11 hv_ls hx₀_cap
      have h2 := integrable_second_diff_of_isLocC11On hs₀ hs₁
        ((hφ_c11.mono hcap_open (subset_univ _)).const_mul eps) (hφ_ls.smul eps) hx₀_cap
      change fracLaplacianPointwise s (v - fun y ↦ eps * φ y) x₀ = _
      rw [fracLaplacianPointwise_sub h1 h2, hv_lap x₀ hx₀_cap, fracLaplacianPointwise_const_mul]
      ring
    rcases eq_or_lt_of_le hI_D_nn with hI0 | hI_pos
    · have heps0 : eps = 0 := by
        dsimp only [eps]
        change _ * I_D = 0
        rw [← hI0, mul_zero]
      have hlap0 : fracLaplacianPointwise s W x₀ = 0 := by rw [hW_lap_eq, heps0, neg_zero, zero_mul]
      have hle := (fracLaplacianPointwise_le_of_antisymm_min hs₀ hs₁ lam hW_anti hW_c11 hW_ls
        hx₀_cap hx₀_left hglobal_min).2
      have hint_pos := integral_inv_norm_sub_hyperplaneReflect_pos hs₀ lam hx₀_lt
      have hc_pos : 0 < MeasureTheory.fractionalKernelConst n (2 * s) :=
        MeasureTheory.fractionalKernelConst_pos n (by linarith only [hs₀]) (by linarith only [hs₁])
      have hprod_neg : 2 * MeasureTheory.fractionalKernelConst n (2 * s) * W x₀ *
          ∫ y in leftHalfSpace n lam,
            1 / ‖x₀ - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) < 0 :=
        mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hc_pos) hx₀_neg) hint_pos
      linarith
    · obtain ⟨r_sep, hr_sep, hball_cap⟩ := Metric.isOpen_iff.mp hcap_open x₀ hx₀_cap
      have hdisj_D : ∃ r > 0, Disjoint (ball x₀ r) D :=
        ⟨r_sep, hr_sep, Set.disjoint_left.mpr fun y hyb hyD ↦ hD_out y hyD (hball_cap hyb).1⟩
      have hW_ge_D : ∀ y ∈ D, c₀ ≤ W y := fun y hy ↦ by
        dsimp only [W]
        rw [hφ_supp y (hD_left hy) (hD_out y hy), mul_zero, sub_zero]
        exact hD_ge y hy
      obtain ⟨hint_diff, hlap_le⟩ := fracLaplacianPointwise_le_of_antisymm_min_with_pos hs₀ hs₁ lam
        hW_anti hW_c11 hW_ls hx₀_cap hx₀_left hglobal_min hx₀_neg.le hD_meas hD_left hdisj_D hW_ge_D
      set α : ℝ := (n : ℝ) + 2 * s
      set c_k : ℝ := MeasureTheory.fractionalKernelConst n (2 * s)
      have hc_k_pos : 0 < c_k :=
        MeasureTheory.fractionalKernelConst_pos n (by linarith only [hs₀]) (by linarith only [hs₁])
      have hα_pos : 0 < α := by positivity
      have hpt_lb : ∀ y ∈ D,
          (2 * α / D_max ^ (α + 2) * (lam - x₀ 0)) * (lam - y 0) ≤
            1 / ‖x₀ - y‖ ^ α - 1 / ‖x₀ - hyperplaneReflect lam y‖ ^ α := fun y hy ↦ by
        have hne : y ≠ x₀ := fun heq ↦ hD_out y hy (heq ▸ hx₀_cap.1)
        have ha : 0 < ‖x₀ - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
        have hdiff_sq : ‖x₀ - hyperplaneReflect lam y‖ ^ 2 - ‖x₀ - y‖ ^ 2 =
            4 * (lam - x₀ 0) * (lam - y 0) := by
          rw [norm_sub_hyperplaneReflect_sq]
        have hy_lt : y 0 < lam := (mem_leftHalfSpace_iff lam y).mp (hD_left hy)
        have hab : ‖x₀ - y‖ ^ 2 < ‖x₀ - hyperplaneReflect lam y‖ ^ 2 := by
          have hprod : 0 < 4 * (lam - x₀ 0) * (lam - y 0) :=
            mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx₀_lt)) (sub_pos.mpr hy_lt)
          linarith
        have hbB : ‖x₀ - hyperplaneReflect lam y‖ ^ 2 ≤ D_max ^ 2 := by
          have hd : ‖x₀ - hyperplaneReflect lam y‖ ≤ D_max :=
            (Metric.dist_le_diam_of_mem hΩ_bdd hx₀_cap.1 (hD_refl y hy)).trans hΩ_diam
          exact pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hmvt := inv_rpow_sub_inv_rpow_ge (p := α / 2) (by positivity) ha hab hbB
        have h1 : (‖x₀ - y‖ ^ 2) ^ (-(α / 2)) = 1 / ‖x₀ - y‖ ^ α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            show (2 : ℕ) * (-(α / 2)) = -α by push_cast; ring, Real.rpow_neg (norm_nonneg _),
            one_div]
        have h2 : (‖x₀ - hyperplaneReflect lam y‖ ^ 2) ^ (-(α / 2)) =
            1 / ‖x₀ - hyperplaneReflect lam y‖ ^ α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            show (2 : ℕ) * (-(α / 2)) = -α by push_cast; ring, Real.rpow_neg (norm_nonneg _),
            one_div]
        have h3 : (D_max ^ 2) ^ (-(α / 2) - 1) = 1 / D_max ^ (α + 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD_max.le,
            show (2 : ℕ) * (-(α / 2) - 1) = -(α + 2) by push_cast; ring,
            Real.rpow_neg hD_max.le, one_div]
        rw [h1, h2, h3, hdiff_sq] at hmvt
        calc (2 * α / D_max ^ (α + 2) * (lam - x₀ 0)) * (lam - y 0)
            = (α / 2) * (1 / D_max ^ (α + 2)) * (4 * (lam - x₀ 0) * (lam - y 0)) := by ring
          _ ≤ 1 / ‖x₀ - y‖ ^ α - 1 / ‖x₀ - hyperplaneReflect lam y‖ ^ α := hmvt
      have hint_lb : (2 * α / D_max ^ (α + 2) * (lam - x₀ 0)) * I_D ≤
          ∫ y in D, (1 / ‖x₀ - y‖ ^ α - 1 / ‖x₀ - hyperplaneReflect lam y‖ ^ α) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hD_int_wt.const_mul _) hint_diff hD_meas hpt_lb
      have hlap_ub : fracLaplacianPointwise s W x₀ ≤ -2 * eps * C_φ * (lam - x₀ 0) := by
        have h1 : -c_k * c₀ * (∫ y in D, (1 / ‖x₀ - y‖ ^ α -
            1 / ‖x₀ - hyperplaneReflect lam y‖ ^ α)) ≤
            -c_k * c₀ * ((2 * α / D_max ^ (α + 2) * (lam - x₀ 0)) * I_D) := by
          have hneg_c : -c_k * c₀ ≤ 0 := by nlinarith [hc_k_pos, hc₀]
          nlinarith [mul_le_mul_of_nonpos_left hint_lb hneg_c]
        have heq_rhs : -c_k * c₀ * ((2 * α / D_max ^ (α + 2) * (lam - x₀ 0)) * I_D) =
            -2 * eps * C_φ * (lam - x₀ 0) := by
          dsimp only [eps, c_k, α, I_D]
          have hDne : D_max ^ ((n : ℝ) + 2 * s + 2) ≠ 0 := (Real.rpow_pos_of_pos hD_max _).ne'
          field_simp [hDne, hC_φ.ne']
        linarith [hlap_le, h1, heq_rhs]
      have heps_pos : 0 < eps := by
        dsimp only [eps, I_D]
        have hDpos : 0 < D_max ^ ((n : ℝ) + 2 * s + 2) := Real.rpow_pos_of_pos hD_max _
        exact mul_pos (mul_pos (div_pos (mul_pos hc_k_pos hα_pos) (mul_pos hDpos hC_φ)) hc₀) hI_pos
      have hlap_lb : -(eps * (C_φ * (lam - x₀ 0))) ≤ fracLaplacianPointwise s W x₀ := by
        rw [hW_lap_eq]
        have h1 := (abs_le.mp (hφ_lap x₀ hx₀_left)).2
        nlinarith [heps_pos]
      have hdx : 0 < lam - x₀ 0 := sub_pos.mpr hx₀_lt
      have hstrict : 0 < eps * C_φ * (lam - x₀ 0) := by positivity
      linarith
  intro x hx
  have h := hW_nn x hx
  dsimp only [W] at h
  linarith

end QuantitativeHopf

end PaperLib.FractionalSobolev

end
