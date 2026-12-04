module

public import PaperLib.Analysis.FractionalSobolev.NonlocalMeanCurvature

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter

/-!
# Truncation and Lipschitz Ball Cutoff Energy Bounds on Convex Boundaries

This module establishes truncation stability and uniform radial Lipschitz cutoff energy bounds for
the fractional Gagliardo seminorm on the boundary `frontier Ω` of an open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.MeasureTheory.gagliardoEnergy_min_abs_le`: upper truncation of `|u|` does not increase
  `gagliardoEnergy`.
* `PaperLib.MeasureTheory.cutoffBall`, `PaperLib.MeasureTheory.cutoffBall_def`,
  `PaperLib.MeasureTheory.cutoffBall_nonneg`, `PaperLib.MeasureTheory.cutoffBall_le_one`,
  `PaperLib.MeasureTheory.cutoffBall_eq_one`, `PaperLib.MeasureTheory.cutoffBall_eq_zero`,
  `PaperLib.MeasureTheory.continuous_cutoffBall`,
  `PaperLib.MeasureTheory.hasCompactSupport_cutoffBall`,
  `PaperLib.MeasureTheory.abs_cutoffBall_sub_le`,
  `PaperLib.MeasureTheory.abs_cutoffBall_sub_le_one`:
  standard radial Lipschitz cutoff `max 0 (min 1 (2 - ‖x‖ / R))` and its regularity API.
* `PaperLib.MeasureTheory.gagliardoEnergy_cutoffBall_le`: uniform Gagliardo energy estimate for
  `x ↦ u x * cutoffBall R x` on `frontier Ω` via upper Ahlfors regularity.
* `PaperLib.MeasureTheory.limsup_gagliardoEnergy_cutoffBall_le`: asymptotic bound
  `Filter.limsup (fun R ↦ gagliardoEnergy n (frontier Ω) s p (fun x ↦ u x * cutoffBall R x))`
  is at most `gagliardoEnergy n (frontier Ω) s p u`.

## References

* E. Di Nezza, G. Palatucci, and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), `doi:10.1016/j.bulsci.2011.12.004`.
* L. Caffarelli and E. Valdinoci, *Uniform estimates and limiting arguments for nonlocal minimal
  surfaces*, Calc. Var. Partial Differential Equations (2010), `doi:10.1007/s00526-010-0359-6`.
* G. Leoni, *A First Course in Sobolev Spaces*, Amer. Math. Soc. (2017), `doi:10.1090/gsm/181`.
* R. Schneider, *Convex Bodies: The Brunn-Minkowski Theory*, Cambridge Univ. Press (2013),
  `doi:10.1017/cbo9781139003858`.
* V. Maz'ya and T. Shaposhnikova, *On the Bourgain, Brezis, and Mironescu theorem concerning
  limiting embeddings of fractional Sobolev spaces*, J. Funct. Anal. (2002),
  `doi:10.1006/jfan.2002.3955`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory _root_.MeasureTheory.Measure

private lemma ae_eq_of_aemeasurable {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) :
    ∃ u' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Measurable u' ∧
      μHE[n] {x ∈ M | u x ≠ u' x} = 0 := by
  obtain ⟨u', hu'_meas, hu_ae⟩ := hu
  refine ⟨u', hu'_meas, ?_⟩
  rw [EventuallyEq, ae_iff] at hu_ae
  have heq : {x ∈ M | u x ≠ u' x} = {x | ¬ u x = u' x} ∩ M := by ext x; simp [and_comm]
  rwa [heq, ← Measure.restrict_apply' hM]

private lemma two_rpow_neg_tsum_ne_top {p : ℝ} (hp : 0 < p) :
    (∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
  have hlt1 : (2 : ℝ≥0∞) ^ (-p) < 1 :=
    (ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top
      (neg_lt_zero.mpr hp)).trans_eq ENNReal.rpow_zero
  exact (tsub_pos_of_lt hlt1).ne'

/-! ### 1. Truncation and Lipschitz cutoff reduction -/

section TruncationAndCutoff

/-- Truncating `|u|` above at `K` does not increase `gagliardoEnergy` when `0 ≤ p`. -/
theorem gagliardoEnergy_min_abs_le {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s p : ℝ} (hp : 0 ≤ p) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ) :
    gagliardoEnergy n M s p (fun x ↦ min |u x| K) ≤ gagliardoEnergy n M s p u :=
  (gagliardoEnergy_min_const_le hp (fun x ↦ |u x|) K).trans (gagliardoEnergy_abs_le hp u)

/-- Standard radial Lipschitz cutoff function `max 0 (min 1 (2 - ‖x‖ / R))` equal to `1` on
`Metric.closedBall 0 R` and vanishing outside `Metric.ball 0 (2 * R)` for `0 < R`. -/
def cutoffBall {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) : ℝ :=
  max 0 (min 1 (2 - ‖x‖ / R))

/-- Unfolding lemma for `cutoffBall`. -/
theorem cutoffBall_def {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) :
    cutoffBall R x = max 0 (min 1 (2 - ‖x‖ / R)) := by
  rw [cutoffBall]

/-- The radial cutoff function `cutoffBall R x` is everywhere nonnegative. -/
theorem cutoffBall_nonneg {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) :
    0 ≤ cutoffBall R x := by
  rw [cutoffBall_def]; exact le_max_left _ _

/-- The radial cutoff function `cutoffBall R x` is everywhere at most `1`. -/
theorem cutoffBall_le_one {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) :
    cutoffBall R x ≤ 1 := by
  rw [cutoffBall_def]; exact max_le zero_le_one (min_le_left _ _)

/-- On `Metric.closedBall 0 R` (`‖x‖ ≤ R`) with `0 < R`, `cutoffBall R x` equals `1`. -/
theorem cutoffBall_eq_one {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R) {x : E}
    (hx : ‖x‖ ≤ R) : cutoffBall R x = 1 := by
  rw [cutoffBall_def]
  rw [min_eq_left (by linarith [div_le_one_of_le₀ hx hR.le]), max_eq_right zero_le_one]

/-- Outside `Metric.ball 0 (2 * R)` (`2 * R ≤ ‖x‖`) with `0 < R`, `cutoffBall R x` vanishes. -/
theorem cutoffBall_eq_zero {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R) {x : E}
    (hx : 2 * R ≤ ‖x‖) : cutoffBall R x = 0 := by
  rw [cutoffBall_def]
  exact max_eq_left ((min_le_right _ _).trans (by linarith [(le_div_iff₀ hR).mpr hx]))

/-- Continuity of the radial cutoff function `cutoffBall R`. -/
theorem continuous_cutoffBall {E : Type*} [NormedAddCommGroup E] (R : ℝ) :
    Continuous (cutoffBall (E := E) R) := by
  rw [funext (cutoffBall_def R)]
  exact continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_norm.div_const R)))

/-- In a proper normed space, `cutoffBall R` has compact support for every `0 < R`. -/
theorem hasCompactSupport_cutoffBall {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffBall (E := E) R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R)) ?_
  intro x hx
  rw [Function.mem_support, ne_eq] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hx (cutoffBall_eq_zero hR hlt.le)

/-- Global `1 / R`-Lipschitz bound for `cutoffBall R` when `0 < R`. -/
theorem abs_cutoffBall_sub_le {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R)
    (x y : E) : |cutoffBall R x - cutoffBall R y| ≤ ‖x - y‖ / R := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left ha, max_eq_left hb]
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · simp [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [min_eq_left ha, min_eq_left hb]
  rw [cutoffBall_def, cutoffBall_def]
  refine (hmax _ _).trans ((hmin _ _).trans ?_)
  rw [show (2 - ‖x‖ / R) - (2 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R by ring, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x)) hR.le

/-- Uniform oscillation bound `|cutoffBall R x - cutoffBall R y| ≤ 1`. -/
theorem abs_cutoffBall_sub_le_one {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x y : E) :
    |cutoffBall R x - cutoffBall R y| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [cutoffBall_le_one R x, cutoffBall_nonneg R y],
    by linarith [cutoffBall_le_one R y, cutoffBall_nonneg R x]⟩

private lemma real_add_rpow_le_delta {a b p δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) (hδ : 0 < δ) :
    (a + b) ^ p ≤ (1 + δ) ^ (p - 1) * a ^ p + (1 + δ⁻¹) ^ (p - 1) * b ^ p := by
  let θ : ℝ := (1 + δ)⁻¹
  have hθ_pos : 0 < θ := by positivity
  have h1θ_eq : 1 - θ = (1 + δ⁻¹)⁻¹ := by dsimp only [θ]; field_simp [hδ.ne']; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; positivity
  have hconv := (_root_.convexOn_rpow hp).2 (mem_Ici.mpr (by positivity : 0 ≤ a / θ))
    (mem_Ici.mpr (by positivity : 0 ≤ b / (1 - θ))) hθ_pos.le h1θ_pos.le (add_sub_cancel θ 1)
  simp only [smul_eq_mul, mul_div_cancel₀ _ hθ_pos.ne', mul_div_cancel₀ _ h1θ_pos.ne'] at hconv
  have hpow (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
      t * (x / t) ^ p = t⁻¹ ^ (p - 1) * x ^ p := by
    have ht' : 0 < t⁻¹ := inv_pos.mpr ht
    rw [div_eq_mul_inv, Real.mul_rpow hx ht'.le, Real.rpow_sub ht', Real.rpow_one,
      div_eq_mul_inv, inv_inv]
    ring
  have h1 : θ * (a / θ) ^ p = (1 + δ) ^ (p - 1) * a ^ p := by
    simpa [θ] using hpow θ a hθ_pos ha
  have h2 : (1 - θ) * (b / (1 - θ)) ^ p = (1 + δ⁻¹) ^ (p - 1) * b ^ p := by
    simpa [h1θ_eq] using hpow (1 - θ) b h1θ_pos hb
  linarith

private noncomputable def cutoffConst (n : ℕ) (s p : ℝ) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
    ((2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) * (∑' k : ℕ, ((2 : ℝ≥0∞) ^ (-((1 - s) * p))) ^ k) +
      (2 : ℝ≥0∞) ^ (n : ℝ) * (∑' k : ℕ, ((2 : ℝ≥0∞) ^ (-(s * p))) ^ k))

private lemma cutoffConst_ne_top {n : ℕ} {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p) :
    cutoffConst n s p ≠ ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)
    (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
      (two_rpow_neg_tsum_ne_top (mul_pos (sub_pos.mpr hs1) hp0))
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
      (two_rpow_neg_tsum_ne_top (mul_pos hs0 hp0))

private lemma lintegral_cutoffBall_diff_le {n : ℕ} {s p R : ℝ}
    (hs0 : 0 < s) (hp : 1 ≤ p) (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫⁻ x in frontier Ω,
      (ENNReal.ofReal |cutoffBall R x - cutoffBall R y|) ^ p /
        (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n] ≤
      cutoffConst n s p * (ENNReal.ofReal R) ^ (-(s * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun x ↦
    (ENNReal.ofReal |cutoffBall R x - cutoffBall R y|) ^ p /
      (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    frontier Ω ∩ Metric.ball y (R / 2 ^ k) ∩ {x | R / 2 ^ (k + 1) ≤ ‖x - y‖}
  let B : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    frontier Ω ∩ Metric.ball y (2 ^ (k + 1) * R) ∩ {x | 2 ^ k * R ≤ ‖x - y‖}
  have hcov : frontier Ω ⊆ {y} ∪ ((⋃ k : ℕ, A k) ∪ (⋃ k : ℕ, B k)) := by
    intro x hx
    by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ?_
      by_cases hball : ‖x - y‖ < R
      · refine Or.inl (mem_iUnion.mpr ?_)
        have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        have h1lt : 1 < R / ‖x - y‖ := (one_lt_div hpos).mpr hball
        have hex : ∃ k : ℕ, R / ‖x - y‖ ≤ (2 : ℝ) ^ (k + 1) := by
          obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / ‖x - y‖) one_lt_two
          exact ⟨N, hN.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ N))⟩
        classical
        let k := Nat.find hex
        have hk_le : R / ‖x - y‖ ≤ (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
        have hk_gt : (2 : ℝ) ^ k < R / ‖x - y‖ := by
          by_cases hk0 : k = 0
          · simpa [hk0] using h1lt
          · have hm := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
            push Not at hm
            rwa [show k - 1 + 1 = k by omega] at hm
        refine ⟨k, ⟨⟨hx, ?_⟩, ?_⟩⟩
        · rw [mem_ball, dist_eq_norm]
          exact (lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)).mpr
            (by rw [mul_comm]; exact (lt_div_iff₀ hpos).mp hk_gt)
        · exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1))).mpr
            (by rw [mul_comm]; exact (div_le_iff₀ hpos).mp hk_le)
      · refine Or.inr (mem_iUnion.mpr ?_)
        push Not at hball
        have hex : ∃ k : ℕ, ‖x - y‖ / R < (2 : ℝ) ^ (k + 1) := by
          obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖x - y‖ / R) one_lt_two
          exact ⟨N, hN.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ N))⟩
        classical
        let k := Nat.find hex
        have hk_lt : ‖x - y‖ / R < (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
        have hk_ge : (2 : ℝ) ^ k ≤ ‖x - y‖ / R := by
          by_cases hk0 : k = 0
          · simpa [hk0] using (one_le_div hR).mpr hball
          · have hm := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
            push Not at hm
            rwa [show k - 1 + 1 = k by omega] at hm
        refine ⟨k, ⟨⟨hx, ?_⟩, ?_⟩⟩
        · rw [mem_ball, dist_eq_norm]; exact (div_lt_iff₀ hR).mp hk_lt
        · exact (le_div_iff₀ hR).mp hk_ge
  have hfront_le : ∫⁻ x in frontier Ω, f x ∂μHE[n] ≤
      (∑' k : ℕ, ∫⁻ x in A k, f x ∂μHE[n]) + ∑' k : ℕ, ∫⁻ x in B k, f x ∂μHE[n] := by
    have hfy0 : ∫⁻ x in ({y} : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x ∂μHE[n] = 0 := by
      simp [f, ENNReal.zero_rpow_of_pos hp0, Measure.restrict_singleton]
    calc ∫⁻ x in frontier Ω, f x ∂μHE[n]
        ≤ ∫⁻ x in {y} ∪ ((⋃ k : ℕ, A k) ∪ (⋃ k : ℕ, B k)), f x ∂μHE[n] :=
          lintegral_mono_set hcov
      _ ≤ ∫⁻ x in {y}, f x ∂μHE[n] + ∫⁻ x in (⋃ k : ℕ, A k) ∪ (⋃ k : ℕ, B k), f x ∂μHE[n] :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in ⋃ k : ℕ, A k, f x ∂μHE[n]) + ∫⁻ x in ⋃ k : ℕ, B k, f x ∂μHE[n] := by
          rw [hfy0, zero_add]; exact lintegral_union_le _ _ _
      _ ≤ (∑' k : ℕ, ∫⁻ x in A k, f x ∂μHE[n]) + ∑' k : ℕ, ∫⁻ x in B k, f x ∂μHE[n] :=
          add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
  have hshell {r : ℝ} (hr : 0 < r) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (hS_meas : MeasurableSet S) (hS_sub : S ⊆ frontier Ω ∩ Metric.ball y r)
      {M : ℝ≥0∞} (hpt : ∀ x ∈ S, f x ≤ M) :
      ∫⁻ x in S, f x ∂μHE[n] ≤
        M * (((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal r) ^ n *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
    have hmeas : μHE[n] S ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal r) ^ n *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
      refine (measure_mono hS_sub).trans ?_
      simpa [finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le] using
        hΩ_conv.euclideanHausdorffMeasure_frontier_inter_ball_le hΩ_open y hr
    calc ∫⁻ x in S, f x ∂μHE[n]
        ≤ ∫⁻ _ in S, M ∂μHE[n] := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ hS_meas.nullMeasurableSet] with x hx
          exact hpt x hx
      _ = M * μHE[n] S := setLIntegral_const S M
      _ ≤ _ := by gcongr
  have hpow2 : ∀ m : ℕ, ∀ t : ℝ, (ENNReal.ofReal ((2 : ℝ) ^ m)) ^ t =
      (2 : ℝ≥0∞) ^ ((m : ℝ) * t) := fun m t ↦ by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← ENNReal.ofReal_rpow_of_pos two_pos,
      ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul]
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have hRne : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.mpr hR).ne'
  have hRtop : ENNReal.ofReal R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA_term : ∀ k : ℕ, ∫⁻ x in A k, f x ∂μHE[n] ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        (2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) * (ENNReal.ofReal R) ^ (-(s * p)) *
        ((2 : ℝ≥0∞) ^ (-((1 - s) * p))) ^ k := by
    intro k
    have hS_meas : MeasurableSet (A k) :=
      (isClosed_frontier.measurableSet.inter measurableSet_ball).inter
        (measurableSet_le continuous_const.measurable
          ((continuous_id.sub continuous_const).norm.measurable))
    refine (hshell (by positivity) (A k) hS_meas inter_subset_left
      (M := (2 : ℝ≥0∞) ^ (-(k : ℝ) * p) *
        (ENNReal.ofReal (R / 2 ^ (k + 1))) ^ (-((n : ℝ) + s * p)))
      (fun x ⟨⟨_, hxB⟩, hxL⟩ ↦ ?_)).trans_eq ?_
    · rw [mem_ball, dist_eq_norm] at hxB
      have hnum : (ENNReal.ofReal |cutoffBall R x - cutoffBall R y|) ^ p ≤
          (2 : ℝ≥0∞) ^ (-(k : ℝ) * p) := by
        have h1 : |cutoffBall R x - cutoffBall R y| ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
          (abs_cutoffBall_sub_le hR x y).trans <|
            (div_le_div_of_nonneg_right hxB.le hR.le).trans_eq <| by
              rw [div_div, mul_comm ((2 : ℝ) ^ k) R, ← div_div, div_self hR.ne', one_div,
                ← Real.rpow_natCast (2 : ℝ) k, Real.rpow_neg zero_le_two]
        have h2 : (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ)))) ^ p = (2 : ℝ≥0∞) ^ (-(k : ℝ) * p) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
            ← Real.rpow_mul zero_le_two, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
        exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hp0.le).trans_eq h2
      have hden : ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p))⁻¹ ≤
          (ENNReal.ofReal (R / 2 ^ (k + 1))) ^ (-((n : ℝ) + s * p)) := by
        rw [ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hxL) (by positivity))
      dsimp only [f]; rw [div_eq_mul_inv]; exact mul_le_mul' hnum hden
    · have hdiv (m : ℕ) (t : ℝ) : (ENNReal.ofReal (R / 2 ^ m)) ^ t =
          (ENNReal.ofReal R) ^ t * (2 : ℝ≥0∞) ^ (-(m : ℝ) * t) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hR.le, ENNReal.mul_rpow_of_ne_top hRtop
          ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos (pow_pos two_pos m),
          ENNReal.inv_rpow, ← ENNReal.rpow_neg, hpow2 m (-t),
          show (m : ℝ) * -t = -(m : ℝ) * t by ring]
      rw [hdiv (k + 1) (-((n : ℝ) + s * p)), ← ENNReal.rpow_natCast (ENNReal.ofReal (R / 2 ^ k)) n,
        hdiv k (n : ℝ), ← ENNReal.rpow_natCast ((2 : ℝ≥0∞) ^ (-((1 - s) * p))) k,
        ← ENNReal.rpow_mul]
      have hRcomb : (ENNReal.ofReal R) ^ (-((n : ℝ) + s * p)) * (ENNReal.ofReal R) ^ (n : ℝ) =
          (ENNReal.ofReal R) ^ (-(s * p)) := by
        rw [← ENNReal.rpow_add _ _ hRne hRtop]; congr 1; ring
      have h2comb : (2 : ℝ≥0∞) ^ (-(k : ℝ) * p) *
            (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * -((n : ℝ) + s * p)) *
            (2 : ℝ≥0∞) ^ (-(k : ℝ) * (n : ℝ)) =
          (2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) * (2 : ℝ≥0∞) ^ (-((1 - s) * p) * (k : ℝ)) := by
        rw [← ENNReal.rpow_add _ _ h2ne ENNReal.ofNat_ne_top,
          ← ENNReal.rpow_add _ _ h2ne ENNReal.ofNat_ne_top,
          ← ENNReal.rpow_add _ _ h2ne ENNReal.ofNat_ne_top]
        congr 1; push_cast; ring
      calc _ = ((n + 1 : ℕ) : ℝ≥0∞) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
              ((ENNReal.ofReal R) ^ (-((n : ℝ) + s * p)) * (ENNReal.ofReal R) ^ (n : ℝ)) *
              ((2 : ℝ≥0∞) ^ (-(k : ℝ) * p) *
                (2 : ℝ≥0∞) ^ (-((k + 1 : ℕ) : ℝ) * -((n : ℝ) + s * p)) *
                (2 : ℝ≥0∞) ^ (-(k : ℝ) * (n : ℝ))) := by ring
        _ = _ := by rw [hRcomb, h2comb]; ring
  have hB_term : ∀ k : ℕ, ∫⁻ x in B k, f x ∂μHE[n] ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        (2 : ℝ≥0∞) ^ (n : ℝ) * (ENNReal.ofReal R) ^ (-(s * p)) *
        ((2 : ℝ≥0∞) ^ (-(s * p))) ^ k := by
    intro k
    have hS_meas : MeasurableSet (B k) :=
      (isClosed_frontier.measurableSet.inter measurableSet_ball).inter
        (measurableSet_le continuous_const.measurable
          ((continuous_id.sub continuous_const).norm.measurable))
    refine (hshell (by positivity) (B k) hS_meas inter_subset_left
      (M := (ENNReal.ofReal (2 ^ k * R)) ^ (-((n : ℝ) + s * p)))
      (fun x ⟨_, hxL⟩ ↦ ?_)).trans_eq ?_
    · have hnum : (ENNReal.ofReal |cutoffBall R x - cutoffBall R y|) ^ p ≤ 1 := by
        calc (ENNReal.ofReal |cutoffBall R x - cutoffBall R y|) ^ p
            ≤ (ENNReal.ofReal 1) ^ p :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_cutoffBall_sub_le_one R x y))
                hp0.le
          _ = 1 := by simp
      have hden : ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p))⁻¹ ≤
          (ENNReal.ofReal (2 ^ k * R)) ^ (-((n : ℝ) + s * p)) := by
        rw [ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hxL) (by positivity))
      dsimp only [f]; rw [div_eq_mul_inv]
      exact (mul_le_mul' hnum hden).trans_eq (one_mul _)
    · have hmul (m : ℕ) (t : ℝ) : (ENNReal.ofReal (2 ^ m * R)) ^ t =
          (2 : ℝ≥0∞) ^ ((m : ℝ) * t) * (ENNReal.ofReal R) ^ t := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          hRtop, hpow2]
      rw [hmul k (-((n : ℝ) + s * p)), ← ENNReal.rpow_natCast (ENNReal.ofReal (2 ^ (k + 1) * R)) n,
        hmul (k + 1) (n : ℝ), ← ENNReal.rpow_natCast ((2 : ℝ≥0∞) ^ (-(s * p))) k,
        ← ENNReal.rpow_mul]
      have hRcomb : (ENNReal.ofReal R) ^ (-((n : ℝ) + s * p)) * (ENNReal.ofReal R) ^ (n : ℝ) =
          (ENNReal.ofReal R) ^ (-(s * p)) := by
        rw [← ENNReal.rpow_add _ _ hRne hRtop]; congr 1; ring
      have h2comb : (2 : ℝ≥0∞) ^ ((k : ℝ) * -((n : ℝ) + s * p)) *
            (2 : ℝ≥0∞) ^ (((k + 1 : ℕ) : ℝ) * (n : ℝ)) =
          (2 : ℝ≥0∞) ^ (n : ℝ) * (2 : ℝ≥0∞) ^ (-(s * p) * (k : ℝ)) := by
        rw [← ENNReal.rpow_add _ _ h2ne ENNReal.ofNat_ne_top,
          ← ENNReal.rpow_add _ _ h2ne ENNReal.ofNat_ne_top]
        congr 1; push_cast; ring
      calc _ = ((n + 1 : ℕ) : ℝ≥0∞) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
              ((ENNReal.ofReal R) ^ (-((n : ℝ) + s * p)) * (ENNReal.ofReal R) ^ (n : ℝ)) *
              ((2 : ℝ≥0∞) ^ ((k : ℝ) * -((n : ℝ) + s * p)) *
                (2 : ℝ≥0∞) ^ (((k + 1 : ℕ) : ℝ) * (n : ℝ))) := by ring
        _ = _ := by rw [hRcomb, h2comb]; ring
  calc ∫⁻ x in frontier Ω, f x ∂μHE[n]
      ≤ (∑' k : ℕ, ∫⁻ x in A k, f x ∂μHE[n]) + ∑' k : ℕ, ∫⁻ x in B k, f x ∂μHE[n] := hfront_le
    _ ≤ (∑' k : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
          (2 : ℝ≥0∞) ^ ((n : ℝ) + s * p) * (ENNReal.ofReal R) ^ (-(s * p)) *
          ((2 : ℝ≥0∞) ^ (-((1 - s) * p))) ^ k) +
        (∑' k : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
          (2 : ℝ≥0∞) ^ (n : ℝ) * (ENNReal.ofReal R) ^ (-(s * p)) *
          ((2 : ℝ≥0∞) ^ (-(s * p))) ^ k) := add_le_add (tsum_le_tsum hA_term) (tsum_le_tsum hB_term)
    _ = cutoffConst n s p * (ENNReal.ofReal R) ^ (-(s * p)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; dsimp only [cutoffConst]; ring

/-- **Gagliardo energy cutoff estimate on open convex boundaries.** For `s ∈ (0, 1)` and `1 ≤ p`,
there exists a universal finite constant `C` depending only on `n`, `s`, `p` such that for any
open convex `Ω`, any `a.e.` measurable `u` on `frontier Ω`, and any `R > 0`, `δ > 0`,
multiplying `u` by `cutoffBall R` satisfies
`gagliardoEnergy n (frontier Ω) s p (fun x ↦ u x * cutoffBall R x)
  ≤ (1 + δ)^(p - 1) * gagliardoEnergy n (frontier Ω) s p u
    + (1 + δ⁻¹)^(p - 1) * C * R^(-s * p) * ∫⁻ y in frontier Ω, |u y|^p ∂μHE[n]`. -/
theorem gagliardoEnergy_cutoffBall_le {n : ℕ} {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}, IsOpen Ω → Convex ℝ Ω →
        ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          AEMeasurable u (μHE[n].restrict (frontier Ω)) →
          ∀ {R δ : ℝ}, 0 < R → 0 < δ →
            gagliardoEnergy n (frontier Ω) s p (fun x ↦ u x * cutoffBall R x) ≤
              ENNReal.ofReal ((1 + δ) ^ (p - 1)) * gagliardoEnergy n (frontier Ω) s p u +
                ENNReal.ofReal ((1 + δ⁻¹) ^ (p - 1)) * C * (ENNReal.ofReal R) ^ (-(s * p)) *
                  ∫⁻ y in frontier Ω, (ENNReal.ofReal |u y|) ^ p ∂μHE[n] := by
  refine ⟨cutoffConst n s p, cutoffConst_ne_top hs0 hs1 hp,
    @fun Ω hΩ_open hΩ_conv u hu R δ hR hδ ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u', hu'_meas, hnull⟩ := ae_eq_of_aemeasurable isClosed_frontier.measurableSet hu
  have hu_ae : u =ᵐ[μHE[n].restrict (frontier Ω)] u' := by
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' isClosed_frontier.measurableSet]
    rwa [show {x | ¬ u x = u' x} ∩ frontier Ω = {x ∈ frontier Ω | u x ≠ u' x} by
      ext x; simp [and_comm]]
  have hg_congr : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      v₁ =ᵐ[μHE[n].restrict (frontier Ω)] v₂ →
      gagliardoEnergy n (frontier Ω) s p v₁ = gagliardoEnergy n (frontier Ω) s p v₂ := by
    intro v₁ v₂ hv
    simp only [gagliardoEnergy_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hv] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hv] with y hy
    rw [hx, hy]
  have hL_congr :
      ∫⁻ y in frontier Ω, (ENNReal.ofReal |u y|) ^ p ∂μHE[n] =
        ∫⁻ y in frontier Ω, (ENNReal.ofReal |u' y|) ^ p ∂μHE[n] := by
    refine lintegral_congr_ae ?_
    filter_upwards [hu_ae] with y hy; rw [hy]
  have hmul_ae : (fun x ↦ u x * cutoffBall R x) =ᵐ[μHE[n].restrict (frontier Ω)]
      (fun x ↦ u' x * cutoffBall R x) := by
    filter_upwards [hu_ae] with x hx; rw [hx]
  rw [hg_congr hmul_ae, hg_congr hu_ae, hL_congr]
  have : IsLocallyFiniteMeasure
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (frontier Ω)) := by
    simpa [finrank_euclideanSpace_fin] using
      hΩ_conv.isLocallyFiniteMeasure_euclideanHausdorffMeasure_restrict_frontier hΩ_open
  let η : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := cutoffBall R
  let cδ₁ : ℝ≥0∞ := ENNReal.ofReal ((1 + δ) ^ (p - 1))
  let cδ₂ : ℝ≥0∞ := ENNReal.ofReal ((1 + δ⁻¹) ^ (p - 1))
  let K₁ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal |u' x - u' y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)
  let K₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal |u' y|) ^ p *
      ((ENNReal.ofReal |η x - η y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p))
  have hpt : ∀ x y,
      (ENNReal.ofReal |u' x * η x - u' y * η y|) ^ p /
          (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ≤
        cδ₁ * K₁ x y + cδ₂ * K₂ x y := by
    intro x y
    have htri : |u' x * η x - u' y * η y| ≤ |u' x - u' y| + |u' y| * |η x - η y| := by
      have hsplit : u' x * η x - u' y * η y = (u' x - u' y) * η x + u' y * (η x - η y) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (cutoffBall_nonneg R x)]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (cutoffBall_le_one R x)) le_rfl
    have hrpow : (ENNReal.ofReal |u' x * η x - u' y * η y|) ^ p ≤
        cδ₁ * (ENNReal.ofReal |u' x - u' y|) ^ p +
          cδ₂ * ((ENNReal.ofReal |u' y|) ^ p * (ENNReal.ofReal |η x - η y|) ^ p) := by
      have h1 : (ENNReal.ofReal |u' x * η x - u' y * η y|) ^ p ≤
          (ENNReal.ofReal (|u' x - u' y| + |u' y| * |η x - η y|)) ^ p :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htri) hp0.le
      have h2 := ENNReal.ofReal_le_ofReal
        (real_add_rpow_le_delta (a := |u' x - u' y|) (b := |u' y| * |η x - η y|)
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hp hδ)
      have h1' : (ENNReal.ofReal |u' x * η x - u' y * η y|) ^ p ≤
          ENNReal.ofReal ((|u' x - u' y| + |u' y| * |η x - η y|) ^ p) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
        exact h1
      refine h1'.trans (h2.trans_eq ?_)
      rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    have hdiv (a b d : ℝ≥0∞) : (a + b) / d = a / d + b / d := by simp only [div_eq_mul_inv, add_mul]
    refine (ENNReal.div_le_div_right hrpow _).trans_eq ?_
    rw [hdiv]; simp only [K₁, K₂, div_eq_mul_inv, mul_assoc]
  have hK₂_meas : Measurable (Function.uncurry K₂) := by
    have hη_meas : Measurable η := (continuous_cutoffBall R).measurable
    refine (((continuous_abs.measurable.comp
      (hu'_meas.comp measurable_snd)).ennreal_ofReal.pow_const p).mul ?_)
    exact ((((continuous_abs.measurable.comp ((hη_meas.comp measurable_fst).sub
      (hη_meas.comp measurable_snd))).ennreal_ofReal).pow_const p).div
      ((continuous_fst.sub continuous_snd).norm.measurable.ennreal_ofReal.pow_const _))
  have hK₂_swap :
      (∫⁻ x in frontier Ω, ∫⁻ y in frontier Ω, K₂ x y ∂μHE[n] ∂μHE[n]) =
        ∫⁻ y in frontier Ω, ∫⁻ x in frontier Ω, K₂ x y ∂μHE[n] ∂μHE[n] :=
    lintegral_lintegral_swap hK₂_meas.aemeasurable
  have hc1_top : cδ₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2_top : cδ₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  calc gagliardoEnergy n (frontier Ω) s p (fun x ↦ u' x * η x)
      = ∫⁻ x in frontier Ω, ∫⁻ y in frontier Ω,
          (ENNReal.ofReal |u' x * η x - u' y * η y|) ^ p /
            (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n] ∂μHE[n] :=
        gagliardoEnergy_def _ _ _ _ _
    _ ≤ ∫⁻ x in frontier Ω, ∫⁻ y in frontier Ω, (cδ₁ * K₁ x y + cδ₂ * K₂ x y)
          ∂μHE[n] ∂μHE[n] := by
        refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ∫⁻ x in frontier Ω,
          ((∫⁻ y in frontier Ω, cδ₁ * K₁ x y ∂μHE[n]) +
            ∫⁻ y in frontier Ω, cδ₂ * K₂ x y ∂μHE[n]) ∂μHE[n] := by
        refine lintegral_congr fun x ↦ lintegral_add_right' _ ?_
        exact (hK₂_meas.comp (measurable_const.prodMk measurable_id)).const_mul cδ₂ |>.aemeasurable
    _ = (∫⁻ x in frontier Ω, ∫⁻ y in frontier Ω, cδ₁ * K₁ x y ∂μHE[n] ∂μHE[n]) +
          ∫⁻ x in frontier Ω, ∫⁻ y in frontier Ω, cδ₂ * K₂ x y ∂μHE[n] ∂μHE[n] := by
        refine lintegral_add_right' _ ?_
        exact (Measurable.lintegral_prod_right' (hK₂_meas.const_mul cδ₂)).aemeasurable
    _ = cδ₁ * gagliardoEnergy n (frontier Ω) s p u' +
          cδ₂ * ∫⁻ x in frontier Ω, ∫⁻ y in frontier Ω, K₂ x y ∂μHE[n] ∂μHE[n] := by
        simp_rw [lintegral_const_mul' _ _ hc1_top, lintegral_const_mul' _ _ hc2_top,
          gagliardoEnergy_def]
        rfl
    _ = cδ₁ * gagliardoEnergy n (frontier Ω) s p u' +
          cδ₂ * ∫⁻ y in frontier Ω, ∫⁻ x in frontier Ω, K₂ x y ∂μHE[n] ∂μHE[n] := by
        rw [hK₂_swap]
    _ = cδ₁ * gagliardoEnergy n (frontier Ω) s p u' +
          cδ₂ * ∫⁻ y in frontier Ω, (ENNReal.ofReal |u' y|) ^ p *
            ∫⁻ x in frontier Ω,
              (ENNReal.ofReal |η x - η y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)
              ∂μHE[n] ∂μHE[n] := by
        congr 2; refine lintegral_congr fun y ↦ ?_
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    _ ≤ cδ₁ * gagliardoEnergy n (frontier Ω) s p u' +
          cδ₂ * ∫⁻ y in frontier Ω, (ENNReal.ofReal |u' y|) ^ p *
            (cutoffConst n s p * (ENNReal.ofReal R) ^ (-(s * p))) ∂μHE[n] := by
        gcongr with y
        exact lintegral_cutoffBall_diff_le hs0 hp hR hΩ_open hΩ_conv y
    _ = ENNReal.ofReal ((1 + δ) ^ (p - 1)) * gagliardoEnergy n (frontier Ω) s p u' +
          ENNReal.ofReal ((1 + δ⁻¹) ^ (p - 1)) * cutoffConst n s p *
            (ENNReal.ofReal R) ^ (-(s * p)) *
            ∫⁻ y in frontier Ω, (ENNReal.ofReal |u' y|) ^ p ∂μHE[n] := by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (cutoffConst_ne_top hs0 hs1 hp)
          (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top))]
        ring

/-- **Asymptotic cutoff energy bound on open convex boundaries.** For `s ∈ (0, 1)`, `1 ≤ p`,
open convex `Ω`, and `u ∈ L^p(frontier Ω)`, the truncated functions `x ↦ u x * cutoffBall R x`
satisfy `limsup_{R → ∞} gagliardoEnergy n (frontier Ω) s p (u * cutoffBall R) ≤ gagliardoEnergy u`.
-/
theorem limsup_gagliardoEnergy_cutoffBall_le {n : ℕ} {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict (frontier Ω)))
    (hu_lp : ∫⁻ y in frontier Ω, (ENNReal.ofReal |u y|) ^ p ∂μHE[n] < ⊤) :
    Filter.limsup (fun R : ℝ ↦ gagliardoEnergy n (frontier Ω) s p (fun x ↦ u x * cutoffBall R x))
        Filter.atTop ≤
      gagliardoEnergy n (frontier Ω) s p u := by
  by_cases htop : gagliardoEnergy n (frontier Ω) s p u = ⊤
  · rw [htop]; exact le_top
  obtain ⟨C, hC_top, hcut⟩ := gagliardoEnergy_cutoffBall_le (n := n) hs0 hs1 hp
  have h_delta : ∀ δ : ℝ, 0 < δ →
      Filter.limsup (fun R : ℝ ↦ gagliardoEnergy n (frontier Ω) s p (fun x ↦ u x * cutoffBall R x))
          Filter.atTop ≤
        ENNReal.ofReal ((1 + δ) ^ (p - 1)) * gagliardoEnergy n (frontier Ω) s p u := by
    intro δ hδ
    let A : ℝ≥0∞ := ENNReal.ofReal ((1 + δ⁻¹) ^ (p - 1)) * C *
      ∫⁻ y in frontier Ω, (ENNReal.ofReal |u y|) ^ p ∂μHE[n]
    have hA_top : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_top)
      hu_lp.ne
    have hsp_pos : 0 < s * p := mul_pos hs0 (zero_lt_one.trans_le hp)
    have hR_tend : Tendsto (fun R : ℝ ↦ (ENNReal.ofReal R) ^ (-(s * p))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun R : ℝ ↦ R ^ (-(s * p))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hsp_pos
      have hcongr : ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (R ^ (-(s * p))) = (ENNReal.ofReal R) ^ (-(s * p)) := by
        filter_upwards [eventually_gt_atTop 0] with R hR
        exact (ENNReal.ofReal_rpow_of_pos hR).symm
      exact (by simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
        Tendsto (fun R : ℝ ↦ ENNReal.ofReal (R ^ (-(s * p)))) atTop (𝓝 0)).congr' hcongr
    have hRHS_tend : Tendsto (fun R : ℝ ↦
        ENNReal.ofReal ((1 + δ) ^ (p - 1)) * gagliardoEnergy n (frontier Ω) s p u +
          A * (ENNReal.ofReal R) ^ (-(s * p))) atTop
        (𝓝 (ENNReal.ofReal ((1 + δ) ^ (p - 1)) * gagliardoEnergy n (frontier Ω) s p u)) := by
      simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hR_tend (Or.inr hA_top))
    refine le_of_le_of_eq (Filter.limsup_le_limsup ?_) hRHS_tend.limsup_eq
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact (hcut hΩ_open hΩ_conv hu hR hδ).trans_eq (by dsimp only [A]; ring)
  have htend_delta : Tendsto (fun δ : ℝ ↦
      ENNReal.ofReal ((1 + δ) ^ (p - 1)) * gagliardoEnergy n (frontier Ω) s p u)
      (𝓝[>] (0 : ℝ)) (𝓝 (gagliardoEnergy n (frontier Ω) s p u)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ (p - 1)) 0 :=
        (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((1 + δ) ^ (p - 1))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal h1
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr htop)
  exact ge_of_tendsto htend_delta
    (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact h_delta δ (mem_Ioi.mp hδ))

end TruncationAndCutoff

/-! ### 2. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for `cutoffBall` and
`gagliardoEnergy_cutoffBall_le` on the unit circle `frontier (Metric.ball 0 1)`: multiplying the
constant function `1` by `cutoffBall 1` equals `1` everywhere on the unit circle, has compact
support, has positive `L^1`-norm `2 * π` on the unit circle, and satisfies
`gagliardoEnergy_cutoffBall_le` with a finite universal constant `C ≠ ⊤`. -/
private theorem gagliardoEnergy_cutoffBall_witness_euclideanFinTwo :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
      let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
      HasCompactSupport (cutoffBall (E := EuclideanSpace ℝ (Fin 2)) 1) ∧
        (∀ x ∈ frontier Ω, u x * cutoffBall 1 x = 1) ∧
        (∫⁻ y in frontier Ω, (ENNReal.ofReal |u y|) ^ (1 : ℝ) ∂μHE[1] =
          ENNReal.ofReal (2 * Real.pi)) ∧
        gagliardoEnergy 1 (frontier Ω) (1 / 2) 1 (fun x ↦ u x * cutoffBall 1 x) ≤
          ENNReal.ofReal ((1 + (1 : ℝ)) ^ ((1 : ℝ) - 1)) *
              gagliardoEnergy 1 (frontier Ω) (1 / 2) 1 u +
            ENNReal.ofReal ((1 + (1 : ℝ)⁻¹) ^ ((1 : ℝ) - 1)) * C *
              (ENNReal.ofReal 1) ^ (-((1 / 2 : ℝ) * 1)) *
              ∫⁻ y in frontier Ω, (ENNReal.ofReal |u y|) ^ (1 : ℝ) ∂μHE[1] := by
  obtain ⟨C, hC_top, hC⟩ := gagliardoEnergy_cutoffBall_le (n := 1) (s := 1 / 2) (p := 1)
    (by norm_num) (by norm_num) le_rfl
  refine ⟨C, hC_top, hasCompactSupport_cutoffBall one_pos, ?_, ?_, ?_⟩
  · intro x hx
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hx
    simp [cutoffBall_eq_one one_pos hx.le]
  · simp [Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo.2.1]
  · exact hC (isOpen_ball : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (convex_ball 0 1) (u := fun _ ↦ 1) aemeasurable_const (R := 1) (δ := 1) one_pos one_pos

end Witnesses

end PaperLib.MeasureTheory

end
