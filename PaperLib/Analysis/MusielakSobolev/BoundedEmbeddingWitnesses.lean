/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.ConjugateScaling
public import PaperLib.Analysis.MusielakSobolev.FractionalCalculus

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Musielak--Sobolev Bounded-Domain Witnesses and Sharpness

Pure standard-axiom base cases, joint domain witnesses, and sharpness counterexamples for
fractional Musielak--Sobolev embeddings on bounded domains `Ω ⊆ ℝ^d`:

1. **Empty-domain base case**: `empty_boundedEmbedding` verifies critical Musielak--Orlicz
   membership and norm control on `Ω = ∅`.
2. **Non-degenerate 3D joint witness**: `openUnitLatticeCube_boundedEmbedding_witness` exhibits a
   nontrivial fractional Musielak--Sobolev space on `openUnitLatticeCube 3` satisfying all scaling,
   unit, Lipschitz-domain, subcritical, and `TwoPointA1` hypotheses simultaneously.
3. **Necessity of `TwoPointA1` (`diagJumpKernel`)**: `diagJumpKernel` satisfies `IsGenNFunction`,
   uniform scaling `(2, 4)` with `(1 / 2) * 4 < 3`, and uniform unit bounds `(1 / 4, 1 / 2)` on
   `Metric.ball 0 1 ⊆ ℝ³`, yet violates `TwoPointA1` (`not_twoPointA1_diagJumpKernel`) and admits
   a uniformly bounded tent sequence diverging in `L^{\widehat{G}_x^*}`
   (`exists_not_continuous_embedding_without_twoPointA1`).
4. **Supercritical sharpness**: `not_fracDonaldsonTrudinger_of_supercritical` packages the failure
   of `FracDonaldsonTrudinger` when `s * ℓ > d`.
-/

namespace MeasureTheory

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace

noncomputable section
public section

/-! ### 1. Empty-domain base case and joint 3D bounded-domain witness -/

section BaseWitnesses

/-- **Empty-domain base case**: on `Ω = ∅ ⊆ ℝ^d`, every `u ∈ W^{s, G}(∅)` belongs to
`L^{\widehat{G}_x^*}(∅)` with Luxemburg norm `0 ≤ 1 * ‖u‖`. -/
theorem empty_boundedEmbedding {d : ℕ} {s : ℝ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    (u : FractionalMusielakSobolev d s G (∅ : Set (EuclideanSpace ℝ (Fin d)))) :
    MemGenMusielakOrlicz (fun x ↦ fracSobolevConjugate d s (diagTrace G x)) u
      (volume.restrict (∅ : Set (EuclideanSpace ℝ (Fin d)))) ∧
    musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate d s (diagTrace G x)) u
      (volume.restrict (∅ : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1 * ‖u‖ := by
  have hzero : eMusielakLuxemburgNorm (fun x ↦ fracSobolevConjugate d s (diagTrace G x))
      (⇑u) (volume.restrict (∅ : Set (EuclideanSpace ℝ (Fin d)))) = 0 :=
    (congrArg (fun μ ↦ eMusielakLuxemburgNorm
        (fun x ↦ fracSobolevConjugate d s (diagTrace G x)) (⇑u) μ)
        (Measure.restrict_empty (μ := volume))).trans
      (eMusielakLuxemburgNorm_zero_measure _ _)
  refine ⟨⟨u.aestronglyMeasurable, by rw [hzero]; simp⟩, ?_⟩
  rw [musielakLuxemburgNorm_def, hzero, ENNReal.toReal_zero]
  exact mul_nonneg zero_le_one (norm_nonneg u)

private lemma hasScalingBounds_rpow_div {p : ℝ} (_hp : 1 < p) :
    HasScalingBounds (fun t : ℝ ↦ |t| ^ p / p) p p := by
  rw [hasScalingBounds_iff]
  intro ρ hρ t ht
  have heq : |ρ * t| ^ p / p = t ^ p * (|ρ| ^ p / p) := by
    rw [abs_of_nonneg (mul_nonneg hρ ht), abs_of_nonneg hρ, Real.mul_rpow hρ ht, mul_div_assoc,
      mul_comm (ρ ^ p)]
    ring
  simp only [simonenkoLower_def, simonenkoUpper_def, min_self, max_self, heq]
  exact ⟨le_rfl, le_rfl⟩

/-- **Joint bounded-domain witness**: `Ω = openUnitLatticeCube 3 ⊆ ℝ³`, `s = 1 / 2`, and
`G(x, y, t) = |t| ^ 2 / 2` simultaneously satisfy boundedness, Lipschitz-domain regularity,
`IsGenNFunction`, uniform scaling `(2, 2)`, uniform unit bounds `(1 / 2, 1 / 2)`, `TwoPointA1`,
subcriticality `s * m < 3`, and nontriviality of `W^{s, G}(Ω)`. -/
theorem openUnitLatticeCube_boundedEmbedding_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := openUnitLatticeCube 3
    let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ _ t ↦ |t| ^ (2 : ℝ) / 2
    Bornology.IsBounded Ω ∧
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) ∧
    IsGenNFunction (uncurryTwoPoint G) ∧
    HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) 2 2 ∧
    UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) (1 / 2) (1 / 2) ∧
    TwoPointA1 3 Ω G 1 ∧
    ((1 / 2 : ℝ) * 2 < ((2 + 1 : ℕ) : ℝ)) ∧
    ∃ _ : Fact (IsGenNFunction (uncurryTwoPoint G)),
      ∃ u : FractionalMusielakSobolev 3 (1 / 2) G Ω, u ≠ 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := openUnitLatticeCube 3
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun _ _ t ↦ |t| ^ (2 : ℝ) / 2
  have hG : IsGenNFunction (uncurryTwoPoint G) :=
    (isNFunction_rpow_div one_lt_two).isGenNFunction_const
  have hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) 2 2 :=
    fun _ _ ↦ hasScalingBounds_rpow_div one_lt_two
  have hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) (1 / 2) (1 / 2) :=
    ⟨by positivity, le_rfl, fun _ _ ↦ by simp [uncurryTwoPoint_apply, G]⟩
  have hbdd : Bornology.IsBounded Ω := isBounded_openLatticeCube 3 1 0
  have hlip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) :=
    isLipschitzDomain_openLatticeCube 2 1 0
  have ha1 : TwoPointA1 3 Ω G 1 := twoPointA1_const 3 Ω (fun t ↦ |t| ^ (2 : ℝ) / 2)
  refine ⟨hbdd, hlip, hG, hsc, hb, ha1, by norm_num, ⟨hG⟩, ?_⟩
  let _ : Fact (IsGenNFunction (uncurryTwoPoint G)) := ⟨hG⟩
  let c : EuclideanSpace ℝ (Fin 3) := openLatticeCubeCenter 3 1 0
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ max 0 (1 / 4 - ‖x - c‖)
  have hflip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have h1 : |max 0 (1 / 4 - ‖x - c‖) - max 0 (1 / 4 - ‖y - c‖)| ≤
        |(1 / 4 - ‖x - c‖) - (1 / 4 - ‖y - c‖)| := by
      rcases le_total 0 (1 / 4 - ‖x - c‖) with hx | hx <;>
        rcases le_total 0 (1 / 4 - ‖y - c‖) with hy | hy
      · simp only [max_eq_right hx, max_eq_right hy, le_rfl]
      · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
        exact le_trans (by linarith) (le_abs_self _)
      · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
        exact le_trans (by linarith) (neg_le_abs _)
      · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]
    refine h1.trans ?_
    rw [show (1 / 4 - ‖x - c‖) - (1 / 4 - ‖y - c‖) = ‖y - c‖ - ‖x - c‖ by ring]
    exact (abs_norm_sub_norm_le (y - c) (x - c)).trans_eq (by
      rw [show (y - c) - (x - c) = -(x - y) by abel, norm_neg])
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (1 / 4))
      fun x hx ↦ ?_
    by_contra hnc
    have hlt : 1 / 4 < ‖x - c‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnc
    exact hx (max_eq_left (by linarith))
  have hf_mem : MemFractionalMusielakSobolev 3 (1 / 2) G Ω f :=
    memFractionalMusielakSobolev_of_lipschitzWith_of_hasCompactSupport (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hG hsc hb Ω hflip hsupp
  refine ⟨hf_mem.toFractionalMusielakSobolev f, fun hu0 ↦ ?_⟩
  have hae_f0 : f =ᵐ[volume.restrict Ω] 0 := by
    refine (FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev hf_mem).symm.trans ?_
    rw [hu0]
    exact FractionalMusielakSobolev.coeFn_zero
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball c (1 / 8)
  have hS_sub : S ⊆ Ω := fun x hx ↦ by
    dsimp only [Ω]
    rw [openUnitLatticeCube_def, mem_openLatticeCube_iff]
    intro i
    have hxi : |x i - c i| < 1 / 8 := by
      have h1 : |x i - c i| ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) i
      exact h1.trans_lt (by simpa [S, Metric.mem_ball, dist_eq_norm] using hx)
    have hci : c i = 1 / 2 := by simp [c, openLatticeCubeCenter_apply]
    rw [hci, abs_lt] at hxi
    simp only [Pi.zero_apply, Int.cast_zero, one_mul, zero_add]
    constructor <;> linarith
  have hS_pos : 0 < volume.restrict Ω S := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hS_sub]
    exact Metric.measure_ball_pos volume c (by norm_num)
  have hx_ex : ∃ x ∈ S, f x = 0 := by
    by_contra hnone
    push Not at hnone
    have hle0 : volume.restrict Ω S ≤ volume.restrict Ω {x | f x ≠ 0} :=
      measure_mono fun x hx ↦ hnone x hx
    have hmeas0 : volume.restrict Ω {x | f x ≠ 0} = 0 := by
      simpa using ae_iff.1 hae_f0
    rw [hmeas0] at hle0
    exact hS_pos.not_ge hle0
  obtain ⟨x, hxS, hfx⟩ := hx_ex
  have hlt : ‖x - c‖ < 1 / 8 := by simpa [S, Metric.mem_ball, dist_eq_norm] using hxS
  have hpos : 1 / 8 ≤ f x := (by linarith : 1 / 8 ≤ 1 / 4 - ‖x - c‖).trans (le_max_right _ _)
  linarith [show f x = 0 from hfx]

end BaseWitnesses

/-! ### 2. Necessity of `TwoPointA1` via the diagonal-jump kernel -/

section DiagJumpSharpness

/-- **Diagonal-jump two-point kernel**: `G(x, x, t) = |t| ^ 4 / 4` on the diagonal and
`G(x, y, t) = |t| ^ 2 / 2` off the diagonal. Satisfies `IsGenNFunction`, uniform scaling `(2, 4)`
with `(1 / 2) * 4 < 3`, and `(ℬ_f)` (`1 / 4, 1 / 2`), yet breaks `TwoPointA1` and the critical
bounded-domain embedding in `ℝ³` for `s = 1 / 2`. -/
@[expose]
def diagJumpKernel {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  if x = y then |t| ^ (4 : ℝ) / 4 else |t| ^ (2 : ℝ) / 2

theorem diagJumpKernel_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    diagJumpKernel x y t = if x = y then |t| ^ (4 : ℝ) / 4 else |t| ^ (2 : ℝ) / 2 := rfl

@[simp]
theorem diagJumpKernel_diag {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    diagJumpKernel x x t = |t| ^ (4 : ℝ) / 4 := by
  simp [diagJumpKernel_def]

@[simp]
theorem diagJumpKernel_of_ne {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) (t : ℝ) :
    diagJumpKernel x y t = |t| ^ (2 : ℝ) / 2 := by
  simp [diagJumpKernel_def, hxy]

@[simp]
theorem diagTrace_diagJumpKernel {d : ℕ} :
    diagTrace (diagJumpKernel (d := d)) = fun _ t ↦ |t| ^ (4 : ℝ) / 4 := by
  ext x t; simp [diagTrace_apply]

theorem isGenNFunction_diagJumpKernel {d : ℕ} :
    IsGenNFunction (uncurryTwoPoint (diagJumpKernel (d := d))) := by
  rw [isGenNFunction_iff]
  refine ⟨fun t ↦ ?_, fun p ↦ ?_⟩
  · have hm : MeasurableSet (Set.diagonal (EuclideanSpace ℝ (Fin d))) :=
      isClosed_diagonal.measurableSet
    simpa only [uncurryTwoPoint_def, diagJumpKernel_def] using
      Measurable.ite hm measurable_const measurable_const
  · change IsNFunction (diagJumpKernel p.1 p.2)
    by_cases h : p.1 = p.2
    · have heq : diagJumpKernel p.1 p.2 = fun t ↦ |t| ^ (4 : ℝ) / 4 :=
        funext fun t ↦ by simp [h]
      rw [heq]; exact isNFunction_rpow_div (by norm_num : (1 : ℝ) < 4)
    · have heq : diagJumpKernel p.1 p.2 = fun t ↦ |t| ^ (2 : ℝ) / 2 :=
        funext fun t ↦ by simp [h]
      rw [heq]; exact isNFunction_rpow_div (by norm_num : (1 : ℝ) < 2)

theorem hasUniformScalingBounds_diagJumpKernel {d : ℕ} :
    HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint (diagJumpKernel (d := d))) 2 4 := by
  rw [hasUniformScalingBoundsOn_iff]
  intro p _
  rw [hasScalingBounds_iff]
  intro ρ hρ t ht
  by_cases h : p.1 = p.2
  · have heq := hasScalingBounds_rpow_div (by norm_num : (1 : ℝ) < 4)
    have h4 := hasScalingBounds_iff.1 heq ρ hρ t ht
    simp only [simonenkoLower_def, simonenkoUpper_def, min_self, max_self] at h4
    simp only [uncurryTwoPoint_apply, diagJumpKernel_def,
      ite_eq_left_iff.2 (fun hn ↦ (hn h).elim), simonenkoLower_def, simonenkoUpper_def]
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h4.1,
      h4.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · have heq := hasScalingBounds_rpow_div (by norm_num : (1 : ℝ) < 2)
    have h2 := hasScalingBounds_iff.1 heq ρ hρ t ht
    simp only [simonenkoLower_def, simonenkoUpper_def, min_self, max_self] at h2
    simp only [uncurryTwoPoint_apply, diagJumpKernel_def,
      ite_eq_right_iff.2 (fun he ↦ (h he).elim), simonenkoLower_def, simonenkoUpper_def]
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h2.1,
      h2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

theorem uniformUnitBounds_diagJumpKernel {d : ℕ} :
    UniformUnitBoundsOn Set.univ (uncurryTwoPoint (diagJumpKernel (d := d))) (1 / 4) (1 / 2) := by
  rw [uniformUnitBoundsOn_iff]
  refine ⟨by norm_num, by norm_num, fun p _ ↦ ?_⟩
  by_cases h : p.1 = p.2
  · simp [uncurryTwoPoint_apply, h]; norm_num
  · simp [uncurryTwoPoint_apply, h]; norm_num

private lemma volume_ball_three_eq (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) =
      ENNReal.ofReal (r ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have h1 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 3))) c hr
  have hlt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤ := measure_ball_lt_top
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hlt.ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le 3)] at h1
  simpa [Measure.real_def] using h1

/-- **Necessity of `TwoPointA1` (negative witness)**: `diagJumpKernel` fails `TwoPointA1` on
`Metric.ball 0 1 ⊆ ℝ³` for every `β : ℝ`. -/
theorem not_twoPointA1_diagJumpKernel (β : ℝ) :
    ¬ TwoPointA1 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) diagJumpKernel β := by
  intro ⟨hβ0, hβ1, h⟩
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤).ne
  let δ : ℝ := min 1 (β ^ 8 / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  let r : ℝ := min (1 / 2) ((δ / (2 * V₁)) ^ ((1 : ℝ) / 3))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr3_le : r ^ 3 ≤ δ / (2 * V₁) := by
    have hle : r ≤ (δ / (2 * V₁)) ^ ((1 : ℝ) / 3) := min_le_right _ _
    calc r ^ 3 = r ^ (3 : ℝ) := (Real.rpow_natCast r 3).symm
      _ ≤ ((δ / (2 * V₁)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) :=
          Real.rpow_le_rpow hr_pos.le hle (by norm_num)
      _ = δ / (2 * V₁) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
  have hrV_lt : r ^ 3 * V₁ ≤ δ / 2 := by
    calc r ^ 3 * V₁ ≤ (δ / (2 * V₁)) * V₁ := mul_le_mul_of_nonneg_right hr3_le hV₁_pos.le
      _ = δ / 2 := by field_simp
  have hvol_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) =
      ENNReal.ofReal (r ^ 3 * V₁) := volume_ball_three_eq 0 hr_pos
  have hvol_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) ≤ 1 := by
    rw [hvol_eq, ENNReal.ofReal_le_one]
    exact hrV_lt.trans (by linarith [min_le_left (1 : ℝ) (β ^ 8 / 4)])
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (r / 2)
  have hy_ne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ y := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq
    simp [y] at h0
    linarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.ball 0 r ∩ Metric.ball 0 1 :=
    ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self zero_lt_one⟩
  have hy_mem : y ∈ Metric.ball 0 r ∩ Metric.ball 0 1 := by
    have hyn : ‖y‖ = r / 2 := by
      simp [y, PiLp.norm_single, Real.norm_of_nonneg (half_pos hr_pos).le]
    refine ⟨?_, ?_⟩ <;> simp only [Metric.mem_ball, dist_zero_right, hyn] <;> linarith
  let t : ℝ := 2 / β ^ 2
  have ht_nn : 0 ≤ t := by positivity
  have hdiag_t : diagTrace (diagJumpKernel (d := 3)) 0 t = 4 / β ^ 8 := by
    simp only [diagTrace_diagJumpKernel (d := 3)]
    rw [abs_of_nonneg ht_nn]
    have hpow : (2 / β ^ 2) ^ (4 : ℝ) = (2 / β ^ 2) ^ (4 : ℕ) := Real.rpow_natCast _ 4
    rw [hpow]; ring
  have hge1 : 1 ≤ diagTrace (diagJumpKernel (d := 3)) 0 t := by
    rw [hdiag_t]
    have hb8 : β ^ 8 ≤ 1 := pow_le_one₀ hβ0.le hβ1
    exact (by norm_num : (1 : ℝ) ≤ 4 / 1).trans (div_le_div_of_nonneg_left (by norm_num)
      (pow_pos hβ0 8) hb8)
  have hle_vol : diagTrace (diagJumpKernel (d := 3)) 0 t ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)).toReal⁻¹ := by
    rw [hdiag_t, hvol_eq, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr_pos.le 3) hV₁_pos.le)]
    have h1 : r ^ 3 * V₁ ≤ β ^ 8 / 4 :=
      hrV_lt.trans (by linarith [min_le_right (1 : ℝ) (β ^ 8 / 4)])
    have hpos_v : 0 < r ^ 3 * V₁ := mul_pos (pow_pos hr_pos 3) hV₁_pos
    calc 4 / β ^ 8 = (β ^ 8 / 4)⁻¹ := by field_simp
      _ ≤ (r ^ 3 * V₁)⁻¹ := inv_anti₀ hpos_v h1
  have hbad := (h 0 r hr_pos hvol_le 0 h0_mem y hy_mem 0 h0_mem t ht_nn).1 hge1 hle_vol
  have hL : diagTrace (diagJumpKernel (d := 3)) 0 (β * t) = 4 / β ^ 4 := by
    simp only [diagTrace_diagJumpKernel (d := 3)]
    rw [abs_of_nonneg (mul_nonneg hβ0.le ht_nn)]
    have hbt : β * t = 2 / β := by dsimp [t]; field_simp
    have h4 : (2 / β) ^ (4 : ℝ) = (2 / β) ^ (4 : ℕ) := Real.rpow_natCast _ 4
    rw [hbt, h4]; ring
  have hR : diagJumpKernel (d := 3) 0 y t = 2 / β ^ 4 := by
    rw [diagJumpKernel_of_ne hy_ne, abs_of_nonneg ht_nn]
    have h2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
    rw [h2]; dsimp [t]; ring
  rw [hL, hR] at hbad
  have hpos4 : 0 < 1 / β ^ 4 := div_pos zero_lt_one (pow_pos hβ0 4)
  linarith [show 4 / β ^ 4 = 4 * (1 / β ^ 4) by ring, show 2 / β ^ 4 = 2 * (1 / β ^ 4) by ring]

private lemma setLIntegral_compl_closedBall_rpow_neg_four (x : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (Metric.closedBall x R)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) ∂volume =
      ENNReal.ofReal (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * R⁻¹) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨0, EuclideanSpace.single 0 1, fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
      simp at this⟩⟩
  have hlt : (-4 : ℝ) < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-4 : ℝ))
      (Metric.closedBall 0 R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin 3))
      (mu := volume) hR).2 hlt
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) x
  have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
  have hpre : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z + x) ⁻¹' (Metric.closedBall x R)ᶜ =
      (Metric.closedBall 0 R)ᶜ := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  have hshift : ∫⁻ y in (Metric.closedBall x R)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) ∂volume =
      ∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ,
        ENNReal.ofReal (‖z‖ ^ (-4 : ℝ)) ∂volume := by
    rw [← hpres.setLIntegral_comp_preimage_emb hemb _ (Metric.closedBall x R)ᶜ, hpre]
    refine setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun z _ ↦ ?_
    simp [norm_neg]
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
  congr 1
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
  have h_ind : (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (Metric.closedBall 0 R)ᶜ.indicator (fun w ↦ ‖w‖ ^ (-4 : ℝ)) z) =
      fun z ↦ (Set.Ioi R).indicator (fun t : ℝ ↦ t ^ (-4 : ℝ)) ‖z‖ := by
    ext z
    by_cases hz : z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ
    · have hz' : ‖z‖ ∈ Set.Ioi R := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      simp [hz, hz']
    · have hz' : ‖z‖ ∉ Set.Ioi R := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      simp [hz, hz']
  rw [h_ind, integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  rw [← mul_assoc]
  congr 1
  have h_mul : ∫ t in Ioi (0 : ℝ), t ^ (2 : ℕ) * (Set.Ioi R).indicator (fun u ↦ u ^ (-4 : ℝ)) t =
      ∫ t in Ioi R, t ^ (-2 : ℝ) := by
    have heq : (fun t : ℝ ↦ t ^ (2 : ℕ) * (Set.Ioi R).indicator (fun u ↦ u ^ (-4 : ℝ)) t) =
        (Set.Ioi R).indicator (fun t : ℝ ↦ t ^ (2 : ℕ) * t ^ (-4 : ℝ)) := by
      ext t; by_cases ht : t ∈ Set.Ioi R <;> simp [ht]
    rw [heq, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR.le]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hR.trans ht
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
    norm_num
  rw [h_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- **Sharpness of `TwoPointA1` for the critical bounded embedding**: `diagJumpKernel` in `ℝ³`
with `s = 1 / 2` and `Ω = Metric.ball 0 1` satisfies every non-`TwoPointA1` hypothesis of
`fractionalMusielakSobolev_continuous_embedding_bounded`, yet no constant `C > 0` makes the
critical embedding `W^{1/2, G}(Ω) ↪ L^{\widehat{G}_x^*}(Ω)` continuous. -/
theorem exists_not_continuous_embedding_without_twoPointA1 :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let G := diagJumpKernel (d := 3)
    let _ : Fact (IsGenNFunction (uncurryTwoPoint G)) := ⟨isGenNFunction_diagJumpKernel⟩
    Bornology.IsBounded Ω ∧
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) ∧
    HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) 2 4 ∧
    UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) (1 / 4) (1 / 2) ∧
    ((1 / 2 : ℝ) * 4 < ((2 + 1 : ℕ) : ℝ)) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : FractionalMusielakSobolev 3 (1 / 2) G Ω,
      MemGenMusielakOrlicz (fun x ↦ fracSobolevConjugate 3 (1 / 2) (diagTrace G x)) u
        (volume.restrict Ω) ∧
      musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (1 / 2) (diagTrace G x)) u
        (volume.restrict Ω) ≤ C * ‖u‖ := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let G := diagJumpKernel (d := 3)
  let _ : Fact (IsGenNFunction (uncurryTwoPoint G)) := ⟨isGenNFunction_diagJumpKernel⟩
  refine ⟨isBounded_ball, Metric.isLipschitzDomain_ball_euclideanSpace 0 1,
    hasUniformScalingBounds_diagJumpKernel, uniformUnitBounds_diagJumpKernel, by norm_num, ?_⟩
  rintro ⟨C, hC_pos, hC⟩
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤).ne
  let Φ₄ : ℝ → ℝ := fun t ↦ |t| ^ (4 : ℝ) / 4
  have hΦ₄ : IsNFunction Φ₄ := isNFunction_rpow_div (by norm_num : (1 : ℝ) < 4)
  have hsc₄ : HasScalingBounds Φ₄ 4 4 := hasScalingBounds_rpow_div (by norm_num : (1 : ℝ) < 4)
  have hsc_u : HasUniformScalingBoundsOn Set.univ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ Φ₄) 4 4 :=
    fun _ _ ↦ hsc₄
  have hdt : FracDonaldsonTrudinger 3 (1 / 2) Φ₄ :=
    (hsc_u.fracDonaldsonTrudingerOn (by norm_num) (by norm_num) hΦ₄.isGenNFunction_const
      (by norm_num) le_rfl (by norm_num : (1 / 2 : ℝ) * 4 < (3 : ℕ))) 0 (mem_univ 0)
  let K₀ : ℝ := max 1 (fracSobolevConjugateInv 3 (1 / 2) Φ₄ 1)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp12 : fracSobolevConjugateExp 3 (1 / 2) 4 = 12 := by
    rw [fracSobolevConjugateExp_def]; norm_num
  have hstar_lb : ∀ t : ℝ, K₀ ≤ |t| → (|t| / K₀) ^ (12 : ℝ) ≤ fracSobolevConjugate 3 (1 / 2) Φ₄ t :=
    fun t ht ↦ by
      rw [← hexp12]
      exact HasScalingBounds.rpow_le_fracSobolevConjugate_of_inv_one_le
        (by norm_num) (by norm_num) hΦ₄ (by norm_num) le_rfl hsc₄ (by norm_num) hdt
        (K₀ := fracSobolevConjugateInv 3 (1 / 2) Φ₄ 1) le_rfl ht
  let M₀ : ℝ := (V₁ / 4 + 1) + (30 * V₁ ^ 2 + 1)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let M : ℝ := max 1 (C * M₀ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : ℝ := 2 * M * K₀
  have hA_pos : 0 < A := by positivity
  let B₀ : ℝ := V₁ / (64 * A ^ 12)
  have hB₀_pos : 0 < B₀ := by positivity
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 2 (max (A ^ 2) (B₀⁻¹ + 1)))
  have hk2 : 2 ≤ k := by
    exact_mod_cast (le_max_left (2 : ℝ) (max (A ^ 2) (B₀⁻¹ + 1)) |>.trans hk_gt.le)
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk_A : A ^ 2 < k :=
    (le_max_left (A ^ 2) (B₀⁻¹ + 1)).trans_lt ((le_max_right (2 : ℝ) _).trans_lt hk_gt)
  have hk_B : B₀⁻¹ + 1 < k :=
    (le_max_right (A ^ 2) (B₀⁻¹ + 1)).trans_lt ((le_max_right (2 : ℝ) _).trans_lt hk_gt)
  let R : ℝ := 1 / (2 * (k : ℝ))
  have hR_pos : 0 < R := by positivity
  let H : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hk_pos _
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ H * max 0 (1 - 2 * (k : ℝ) * ‖x‖)
  have hf_lip : LipschitzWith ⟨2 * (k : ℝ) * H, by positivity⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |f x - f y| ≤ 2 * (k : ℝ) * H * ‖x - y‖
    have h0 : |max 0 (1 - 2 * (k : ℝ) * ‖x‖) - max 0 (1 - 2 * (k : ℝ) * ‖y‖)| ≤
        2 * (k : ℝ) * ‖x - y‖ := by
      have h1 : |max 0 (1 - 2 * (k : ℝ) * ‖x‖) - max 0 (1 - 2 * (k : ℝ) * ‖y‖)| ≤
          |(1 - 2 * (k : ℝ) * ‖x‖) - (1 - 2 * (k : ℝ) * ‖y‖)| := by
        rcases le_total 0 (1 - 2 * (k : ℝ) * ‖x‖) with hx | hx <;>
          rcases le_total 0 (1 - 2 * (k : ℝ) * ‖y‖) with hy | hy
        · simp only [max_eq_right hx, max_eq_right hy, le_rfl]
        · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
          exact le_trans (by linarith) (le_abs_self _)
        · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
          exact le_trans (by linarith) (neg_le_abs _)
        · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]
      refine h1.trans ?_
      rw [show (1 - 2 * (k : ℝ) * ‖x‖) - (1 - 2 * (k : ℝ) * ‖y‖) =
          (2 * (k : ℝ)) * (‖y‖ - ‖x‖) by ring, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le y x).trans_eq (by
        rw [show y - x = -(x - y) by abel, norm_neg])) (by positivity)
    rw [← mul_sub, abs_mul, abs_of_nonneg hH_pos.le]
    calc H * |max 0 (1 - 2 * (k : ℝ) * ‖x‖) - max 0 (1 - 2 * (k : ℝ) * ‖y‖)|
        ≤ H * (2 * (k : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left h0 hH_pos.le
      _ = 2 * (k : ℝ) * H * ‖x - y‖ := by ring
  have hf_zero_of_ge : ∀ x, R ≤ ‖x‖ → f x = 0 := fun x hx ↦ by
    have h1 : 1 - 2 * (k : ℝ) * ‖x‖ ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * k)
      have hmul : 2 * (k : ℝ) * R = 1 := by dsimp [R]; field_simp
      linarith
    simp [f, max_eq_left h1]
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
      by_contra hnc
      have hlt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnc
      exact hx (hf_zero_of_ge x hlt.le)
  have hf_mem : MemFractionalMusielakSobolev 3 (1 / 2) G Ω f :=
    memFractionalMusielakSobolev_of_lipschitzWith_of_hasCompactSupport (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) isGenNFunction_diagJumpKernel
      hasUniformScalingBounds_diagJumpKernel uniformUnitBounds_diagJumpKernel Ω hf_lip hf_supp
  let u : FractionalMusielakSobolev 3 (1 / 2) G Ω := hf_mem.toFractionalMusielakSobolev f
  have hae_u : ⇑u =ᵐ[volume.restrict Ω] f :=
    FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev hf_mem
  have hf_le_H : ∀ x, |f x| ≤ H := fun x ↦ by
    have h0 : 0 ≤ f x := mul_nonneg hH_pos.le (le_max_left _ _)
    have h1 : max 0 (1 - 2 * (k : ℝ) * ‖x‖) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ 2 * (k : ℝ) * ‖x‖ := by positivity
      linarith)
    rw [abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left h1 hH_pos.le).trans_eq (mul_one H)
  have hH4 : H ^ (4 : ℝ) = (k : ℝ) ^ 3 := by
    dsimp [H]
    rw [← Real.rpow_mul hk_pos.le, show (3 : ℝ) / 4 * 4 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hH2 : H ^ 2 = (k : ℝ) ^ ((3 : ℝ) / 2) := by
    dsimp [H]; rw [← Real.rpow_natCast H 2, ← Real.rpow_mul hk_pos.le]; norm_num
  have hdiag_mod : genMusielakModular (diagTrace G) f (volume.restrict Ω) ≤
      ENNReal.ofReal (V₁ / 4) := by
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (2 * R)
    have h1 : genMusielakModular (diagTrace G) f (volume.restrict Ω) ≤
        ∫⁻ x in B, ENNReal.ofReal ((k : ℝ) ^ 3 / 4) ∂volume := by
      rw [genMusielakModular_def]
      calc ∫⁻ x in Ω, ENNReal.ofReal (diagTrace G x ‖f x‖) ∂volume
          ≤ ∫⁻ x, ENNReal.ofReal (diagTrace G x ‖f x‖) ∂volume :=
            lintegral_mono' (Measure.restrict_le_self) le_rfl
        _ ≤ ∫⁻ x in B, ENNReal.ofReal ((k : ℝ) ^ 3 / 4) ∂volume := by
            rw [← lintegral_indicator measurableSet_ball]
            refine lintegral_mono fun x ↦ ?_
            by_cases hxB : x ∈ B
            · dsimp only [G]
              rw [Set.indicator_of_mem hxB, diagTrace_diagJumpKernel]
              dsimp only
              rw [Real.norm_eq_abs, abs_abs]
              refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by norm_num))
              calc |f x| ^ (4 : ℝ) ≤ H ^ (4 : ℝ) :=
                    Real.rpow_le_rpow (abs_nonneg _) (hf_le_H x) (by norm_num)
                _ = (k : ℝ) ^ 3 := hH4
            · have hge : R ≤ ‖x‖ := by
                have : 2 * R ≤ ‖x‖ := by
                  simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hxB
                linarith
              dsimp only [G]
              rw [Set.indicator_of_notMem hxB, hf_zero_of_ge x hge]
              simp
    refine h1.trans ?_
    rw [setLIntegral_const, volume_ball_three_eq 0 (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2R : (2 * R) ^ 3 = (k : ℝ)⁻¹ ^ 3 := by dsimp [R]; field_simp
    rw [h2R]
    calc (k : ℝ) ^ 3 / 4 * ((k : ℝ)⁻¹ ^ 3 * V₁) = V₁ / 4 := by field_simp
      _ ≤ V₁ / 4 := le_rfl
  have hdiag_norm : ‖u.toMusielakOrlicz‖ ≤ V₁ / 4 + 1 := by
    rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def,
      eMusielakLuxemburgNorm_congr_ae (FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
        hf_mem)]
    have hdiag_mod' : genMusielakModular (diagTrace diagJumpKernel) f (volume.restrict Ω) ≤
        ENNReal.ofReal (V₁ / 4) := hdiag_mod
    have hle := (eMusielakLuxemburgNorm_le_genMusielakModular_add_one
      isGenNFunction_diagJumpKernel.diagTrace f (volume.restrict Ω)).trans
      (add_le_add hdiag_mod' le_rfl)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one] at hle
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  -- Bound Gagliardo modular over univ × univ
  have hgagl_mod : fracGagliardoModular 3 (1 / 2) G Ω f ≤ ENNReal.ofReal (30 * V₁ ^ 2) := by
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (2 * R)
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal ((f x - f y) ^ 2 / 2) / edist x y ^ (4 : ℝ)
    have hF_meas : Measurable (Function.uncurry F) := by
      have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / 2) :=
        ENNReal.measurable_ofReal.comp
          ((((hf_lip.continuous.comp continuous_fst).sub
            (hf_lip.continuous.comp continuous_snd)).pow 2).div_const 2).measurable
      exact hm1.div ((continuous_fst.edist continuous_snd).measurable.pow_const 4)
    have hF_symm : ∀ x y, F x y = F y x := fun x y ↦ by
      simp only [F, edist_comm, sub_sq]
      ring_nf
    have hmod_le : fracGagliardoModular 3 (1 / 2) G Ω f ≤
        ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) *
            F p.1 p.2 ∂(volume.prod volume) := by
      rw [fracGagliardoModular_def, genMusielakModular_def]
      calc ∫⁻ p, ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot (1 / 2) f p‖)
              ∂(fracGagliardoMeasure 3 Ω)
          ≤ ∫⁻ p, ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot (1 / 2) f p‖)
              ∂(fracGagliardoMeasure 3 Set.univ) :=
            lintegral_mono' (fracGagliardoMeasure_mono (subset_univ Ω)) le_rfl
        _ = ∫⁻ p in Set.univ ×ˢ Set.univ,
              ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot (1 / 2) f p‖) /
                edist p.1 p.2 ^ (3 : ℝ) ∂(volume.prod volume) :=
            lintegral_fracGagliardoMeasure_eq_setLIntegral (by norm_num) Set.univ _
        _ ≤ ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
              (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) *
                F p.1 p.2 ∂(volume.prod volume) := by
            rw [Set.univ_prod_univ, setLIntegral_univ]
            refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
            rcases eq_or_ne x y with rfl | hxy
            · dsimp only [G]; simp [fracDiffQuot_diag]
            · have hpos_d : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
              have hpt : ENNReal.ofReal (uncurryTwoPoint G (x, y) ‖fracDiffQuot (1 / 2) f (x, y)‖) /
                  edist x y ^ (3 : ℝ) = F x y := by
                dsimp only [G]
                rw [uncurryTwoPoint_apply, diagJumpKernel_of_ne hxy, Real.norm_eq_abs, abs_abs,
                  fracDiffQuot_def]
                have hsq : |((f x - f y) / ‖x - y‖ ^ (1 / 2 : ℝ))| ^ (2 : ℝ) / 2 =
                    (f x - f y) ^ 2 / 2 / ‖x - y‖ := by
                  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, div_pow,
                    ← Real.rpow_natCast (‖x - y‖ ^ _) 2, Nat.cast_ofNat, ← Real.rpow_mul hpos_d.le,
                    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
                  ring
                rw [hsq]
                dsimp only [F]
                rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                  ENNReal.ofReal_rpow_of_pos hpos_d,
                  ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d 3),
                  ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d 4)]
                congr 1
                rw [div_div, mul_comm ‖x - y‖ _, ← Real.rpow_add_one hpos_d.ne',
                  show (3 : ℝ) + 1 = 4 by norm_num]
              rw [hpt]
              by_cases hxB : x ∈ B
              · simp only [Set.indicator_of_mem hxB]
                exact le_mul_of_one_le_left' (le_add_right le_rfl)
              · by_cases hyB : y ∈ B
                · simp only [Set.indicator_of_mem hyB]
                  exact le_mul_of_one_le_left' (le_add_left le_rfl)
                · have hxR : R ≤ ‖x‖ := by
                    have : 2 * R ≤ ‖x‖ := by
                      simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hxB
                    linarith
                  have hyR : R ≤ ‖y‖ := by
                    have : 2 * R ≤ ‖y‖ := by
                      simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hyB
                    linarith
                  simp [F, hf_zero_of_ge x hxR, hf_zero_of_ge y hyR]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
        ∫⁻ y, F x y ∂volume ≤ ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) := fun x ↦ by
      have hsplit : ∫⁻ y, F x y ∂volume ≤
          ∫⁻ y in Metric.closedBall x R, F x y ∂volume +
            ∫⁻ y in (Metric.closedBall x R)ᶜ, F x y ∂volume := by
        calc ∫⁻ y, F x y ∂volume
            = ∫⁻ y in Metric.closedBall x R ∪ (Metric.closedBall x R)ᶜ, F x y ∂volume := by
              rw [union_compl_self, setLIntegral_univ]
          _ ≤ ∫⁻ y in Metric.closedBall x R, F x y ∂volume +
              ∫⁻ y in (Metric.closedBall x R)ᶜ, F x y ∂volume :=
              lintegral_union_le _ _ _
      have hnear : ∫⁻ y in Metric.closedBall x R, F x y ∂volume ≤
          ENNReal.ofReal (3 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) := by
        have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ₑ ^ (-2 : ℝ) :=
          (measurable_const.sub measurable_id).eNorm.pow_const _
        have hle_pt : ∀ y, F x y ≤ ENNReal.ofReal (2 * (k : ℝ) ^ 2 * H ^ 2) *
            ‖x - y‖ₑ ^ (-2 : ℝ) := fun y ↦ by
          rcases eq_or_ne x y with rfl | hxy
          · simp [F]
          · have hpos_d : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
            have hlip_bd : (f x - f y) ^ 2 / 2 ≤ 2 * (k : ℝ) ^ 2 * H ^ 2 * ‖x - y‖ ^ 2 := by
              have hd := hf_lip.dist_le_mul x y
              change |f x - f y| ≤ 2 * (k : ℝ) * H * ‖x - y‖ at hd
              have hsq : (f x - f y) ^ 2 ≤ (2 * (k : ℝ) * H * ‖x - y‖) ^ 2 := by
                rw [← sq_abs (f x - f y)]
                exact sq_le_sq' (by linarith [abs_nonneg (f x - f y), hd]) hd
              linarith
            calc F x y ≤ ENNReal.ofReal (2 * (k : ℝ) ^ 2 * H ^ 2 * ‖x - y‖ ^ 2) /
                    edist x y ^ (4 : ℝ) :=
                  ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hlip_bd) _
              _ = ENNReal.ofReal (2 * (k : ℝ) ^ 2 * H ^ 2) * ‖x - y‖ₑ ^ (-2 : ℝ) := by
                  rw [ENNReal.ofReal_mul (by positivity), mul_div_assoc]
                  congr 1
                  rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                    ENNReal.ofReal_rpow_of_pos hpos_d,
                    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d 4),
                    ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_sub hpos_d]
                  norm_num
        refine (setLIntegral_mono_ae' isClosed_closedBall.measurableSet
          (ae_of_all _ fun y _ ↦ hle_pt y)).trans ?_
        have hs_fin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-2 : ℝ) := by
          rw [finrank_euclideanSpace_fin]; norm_num
        rw [lintegral_const_mul _ hm,
          TauCeti.setLIntegral_closedBall_enorm_sub_rpow hs_fin hR_pos.le x,
          finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Nat.cast_ofNat]
        rw [show (3 : ℝ) + -2 = 1 by norm_num, Real.rpow_one, div_one R, hH2]
        have heq : 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (3 * V₁ * R) =
            3 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2) := by
          have hkpow : (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * R =
              (1 / 2) * (k : ℝ) ^ ((5 : ℝ) / 2) := by
            dsimp [R]
            calc (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (1 / (2 * (k : ℝ)))
                = (1 / 2) * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ)⁻¹) := by
                  rw [← Real.rpow_natCast (k : ℝ) 2, Nat.cast_ofNat]; ring
              _ = (1 / 2) * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-1 : ℝ)) := by
                  rw [Real.rpow_neg_one]
              _ = (1 / 2) * (k : ℝ) ^ ((5 : ℝ) / 2) := by
                  rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; norm_num
          calc 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (3 * V₁ * R)
              = 6 * V₁ * ((k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * R) := by ring
            _ = 6 * V₁ * ((1 / 2) * (k : ℝ) ^ ((5 : ℝ) / 2)) := by rw [hkpow]
            _ = 3 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2) := by ring
        change 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (3 * V₁ * R) ≤
          3 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)
        exact le_of_eq heq
      have hfar : ∫⁻ y in (Metric.closedBall x R)ᶜ, F x y ∂volume ≤
          ENNReal.ofReal (12 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) := by
        have hle_pt : ∀ y ∈ (Metric.closedBall x R)ᶜ, F x y ≤ ENNReal.ofReal (2 * H ^ 2) *
            ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) := fun y hy ↦ by
          have hpos_d : 0 < ‖x - y‖ := by
            have h1 : R < ‖y - x‖ := by
              simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy
            rw [norm_sub_rev] at h1
            exact hR_pos.trans h1
          have hsq_bd : (f x - f y) ^ 2 / 2 ≤ 2 * H ^ 2 := by
            have h1 : |f x - f y| ≤ 2 * H :=
              (abs_sub (f x) (f y)).trans (by linarith [hf_le_H x, hf_le_H y])
            have h2 : (f x - f y) ^ 2 ≤ (2 * H) ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (f x - f y)]) h1
            linarith
          calc F x y ≤ ENNReal.ofReal (2 * H ^ 2) / edist x y ^ (4 : ℝ) :=
                ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsq_bd) _
            _ = ENNReal.ofReal (2 * H ^ 2) * ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) := by
                rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                  ENNReal.div_eq_inv_mul, mul_comm,
                  ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos_d 4),
                  ← Real.rpow_neg hpos_d.le]
        have hm_far : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
            ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) :=
          ENNReal.measurable_ofReal.comp
            ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const _)
        refine (setLIntegral_mono_ae' isClosed_closedBall.measurableSet.compl
          (ae_of_all _ hle_pt)).trans ?_
        rw [lintegral_const_mul _ hm_far, setLIntegral_compl_closedBall_rpow_neg_four x hR_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [hH2]
        have hR_inv : R⁻¹ = 2 * (k : ℝ) := by dsimp [R]; field_simp
        rw [hR_inv]
        have hpow : (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) = (k : ℝ) ^ ((5 : ℝ) / 2) := by
          nth_rw 2 [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_add hk_pos]
          norm_num
        calc 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (3 * V₁ * (2 * k))
            = 12 * V₁ * ((k : ℝ) ^ ((3 : ℝ) / 2) * k) := by ring
          _ = 12 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2) := by rw [hpow]
      calc ∫⁻ y, F x y ∂volume
          ≤ ENNReal.ofReal (3 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) +
              ENNReal.ofReal (12 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) :=
            hsplit.trans (add_le_add hnear hfar)
        _ = ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hg1_meas : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 :=
      ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul hF_meas
    have hg2_meas : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2 :=
      ((measurable_const.indicator measurableSet_ball).comp measurable_snd).mul hF_meas
    have hprod1 : ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 ∂(volume.prod volume) ≤
        ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) * volume B := by
      rw [lintegral_prod _ hg1_meas.aemeasurable]
      have heq_x : ∀ x, ∫⁻ y, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * F x y ∂volume =
          B.indicator (fun z ↦ ∫⁻ y, F z y ∂volume) x := fun x ↦ by
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          simp only [one_mul]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
          simp only [zero_mul, lintegral_zero]
      simp_rw [heq_x]
      rw [lintegral_indicator (s := B) measurableSet_ball]
      calc ∫⁻ x in B, ∫⁻ y, F x y ∂volume ∂volume
          ≤ ∫⁻ _ in B, ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) ∂volume :=
            lintegral_mono fun x ↦ hinner x
        _ = ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) * volume B :=
            setLIntegral_const B _
    have hprod2 : ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2 ∂(volume.prod volume) ≤
        ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) * volume B := by
      rw [lintegral_prod_symm _ hg2_meas.aemeasurable]
      have heq_y : ∀ y, ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * F x y ∂volume =
          B.indicator (fun z ↦ ∫⁻ x, F z x ∂volume) y := fun y ↦ by
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          simp only [one_mul]
          exact lintegral_congr fun x ↦ hF_symm x y
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
          simp only [zero_mul, lintegral_zero]
      simp_rw [heq_y]
      rw [lintegral_indicator (s := B) measurableSet_ball]
      calc ∫⁻ y in B, ∫⁻ x, F y x ∂volume ∂volume
          ≤ ∫⁻ _ in B, ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) ∂volume :=
            lintegral_mono fun y ↦ hinner y
        _ = ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) * volume B :=
            setLIntegral_const B _
    calc fracGagliardoModular 3 (1 / 2) G Ω f
        ≤ ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
            (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 +
              B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2) ∂(volume.prod volume) := by
          refine hmod_le.trans (lintegral_mono fun p ↦ ?_)
          rw [add_mul]
      _ = (∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 ∂(volume.prod volume)) +
            (∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2 ∂(volume.prod volume)) :=
          lintegral_add_left hg1_meas _
      _ ≤ ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) * volume B +
            ENNReal.ofReal (15 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) * volume B :=
          add_le_add hprod1 hprod2
      _ = ENNReal.ofReal (30 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2)) * volume B := by
          rw [← two_mul, ← mul_assoc]
          congr 1
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (30 * V₁ ^ 2) := by
          dsimp only [B]
          rw [volume_ball_three_eq 0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2R : (2 * R) ^ 3 = (k : ℝ)⁻¹ ^ 3 := by dsimp [R]; field_simp
          rw [h2R]
          have hpow : (k : ℝ) ^ ((5 : ℝ) / 2) * (k : ℝ)⁻¹ ^ 3 = (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [inv_pow, ← Real.rpow_natCast (k : ℝ) 3, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
              ← Real.rpow_add hk_pos]
            norm_num
          have hle1 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
          calc 30 * V₁ * (k : ℝ) ^ ((5 : ℝ) / 2) * ((k : ℝ)⁻¹ ^ 3 * V₁)
              = 30 * V₁ ^ 2 * ((k : ℝ) ^ ((5 : ℝ) / 2) * (k : ℝ)⁻¹ ^ 3) := by ring
            _ = 30 * V₁ ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hpow]
            _ ≤ 30 * V₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = 30 * V₁ ^ 2 := mul_one _
  have hgagl_norm : ‖u.diffQuotOrlicz‖ ≤ 30 * V₁ ^ 2 + 1 := by
    rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def,
      eMusielakLuxemburgNorm_congr_ae ((FractionalMusielakSobolev.coeFn_diffQuotOrlicz u).trans
        (fracDiffQuot_congr_ae (1 / 2) hae_u))]
    have hgagl_mod' : genMusielakModular (uncurryTwoPoint diagJumpKernel)
        (fracDiffQuot (1 / 2) f) (fracGagliardoMeasure 3 Ω) ≤ ENNReal.ofReal (30 * V₁ ^ 2) := by
      rwa [← fracGagliardoModular_def]
    have hle := (eMusielakLuxemburgNorm_le_genMusielakModular_add_one
      isGenNFunction_diagJumpKernel (fracDiffQuot (1 / 2) f) (fracGagliardoMeasure 3 Ω)).trans
      (add_le_add hgagl_mod' le_rfl)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one] at hle
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hu_norm_le : ‖u‖ ≤ M₀ := by
    rw [FractionalMusielakSobolev.norm_def]
    exact add_le_add hdiag_norm hgagl_norm
  obtain ⟨hmem_star, hnorm_star⟩ := hC u
  have hnorm_lt_M : musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (1 / 2) (diagTrace G x))
      u (volume.restrict Ω) ≤ M :=
    hnorm_star.trans (le_trans (mul_le_mul_of_nonneg_left hu_norm_le hC_pos.le)
      (le_trans (by linarith : C * M₀ ≤ C * M₀ + 1) (le_max_right _ _)))
  let Mnn : ℝ≥0 := ⟨M, hM_pos.le⟩
  have he_le_M : eMusielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (1 / 2) (diagTrace G x))
      u (volume.restrict Ω) ≤ (Mnn : ℝ≥0∞) := by
    have htop := hmem_star.eMusielakLuxemburgNorm_lt_top.ne
    dsimp only [G, Ω] at hnorm_lt_M ⊢
    rw [← ENNReal.ofReal_toReal htop, ← musielakLuxemburgNorm_def]
    exact (ENNReal.ofReal_le_ofReal hnorm_lt_M).trans_eq (ENNReal.ofReal_coe_nnreal (p := Mnn))
  have hΦstar_gen : IsGenNFunction fun x : EuclideanSpace ℝ (Fin 3) ↦
      fracSobolevConjugate 3 (1 / 2) (diagTrace G x) := by
    rw [diagTrace_diagJumpKernel]
    exact hΦ₄.isGenNFunction_const.fracSobolevConjugate (by norm_num) (by norm_num) fun _ ↦ hdt
  have he_le_f : eMusielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (1 / 2) (diagTrace G x))
      f (volume.restrict Ω) ≤ (Mnn : ℝ≥0∞) :=
    (eMusielakLuxemburgNorm_congr_ae hae_u.symm).trans_le he_le_M
  have hint_le_one : ∫⁻ x in Ω, ENNReal.ofReal (fracSobolevConjugate 3 (1 / 2) Φ₄ (‖f x‖ / M))
      ∂volume ≤ 1 := by
    have h1 := (eMusielakLuxemburgNorm_le_coe_iff hΦstar_gen
      hf_lip.continuous.aestronglyMeasurable hM_pos).1 he_le_f
    dsimp only [G, Mnn] at h1
    rwa [diagTrace_diagJumpKernel] at h1
  let B' : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (R / 2)
  have hB'_sub : B' ⊆ Ω := fun x hx ↦ by
    have h1 : ‖x‖ < R / 2 := by simpa [B', Metric.mem_ball, dist_zero_right] using hx
    have hR_le : R / 2 ≤ 1 / 8 := by
      dsimp [R]; rw [div_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    simpa [Ω, Metric.mem_ball, dist_zero_right] using h1.trans_le (hR_le.trans (by norm_num))
  have hHk_lb : ∀ x ∈ B', H / 2 ≤ f x := fun x hx ↦ by
    have h1 : ‖x‖ < R / 2 := by simpa [B', Metric.mem_ball, dist_zero_right] using hx
    have h2 : 2 * (k : ℝ) * ‖x‖ < 1 / 2 := by
      have hm : 2 * (k : ℝ) * (R / 2) = 1 / 2 := by dsimp [R]; field_simp
      nlinarith
    have h3 : 1 / 2 ≤ max 0 (1 - 2 * (k : ℝ) * ‖x‖) :=
      (by linarith : (1 : ℝ) / 2 ≤ 1 - 2 * (k : ℝ) * ‖x‖).trans (le_max_right _ _)
    calc H / 2 = H * (1 / 2) := by ring
      _ ≤ H * max 0 (1 - 2 * (k : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left h3 hH_pos.le
  have hk_half : A < (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : A ^ 2 < ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ _) 2, ← Real.rpow_mul hk_pos.le]
      simpa using hk_A
    nlinarith [Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ), hA_pos]
  have hH_ge_A : A ≤ H := by
    have h1 : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ H :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact hk_half.le.trans h1
  have hK₀_le_f : ∀ x ∈ B', K₀ ≤ ‖f x‖ / M := fun x hx ↦ by
    have hfx : H / 2 ≤ f x := hHk_lb x hx
    have hfx_nn : 0 ≤ f x := le_trans (by positivity) hfx
    rw [Real.norm_of_nonneg hfx_nn]
    calc K₀ = A / (2 * M) := by dsimp [A]; field_simp
      _ ≤ H / (2 * M) := div_le_div_of_nonneg_right hH_ge_A (by positivity)
      _ = (H / 2) / M := by ring
      _ ≤ f x / M := div_le_div_of_nonneg_right hfx hM_pos.le
  have hpt_star : ∀ x ∈ B', ENNReal.ofReal ((k : ℝ) ^ 9 / A ^ 12) ≤
      ENNReal.ofReal (fracSobolevConjugate 3 (1 / 2) Φ₄ (‖f x‖ / M)) := fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (‖f x‖ / M / K₀) ^ (12 : ℝ) ≤ fracSobolevConjugate 3 (1 / 2) Φ₄ (‖f x‖ / M) := by
      simpa only [abs_of_nonneg (div_nonneg (norm_nonneg _) hM_pos.le)] using
        hstar_lb (‖f x‖ / M)
          (by rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hM_pos.le)]; exact hK₀_le_f x hx)
    refine le_trans ?_ h1
    have hfx : H / 2 ≤ f x := hHk_lb x hx
    have hfx_nn : 0 ≤ f x := le_trans (by positivity) hfx
    have hdiv : H / A ≤ ‖f x‖ / M / K₀ := by
      rw [Real.norm_of_nonneg hfx_nn]
      calc H / A = (H / 2) / M / K₀ := by dsimp [A]; field_simp
        _ ≤ f x / M / K₀ := div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hfx hM_pos.le) hK₀_pos.le
    have hpow9 : (H / A) ^ (12 : ℝ) = (k : ℝ) ^ 9 / A ^ 12 := by
      rw [Real.div_rpow hH_pos.le hA_pos.le,
        show A ^ (12 : ℝ) = A ^ (12 : ℕ) by
          rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      dsimp [H]
      rw [← Real.rpow_mul hk_pos.le, show (3 : ℝ) / 4 * 12 = ((9 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [← hpow9]
    exact Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
  have hcontra : ENNReal.ofReal (B₀ * (k : ℝ) ^ 6) ≤ 1 := by
    calc ENNReal.ofReal (B₀ * (k : ℝ) ^ 6)
        = ENNReal.ofReal ((k : ℝ) ^ 9 / A ^ 12) * volume B' := by
          dsimp only [B', B₀]
          rw [volume_ball_three_eq 0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hR2 : (R / 2) ^ 3 = 1 / (64 * (k : ℝ) ^ 3) := by dsimp [R]; field_simp; ring
          rw [hR2]; field_simp; ring
      _ = ∫⁻ _ in B', ENNReal.ofReal ((k : ℝ) ^ 9 / A ^ 12) ∂volume :=
          (setLIntegral_const B' _).symm
      _ ≤ ∫⁻ x in B', ENNReal.ofReal (fracSobolevConjugate 3 (1 / 2) Φ₄ (‖f x‖ / M)) ∂volume :=
          setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ hpt_star)
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal (fracSobolevConjugate 3 (1 / 2) Φ₄ (‖f x‖ / M)) ∂volume :=
          lintegral_mono' (Measure.restrict_mono hB'_sub le_rfl) le_rfl
      _ ≤ 1 := hint_le_one
  have hk6 : (k : ℝ) ≤ (k : ℝ) ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by norm_num : 1 ≤ 6)
  have hgt1 : 1 < B₀ * (k : ℝ) ^ 6 := by
    calc (1 : ℝ) = B₀ * B₀⁻¹ := by field_simp
      _ < B₀ * (k : ℝ) := mul_lt_mul_of_pos_left (by linarith) hB₀_pos
      _ ≤ B₀ * (k : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hk6 hB₀_pos.le
  exact not_lt_of_ge (ENNReal.ofReal_le_one.1 hcontra) hgt1

end DiagJumpSharpness

/-! ### 3. Supercritical Donaldson--Trudinger sharpness witness -/

section SupercriticalWitness

/-- **Supercritical sharpness**: when `s * ℓ > d`, `FracDonaldsonTrudinger d s Φ` can fail
(explicitly witnessed by `d = 3`, `s = 1 / 2`, `Φ(t) = |t| ^ 10 / 10`). -/
theorem not_fracDonaldsonTrudinger_of_supercritical :
    ∃ (d : ℕ) (s ℓ : ℝ) (Φ : ℝ → ℝ),
      0 < d ∧ 0 < s ∧ s < 1 ∧ 1 < ℓ ∧ (d : ℝ) < s * ℓ ∧
      IsNFunction Φ ∧ HasScalingBounds Φ ℓ ℓ ∧ ¬ FracDonaldsonTrudinger d s Φ :=
  ⟨3, 1 / 2, 10, fun t : ℝ ↦ |t| ^ (10 : ℝ) / 10, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, isNFunction_rpow_div (by norm_num),
    hasScalingBounds_rpow_div (by norm_num), not_fracDonaldsonTrudinger_rpow_ten⟩

end SupercriticalWitness

end
end
end MeasureTheory
