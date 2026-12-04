/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.NormalIntegrand
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import PaperLib.MeasureTheory.Integral.VectorWeakL1
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact

/-!
# Balder's Strong–Weak $L^1$ Lower Semicontinuity Theorem

This module proves **Balder's strong–weak $L^1$ lower semicontinuity theorem** (E. J. Balder,
*A general approach to lower semicontinuity and lower closure in optimal control theory*, SIAM J.
Control Optim. **22** (1984), 570–598) for measurable sequences $x_k \to x_0$ almost everywhere in
a Polish space $X$ and weakly convergent integrable controls $v_k \rightharpoonup v_0$ in
$L^1(\mu; Y)$ valued in a finite-dimensional real normed space $Y$, together with non-vacuity and
sharpness witnesses.

## Main declarations

- Balder's strong–weak $L^1$ lower semicontinuity theorem:
  `MeasureTheory.erealIntegral_le_liminf_of_isERealNormalIntegrand_convex`,
  `MeasureTheory.erealIntegral_le_liminf_of_isERealNormalIntegrand`,
  `MeasureTheory.erealIntegralOn_le_liminf_of_isERealNormalIntegrand_convex`,
  `MeasureTheory.erealIntegralOn_Icc_le_liminf_of_isERealNormalIntegrand_convex`,
  `MeasureTheory.erealIntegralOn_Icc_le_liminf_of_isERealNormalIntegrand`.
- Non-vacuity and sharpness witnesses: `MeasureTheory.balderQuadraticWitness`,
  `MeasureTheory.balderQuadraticWitness_apply`,
  `MeasureTheory.isERealNormalIntegrand_balderQuadraticWitness`,
  `MeasureTheory.balderSinOscillation`,
  `MeasureTheory.balderSinOscillation_apply`, `MeasureTheory.balderSinLp`,
  `MeasureTheory.tendsto_toWeakSpace_balderSinOscillation`,
  `MeasureTheory.erealIntegral_balderQuadraticWitness_strict_lt_liminf`,
  `MeasureTheory.balderNonConvexWitness`, `MeasureTheory.balderNonConvexWitness_apply`,
  `MeasureTheory.not_erealIntegral_balderNonConvexWitness_le_liminf`.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: Private weak-$L^1$ helpers via `VectorWeakL1` -/

section WeakL1Private

private lemma tendsto_setIntegral_eval_of_tendsto_weak {T Y : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ℕ → Lp Y 1 μ} {v₀ : Lp Y 1 μ}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 μ) (v k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 μ) v₀)))
    (a : StrongDual ℝ Y) (E : Set T) :
    Tendsto (fun k ↦ ∫ t in E, a ((v k : T → Y) t) ∂μ) atTop
      (𝓝 (∫ t in E, a ((v₀ : T → Y) t) ∂μ)) := by
  let L := a.compLpL 1 μ
  have hL_tend : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (L (v k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) (L v₀))) :=
    ((WeakSpace.map L).continuous.tendsto (toWeakSpace ℝ (Lp Y 1 μ) v₀)).comp hv
  have hlim := Lp.tendsto_setIntegral_of_tendsto_toWeakSpace hL_tend E
  have hseq (k : ℕ) : ∫ t in E, (L (v k) : T → ℝ) t ∂μ = ∫ t in E, a ((v k : T → Y) t) ∂μ :=
    integral_congr_ae ((a.coeFn_compLpL (v k)).filter_mono ae_restrict_le)
  have hval : ∫ t in E, (L v₀ : T → ℝ) t ∂μ = ∫ t in E, a ((v₀ : T → Y) t) ∂μ :=
    integral_congr_ae ((a.coeFn_compLpL v₀).filter_mono ae_restrict_le)
  simpa only [hseq, hval] using hlim

private lemma ae_mem_of_tendsto_weak_of_isClosed_convex {T Y : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set Y} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {v : ℕ → Lp Y 1 μ} {v₀ : Lp Y 1 μ}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 μ) (v k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 μ) v₀)))
    (hv_mem : ∀ k, ∀ᵐ t ∂μ, (v k : T → Y) t ∈ K) :
    ∀ᵐ t ∂μ, (v₀ : T → Y) t ∈ K := by
  filter_upwards [ae_mem_iInter_closure_convexHull_of_tendsto_toWeakSpace hv,
    ae_all_iff.2 hv_mem] with t ht_hull ht_mem
  refine closure_minimal (convexHull_min ?_ hK_conv) hK_closed ((mem_iInter.1 ht_hull) 0)
  rintro _ ⟨k, -, rfl⟩; exact ht_mem k

end WeakL1Private

/-! ### Part 2: Balder's strong–weak $L^1$ lower semicontinuity theorem -/

section BalderTheorem

private lemma exists_affine_strict_lt_of_closed_convex {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ψ : Y → EReal} (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_conv : Convex ℝ {p : Y × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_nn : ∀ y, 0 ≤ ψ y) {y₀ : Y} {s₀ : ℝ} (hs₀ : (s₀ : EReal) < ψ y₀) :
    ∃ (a : StrongDual ℝ Y) (b : ℝ),
      s₀ < a y₀ + b ∧ ∀ y : Y, ((a y + b : ℝ) : EReal) < ψ y := by
  let E := {p : Y × ℝ | ψ p.1 ≤ (p.2 : EReal)}
  rcases E.eq_empty_or_nonempty with hE_empty | ⟨p₀, hp₀⟩
  · refine ⟨0, s₀ + 1, by simp, fun y ↦ ?_⟩
    cases hy : ψ y using EReal.rec with
    | bot => exact absurd (by simp [E, hy] : (y, (0 : ℝ)) ∈ E) (by rw [hE_empty]; simp)
    | top => exact EReal.coe_lt_top _
    | coe u => exact absurd (by simp [E, hy] : (y, u) ∈ E) (by rw [hE_empty]; simp)
  · have hnot : (y₀, s₀) ∉ E := by simpa [E] using hs₀
    obtain ⟨Φ, γ, hE_lt, hγ_lt⟩ :=
      geometric_hahn_banach_closed_point hψ_conv hψ_lsc.isClosed_epi hnot
    let ℓ : StrongDual ℝ Y := Φ.comp (ContinuousLinearMap.inl ℝ Y ℝ); let β : ℝ := Φ (0, 1)
    have hΦ_eq (y : Y) (r : ℝ) : Φ (y, r) = ℓ y + β * r := by
      have hsplit : (y, r) = (y, 0) + r • (0, (1 : ℝ)) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm]; rfl
    have hβ_nonpos : β ≤ 0 := by
      by_contra hβ_pos; push Not at hβ_pos
      obtain ⟨k, hk⟩ := exists_nat_gt ((γ - ℓ p₀.1 - β * p₀.2) / β)
      have hmem : (p₀.1, p₀.2 + (k : ℝ)) ∈ E :=
        hp₀.trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right (Nat.cast_nonneg k)))
      have hlt := hE_lt _ hmem; rw [hΦ_eq] at hlt; linarith [(div_lt_iff₀' hβ_pos).1 hk]
    let α : ℝ := -β; let a₁ : StrongDual ℝ Y := -ℓ; let γ₁ : ℝ := -γ
    have hE_gt (y : Y) (r : ℝ) (h : (y, r) ∈ E) : γ₁ < α * r + a₁ y := by
      have hlt := hE_lt (y, r) h; rw [hΦ_eq] at hlt
      change -γ < (-β) * r + (-ℓ) y; simp only [neg_apply]; linarith
    have hγ₁_gt : α * s₀ + a₁ y₀ < γ₁ := by
      have hlt := hγ_lt; rw [hΦ_eq] at hlt
      change (-β) * s₀ + (-ℓ) y₀ < -γ; simp only [neg_apply]; linarith
    rcases eq_or_lt_of_le (neg_nonneg.2 hβ_nonpos : 0 ≤ α) with hα0 | hα_pos
    · have hE_a₁ (y : Y) (r : ℝ) (h : (y, r) ∈ E) : γ₁ < a₁ y := by
        simpa [show α = 0 from hα0.symm] using hE_gt y r h
      have hy₀_lt : a₁ y₀ < γ₁ := by simpa [show α = 0 from hα0.symm] using hγ₁_gt
      let m : ℝ := (a₁ y₀ + γ₁) / 2
      have hm1 : a₁ y₀ < m := by dsimp only [m]; linarith
      have hm2 : m < γ₁ := by dsimp only [m]; linarith
      obtain ⟨c, hc_pos, hc_gt⟩ : ∃ c : ℝ, 0 < c ∧ (s₀ + 1) / (γ₁ - m) < c :=
        ⟨max 1 ((s₀ + 1) / (γ₁ - m) + 1), by positivity,
          lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩
      refine ⟨(-c) • a₁, c * m + s₀ + 1, ?_, fun y ↦ ?_⟩
      · simp only [smul_apply, smul_eq_mul]; linarith [mul_pos hc_pos (sub_pos.2 hm1)]
      · cases hy : ψ y using EReal.rec with
        | bot => exact absurd (hψ_nn y) (by simp [hy])
        | top => exact EReal.coe_lt_top _
        | coe u =>
          have hlt_a₁ := hE_a₁ y u (by simp [E, hy])
          have hcm := (div_lt_iff₀ (sub_pos.2 hm2)).1 hc_gt
          have hstep := mul_lt_mul_of_pos_left (by linarith : γ₁ - m < a₁ y - m) hc_pos
          have hu_nn : 0 ≤ u := EReal.coe_nonneg.1 (hy ▸ hψ_nn y)
          rw [EReal.coe_lt_coe_iff]; simp only [smul_apply, smul_eq_mul]; linarith
    · refine ⟨(-α⁻¹) • a₁, α⁻¹ * γ₁, ?_, fun y ↦ ?_⟩
      · simp only [smul_apply, smul_eq_mul]
        have hmul := mul_lt_mul_of_pos_left hγ₁_gt (inv_pos.2 hα_pos)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hmul; linarith
      · cases hy : ψ y using EReal.rec with
        | bot => exact absurd (hψ_nn y) (by simp [hy])
        | top => exact EReal.coe_lt_top _
        | coe u =>
          have hmul := mul_lt_mul_of_pos_left (hE_gt y u (by simp [E, hy])) (inv_pos.2 hα_pos)
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hmul
          rw [EReal.coe_lt_coe_iff]; simp only [smul_apply, smul_eq_mul]; linarith

private lemma nullMeasurableSet_minorant_region {T X Y : Type*} [MeasurableSpace T] (μ : Measure T)
    [IsFiniteMeasure μ] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {ψ : T → X → Y → EReal}
    (hψ_meas : Measurable (fun q : T × (X × Y) ↦ ψ q.1 q.2.1 q.2.2))
    {x₀ : T → X} (hx₀ : Measurable x₀) (mX : MetricSpace X)
    (hmX : mX.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (a : StrongDual ℝ Y) (b : ℝ) (N R : ℕ) :
    @NullMeasurableSet T _
      {t : T | ∀ x' ∈ @Metric.closedBall X mX.toPseudoMetricSpace (x₀ t) (1 / ((N : ℝ) + 1)),
        ∀ y ∈ closedBall (0 : Y) (R : ℝ), ((a y + b : ℝ) : EReal) ≤ ψ t x' y} μ := by
  let := mX; subst hmX
  have : IsSuslinSpace (X × Y) := IsSuslinSpace.of_polishSpace (X × Y)
  let G : Set (T × (X × Y)) :=
    {q : T × (X × Y) | dist q.2.1 (x₀ q.1) ≤ 1 / ((N : ℝ) + 1) ∧ ‖q.2.2‖ ≤ (R : ℝ) ∧
      ψ q.1 q.2.1 q.2.2 < ((a q.2.2 + b : ℝ) : EReal)}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {q : T × (X × Y) | dist q.2.1 (x₀ q.1) ≤ 1 / ((N : ℝ) + 1)} :=
      (continuous_dist.measurable.comp
        ((measurable_fst.comp
          (measurable_snd : Measurable (fun q : T × (X × Y) ↦ q.2))).prodMk
          (hx₀.comp measurable_fst))) measurableSet_Iic
    have h2 : MeasurableSet {q : T × (X × Y) | ‖q.2.2‖ ≤ (R : ℝ)} :=
      (continuous_norm.measurable.comp
        (measurable_snd.comp
          (measurable_snd : Measurable (fun q : T × (X × Y) ↦ q.2)))) measurableSet_Iic
    have h3 : MeasurableSet
        {q : T × (X × Y) | ψ q.1 q.2.1 q.2.2 < ((a q.2.2 + b : ℝ) : EReal)} :=
      measurableSet_lt hψ_meas
        (((a.continuous.measurable.comp
          (measurable_snd.comp
            (measurable_snd : Measurable (fun q : T × (X × Y) ↦ q.2)))).add
          measurable_const).coe_real_ereal)
    exact h1.inter (h2.inter h3)
  have hcompl :
      {t : T | ∀ x' ∈ closedBall (x₀ t) (1 / ((N : ℝ) + 1)), ∀ y ∈ closedBall (0 : Y) (R : ℝ),
        ((a y + b : ℝ) : EReal) ≤ ψ t x' y}ᶜ = Prod.fst '' G := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_image,
      G, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x', hx', y, hy, hlt⟩; exact ⟨(t, x', y), ⟨hx', hy, hlt⟩, rfl⟩
    · rintro ⟨⟨t', x', y⟩, ⟨hx', hy, hlt⟩, rfl⟩; exact ⟨x', hx', y, hy, hlt⟩
  rw [← compl_compl {t : T | _}, hcompl]
  exact (hG_meas.nullMeasurableSet_fst_image μ).compl

private lemma integrable_affine_lp {T Y : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : StrongDual ℝ Y) (b : ℝ) (v : Lp Y 1 μ) :
    Integrable (fun t ↦ a ((v : T → Y) t) + b) μ :=
  (a.integrable_comp (L1.integrable_coeFn v)).add (integrable_const b)

private lemma lintegral_balder_nonneg_step {T X Y : Type*} [MeasurableSpace T] (μ : Measure T)
    [IsFiniteMeasure μ] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {ψ : T → X → Y → EReal}
    (hψ_lsc : ∀ t, LowerSemicontinuous (fun p : X × Y ↦ ψ t p.1 p.2))
    (hψ_meas : Measurable (fun q : T × (X × Y) ↦ ψ q.1 q.2.1 q.2.2))
    (hψ_conv : ∀ᵐ t ∂μ, ∀ x : X, Convex ℝ {p : Y × ℝ | ψ t x p.1 ≤ (p.2 : EReal)})
    (hψ_nn : ∀ᵐ t ∂μ, ∀ x : X, ∀ y : Y, 0 ≤ ψ t x y)
    {x_seq : ℕ → T → X} {x₀ : T → X}
    (hx_seq : ∀ k, Measurable (x_seq k)) (hx₀ : Measurable x₀)
    (hx_ae : ∀ᵐ t ∂μ, Tendsto (fun k ↦ x_seq k t) atTop (𝓝 (x₀ t)))
    {v_seq : ℕ → Lp Y 1 μ} {v₀ : Lp Y 1 μ}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 μ) (v_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 μ) v₀)))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal
      ((∫ t, (min ((ψ t (x₀ t) ((v₀ : T → Y) t)).toENNReal) (M : ℝ≥0∞)).toReal ∂μ) - ε) ≤
      Filter.liminf (fun k ↦ ∫⁻ t, (ψ t (x_seq k t) ((v_seq k : T → Y) t)).toENNReal ∂μ)
        atTop := by
  by_cases hμ_zero : μ Set.univ = 0
  · rw [Measure.measure_univ_eq_zero] at hμ_zero
    simp [hμ_zero, ENNReal.ofReal_of_nonpos (neg_nonpos.2 hε.le)]
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ Y × ℝ)
  let seq : ℕ → StrongDual ℝ Y × ℝ := fun m ↦ Nat.casesOn m (0, 0) d
  have hseq_dense : DenseRange seq := by
    rw [denseRange_iff_closure_range]
    have hsub : Set.range d ⊆ Set.range seq := by rintro _ ⟨m, rfl⟩; exact ⟨m + 1, rfl⟩
    exact Set.eq_univ_iff_forall.2 fun p ↦ closure_mono hsub (hd.closure_range ▸ Set.mem_univ p)
  let g₀ : T → ℝ≥0∞ := fun t ↦ min ((ψ t (x₀ t) ((v₀ : T → Y) t)).toENNReal) (M : ℝ≥0∞)
  let g : T → ℝ := fun t ↦ (g₀ t).toReal
  have hg₀_meas : Measurable g₀ :=
    (hψ_meas.comp (measurable_id.prodMk (hx₀.prodMk
      (Lp.stronglyMeasurable v₀).measurable))).ereal_toENNReal.min measurable_const
  have hg_meas : Measurable g := hg₀_meas.ennreal_toReal
  have hg_le_M : ∀ t, g t ≤ (M : ℝ) := fun t ↦ by
    simpa [g] using ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable (M : ℝ)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hg_le_M t)
  choose A hA_sub hA_meas hA_ae using fun m N R ↦
    (nullMeasurableSet_minorant_region μ hψ_meas hx₀ (inferInstance : MetricSpace X) rfl
      (seq m).1 (seq m).2 N R).exists_measurable_subset_ae_eq
  let ε₀ : ℝ := ε / (8 * (μ.real Set.univ + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  let U : ℕ → ℕ → Set T := fun C₀ R ↦
    ⋃ m : ℕ, ⋃ (_ : ‖(seq m).1‖ + |(seq m).2| ≤ (C₀ : ℝ) + 1), ⋃ N : ℕ,
      A m N R ∩ {t : T | g t - ε₀ < (seq m).1 ((v₀ : T → Y) t) + (seq m).2}
  have hU_meas (C₀ R : ℕ) : MeasurableSet (U C₀ R) :=
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun N ↦
      (hA_meas m N R).inter (measurableSet_lt (hg_meas.sub measurable_const)
        (((seq m).1.continuous.measurable.comp (Lp.stronglyMeasurable v₀).measurable).add
          measurable_const))
  let V : ℕ → Set T := fun C₀ ↦ ⋂ R : ℕ, U C₀ R
  have hV_meas (C₀ : ℕ) : MeasurableSet (V C₀) := MeasurableSet.iInter fun R ↦ hU_meas C₀ R
  have hV_mono : Monotone V := fun C₁ C₂ hle ↦
    Set.iInter_mono fun R ↦ Set.iUnion₂_mono' fun m hm ↦ ⟨m, hm.trans (by gcongr), Subset.rfl⟩
  have hS_minus_A : ∀ᵐ t ∂μ, ∀ m N R : ℕ,
      (∀ x' ∈ closedBall (x₀ t) (1 / ((N : ℝ) + 1)), ∀ y ∈ closedBall (0 : Y) (R : ℝ),
        (((seq m).1 y + (seq m).2 : ℝ) : EReal) ≤ ψ t x' y) → t ∈ A m N R := by
    refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun N ↦ ae_all_iff.2 fun R ↦ ?_
    filter_upwards [hA_ae m N R] with t ht hmem; rwa [ht]
  have hV_cover : ∀ᵐ t ∂μ, ∃ C₀ : ℕ, t ∈ V C₀ := by
    filter_upwards [hψ_conv, hψ_nn, hS_minus_A] with t ht_conv ht_nn ht_A
    by_cases hg_lt : g t < ε₀
    · refine ⟨0, Set.mem_iInter.2 fun R ↦
          Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨by simp [seq], ?_⟩⟩⟩
      exact Set.mem_iUnion.2 ⟨0, ht_A 0 0 R fun x' _ y _ ↦ by simpa [seq] using ht_nn x' y,
        by simpa [seq] using sub_lt_zero.2 hg_lt⟩
    · push Not at hg_lt
      have hs₀_lt : ((g t - ε₀ : ℝ) : EReal) < ψ t (x₀ t) ((v₀ : T → Y) t) := by
        have hg₀_ne_top : g₀ t ≠ ⊤ := ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne
        have heq : ((g t : ℝ) : EReal) = (g₀ t : EReal) := by
          change ((g₀ t).toReal : EReal) = (g₀ t : EReal)
          rw [← ENNReal.ofReal_toReal hg₀_ne_top, EReal.coe_ennreal_ofReal,
            max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hg₀_ne_top]
        exact (EReal.coe_lt_coe_iff.2 (sub_lt_self _ hε₀_pos)).trans_le (heq ▸
          (EReal.coe_ennreal_le_coe_ennreal_iff.2 (min_le_left _ _)).trans_eq
            (EReal.coe_toENNReal (ht_nn (x₀ t) ((v₀ : T → Y) t))))
      obtain ⟨a_sol, b_sol, ha_lim, ha_all⟩ := exists_affine_strict_lt_of_closed_convex
        ((hψ_lsc t).comp (continuous_const.prodMk continuous_id)) (ht_conv (x₀ t)) (ht_nn (x₀ t))
        hs₀_lt
      refine ⟨⌈‖a_sol‖ + |b_sol|⌉₊ + 1, Set.mem_iInter.2 fun R ↦ ?_⟩
      have hψ_x₀_lsc : LowerSemicontinuous (fun y : Y ↦ ψ t (x₀ t) y) :=
        (hψ_lsc t).comp (continuous_const.prodMk continuous_id)
      have hdiff_lsc := hψ_x₀_lsc.sub_continuous
        (a_sol.continuous.add (continuous_const : Continuous fun _ : Y ↦ b_sol))
      obtain ⟨y_min, _, hy_min⟩ :=
        (hdiff_lsc.lowerSemicontinuousOn (closedBall (0 : Y) (R : ℝ))).exists_isMinOn
          ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg R)⟩ (isCompact_closedBall _ _)
      have hpos_min : 0 < ψ t (x₀ t) y_min - ((a_sol y_min + b_sol : ℝ) : EReal) :=
        EReal.sub_pos.2 (ha_all y_min)
      obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧
          (δ₁ : EReal) < ψ t (x₀ t) y_min - ((a_sol y_min + b_sol : ℝ) : EReal) := by
        cases hval : ψ t (x₀ t) y_min - ((a_sol y_min + b_sol : ℝ) : EReal) using EReal.rec with
        | bot => exact absurd (hval ▸ hpos_min) not_lt_bot
        | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
        | coe u =>
          have hu_pos := EReal.coe_pos.1 (hval ▸ hpos_min)
          exact ⟨u / 2, half_pos hu_pos, EReal.coe_lt_coe_iff.2 (by linarith)⟩
      let η₁ : ℝ := min 1 (min (δ₁ / (2 * ((R : ℝ) + 1)))
        ((a_sol ((v₀ : T → Y) t) + b_sol - (g t - ε₀)) / (2 * (‖(v₀ : T → Y) t‖ + 1))))
      have hη₁_pos : 0 < η₁ :=
        lt_min zero_lt_one (lt_min (by positivity) (div_pos (sub_pos.2 ha_lim) (by positivity)))
      have hB_open : IsOpen
          {p : StrongDual ℝ Y × ℝ | ‖p.1 - a_sol‖ < η₁ / 2 ∧ |p.2 - b_sol| < η₁ / 2} :=
        (isOpen_Iio.preimage (continuous_norm.comp (continuous_fst.sub continuous_const))).inter
          (isOpen_Iio.preimage (continuous_abs.comp (continuous_snd.sub continuous_const)))
      obtain ⟨m, hm⟩ := hseq_dense.exists_mem_open hB_open ⟨(a_sol, b_sol), by simp [hη₁_pos]⟩
      have hm_norm : ‖(seq m).1‖ + |(seq m).2| ≤ ((⌈‖a_sol‖ + |b_sol|⌉₊ + 1 : ℕ) : ℝ) + 1 := by
        have h1 : ‖(seq m).1‖ ≤ ‖a_sol‖ + ‖(seq m).1 - a_sol‖ := by
          simpa using norm_add_le a_sol ((seq m).1 - a_sol)
        have h2 : |(seq m).2| ≤ |b_sol| + |(seq m).2 - b_sol| := by
          simpa using abs_add_le b_sol ((seq m).2 - b_sol)
        have hη₁_le : η₁ ≤ 1 := min_le_left _ _
        have hceil : ‖a_sol‖ + |b_sol| ≤ ⌈‖a_sol‖ + |b_sol|⌉₊ := Nat.le_ceil _
        push_cast; linarith [hm.1, hm.2]
      have hm_lim : g t - ε₀ < (seq m).1 ((v₀ : T → Y) t) + (seq m).2 := by
        have h1 : |((seq m).1 - a_sol) ((v₀ : T → Y) t)| ≤
            ‖(seq m).1 - a_sol‖ * ‖(v₀ : T → Y) t‖ := by
          simpa only [Real.norm_eq_abs] using ((seq m).1 - a_sol).le_opNorm ((v₀ : T → Y) t)
        have hη_le : η₁ ≤ (a_sol ((v₀ : T → Y) t) + b_sol - (g t - ε₀)) /
            (2 * (‖(v₀ : T → Y) t‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at hη_le
        have hsub : -((seq m).1 ((v₀ : T → Y) t) - a_sol ((v₀ : T → Y) t)) ≤
            ‖(seq m).1 - a_sol‖ * ‖(v₀ : T → Y) t‖ := by
          have := (abs_le.1 h1).1; simp only [sub_apply] at this; linarith
        have ha_bd : ‖(seq m).1 - a_sol‖ * ‖(v₀ : T → Y) t‖ ≤ (η₁ / 2) * ‖(v₀ : T → Y) t‖ :=
          mul_le_mul_of_nonneg_right hm.1.le (norm_nonneg _)
        have hhalf : (η₁ / 2) * ‖(v₀ : T → Y) t‖ + η₁ / 2 ≤
            η₁ * (2 * (‖(v₀ : T → Y) t‖ + 1)) := by
          nlinarith [norm_nonneg ((v₀ : T → Y) t), hη₁_pos]
        linarith [hm.2, ha_lim, neg_le_abs ((seq m).2 - b_sol)]
      have hm_ball (y : Y) (hy : y ∈ closedBall (0 : Y) (R : ℝ)) :
          (((seq m).1 y + (seq m).2 : ℝ) : EReal) < ψ t (x₀ t) y := by
        have hy_norm : ‖y‖ ≤ (R : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have h1 : |((seq m).1 - a_sol) y| ≤ ‖(seq m).1 - a_sol‖ * ‖y‖ := by
          simpa only [Real.norm_eq_abs] using ((seq m).1 - a_sol).le_opNorm y
        have hη_le : η₁ ≤ δ₁ / (2 * ((R : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        rw [le_div_iff₀ (by positivity)] at hη_le
        have hR_le : ‖(seq m).1 - a_sol‖ * ‖y‖ ≤ (η₁ / 2) * (R : ℝ) :=
          mul_le_mul hm.1.le hy_norm (norm_nonneg _) (by positivity)
        have hhalfR : (η₁ / 2) * (R : ℝ) + η₁ / 2 ≤ η₁ * (2 * ((R : ℝ) + 1)) := by
          nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R), hη₁_pos]
        have hsub : ((seq m).1 y + (seq m).2) - (a_sol y + b_sol) =
            ((seq m).1 - a_sol) y + ((seq m).2 - b_sol) := by simp; ring
        have hdiff : ((seq m).1 y + (seq m).2) - (a_sol y + b_sol) < δ₁ := by
          have hb_bd : |(seq m).2 - b_sol| < η₁ / 2 := hm.2
          rw [hsub]
          linarith [(abs_le.1 h1).2, le_abs_self ((seq m).2 - b_sol)]
        have hψ_gt : ((a_sol y + b_sol + δ₁ : ℝ) : EReal) < ψ t (x₀ t) y := by
          have hadd := (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _))
            (.inl (EReal.coe_ne_top _))).1 (hδ₁_lt.trans_le (hy_min hy))
          rw [EReal.coe_add, EReal.coe_add, add_comm (a_sol y + b_sol : EReal) _]; exact hadd
        exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans hψ_gt
      let W : Set (X × Y) :=
        {p : X × Y | (((seq m).1 p.2 + (seq m).2 : ℝ) : EReal) < ψ t p.1 p.2}
      have hW_open : IsOpen W := by
        have heq : W =
            {p : X × Y | 0 < ψ t p.1 p.2 - (((seq m).1 p.2 + (seq m).2 : ℝ) : EReal)} := by
          ext p; simp only [W, Set.mem_ofPred_eq, EReal.sub_pos]
        rw [heq]
        exact ((hψ_lsc t).sub_continuous
          (((seq m).1.continuous.comp continuous_snd).add
            (continuous_const : Continuous fun _ : X × Y ↦ (seq m).2))).isOpen_preimage 0
      obtain ⟨U₀, V₀, hU₀_open, _, hx₀U, hBV, hUV⟩ := generalized_tube_lemma
        (isCompact_singleton (x := x₀ t)) (isCompact_closedBall (0 : Y) (R : ℝ)) hW_open
        fun ⟨x', y⟩ ⟨hx', hy⟩ ↦ by rw [Set.mem_singleton_iff] at hx'; subst hx'; exact hm_ball y hy
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.isOpen_iff.1 hU₀_open (x₀ t) (hx₀U rfl)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr₀_pos
      refine Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨hm_norm, Set.mem_iUnion.2 ⟨N, ?_, hm_lim⟩⟩⟩
      exact ht_A m N R fun x' hx' y hy ↦
        (hUV ⟨hr₀ (lt_of_le_of_lt hx' hN), hBV hy⟩ : (x', y) ∈ W).le
  have hV_tend : Tendsto (fun C₀ : ℕ ↦ μ (V C₀)) atTop (𝓝 (μ (⋃ C₀ : ℕ, V C₀))) :=
    tendsto_measure_iUnion_atTop hV_mono
  have hUnion_eq : μ (⋃ C₀ : ℕ, V C₀) = μ Set.univ := le_antisymm (measure_mono (Set.subset_univ _))
    (measure_mono_ae (hV_cover.mono fun t ⟨C₀, ht⟩ _ ↦ Set.mem_iUnion.2 ⟨C₀, ht⟩))
  rw [hUnion_eq] at hV_tend
  have hε_u : 0 < ε / (8 * (M + 1 : ℝ)) := by positivity
  obtain ⟨C₀, hC₀⟩ := (hV_tend.eventually (lt_mem_nhds (ENNReal.sub_lt_self
    (measure_ne_top μ Set.univ) hμ_zero (ENNReal.ofReal_pos.2 hε_u).ne'))).exists
  have hVc_lt : μ (V C₀)ᶜ ≤ ENNReal.ofReal (ε / (8 * (M + 1 : ℝ))) := by
    rw [measure_compl (hV_meas C₀) (measure_ne_top μ _)]
    exact tsub_le_iff_left.2 (add_comm (μ (V C₀)) _ ▸ tsub_le_iff_left.1 hC₀.le)
  have hv_ui := uniformIntegrable_of_tendsto_toWeakSpace_finiteDimensional hv_weak
  let δ_UI : ℝ := ε / (16 * ((C₀ : ℝ) + 2))
  have hδ_UI_pos : 0 < δ_UI := by positivity
  obtain ⟨R₀, hR₀⟩ := hv_ui.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hδ_UI_pos)
  let R_big : ℕ := ⌈(R₀ : ℝ)⌉₊ + 1
  have hR_big_ge_one : (1 : ℝ) ≤ (R_big : ℝ) := by
    have : (1 : ℕ) ≤ R_big := Nat.le_add_left 1 _; exact_mod_cast this
  have hR_big_ge : (R₀ : ℝ) ≤ (R_big : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hv_tail (k : ℕ) :
      ∫ t in {t : T | (R_big : ℝ) < ‖(v_seq k : T → Y) t‖}, ‖(v_seq k : T → Y) t‖ ∂μ ≤ δ_UI := by
    have hsub : {t : T | (R_big : ℝ) < ‖(v_seq k : T → Y) t‖} ⊆
        {t : T | (R₀ : ℝ) ≤ ‖(v_seq k : T → Y) t‖} := fun _ ht ↦ hR_big_ge.trans (le_of_lt ht)
    have hmeas0 : NullMeasurableSet {t : T | (R₀ : ℝ) ≤ ‖(v_seq k : T → Y) t‖} μ :=
      (measurableSet_le measurable_const
        (Lp.stronglyMeasurable (v_seq k)).measurable.norm).nullMeasurableSet
    have hle1 := ENNReal.ofReal_le_ofReal (setIntegral_mono_set
      (L1.integrable_coeFn (v_seq k)).norm.integrableOn
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset)
    have hset : {t : T | (R₀ : ℝ) ≤ ‖(v_seq k : T → Y) t‖} =
        {t : T | R₀ ≤ ‖(v_seq k : T → Y) t‖₊} := rfl
    have heq2 : ENNReal.ofReal
        (∫ t in {t : T | (R₀ : ℝ) ≤ ‖(v_seq k : T → Y) t‖}, ‖(v_seq k : T → Y) t‖ ∂μ) =
        eLpNorm ({t : T | R₀ ≤ ‖(v_seq k : T → Y) t‖₊}.indicator (v_seq k : T → Y)) 1 μ := by
      rw [← hset, eLpNorm_indicator_eq_eLpNorm_restrict hmeas0,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (v_seq k)).restrict,
        ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn (v_seq k)).integrableOn]
    exact (ENNReal.ofReal_le_ofReal_iff hδ_UI_pos.le).1 ((hle1.trans_eq heq2).trans (hR₀ k))
  let B : ℕ → Set T := fun j ↦
    let p := Nat.unpair j
    if ‖(seq p.1).1‖ + |(seq p.1).2| ≤ (C₀ : ℝ) + 1 then
      A p.1 p.2 R_big ∩ {t : T | g t - ε₀ < (seq p.1).1 ((v₀ : T → Y) t) + (seq p.1).2}
    else ∅
  have hB_meas (j : ℕ) : MeasurableSet (B j) := by
    dsimp only [B]; split_ifs
    · exact (hA_meas _ _ R_big).inter (measurableSet_lt (hg_meas.sub measurable_const)
        (((seq _).1.continuous.measurable.comp (Lp.stronglyMeasurable v₀).measurable).add
          measurable_const))
    · exact MeasurableSet.empty
  have hB_union : ⋃ j : ℕ, B j = U C₀ R_big := by
    ext t; simp only [Set.mem_iUnion, B, U]; constructor
    · rintro ⟨j, hj⟩; split_ifs at hj with hnorm
      · exact ⟨(Nat.unpair j).1, hnorm, (Nat.unpair j).2, hj⟩
      · exact absurd hj (Set.notMem_empty t)
    · rintro ⟨m, hnorm, N, hmem⟩; refine ⟨Nat.pair m N, ?_⟩
      simp only [Nat.unpair_pair, hnorm, ↓reduceIte]; exact hmem
  let E : ℕ → Set T := disjointed B
  have hE_meas (j : ℕ) : MeasurableSet (E j) := MeasurableSet.disjointed hB_meas j
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := disjoint_disjointed B
  have hE_union : ⋃ j : ℕ, E j = U C₀ R_big := iUnion_disjointed.trans hB_union
  have hE_tend :
      Tendsto (fun J : ℕ ↦ μ (⋃ j ∈ Finset.range J, E j)) atTop (𝓝 (μ (⋃ j : ℕ, E j))) := by
    have hsum : HasSum (fun j : ℕ ↦ μ (E j)) (μ (⋃ j : ℕ, E j)) := by
      rw [measure_iUnion hE_disj hE_meas]; exact CompleteLattice.summable.hasSum
    simpa only [← measure_biUnion_finset (fun i _ j _ hij ↦ hE_disj hij) (fun i _ ↦ hE_meas i)]
      using hsum.tendsto_sum_nat
  have hUc_le : μ (U C₀ R_big)ᶜ ≤ ENNReal.ofReal (ε / (8 * (M + 1 : ℝ))) :=
    (measure_mono (Set.compl_subset_compl.2 (Set.iInter_subset (U C₀) R_big))).trans hVc_lt
  have hJ_exists : ∃ J : ℕ, μ (⋃ j ∈ Finset.range J, E j)ᶜ ≤
      ENNReal.ofReal (ε / (4 * (M + 1 : ℝ))) := by
    by_cases hU0 : μ (U C₀ R_big) = 0
    · refine ⟨0, ?_⟩
      have hU_eq : μ (U C₀ R_big)ᶜ = μ Set.univ := by
        rw [measure_compl (hU_meas C₀ R_big) (measure_ne_top μ _), hU0, tsub_zero]
      have hle_div : ε / (8 * (M + 1 : ℝ)) ≤ ε / (4 * (M + 1 : ℝ)) :=
        div_le_div_of_nonneg_left hε.le (by positivity) (by gcongr; norm_num)
      calc μ (⋃ j ∈ Finset.range 0, E j)ᶜ = μ Set.univ := by simp
        _ ≤ ENNReal.ofReal (ε / (8 * (M + 1 : ℝ))) := by simpa [hU_eq] using hUc_le
        _ ≤ ENNReal.ofReal (ε / (4 * (M + 1 : ℝ))) := ENNReal.ofReal_le_ofReal hle_div
    · have hlt_tail : μ (⋃ j : ℕ, E j) - ENNReal.ofReal (ε / (8 * (M + 1 : ℝ))) <
          μ (⋃ j : ℕ, E j) := by
        rw [hE_union]
        exact ENNReal.sub_lt_self (measure_ne_top μ _) hU0 (ENNReal.ofReal_pos.2 hε_u).ne'
      obtain ⟨J, hJ⟩ := (hE_tend.eventually (lt_mem_nhds hlt_tail)).exists
      refine ⟨J, ?_⟩
      let E' : Set T := ⋃ j ∈ Finset.range J, E j
      have hE'_meas : MeasurableSet E' :=
        MeasurableSet.biUnion (Finset.countable_toSet (Finset.range J)) fun j _ ↦ hE_meas j
      have hE'_sub : E' ⊆ U C₀ R_big := by
        rw [← hE_union]
        exact Set.iUnion_subset fun j ↦ Set.iUnion_subset fun _ ↦ Set.subset_iUnion E j
      have hdiff_le : μ (U C₀ R_big \ E') ≤ ENNReal.ofReal (ε / (8 * (M + 1 : ℝ))) := by
        rw [measure_sdiff hE'_sub hE'_meas.nullMeasurableSet (measure_ne_top μ _)]
        rw [hE_union] at hJ
        exact tsub_le_iff_left.2 (add_comm (μ E') _ ▸ tsub_le_iff_left.1 hJ.le)
      have hcov_compl : E'ᶜ ⊆ (U C₀ R_big)ᶜ ∪ (U C₀ R_big \ E') := fun t ht ↦ by
        by_cases hmem : t ∈ U C₀ R_big
        · exact Or.inr ⟨hmem, ht⟩
        · exact Or.inl hmem
      calc μ E'ᶜ ≤ μ ((U C₀ R_big)ᶜ ∪ (U C₀ R_big \ E')) := measure_mono hcov_compl
        _ ≤ μ (U C₀ R_big)ᶜ + μ (U C₀ R_big \ E') := measure_union_le _ _
        _ ≤ ENNReal.ofReal (ε / (8 * (M + 1 : ℝ))) + ENNReal.ofReal (ε / (8 * (M + 1 : ℝ))) :=
            add_le_add hUc_le hdiff_le
        _ = ENNReal.ofReal (ε / (4 * (M + 1 : ℝ))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; field_simp; ring
  obtain ⟨J, hJ_compl⟩ := hJ_exists
  let E' : Set T := ⋃ j ∈ Finset.range J, E j
  have hE'_meas : MeasurableSet E' :=
    MeasurableSet.biUnion (Finset.countable_toSet (Finset.range J)) fun j _ ↦ hE_meas j
  let N_max : ℕ := (Finset.range J).sup fun j ↦ (Nat.unpair j).2
  have hN_max_ge (j : ℕ) (hj : j ∈ Finset.range J) : (Nat.unpair j).2 ≤ N_max :=
    Finset.le_sup (f := fun j ↦ (Nat.unpair j).2) hj
  have h_compl_int : ∫ t in E'ᶜ, g t ∂μ ≤ ε / 4 := by
    have h1 : ∫ t in E'ᶜ, g t ∂μ ≤ (M : ℝ) * μ.real E'ᶜ :=
      (setIntegral_mono_ae_restrict hg_int.integrableOn integrableOn_const
        (Eventually.of_forall fun t ↦ hg_le_M t)).trans_eq
        (by simp [smul_eq_mul, mul_comm])
    have h2 : μ.real E'ᶜ ≤ ε / (4 * (M + 1 : ℝ)) := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hJ_compl
    have h3 : (M : ℝ) * μ.real E'ᶜ ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)).trans (by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    exact h1.trans h3
  have h_lim_sum :
      Tendsto (fun k ↦ ∑ j ∈ Finset.range J,
        ∫ t in E j, ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
          (seq (Nat.unpair j).1).2) ∂μ) atTop
      (𝓝 (∑ j ∈ Finset.range J,
        ∫ t in E j, ((seq (Nat.unpair j).1).1 ((v₀ : T → Y) t) +
          (seq (Nat.unpair j).1).2) ∂μ)) := by
    refine tendsto_finsetSum (Finset.range J) fun j _ ↦ ?_
    let a := (seq (Nat.unpair j).1).1; let b := (seq (Nat.unpair j).1).2
    have hadd (k : ℕ) : ∫ t in E j, (a ((v_seq k : T → Y) t) + b) ∂μ =
        ∫ t in E j, a ((v_seq k : T → Y) t) ∂μ + ∫ _ in E j, b ∂μ :=
      integral_add (a.integrable_comp (L1.integrable_coeFn (v_seq k))).integrableOn
        integrableOn_const
    have hadd0 : ∫ t in E j, (a ((v₀ : T → Y) t) + b) ∂μ =
        ∫ t in E j, a ((v₀ : T → Y) t) ∂μ + ∫ _ in E j, b ∂μ :=
      integral_add (a.integrable_comp (L1.integrable_coeFn v₀)).integrableOn integrableOn_const
    have h_lim : Tendsto (fun k ↦ ∫ t in E j, (a ((v_seq k : T → Y) t) + b) ∂μ) atTop
        (𝓝 (∫ t in E j, (a ((v₀ : T → Y) t) + b) ∂μ)) := by
      simpa only [hadd, hadd0] using (tendsto_setIntegral_eval_of_tendsto_weak hv_weak a (E j)).add
        (tendsto_const_nhds (x := ∫ _ in E j, b ∂μ))
    exact h_lim
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
    (h_lim_sum.eventually (Ioi_mem_nhds (sub_lt_self _ (show 0 < ε / 8 by positivity))))
  let δ_Bx : ℝ := ε / (16 * ((C₀ : ℝ) + 2))
  have hδ_Bx_pos : 0 < δ_Bx := by positivity
  obtain ⟨δ_unif, hδ_unif_pos, hδ_unif⟩ :=
    unifIntegrable_iff.1 hv_ui.unifIntegrable (ENNReal.ofReal δ_Bx) (ENNReal.ofReal_pos.2 hδ_Bx_pos)
  let δ_x : ℝ≥0∞ := min δ_unif (ENNReal.ofReal δ_Bx)
  let B_x : ℕ → Set T := fun k ↦ {t : T | 1 / ((N_max : ℝ) + 1) < dist (x_seq k t) (x₀ t)}
  have hB_x_meas (k : ℕ) : MeasurableSet (B_x k) :=
    (continuous_dist.measurable.comp ((hx_seq k).prodMk hx₀)) measurableSet_Ioi
  have hBx_tend : Tendsto (fun k ↦ μ (B_x k)) atTop (𝓝 0) := by
    have hin := tendstoInMeasure_of_tendsto_ae_of_measurable_edist
      (fun k ↦ (continuous_edist.measurable.comp ((hx_seq k).prodMk hx₀)).aemeasurable) hx_ae
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.1 hin (1 / ((N_max : ℝ) + 1)) (by positivity))
      (fun _ ↦ bot_le) (fun k ↦ measure_mono fun t (ht : _ < _) ↦ ht.le)
  obtain ⟨K_x, hK_x⟩ := eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 hBx_tend) δ_x
      (lt_min hδ_unif_pos (ENNReal.ofReal_pos.2 hδ_Bx_pos)))
  refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨max K₁ K_x, fun k hk ↦ ?_⟩)
  let I_k : ℝ≥0∞ := ∫⁻ t, (ψ t (x_seq k t) ((v_seq k : T → Y) t)).toENNReal ∂μ
  rcases eq_or_ne I_k ⊤ with hIk_top | hIk_ne_top
  · change _ ≤ I_k; rw [hIk_top]; exact le_top
  have hK₁_k := hK₁ k (le_trans (le_max_left _ _) hk)
  have hBx_k : μ (B_x k) ≤ δ_x := hK_x k (le_trans (le_max_right _ _) hk)
  let B_v : Set T := {t : T | (R_big : ℝ) < ‖(v_seq k : T → Y) t‖}
  have hBv_meas : MeasurableSet B_v :=
    (Lp.stronglyMeasurable (v_seq k)).measurable.norm measurableSet_Ioi
  let Bad := B_x k ∪ B_v; let Good := Badᶜ
  have hBad_meas : MeasurableSet Bad := (hB_x_meas k).union hBv_meas
  have hGood_meas : MeasurableSet Good := hBad_meas.compl
  have h_g_E' : ∫ t in E', g t ∂μ ≤
      (∑ j ∈ Finset.range J,
        ∫ t in E j, ((seq (Nat.unpair j).1).1 ((v₀ : T → Y) t) +
          (seq (Nat.unpair j).1).2) ∂μ) + ε / 8 := by
    have hsplit := integral_biUnion_finset (Finset.range J) (fun j _ ↦ hE_meas j)
      (fun i _ j _ hij ↦ hE_disj hij) (fun _ _ ↦ hg_int.integrableOn)
    have hterm (j : ℕ) : ∫ t in E j, g t ∂μ ≤
        ∫ t in E j, ((seq (Nat.unpair j).1).1 ((v₀ : T → Y) t) +
          (seq (Nat.unpair j).1).2) ∂μ + ε₀ * μ.real (E j) := by
      have hint_ab := (integrable_affine_lp (seq (Nat.unpair j).1).1 (seq (Nat.unpair j).1).2
        v₀).integrableOn (s := E j)
      have hle : ∀ t ∈ E j, g t ≤ ((seq (Nat.unpair j).1).1 ((v₀ : T → Y) t) +
          (seq (Nat.unpair j).1).2) + ε₀ := fun t ht ↦ by
        have hB : t ∈ B j := disjointed_subset B j ht
        dsimp only [B] at hB; split_ifs at hB with hnorm
        · exact (sub_lt_iff_lt_add.1 hB.2).le
        · exact absurd hB (Set.notMem_empty t)
      have hint_rhs : IntegrableOn (fun t ↦
          ((seq (Nat.unpair j).1).1 ((v₀ : T → Y) t) + (seq (Nat.unpair j).1).2) + ε₀)
          (E j) μ := hint_ab.add (integrableOn_const (C := ε₀))
      exact (setIntegral_mono_ae_restrict hg_int.integrableOn hint_rhs
        ((ae_restrict_mem (hE_meas j)).mono fun t ht ↦ hle t ht)).trans_eq (by
          rw [integral_add hint_ab (integrableOn_const (C := ε₀)),
            setIntegral_const, smul_eq_mul, mul_comm])
    have hμ_sum : ∑ j ∈ Finset.range J, μ.real (E j) = μ.real E' := by
      rw [measureReal_def, measure_biUnion_finset (fun i _ j _ hij ↦ hE_disj hij)
        (fun j _ ↦ hE_meas j), ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ (E j))]; rfl
    have hε₀_le : ε₀ * μ.real E' ≤ ε / 8 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hε₀_pos.le).trans (by
        dsimp only [ε₀]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [measureReal_nonneg (μ := μ) (s := Set.univ)])
    have hsum_le := (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ_sum])
    change ∫ t in ⋃ j ∈ Finset.range J, E j, g t ∂μ ≤ _
    linarith [hsplit]
  have hGood_sum : ∑ j ∈ Finset.range J,
      ∫ t in E j ∩ Good, ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
        (seq (Nat.unpair j).1).2) ∂μ ≤ I_k.toReal := by
    have hsub_le (j : ℕ) (hj : j ∈ Finset.range J) :
        ENNReal.ofReal (∫ t in E j ∩ Good,
          max ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
            (seq (Nat.unpair j).1).2) 0 ∂μ) ≤
        ∫⁻ t in E j ∩ Good, (ψ t (x_seq k t) ((v_seq k : T → Y) t)).toENNReal ∂μ := by
      have hf_j_int := (integrable_affine_lp (seq (Nat.unpair j).1).1 (seq (Nat.unpair j).1).2
        (v_seq k)).pos_part.integrableOn (s := E j ∩ Good)
      rw [ofReal_integral_eq_lintegral_ofReal hf_j_int
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
      refine setLIntegral_mono_ae' ((hE_meas j).inter hGood_meas)
        (Eventually.of_forall fun t ht ↦ ?_)
      have h_good := not_or.1 ht.2
      have hN_inv : 1 / ((N_max : ℝ) + 1) ≤ 1 / (((Nat.unpair j).2 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (hN_max_ge j hj))
      have hdist : dist (x_seq k t) (x₀ t) ≤ 1 / (((Nat.unpair j).2 : ℝ) + 1) :=
        (not_lt.1 h_good.1).trans hN_inv
      have hB : t ∈ B j := disjointed_subset B j ht.1
      dsimp only [B] at hB; split_ifs at hB with hnorm_s
      · have hψ_ge := hA_sub _ _ _ hB.1 (x_seq k t) hdist ((v_seq k : T → Y) t)
          (by simpa [dist_zero_right] using not_lt.1 h_good.2)
        have hle_enn : ENNReal.ofReal ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
            (seq (Nat.unpair j).1).2) ≤ (ψ t (x_seq k t) ((v_seq k : T → Y) t)).toENNReal := by
          rw [← EReal.real_coe_toENNReal]; exact EReal.toENNReal_le_toENNReal hψ_ge
        simpa using hle_enn
      · exact absurd hB (Set.notMem_empty t)
    have hmax_le (j : ℕ) :
        ∫ t in E j ∩ Good, ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
          (seq (Nat.unpair j).1).2) ∂μ ≤
        ∫ t in E j ∩ Good,
          max ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) + (seq (Nat.unpair j).1).2) 0 ∂μ := by
      have hint1 := (integrable_affine_lp (seq (Nat.unpair j).1).1 (seq (Nat.unpair j).1).2
        (v_seq k)).integrableOn (s := E j ∩ Good)
      exact setIntegral_mono_ae_restrict hint1 hint1.pos_part
        (Eventually.of_forall fun _ ↦ le_max_left _ _)
    have hdisj_good : Pairwise fun i j ↦ Disjoint (E i ∩ Good) (E j ∩ Good) :=
      fun i j hij ↦ (hE_disj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hsum_lint : ∑ j ∈ Finset.range J,
        ∫⁻ t in E j ∩ Good, (ψ t (x_seq k t) ((v_seq k : T → Y) t)).toENNReal ∂μ ≤ I_k := by
      rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ hdisj_good hij)
        (fun j _ ↦ (hE_meas j).inter hGood_meas)]
      exact setLIntegral_le_lintegral _ _
    have hsum_ofReal := (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦
      le_max_right _ _).trans_le ((Finset.sum_le_sum fun j hj ↦ hsub_le j hj).trans hsum_lint)
    exact (Finset.sum_le_sum fun j _ ↦ hmax_le j).trans
      ((ENNReal.ofReal_le_iff_le_toReal hIk_ne_top).1 hsum_ofReal)
  have hBad_sum : ∑ j ∈ Finset.range J,
      ∫ t in E j ∩ Bad, ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
        (seq (Nat.unpair j).1).2) ∂μ ≤ ε / 4 := by
    let maj : T → ℝ := fun t ↦ ((C₀ : ℝ) + 1) * (‖(v_seq k : T → Y) t‖ + 1)
    have hmaj_int : Integrable maj μ :=
      ((L1.integrable_coeFn (v_seq k)).norm.add (integrable_const 1)).const_mul _
    have hterm_bad (j : ℕ) :
        ∫ t in E j ∩ Bad, ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
          (seq (Nat.unpair j).1).2) ∂μ ≤ ∫ t in E j ∩ Bad, maj t ∂μ := by
      have hint1 := (integrable_affine_lp (seq (Nat.unpair j).1).1 (seq (Nat.unpair j).1).2
        (v_seq k)).integrableOn (s := E j ∩ Bad)
      refine setIntegral_mono_ae_restrict hint1 hmaj_int.integrableOn
        ((ae_restrict_mem ((hE_meas j).inter hBad_meas)).mono fun t ht ↦ ?_)
      have hB : t ∈ B j := disjointed_subset B j ht.1
      dsimp only [B] at hB; split_ifs at hB with hnorm_s
      · have h1 : (seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) ≤
            ‖(seq (Nat.unpair j).1).1‖ * ‖(v_seq k : T → Y) t‖ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
            (seq (Nat.unpair j).1).1.le_opNorm _)
        have h3 : ‖(seq (Nat.unpair j).1).1‖ ≤ (C₀ : ℝ) + 1 :=
          (le_add_of_nonneg_right (abs_nonneg _)).trans hnorm_s
        have h4 : |(seq (Nat.unpair j).1).2| ≤ (C₀ : ℝ) + 1 :=
          (le_add_of_nonneg_left (norm_nonneg _)).trans hnorm_s
        have h2 := mul_le_mul_of_nonneg_right h3 (norm_nonneg ((v_seq k : T → Y) t))
        dsimp only [maj]; linarith [le_abs_self (seq (Nat.unpair j).1).2]
      · exact absurd hB (Set.notMem_empty t)
    have hdisj_bad : Pairwise fun i j ↦ Disjoint (E i ∩ Bad) (E j ∩ Bad) :=
      fun i j hij ↦ (hE_disj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hsum_maj : ∑ j ∈ Finset.range J, ∫ t in E j ∩ Bad, maj t ∂μ ≤ ∫ t in Bad, maj t ∂μ := by
      rw [← integral_biUnion_finset (Finset.range J) (fun j _ ↦ (hE_meas j).inter hBad_meas)
        (fun i _ j _ hij ↦ hdisj_bad hij) (fun _ _ ↦ hmaj_int.integrableOn)]
      exact setIntegral_mono_set hmaj_int.integrableOn (Eventually.of_forall fun t ↦ by positivity)
        (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right).eventuallySubset
    have hBad_split : ∫ t in Bad, maj t ∂μ ≤ ∫ t in B_x k, maj t ∂μ + ∫ t in B_v, maj t ∂μ := by
      have hsub : Bad = B_x k ∪ (B_v \ B_x k) := by
        ext t; by_cases h : t ∈ B_x k <;> simp [Bad, h]
      rw [hsub, setIntegral_union disjoint_sdiff_self_right
        (hBv_meas.diff (hB_x_meas k)) hmaj_int.integrableOn hmaj_int.integrableOn]
      exact add_le_add le_rfl (setIntegral_mono_set hmaj_int.integrableOn
        (Eventually.of_forall fun _ ↦ by positivity) Set.sdiff_subset.eventuallySubset)
    have hBx_bound : ∫ t in B_x k, maj t ∂μ ≤ ε / 8 := by
      have h1 : ∫ t in B_x k, ‖(v_seq k : T → Y) t‖ ∂μ ≤ δ_Bx := by
        have h_elp := hδ_unif k (B_x k) (hBx_k.trans (min_le_left _ _))
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (v_seq k)).restrict,
          ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn (v_seq k)).integrableOn]
          at h_elp
        exact (ENNReal.ofReal_le_ofReal_iff hδ_Bx_pos.le).1 h_elp
      have h2 : μ.real (B_x k) ≤ δ_Bx := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal hδ_Bx_pos.le (hBx_k.trans (min_le_right _ _))
      have h_int : ∫ t in B_x k, maj t ∂μ =
          ((C₀ : ℝ) + 1) * (∫ t in B_x k, ‖(v_seq k : T → Y) t‖ ∂μ + μ.real (B_x k)) := by
        simp only [maj, integral_const_mul]
        rw [integral_add (L1.integrable_coeFn (v_seq k)).norm.integrableOn
            (integrableOn_const (C := (1 : ℝ))),
          setIntegral_const, smul_eq_mul, mul_one]
      rw [h_int]
      refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans ?_
      dsimp only [δ_Bx]
      rw [← mul_two, div_mul_eq_mul_div, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hBv_bound : ∫ t in B_v, maj t ∂μ ≤ ε / 8 := by
      have hle_ae : ∀ᵐ t ∂(μ.restrict B_v), maj t ≤ 2 * ((C₀ : ℝ) + 1) * ‖(v_seq k : T → Y) t‖ :=
        (ae_restrict_mem hBv_meas).mono fun t ht ↦ by
          have h1 : (1 : ℝ) ≤ ‖(v_seq k : T → Y) t‖ := hR_big_ge_one.trans (le_of_lt ht)
          dsimp only [maj]; nlinarith
      have h1 := setIntegral_mono_ae_restrict hmaj_int.integrableOn
        ((L1.integrable_coeFn (v_seq k)).norm.const_mul _).integrableOn hle_ae
      exact (h1.trans_eq (integral_const_mul _ _)).trans
        ((mul_le_mul_of_nonneg_left (hv_tail k) (by positivity)).trans (by
          dsimp only [δ_UI]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity)
            (by positivity)]; nlinarith))
    linarith [Finset.sum_le_sum (s := Finset.range J) fun j _ ↦ hterm_bad j]
  have hE_split_sum : ∑ j ∈ Finset.range J,
      ∫ t in E j, ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) +
        (seq (Nat.unpair j).1).2) ∂μ =
      (∑ j ∈ Finset.range J, ∫ t in E j ∩ Good,
        ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) + (seq (Nat.unpair j).1).2) ∂μ) +
      (∑ j ∈ Finset.range J, ∫ t in E j ∩ Bad,
        ((seq (Nat.unpair j).1).1 ((v_seq k : T → Y) t) + (seq (Nat.unpair j).1).2) ∂μ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_j := integrable_affine_lp (seq (Nat.unpair j).1).1 (seq (Nat.unpair j).1).2 (v_seq k)
    have hsplit_set : E j = (E j ∩ Good) ∪ (E j ∩ Bad) := by
      ext t; by_cases h : t ∈ Bad <;> simp [Good, h]
    conv_lhs => rw [hsplit_set]
    exact setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.2)
      ((hE_meas j).inter hBad_meas) hint_j.integrableOn hint_j.integrableOn
  have hg_split := (integral_add_compl hE'_meas hg_int).symm
  exact (ENNReal.ofReal_le_iff_le_toReal hIk_ne_top).2 (by linarith)

/-- **Balder's strong–weak $L^1$ lower semicontinuity theorem (convex-constrained form)**:
for a finite measure space $(T, \Sigma_T, \mu)$, Polish Borel $X$, finite-dimensional normed Borel
$Y$, closed convex $K \subseteq Y$, normal integrand $\varphi$ with a.e. convex epigraphs in $y$
and integrable lower bound $\eta(t) \le \varphi(t, x, y)$ on $K$, $x_k \to x_0$ a.e. and
$v_k \rightharpoonup v_0$ weakly in $L^1(\mu; Y)$ with $v_k \in K$ a.e. imply
$\int_T \varphi(t, x_0(t), v_0(t))\,d\mu \le
\liminf_{k \to \infty} \int_T \varphi(t, x_k(t), v_k(t))\,d\mu$. -/
theorem erealIntegral_le_liminf_of_isERealNormalIntegrand_convex
    {T X Y : Type*} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {φ : T → X → Y → EReal}
    (hφ_norm : IsERealNormalIntegrand (fun t (p : X × Y) ↦ φ t p.1 p.2))
    (hφ_conv : ∀ᵐ t ∂μ, ∀ x : X, Convex ℝ {p : Y × ℝ | φ t x p.1 ≤ (p.2 : EReal)})
    {η : T → ℝ} (hη_int : Integrable η μ)
    (hφ_lb : ∀ᵐ t ∂μ, ∀ x : X, ∀ y ∈ K, (η t : EReal) ≤ φ t x y)
    {x_seq : ℕ → T → X} {x_lim : T → X}
    (hx_seq : ∀ k, AEMeasurable (x_seq k) μ) (hx_lim : AEMeasurable x_lim μ)
    (hx_ae : ∀ᵐ t ∂μ, Tendsto (fun k ↦ x_seq k t) atTop (𝓝 (x_lim t)))
    {v_seq : ℕ → Lp Y 1 μ} {v_lim : Lp Y 1 μ}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 μ) (v_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 μ) v_lim)))
    (hv_mem : ∀ k, ∀ᵐ t ∂μ, (v_seq k : T → Y) t ∈ K) :
    erealIntegral μ (fun t ↦ φ t (x_lim t) ((v_lim : T → Y) t)) ≤
      Filter.liminf (fun k ↦ erealIntegral μ (fun t ↦ φ t (x_seq k t) ((v_seq k : T → Y) t)))
        atTop := by
  classical
  by_cases hμ_zero : μ Set.univ = 0
  · rw [Measure.measure_univ_eq_zero] at hμ_zero; simp [hμ_zero]
  have hT_ne : Nonempty T := by
    by_contra hT; rw [not_nonempty_iff] at hT
    exact hμ_zero (by simp [Set.univ_eq_empty_iff.2 hT])
  have hX_ne : Nonempty X := ⟨x_lim (Classical.arbitrary T)⟩
  let η' := hη_int.aestronglyMeasurable.mk η
  have hη'_meas : Measurable η' := hη_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hη'_ae : η =ᵐ[μ] η' := hη_int.aestronglyMeasurable.ae_eq_mk
  have hη'_int : Integrable η' μ := hη_int.congr hη'_ae
  have hη'_int_eq : ∫ t, η' t ∂μ = ∫ t, η t ∂μ := integral_congr_ae hη'_ae.symm
  let x₀ := hx_lim.mk x_lim
  have hx₀_meas : Measurable x₀ := hx_lim.measurable_mk
  have hx₀_ae : x_lim =ᵐ[μ] x₀ := hx_lim.ae_eq_mk
  let x' : ℕ → T → X := fun k ↦ (hx_seq k).mk (x_seq k)
  have hx'_meas : ∀ k, Measurable (x' k) := fun k ↦ (hx_seq k).measurable_mk
  have hx'_ae : ∀ k, x_seq k =ᵐ[μ] x' k := fun k ↦ (hx_seq k).ae_eq_mk
  have hx'_lim_ae : ∀ᵐ t ∂μ, Tendsto (fun k ↦ x' k t) atTop (𝓝 (x₀ t)) := by
    filter_upwards [hx_ae, hx₀_ae, ae_all_iff.2 hx'_ae] with t ht ht₀ ht_seq
    rw [← ht₀]; exact ht.congr fun k ↦ ht_seq k
  have hv_lim_mem := ae_mem_of_tendsto_weak_of_isClosed_convex hK_closed hK_conv hv_weak hv_mem
  let ψ : T → X → Y → EReal := fun t x y ↦ if y ∈ K then φ t x y - (η' t : EReal) else ⊤
  have hψ_lsc (t : T) : LowerSemicontinuous (fun p : X × Y ↦ ψ t p.1 p.2) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    cases a using EReal.rec with
    | top => convert isClosed_univ; ext p; simp
    | bot =>
      have hsub := (hφ_norm.lowerSemicontinuous t).sub_continuous (continuous_const (y := η' t))
      have heq : (fun p : X × Y ↦ ψ t p.1 p.2) ⁻¹' Set.Iic ⊥ =
          (Set.univ ×ˢ K) ∩ ((fun p : X × Y ↦ φ t p.1 p.2 - (η' t : EReal)) ⁻¹' Set.Iic ⊥) := by
        ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_prod,
          Set.mem_univ, true_and, ψ]; by_cases hy : y ∈ K <;> simp [hy]
      rw [heq]; exact (isClosed_univ.prod hK_closed).inter (hsub.isClosed_preimage ⊥)
    | coe r =>
      have hsub := (hφ_norm.lowerSemicontinuous t).sub_continuous (continuous_const (y := η' t))
      have heq : (fun p : X × Y ↦ ψ t p.1 p.2) ⁻¹' Set.Iic (r : EReal) = (Set.univ ×ˢ K) ∩
          ((fun p : X × Y ↦ φ t p.1 p.2 - (η' t : EReal)) ⁻¹' Set.Iic (r : EReal)) := by
        ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_prod,
          Set.mem_univ, true_and, ψ]; by_cases hy : y ∈ K <;> simp [hy]
      rw [heq]; exact (isClosed_univ.prod hK_closed).inter (hsub.isClosed_preimage (r : EReal))
  have hψ_meas : Measurable (fun q : T × (X × Y) ↦ ψ q.1 q.2.1 q.2.2) :=
    Measurable.ite ((measurable_snd.comp measurable_snd) hK_closed.measurableSet)
      (hφ_norm.measurable_sub_measurable hη'_meas) measurable_const
  have hψ_conv : ∀ᵐ t ∂μ, ∀ x : X, Convex ℝ {p : Y × ℝ | ψ t x p.1 ≤ (p.2 : EReal)} := by
    filter_upwards [hφ_conv] with t ht x
    have heq : {p : Y × ℝ | ψ t x p.1 ≤ (p.2 : EReal)} = (K ×ˢ Set.univ) ∩
        ((fun p : Y × ℝ ↦ (p.1, p.2 + η' t)) ⁻¹' {p : Y × ℝ | φ t x p.1 ≤ (p.2 : EReal)}) := by
      ext ⟨y, r⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_preimage, ψ]
      by_cases hy : y ∈ K
      · simp only [hy, ↓reduceIte, EReal.coe_add, true_and]
        exact EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
      · simp [hy]
    rw [heq]
    let f_aff : Y × ℝ →ᵃ[ℝ] Y × ℝ :=
      { toFun := fun p ↦ (p.1, p.2 + η' t), linear := LinearMap.id,
        map_vadd' := fun v p ↦ by ext <;> simp [add_assoc] }
    exact (hK_conv.prod convex_univ).inter ((ht x).affine_preimage f_aff)
  have hψ_nn : ∀ᵐ t ∂μ, ∀ x : X, ∀ y : Y, 0 ≤ ψ t x y := by
    filter_upwards [hφ_lb, hη'_ae] with t hlb hηt x y
    dsimp only [ψ]; split_ifs with hy
    · refine (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).2 ?_
      rw [← hηt]; exact hlb x y hy
    · exact le_top
  have hlim_aem : AEMeasurable (fun t ↦ φ t (x_lim t) ((v_lim : T → Y) t)) μ :=
    hφ_norm.measurable_uncurry.comp_aemeasurable
      (aemeasurable_id.prodMk (hx_lim.prodMk (Lp.aestronglyMeasurable v_lim).aemeasurable))
  have hseq_aem (k : ℕ) : AEMeasurable (fun t ↦ φ t (x_seq k t) ((v_seq k : T → Y) t)) μ :=
    hφ_norm.measurable_uncurry.comp_aemeasurable
      (aemeasurable_id.prodMk ((hx_seq k).prodMk (Lp.aestronglyMeasurable (v_seq k)).aemeasurable))
  have hlim_lb : ∀ᵐ t ∂μ, (η' t : EReal) ≤ φ t (x_lim t) ((v_lim : T → Y) t) := by
    filter_upwards [hφ_lb, hη'_ae, hv_lim_mem] with t hlb hηt hvK
    rw [← hηt]; exact hlb (x_lim t) ((v_lim : T → Y) t) hvK
  have hseq_lb (k : ℕ) : ∀ᵐ t ∂μ, (η' t : EReal) ≤ φ t (x_seq k t) ((v_seq k : T → Y) t) := by
    filter_upwards [hφ_lb, hη'_ae, hv_mem k] with t hlb hηt hvK
    rw [← hηt]; exact hlb (x_seq k t) ((v_seq k : T → Y) t) hvK
  have hlim_eq := erealIntegral_eq_integral_add_lintegral hlim_aem hη'_int hlim_lb
  have hseq_eq (k : ℕ) := erealIntegral_eq_integral_add_lintegral (hseq_aem k) hη'_int (hseq_lb k)
  have hlim_l_eq :
      ∫⁻ t, (φ t (x_lim t) ((v_lim : T → Y) t) - (η' t : EReal)).toENNReal ∂μ =
        ∫⁻ t, (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal ∂μ :=
    lintegral_congr_ae (hv_lim_mem.and hx₀_ae |>.mono fun t ⟨hvK, hxt⟩ ↦ by
      dsimp only [ψ]; rw [ite_eq_left hvK, hxt])
  have hseq_l_eq (k : ℕ) :
      ∫⁻ t, (φ t (x_seq k t) ((v_seq k : T → Y) t) - (η' t : EReal)).toENNReal ∂μ =
        ∫⁻ t, (ψ t (x' k t) ((v_seq k : T → Y) t)).toENNReal ∂μ :=
    lintegral_congr_ae ((hv_mem k).and (hx'_ae k) |>.mono fun t ⟨hvK, hxt⟩ ↦ by
      dsimp only [ψ]; rw [ite_eq_left hvK, hxt])
  have h_lintegral_lsc :
      ∫⁻ t, (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal ∂μ ≤
        Filter.liminf (fun k ↦ ∫⁻ t, (ψ t (x' k t) ((v_seq k : T → Y) t)).toENNReal ∂μ) atTop := by
    have hm (M : ℕ) :
        Measurable (fun t ↦ min ((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal) (M : ℝ≥0∞)) :=
      (hψ_meas.comp (measurable_id.prodMk
        (hx₀_meas.prodMk (Lp.stronglyMeasurable v_lim).measurable))).ereal_toENNReal.min
        measurable_const
    have hsup_eq :
        ∫⁻ t, (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal ∂μ =
          ⨆ M : ℕ, ∫⁻ t, min ((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal) (M : ℝ≥0∞) ∂μ := by
      rw [← lintegral_iSup hm (fun _ _ hle _ ↦ min_le_min_left _ (Nat.cast_le.2 hle))]
      refine lintegral_congr fun t ↦ le_antisymm ?_ (iSup_le fun _ ↦ min_le_left _ _)
      rcases eq_or_ne (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal ⊤ with htop | hfin
      · rw [htop]
        refine le_of_eq (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).symm
        refine le_trans ?_ (le_iSup (fun M : ℕ ↦ min ⊤ (M : ℝ≥0∞)) ⌈(r : ℝ)⌉₊)
        rw [min_eq_right le_top]; exact_mod_cast Nat.le_ceil (r : ℝ)
      · refine le_iSup_of_le ⌈((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal).toReal⌉₊ ?_
        have hle : (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal ≤
            (⌈((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal).toReal⌉₊ : ℝ≥0∞) := by
          calc (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal
              = ENNReal.ofReal ((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal).toReal :=
                  (ENNReal.ofReal_toReal hfin).symm
            _ ≤ ENNReal.ofReal (⌈((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal).toReal⌉₊ : ℝ) :=
                  ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
            _ = (⌈((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal).toReal⌉₊ : ℝ≥0∞) :=
                  ENNReal.ofReal_natCast _
        simp only [min_eq_left hle, le_rfl]
    rw [hsup_eq]
    refine iSup_le fun M : ℕ ↦ ?_
    let L := Filter.liminf (fun k ↦ ∫⁻ t, (ψ t (x' k t) ((v_seq k : T → Y) t)).toENNReal ∂μ) atTop
    have h_ofReal_le :
        ENNReal.ofReal
          (∫ t, (min ((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal) (M : ℝ≥0∞)).toReal ∂μ) ≤ L := by
      rcases eq_or_ne L ⊤ with hL | hL
      · rw [hL]; exact le_top
      · refine (ENNReal.ofReal_le_iff_le_toReal hL).2 ?_
        by_contra hlt; push Not at hlt
        have hstep := lintegral_balder_nonneg_step μ hψ_lsc hψ_meas hψ_conv hψ_nn hx'_meas
          hx₀_meas hx'_lim_ae hv_weak M
          (half_pos (sub_pos.2 hlt : 0 < ∫ t, (min ((ψ t (x₀ t)
            ((v_lim : T → Y) t)).toENNReal) (M : ℝ≥0∞)).toReal ∂μ - L.toReal))
        linarith [(ENNReal.ofReal_le_iff_le_toReal hL).1 hstep]
    have htrunc_eq :
        ∫⁻ t, min ((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal) (M : ℝ≥0∞) ∂μ =
          ENNReal.ofReal
            (∫ t, (min ((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal) (M : ℝ≥0∞)).toReal ∂μ) := by
      have hg_int : Integrable (fun t ↦
          (min ((ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal) (M : ℝ≥0∞)).toReal) μ :=
        Integrable.of_bound (hm M).ennreal_toReal.aestronglyMeasurable (M : ℝ)
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _))
      rw [ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact lintegral_congr fun t ↦
        (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne).symm
    exact htrunc_eq.trans_le h_ofReal_le
  have h_ereal_lsc :
      ((∫⁻ t, (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal) ≤
        Filter.liminf (fun k ↦ ((∫⁻ t, (ψ t (x' k t)
          ((v_seq k : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal)) atTop := by
    have hmap := Monotone.map_liminf_of_continuousAt (F := atTop)
      (f := fun r : ℝ≥0∞ ↦ (r : EReal)) EReal.coe_ennreal_strictMono.monotone
      (fun k ↦ ∫⁻ t, (ψ t (x' k t) ((v_seq k : T → Y) t)).toENNReal ∂μ)
      continuous_coe_ennreal_ereal.continuousAt
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 h_lintegral_lsc).trans_eq hmap
  rw [hlim_eq, hlim_l_eq, hη'_int_eq]
  have hadd_lim :
      ((∫ t, η t ∂μ : ℝ) : EReal) +
        Filter.liminf (fun k ↦ ((∫⁻ t, (ψ t (x' k t)
          ((v_seq k : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal)) atTop ≤
      Filter.liminf (fun k ↦ ((∫ t, η t ∂μ : ℝ) : EReal) +
        ((∫⁻ t, (ψ t (x' k t) ((v_seq k : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal)) atTop := by
    have h := EReal.le_liminf_add (u := fun _ ↦ ((∫ t, η t ∂μ : ℝ) : EReal))
      (v := fun k ↦ ((∫⁻ t, (ψ t (x' k t) ((v_seq k : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal))
      (f := atTop)
    simpa only [liminf_const, Pi.add_def] using h
  calc ((∫ t, η t ∂μ : ℝ) : EReal) +
        ((∫⁻ t, (ψ t (x₀ t) ((v_lim : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal)
      ≤ ((∫ t, η t ∂μ : ℝ) : EReal) + Filter.liminf (fun k ↦ ((∫⁻ t, (ψ t (x' k t)
          ((v_seq k : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal)) atTop :=
        add_le_add_right h_ereal_lsc _
    _ ≤ Filter.liminf (fun k ↦ ((∫ t, η t ∂μ : ℝ) : EReal) +
          ((∫⁻ t, (ψ t (x' k t) ((v_seq k : T → Y) t)).toENNReal ∂μ : ℝ≥0∞) : EReal))
          atTop := hadd_lim
    _ = Filter.liminf (fun k ↦ erealIntegral μ
          (fun t ↦ φ t (x_seq k t) ((v_seq k : T → Y) t))) atTop :=
        liminf_congr (Eventually.of_forall fun k ↦ by rw [hseq_eq k, hseq_l_eq k, hη'_int_eq])

/-- **Balder's strong–weak $L^1$ lower semicontinuity theorem (unconstrained form)**:
specialization of `MeasureTheory.erealIntegral_le_liminf_of_isERealNormalIntegrand_convex`
with $K = Y$. -/
theorem erealIntegral_le_liminf_of_isERealNormalIntegrand
    {T X Y : Type*} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {φ : T → X → Y → EReal}
    (hφ_norm : IsERealNormalIntegrand (fun t (p : X × Y) ↦ φ t p.1 p.2))
    (hφ_conv : ∀ᵐ t ∂μ, ∀ x : X, Convex ℝ {p : Y × ℝ | φ t x p.1 ≤ (p.2 : EReal)})
    {η : T → ℝ} (hη_int : Integrable η μ)
    (hφ_lb : ∀ᵐ t ∂μ, ∀ x : X, ∀ y : Y, (η t : EReal) ≤ φ t x y)
    {x_seq : ℕ → T → X} {x_lim : T → X}
    (hx_seq : ∀ k, AEMeasurable (x_seq k) μ) (hx_lim : AEMeasurable x_lim μ)
    (hx_ae : ∀ᵐ t ∂μ, Tendsto (fun k ↦ x_seq k t) atTop (𝓝 (x_lim t)))
    {v_seq : ℕ → Lp Y 1 μ} {v_lim : Lp Y 1 μ}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 μ) (v_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 μ) v_lim))) :
    erealIntegral μ (fun t ↦ φ t (x_lim t) ((v_lim : T → Y) t)) ≤
      Filter.liminf (fun k ↦ erealIntegral μ (fun t ↦ φ t (x_seq k t) ((v_seq k : T → Y) t)))
        atTop :=
  erealIntegral_le_liminf_of_isERealNormalIntegrand_convex μ isClosed_univ convex_univ
    hφ_norm hφ_conv hη_int (hφ_lb.mono fun _ h x y _ ↦ h x y) hx_seq hx_lim hx_ae hv_weak
    (fun _ ↦ Eventually.of_forall fun _ ↦ Set.mem_univ _)

/-- Restricted-set version of
`MeasureTheory.erealIntegral_le_liminf_of_isERealNormalIntegrand_convex`
over any set $s \subseteq T$ of finite measure $\mu(s) < \infty$. -/
theorem erealIntegralOn_le_liminf_of_isERealNormalIntegrand_convex
    {T X Y : Type*} [MeasurableSpace T] (μ : Measure T) (s : Set T) [Fact (μ s < ⊤)]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {φ : T → X → Y → EReal}
    (hφ_norm : IsERealNormalIntegrand (fun t (p : X × Y) ↦ φ t p.1 p.2))
    (hφ_conv : ∀ᵐ t ∂(μ.restrict s), ∀ x : X, Convex ℝ {p : Y × ℝ | φ t x p.1 ≤ (p.2 : EReal)})
    {η : T → ℝ} (hη_int : IntegrableOn η s μ)
    (hφ_lb : ∀ᵐ t ∂(μ.restrict s), ∀ x : X, ∀ y ∈ K, (η t : EReal) ≤ φ t x y)
    {x_seq : ℕ → T → X} {x_lim : T → X}
    (hx_seq : ∀ k, AEMeasurable (x_seq k) (μ.restrict s))
    (hx_lim : AEMeasurable x_lim (μ.restrict s))
    (hx_ae : ∀ᵐ t ∂(μ.restrict s), Tendsto (fun k ↦ x_seq k t) atTop (𝓝 (x_lim t)))
    {v_seq : ℕ → Lp Y 1 (μ.restrict s)} {v_lim : Lp Y 1 (μ.restrict s)}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 (μ.restrict s)) (v_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 (μ.restrict s)) v_lim)))
    (hv_mem : ∀ k, ∀ᵐ t ∂(μ.restrict s), (v_seq k : T → Y) t ∈ K) :
    erealIntegralOn μ s (fun t ↦ φ t (x_lim t) ((v_lim : T → Y) t)) ≤
      Filter.liminf (fun k ↦ erealIntegralOn μ s (fun t ↦ φ t (x_seq k t) ((v_seq k : T → Y) t)))
        atTop :=
  erealIntegral_le_liminf_of_isERealNormalIntegrand_convex (μ.restrict s) hK_closed hK_conv hφ_norm
    hφ_conv hη_int hφ_lb hx_seq hx_lim hx_ae hv_weak hv_mem

/-- Compact-interval specialization of Balder's strong–weak $L^1$ lower semicontinuity theorem
(convex-constrained form) over $[a, b] \subseteq \mathbb{R}$. -/
theorem erealIntegralOn_Icc_le_liminf_of_isERealNormalIntegrand_convex
    {X Y : Type*} (a b : ℝ)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {φ : ℝ → X → Y → EReal}
    (hφ_norm : IsERealNormalIntegrand (fun t (p : X × Y) ↦ φ t p.1 p.2))
    (hφ_conv : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ∀ x : X, Convex ℝ {p : Y × ℝ | φ t x p.1 ≤ (p.2 : EReal)})
    {η : ℝ → ℝ} (hη_int : IntegrableOn η (Icc a b) volume)
    (hφ_lb : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : X, ∀ y ∈ K, (η t : EReal) ≤ φ t x y)
    {x_seq : ℕ → ℝ → X} {x_lim : ℝ → X}
    (hx_seq : ∀ k, AEMeasurable (x_seq k) (volume.restrict (Icc a b)))
    (hx_lim : AEMeasurable x_lim (volume.restrict (Icc a b)))
    (hx_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), Tendsto (fun k ↦ x_seq k t) atTop (𝓝 (x_lim t)))
    {v_seq : ℕ → Lp Y 1 (volume.restrict (Icc a b))} {v_lim : Lp Y 1 (volume.restrict (Icc a b))}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 (volume.restrict (Icc a b))) (v_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 (volume.restrict (Icc a b))) v_lim)))
    (hv_mem : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc a b)), (v_seq k : ℝ → Y) t ∈ K) :
    erealIntegralOn volume (Icc a b) (fun t ↦ φ t (x_lim t) ((v_lim : ℝ → Y) t)) ≤
      Filter.liminf (fun k ↦
        erealIntegralOn volume (Icc a b) (fun t ↦ φ t (x_seq k t) ((v_seq k : ℝ → Y) t))) atTop :=
  erealIntegral_le_liminf_of_isERealNormalIntegrand_convex (volume.restrict (Icc a b))
    hK_closed hK_conv hφ_norm hφ_conv hη_int hφ_lb hx_seq hx_lim hx_ae hv_weak hv_mem

/-- Compact-interval specialization of Balder's strong–weak $L^1$ lower semicontinuity theorem
(unconstrained form) over $[a, b] \subseteq \mathbb{R}$. -/
theorem erealIntegralOn_Icc_le_liminf_of_isERealNormalIntegrand
    {X Y : Type*} (a b : ℝ)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {φ : ℝ → X → Y → EReal}
    (hφ_norm : IsERealNormalIntegrand (fun t (p : X × Y) ↦ φ t p.1 p.2))
    (hφ_conv : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ∀ x : X, Convex ℝ {p : Y × ℝ | φ t x p.1 ≤ (p.2 : EReal)})
    {η : ℝ → ℝ} (hη_int : IntegrableOn η (Icc a b) volume)
    (hφ_lb : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : X, ∀ y : Y, (η t : EReal) ≤ φ t x y)
    {x_seq : ℕ → ℝ → X} {x_lim : ℝ → X}
    (hx_seq : ∀ k, AEMeasurable (x_seq k) (volume.restrict (Icc a b)))
    (hx_lim : AEMeasurable x_lim (volume.restrict (Icc a b)))
    (hx_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), Tendsto (fun k ↦ x_seq k t) atTop (𝓝 (x_lim t)))
    {v_seq : ℕ → Lp Y 1 (volume.restrict (Icc a b))} {v_lim : Lp Y 1 (volume.restrict (Icc a b))}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp Y 1 (volume.restrict (Icc a b))) (v_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp Y 1 (volume.restrict (Icc a b))) v_lim))) :
    erealIntegralOn volume (Icc a b) (fun t ↦ φ t (x_lim t) ((v_lim : ℝ → Y) t)) ≤
      Filter.liminf (fun k ↦
        erealIntegralOn volume (Icc a b) (fun t ↦ φ t (x_seq k t) ((v_seq k : ℝ → Y) t))) atTop :=
  erealIntegralOn_Icc_le_liminf_of_isERealNormalIntegrand_convex a b isClosed_univ convex_univ
    hφ_norm hφ_conv hη_int (hφ_lb.mono fun _ h x y _ ↦ h x y) hx_seq hx_lim hx_ae hv_weak
    (fun _ ↦ Eventually.of_forall fun _ ↦ Set.mem_univ _)

end BalderTheorem

/-! ### Part 3: Non-vacuity, strict oscillation, and non-convex sharpness witnesses -/

section Witnesses

/-- Concrete nonnegative quadratic normal integrand $\varphi(t, x, y) = (1 + x^2) y^2$. -/
def balderQuadraticWitness : ℝ → ℝ × ℝ → EReal :=
  fun _ p ↦ (((1 + p.1 ^ 2) * p.2 ^ 2 : ℝ) : EReal)

@[simp]
lemma balderQuadraticWitness_apply (t : ℝ) (p : ℝ × ℝ) :
    balderQuadraticWitness t p = (((1 + p.1 ^ 2) * p.2 ^ 2 : ℝ) : EReal) := by rfl

/-- `balderQuadraticWitness` is a normal integrand on $\mathbb{R} \times \mathbb{R}$. -/
theorem isERealNormalIntegrand_balderQuadraticWitness :
    IsERealNormalIntegrand balderQuadraticWitness :=
  isERealNormalIntegrand_of_continuous_of_measurable
    (fun _ ↦ continuous_coe_real_ereal.comp (by fun_prop)) (fun _ ↦ measurable_const)

/-- High-frequency sine oscillation $v_k(t) = \sin(k \pi t)$ on $[0, 1]$. -/
def balderSinOscillation (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * t)

@[simp]
lemma balderSinOscillation_apply (k : ℕ) (t : ℝ) :
    balderSinOscillation k t = Real.sin ((k : ℝ) * Real.pi * t) := by rfl

/-- $L^1([0, 1])$ class of `balderSinOscillation k`. -/
def balderSinLp (k : ℕ) : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_one_iff_integrable.2
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).integrableOn_Icc)).toLp
    (balderSinOscillation k)

private lemma balderSinLp_coeFn (k : ℕ) :
    (balderSinLp k : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] balderSinOscillation k :=
  MemLp.coeFn_toLp _

/-- The oscillatory sequence `balderSinLp k` converges weakly to `0` in $L^1([0, 1])$ by the
Riemann–Lebesgue lemma. -/
theorem tendsto_toWeakSpace_balderSinOscillation :
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) (balderSinLp k))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Φ
  let μIcc : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let g : Lp ℝ ∞ μIcc := (Lp.dualOneEquiv ℝ μIcc).symm Φ
  have hg_int : Integrable (fun t ↦ (Icc (0 : ℝ) 1).indicator (g : ℝ → ℝ) t) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 ((Lp.memLp g).integrable le_top)
  let h : ℝ → ℂ := fun t ↦ Complex.ofReal ((Icc (0 : ℝ) 1).indicator (g : ℝ → ℝ) t)
  have hfreq : Tendsto (fun k : ℕ ↦ -((k : ℝ) / 2)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_div_const
      two_pos)).mono_right atBot_le_cocompact
  have him : Tendsto (fun k : ℕ ↦ Complex.imCLM (∫ t : ℝ,
      Real.fourierChar (-(t * -((k : ℝ) / 2))) • h t)) atTop (𝓝 0) := by
    have hcomp := (Complex.imCLM.continuous.tendsto 0).comp
      ((Real.tendsto_integral_exp_smul_cocompact h).comp hfreq)
    simpa only [Function.comp_def, map_zero] using hcomp
  have h_eq (k : ℕ) :
      Φ (balderSinLp k) =
        Complex.imCLM (∫ t : ℝ, Real.fourierChar (-(t * -((k : ℝ) / 2))) • h t) := by
    have hΦ_eq : Φ (balderSinLp k) =
        ∫ t in Icc (0 : ℝ) 1, (g : ℝ → ℝ) t * (balderSinLp k : ℝ → ℝ) t :=
      (Lp.integral_dualOneEquiv_symm_mul Φ (balderSinLp k)).symm
    have hae : (fun t ↦ (g : ℝ → ℝ) t * (balderSinLp k : ℝ → ℝ) t) =ᵐ[μIcc]
        fun t ↦ (g : ℝ → ℝ) t * balderSinOscillation k t :=
      (balderSinLp_coeFn k).mono fun t ht ↦ by simp [ht]
    rw [hΦ_eq, integral_congr_ae hae]
    have hfun : (fun t : ℝ ↦ Real.fourierChar (-(t * -((k : ℝ) / 2))) • h t) =
        fun t : ℝ ↦ Complex.exp ((((k : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I) * h t := by
      ext t
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; ring
    have hint_c :
        Integrable (fun t : ℝ ↦ Real.fourierChar (-(t * -((k : ℝ) / 2))) • h t) volume := by
      rw [hfun]
      refine hg_int.ofReal.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun t ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [← Complex.imCLM.integral_comp_comm hint_c]
    have him_eq (t : ℝ) :
        Complex.imCLM (Real.fourierChar (-(t * -((k : ℝ) / 2))) • h t) =
          (Icc (0 : ℝ) 1).indicator (fun t ↦ (g : ℝ → ℝ) t * balderSinOscillation k t) t := by
      rw [congrFun hfun t, Complex.imCLM_apply, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · simp only [h, ht, Set.indicator_of_mem, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add,
          balderSinOscillation]
        ring
      · simp [h, ht]
    simp_rw [him_eq]; exact (integral_indicator measurableSet_Icc).symm
  simpa only [map_zero, h_eq] using him

private lemma integral_Icc_balderSinOscillation_sq {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in Icc (0 : ℝ) 1, balderSinOscillation k t ^ 2 = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hk0 : (k : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hk)) Real.pi_ne_zero
  calc ∫ t in (0 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * t) ^ 2
      = ((k : ℝ) * Real.pi)⁻¹ * ∫ u in ((k : ℝ) * Real.pi * 0)..((k : ℝ) * Real.pi * 1),
          Real.sin u ^ 2 := by
        rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2) hk0, smul_eq_mul]
    _ = ((k : ℝ) * Real.pi)⁻¹ *
          ((Real.sin 0 * Real.cos 0 - Real.sin ((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi) +
            (k : ℝ) * Real.pi - 0) / 2) := by rw [mul_zero, mul_one, integral_sin_sq]
    _ = 1 / 2 := by
        rw [Real.sin_zero, zero_mul, Real.sin_nat_mul_pi, zero_mul, sub_self, zero_add, sub_zero]
        field_simp [hk0]

/-- Strict inequality in Balder's theorem for `balderQuadraticWitness` along `balderSinLp k`:
the limit integral is $0$ while the `liminf` is $1/2$. -/
theorem erealIntegral_balderQuadraticWitness_strict_lt_liminf :
    erealIntegralOn volume (Icc (0 : ℝ) 1)
        (fun t ↦ balderQuadraticWitness t
          (0, ((0 : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) t)) <
      Filter.liminf (fun k ↦ erealIntegralOn volume (Icc (0 : ℝ) 1)
        (fun t ↦ balderQuadraticWitness t (0, (balderSinLp k : ℝ → ℝ) t))) atTop := by
  let μIcc : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hlim_zero : erealIntegralOn volume (Icc (0 : ℝ) 1)
      (fun t ↦ balderQuadraticWitness t (0, ((0 : Lp ℝ 1 μIcc) : ℝ → ℝ) t)) = 0 := by
    have hae : (fun t ↦ balderQuadraticWitness t (0, ((0 : Lp ℝ 1 μIcc) : ℝ → ℝ) t)) =ᵐ[μIcc]
        fun _ ↦ ((0 : ℝ) : EReal) :=
      (Lp.coeFn_zero ℝ 1 μIcc).mono fun t ht ↦ by
        simp only [balderQuadraticWitness, ht, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero]
    have hint0 : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1) volume := integrableOn_zero
    rw [erealIntegralOn_congr_ae hae, erealIntegralOn_coe_eq_setIntegral hint0]
    simp
  have hseq_half (k : ℕ) (hk : 1 ≤ k) : erealIntegralOn volume (Icc (0 : ℝ) 1)
      (fun t ↦ balderQuadraticWitness t (0, (balderSinLp k : ℝ → ℝ) t)) =
        ((1 / 2 : ℝ) : EReal) := by
    have hae : (fun t ↦ balderQuadraticWitness t (0, (balderSinLp k : ℝ → ℝ) t)) =ᵐ[μIcc]
        fun t ↦ ((balderSinOscillation k t ^ 2 : ℝ) : EReal) :=
      (balderSinLp_coeFn k).mono fun t ht ↦ by simp [balderQuadraticWitness, ht]
    have hint : IntegrableOn (fun t ↦ balderSinOscillation k t ^ 2) (Icc (0 : ℝ) 1) volume :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Icc
    rw [erealIntegralOn_congr_ae hae, erealIntegralOn_coe_eq_setIntegral hint,
      integral_Icc_balderSinOscillation_sq hk]
  have hliminf_eq :
      Filter.liminf (fun k ↦ erealIntegralOn volume (Icc (0 : ℝ) 1)
        (fun t ↦ balderQuadraticWitness t (0, (balderSinLp k : ℝ → ℝ) t))) atTop =
        ((1 / 2 : ℝ) : EReal) :=
    Tendsto.liminf_eq (tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ hseq_half k hk)
  rw [hlim_zero, hliminf_eq]
  exact EReal.coe_lt_coe_iff.2 (by norm_num)

/-- Non-convex sharpness integrand $\varphi_{\mathrm{nc}}(t, x, y) = 1 - y^2$, which is nonnegative
on $K = [-1, 1]$ and satisfies all hypotheses of Balder's theorem except convexity in $y$. -/
def balderNonConvexWitness : ℝ → ℝ × ℝ → EReal :=
  fun _ p ↦ ((1 - p.2 ^ 2 : ℝ) : EReal)

@[simp]
lemma balderNonConvexWitness_apply (t : ℝ) (p : ℝ × ℝ) :
    balderNonConvexWitness t p = ((1 - p.2 ^ 2 : ℝ) : EReal) := by rfl

/-- Dropping convexity in $y$ makes Balder's lower semicontinuity inequality fail for
`balderNonConvexWitness` on $K = [-1, 1]$ along `balderSinLp k`. -/
theorem not_erealIntegral_balderNonConvexWitness_le_liminf :
    IsERealNormalIntegrand balderNonConvexWitness ∧
    (∀ t x, ∀ y ∈ Icc (-1 : ℝ) 1, (0 : EReal) ≤ balderNonConvexWitness t (x, y)) ∧
    (∀ k, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), (balderSinLp k : ℝ → ℝ) t ∈ Icc (-1 : ℝ) 1) ∧
    ¬ erealIntegralOn volume (Icc (0 : ℝ) 1)
        (fun t ↦ balderNonConvexWitness t
          (0, ((0 : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) t)) ≤
      Filter.liminf (fun k ↦ erealIntegralOn volume (Icc (0 : ℝ) 1)
        (fun t ↦ balderNonConvexWitness t (0, (balderSinLp k : ℝ → ℝ) t))) atTop := by
  let μIcc : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  refine ⟨isERealNormalIntegrand_of_continuous_of_measurable
      (fun _ ↦ continuous_coe_real_ereal.comp (by fun_prop)) (fun _ ↦ measurable_const),
    fun _ _ y hy ↦ EReal.coe_nonneg.2 (by nlinarith [hy.1, hy.2]),
    fun k ↦ (balderSinLp_coeFn k).mono fun t ht ↦ by
      rw [ht, mem_Icc]; exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩,
    ?_⟩
  have hlim_one : erealIntegralOn volume (Icc (0 : ℝ) 1)
      (fun t ↦ balderNonConvexWitness t (0, ((0 : Lp ℝ 1 μIcc) : ℝ → ℝ) t)) = (1 : EReal) := by
    have hae : (fun t ↦ balderNonConvexWitness t (0, ((0 : Lp ℝ 1 μIcc) : ℝ → ℝ) t)) =ᵐ[μIcc]
        fun _ ↦ ((1 : ℝ) : EReal) :=
      (Lp.coeFn_zero ℝ 1 μIcc).mono fun t ht ↦ by
        simp only [balderNonConvexWitness, ht, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sub_zero, EReal.coe_one]
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) volume :=
      continuous_const.integrableOn_Icc
    rw [erealIntegralOn_congr_ae hae, erealIntegralOn_coe_eq_setIntegral hint1]
    simp [Real.volume_real_Icc_of_le zero_le_one]
  have hseq_half (k : ℕ) (hk : 1 ≤ k) : erealIntegralOn volume (Icc (0 : ℝ) 1)
      (fun t ↦ balderNonConvexWitness t (0, (balderSinLp k : ℝ → ℝ) t)) =
        ((1 / 2 : ℝ) : EReal) := by
    have hae : (fun t ↦ balderNonConvexWitness t (0, (balderSinLp k : ℝ → ℝ) t)) =ᵐ[μIcc]
        fun t ↦ ((1 - balderSinOscillation k t ^ 2 : ℝ) : EReal) :=
      (balderSinLp_coeFn k).mono fun t ht ↦ by simp [balderNonConvexWitness, ht]
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) volume :=
      continuous_const.integrableOn_Icc
    have hint : IntegrableOn (fun t ↦ balderSinOscillation k t ^ 2) (Icc (0 : ℝ) 1) volume :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Icc
    have hint_sub :
        IntegrableOn (fun t ↦ 1 - balderSinOscillation k t ^ 2) (Icc (0 : ℝ) 1) volume :=
      hint1.sub hint
    have hint_diff : ∫ t in Icc (0 : ℝ) 1, (1 - balderSinOscillation k t ^ 2) = 1 / 2 := by
      rw [integral_sub hint1 hint, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le zero_le_one, integral_Icc_balderSinOscillation_sq hk]
      norm_num
    rw [erealIntegralOn_congr_ae hae, erealIntegralOn_coe_eq_setIntegral hint_sub,
      hint_diff]
  have hliminf_eq :
      Filter.liminf (fun k ↦ erealIntegralOn volume (Icc (0 : ℝ) 1)
        (fun t ↦ balderNonConvexWitness t (0, (balderSinLp k : ℝ → ℝ) t))) atTop =
        ((1 / 2 : ℝ) : EReal) :=
    Tendsto.liminf_eq (tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ hseq_half k hk)
  rw [hlim_one, hliminf_eq]
  exact not_le_of_gt (EReal.coe_lt_coe_iff.2 (by norm_num))

end Witnesses

end MeasureTheory
