module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpLaplaceLimit
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Truncated-Band Nash Inequality and Scale-Inverse Comparisons

This file establishes the scale-adapted Nash inequality for the double-truncated jump kernel
`bandJumpKernel` on intermediate scales $r' \in [2\varepsilon, R]$
(`ProbabilityTheory.exists_bandJumpKernel_nash`), together with lower scaling bounds on
`stableLikeScaleInv` used in the shifted-time CKS iteration.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

section BandNash

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Direct joint integrability of $(x, z) \mapsto (u(x) - u(x + z))^2$ on
$\mathbb{R}^d \times S$. -/
private lemma integrable_prod_translate_sub_sq_set {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_l2 : MemLp u 2 volume)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : volume S < ⊤) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u (q.1 + q.2)) ^ 2) (volume.prod (volume.restrict S)) := by
  have hu2 : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u (q.1 + q.2)) ^ 2) :=
    ((hu_meas.comp measurable_fst).sub
      (hu_meas.comp (measurable_fst.add measurable_snd))).pow_const 2
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS]⟩
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hslice : ∀ z, Integrable (fun x ↦ (u x - u (x + z)) ^ 2) volume := fun z ↦
    ((hu2.add (hu2.comp_add_right z)).const_mul 2).mono'
      (((hu_meas.sub (hu_meas.comp (measurable_id.add measurable_const))).pow_const
        2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u x + u (x + z))])
  refine ⟨ae_of_all _ hslice, ?_⟩
  refine (integrableOn_const hS.ne (C := 4 * ∫ x, u x ^ 2)).mono'
    (hmeas.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have heq : ∫ x, ‖(u x - u (x + z)) ^ 2‖ = ∫ x, (u x - u (x + z)) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; exact Real.norm_of_nonneg (sq_nonneg _))
  rw [heq]
  calc ∫ x, (u x - u (x + z)) ^ 2
      ≤ ∫ x, (2 * u x ^ 2 + 2 * u (x + z) ^ 2) :=
        integral_mono (hslice z) ((hu2.const_mul 2).add ((hu2.comp_add_right z).const_mul 2))
          fun x ↦ by nlinarith [sq_nonneg (u x + u (x + z))]
    _ = 2 * (∫ x, u x ^ 2) + 2 * (∫ x, u (x + z) ^ 2) := by
        rw [integral_add (hu2.const_mul 2) ((hu2.comp_add_right z).const_mul 2),
          integral_const_mul, integral_const_mul]
    _ = 4 * ∫ x, u x ^ 2 := by
        rw [integral_add_right_eq_self (μ := volume) (fun x ↦ u x ^ 2) z]; ring

/-- Positive real volume of a Euclidean annulus $B(0, R_2) \setminus \overline{B}(0, R_1)$ with
$0 < R_1 < R_2$. -/
private lemma measureReal_annulus_ge (hd : 1 ≤ d) {r₁ r₂ r_mid : ℝ}
    (hr₁ : 0 < r₁) (h1m : r₁ < r_mid) (hm2 : r_mid < r₂) :
    (r₂ ^ d - r_mid ^ d) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂ \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁) := by
  have hr₂ : 0 < r₂ := hr₁.trans (h1m.trans hm2)
  have hrm : 0 < r_mid := hr₁.trans h1m
  have hsub1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_mid :=
    Metric.closedBall_subset_ball h1m
  have hsub2 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_mid ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂ :=
    Metric.ball_subset_ball hm2.le
  have hsub12 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂ := hsub1.trans hsub2
  have hdiff : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂ \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂) -
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁) :=
    measureReal_sdiff hsub12 Metric.isClosed_closedBall.measurableSet
      Metric.isBounded_ball.measure_lt_top.ne
  have hmono : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_mid) :=
    measureReal_mono hsub1 Metric.isBounded_ball.measure_lt_top.ne
  rw [hdiff]
  have hv₂ := measureReal_ball_euclidean hr₂ (0 : EuclideanSpace ℝ (Fin d))
  have hvm := measureReal_ball_euclidean hrm (0 : EuclideanSpace ℝ (Fin d))
  have _ := hd
  linarith

private lemma integrable_sq_sub_mul_kernel {K : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (hK : IsBoundedSymmetricKernel K Λ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v) (hv_l2 : MemLp v 2 volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v z.1 - v z.2) ^ 2 * K z.1 z.2) (volume.prod volume) := by
  have hv2 : Integrable (fun x ↦ v x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable).mp hv_l2
  have hp1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v z.1 ^ 2 * (K z.1 z.2 * (1 : ℝ))) (volume.prod volume) :=
    integrable_prod_mul_kernel hK (hv_meas.pow_const 2) hv2
      (measurable_const (a := (1 : ℝ))) (M := 1) (fun _ ↦ by norm_num)
  have hp2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v z.2 ^ 2 * (K z.1 z.2 * (1 : ℝ))) (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp1).congr
      (ae_of_all _ fun ⟨x, y⟩ ↦ by simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
  refine ((hp1.add hp2).const_mul 2).mono'
    ((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).pow_const 2).mul
      hK.measurable).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hK.nonneg x y))]
  have h1 : (v x - v y) ^ 2 ≤ 2 * (v x ^ 2 + v y ^ 2) := by nlinarith [sq_nonneg (v x + v y)]
  exact (mul_le_mul_of_nonneg_right h1 (hK.nonneg x y)).trans_eq (by ring)

/-- Short-step $L^2$ translation difference bound for $\|v\| \le 1 / 4$ against the double-truncated
band kernel `bandJumpKernel` with $0 < \varepsilon \le 1 / 8$ and $1 < R$. -/
private lemma integral_translate_sub_sq_le_band {L₃ L₄ ρ_h Λ ε R : ℝ}
    (hd : 1 ≤ d) (hα₀ : 0 < α) (hψ : HasTemperingProfile β ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (hK : IsBoundedSymmetricKernel (bandJumpKernel β α ψ κ ε R) Λ)
    (hε_pos : 0 < ε) (hε8 : ε ≤ 1 / 8) (hR1 : 1 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u) (hu_l2 : MemLp u 2 volume)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1 / 4) :
    ∫ x, (u x - u (x + v)) ^ 2 ≤
      4 * L₃ / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) \
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) *
        ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y := by
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  have huJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * bandJumpKernel β α ψ κ ε R q.1 q.2) (volume.prod volume) :=
    integrable_sq_sub_mul_kernel hK hu_meas hu_l2
  have hJ_ae_int : ∀ᵐ x ∂volume, Integrable (fun y ↦
      L₃ * ((u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y)) volume :=
    ((integrable_prod_iff (huJ_int.const_mul L₃).aestronglyMeasurable).mp
      (huJ_int.const_mul L₃)).1
  have hset_int : ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
      MeasurableSet S → volume S < ⊤ → (∀ z ∈ S, ε < ‖z‖ ∧ ‖z‖ ≤ 1) →
      ∫ z in S, ∫ x, (u x - u (x + z)) ^ 2 ≤
        L₃ * ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y := fun S hSm hSfin hSb ↦ by
    have hprod_le := integrable_prod_translate_sub_sq_set hu_meas hu_l2 hSfin
    have hS_ae_int : ∀ᵐ x ∂volume, IntegrableOn (fun z ↦ (u x - u (x + z)) ^ 2) S volume :=
      ((integrable_prod_iff hprod_le.aestronglyMeasurable).mp hprod_le).1
    rw [← integral_prod_symm _ hprod_le, integral_prod _ hprod_le]
    have hshift : ∫ x, ∫ z in S, (u x - u (x + z)) ^ 2 ≤
        ∫ x, ∫ y, L₃ * ((u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := by
      refine integral_mono_ae hprod_le.integral_prod_left
        (huJ_int.const_mul L₃).integral_prod_left ?_
      filter_upwards [hS_ae_int, hJ_ae_int] with x hxS hxJ
      have hind_int : Integrable (S.indicator fun z ↦ (u x - u (x + z)) ^ 2) volume :=
        (integrable_indicator_iff hSm).mpr hxS
      rw [← integral_indicator hSm, ← integral_sub_right_eq_self (μ := volume) _ x]
      refine integral_mono (hind_int.comp_sub_right x) hxJ fun y ↦ ?_
      by_cases hyS : y - x ∈ S
      · rw [Set.indicator_of_mem hyS, add_sub_cancel]
        obtain ⟨hgtε, hle1⟩ := hSb _ hyS
        have hgtε' : ε < ‖x - y‖ := by rwa [norm_sub_rev]
        have hle1' : ‖x - y‖ ≤ 1 := by rwa [norm_sub_rev]
        have hpos : 0 < ‖x - y‖ := hε_pos.trans hgtε'
        have hleR' : ‖x - y‖ ≤ R := hle1'.trans hR1.le
        have hband_eq : bandJumpKernel β α ψ κ ε R x y = stableLikeJumpKernel β α ψ κ x y := by
          rw [bandJumpKernel_def, ite_eq_left_iff]; exact fun h ↦ absurd ⟨hgtε', hleR'⟩ h
        have hrad_ge : 1 ≤ stableLikeRadialProfile β d α ψ ‖x - y‖ := by
          have hrad_eq : stableLikeRadialProfile β d α ψ ‖x - y‖ = ‖x - y‖ ^ (-(d : ℝ) - α) := by
            by_cases hβ : β = ⊤
            · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, hle1'⟩
            · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hpos,
                hψ.eq_one_of_mem_Ioc ⟨hpos, hle1'⟩, inv_one, mul_one]
          rw [hrad_eq]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle1'
            (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hJ_ge : 1 ≤ L₃ * bandJumpKernel β α ψ κ ε R x y := by
          rw [hband_eq]
          have h1 := (stableLikeJumpKernel_bounds hψ hκ x y).1
          have h2 := mul_le_mul_of_nonneg_left h1 hL₃.le
          rw [← mul_assoc, mul_inv_cancel₀ hL₃.ne', one_mul] at h2
          exact hrad_ge.trans h2
        calc (u x - u y) ^ 2 = (u x - u y) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (u x - u y) ^ 2 * (L₃ * bandJumpKernel β α ψ κ ε R x y) :=
              mul_le_mul_of_nonneg_left hJ_ge (sq_nonneg _)
          _ = L₃ * ((u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := by ring
      · rw [Set.indicator_of_notMem hyS]
        exact mul_nonneg hL₃.le (mul_nonneg (sq_nonneg _) (hK.nonneg x y))
    refine hshift.trans_eq ?_
    rw [← integral_prod _ (huJ_int.const_mul L₃), integral_const_mul, integral_prod _ huJ_int]
  let A₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball 0 (3 / 4) \ Metric.closedBall 0 (1 / 2)
  let Av : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball v (3 / 4) \ Metric.closedBall v (1 / 2)
  have hA₀_meas : MeasurableSet A₀ :=
    Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hAv_meas : MeasurableSet Av :=
    Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hA₀_fin : volume A₀ < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt Metric.isBounded_ball.measure_lt_top
  have hAv_fin : volume Av < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt Metric.isBounded_ball.measure_lt_top
  have hvol_pos : 0 < volume.real A₀ := by
    have hge := measureReal_annulus_ge hd (r₁ := 1 / 2) (r₂ := 3 / 4) (r_mid := 5 / 8)
      (by norm_num) (by norm_num) (by norm_num)
    have hpow : ((5 / 8 : ℝ) ^ d) < (3 / 4 : ℝ) ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have hω := measureReal_unitBall_pos d
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hpow) hω) hge
  have hslice_int : ∀ z, Integrable (fun x ↦ (u x - u (x + z)) ^ 2) volume := fun z ↦
    ((hu2_int.add (hu2_int.comp_add_right z)).const_mul 2).mono'
      (((hu_meas.sub (hu_meas.comp (measurable_id.add measurable_const))).pow_const
        2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u x + u (x + z))])
  have hpt_w : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫ x, (u x - u (x + v)) ^ 2 ≤
        2 * (∫ x, (u x - u (x + w)) ^ 2) + 2 * (∫ x, (u x - u (x + (v - w))) ^ 2) := fun w ↦ by
    have heq_f : (fun x ↦ (u (x + w) - u (x + v)) ^ 2) =
        fun x ↦ (u (x + w) - u ((x + w) + (v - w))) ^ 2 := by
      ext x; congr 3; abel
    have hshift_w : ∫ x, (u (x + w) - u (x + v)) ^ 2 = ∫ x, (u x - u (x + (v - w))) ^ 2 := by
      rw [heq_f, integral_add_right_eq_self (μ := volume) (fun y ↦ (u y - u (y + (v - w))) ^ 2) w]
    have hint_w2 : Integrable (fun x ↦ (u (x + w) - u (x + v)) ^ 2) volume := by
      rw [heq_f]; exact (hslice_int (v - w)).comp_add_right w
    calc ∫ x, (u x - u (x + v)) ^ 2
        ≤ ∫ x, (2 * (u x - u (x + w)) ^ 2 + 2 * (u (x + w) - u (x + v)) ^ 2) :=
          integral_mono (hslice_int v) (((hslice_int w).const_mul 2).add (hint_w2.const_mul 2))
            fun x ↦ by nlinarith [sq_nonneg ((u x - u (x + w)) - (u (x + w) - u (x + v)))]
      _ = 2 * (∫ x, (u x - u (x + w)) ^ 2) + 2 * (∫ x, (u (x + w) - u (x + v)) ^ 2) := by
          rw [integral_add ((hslice_int w).const_mul 2) (hint_w2.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 2 * (∫ x, (u x - u (x + w)) ^ 2) + 2 * (∫ x, (u x - u (x + (v - w))) ^ 2) := by
          rw [hshift_w]
  have hF_A₀ : IntegrableOn (fun w ↦ ∫ x, (u x - u (x + w)) ^ 2) A₀ volume :=
    (integrable_prod_translate_sub_sq_set hu_meas hu_l2 hA₀_fin).integral_prod_right
  have hF_Av : IntegrableOn (fun z ↦ ∫ x, (u x - u (x + z)) ^ 2) Av volume :=
    (integrable_prod_translate_sub_sq_set hu_meas hu_l2 hAv_fin).integral_prod_right
  have hcomp : A₀.indicator (fun w ↦ ∫ x, (u x - u (x + (v - w))) ^ 2) =
      fun w ↦ Av.indicator (fun z ↦ ∫ x, (u x - u (x + z)) ^ 2) (v - w) := by
    ext w
    have hiff : v - w ∈ Av ↔ w ∈ A₀ := by
      simp only [A₀, Av, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm,
        sub_zero, sub_sub_cancel_left, norm_neg]
    by_cases hw : w ∈ A₀
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hiff.mpr hw)]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hiff.mp hw)]
  have hF_sub : IntegrableOn (fun w ↦ ∫ x, (u x - u (x + (v - w))) ^ 2) A₀ volume := by
    have hAv_ind : Integrable (Av.indicator fun z ↦ ∫ x, (u x - u (x + z)) ^ 2) volume :=
      (integrable_indicator_iff hAv_meas).mpr hF_Av
    rw [← integrable_indicator_iff hA₀_meas, hcomp]
    exact hAv_ind.comp_sub_left v
  have hsub_eq : ∫ w in A₀, ∫ x, (u x - u (x + (v - w))) ^ 2 =
      ∫ z in Av, ∫ x, (u x - u (x + z)) ^ 2 := by
    rw [← integral_indicator hA₀_meas, hcomp,
      integral_sub_left_eq_self (μ := volume) _ v, integral_indicator hAv_meas]
  have havg : ∫ _ in A₀, (∫ x, (u x - u (x + v)) ^ 2) ≤
      ∫ w in A₀, (2 * (∫ x, (u x - u (x + w)) ^ 2) +
        2 * (∫ x, (u x - u (x + (v - w))) ^ 2)) :=
    setIntegral_mono_on (integrableOn_const hA₀_fin.ne)
      ((hF_A₀.const_mul 2).add (hF_sub.const_mul 2)) hA₀_meas fun w _ ↦ hpt_w w
  rw [setIntegral_const, smul_eq_mul, integral_add (hF_A₀.const_mul 2) (hF_sub.const_mul 2),
    integral_const_mul, integral_const_mul, hsub_eq] at havg
  have hA₀_le := hset_int A₀ hA₀_meas hA₀_fin fun z hz ↦ by
    simp only [A₀, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      not_le] at hz
    exact ⟨by linarith, by linarith⟩
  have hAv_le := hset_int Av hAv_meas hAv_fin fun z hz ↦ by
    simp only [Av, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm,
      not_le] at hz
    have htri1 := norm_le_norm_sub_add z v
    have htri2 := norm_sub_le z v
    exact ⟨by linarith, by linarith⟩
  have htot : volume.real A₀ * ∫ x, (u x - u (x + v)) ^ 2 ≤
      4 * L₃ * ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hvol_pos]
  linarith

/-- Uniform scale-adapted Nash inequality for the double-truncated jump kernel `bandJumpKernel`
across all intermediate scales $2\varepsilon \le r' \le R$ with $0 < \varepsilon \le 1 / 8$:
$\|u\|_{L^2}^2 \le C_B\,(\Phi_{\beta, \alpha}(r')\,\mathcal{E}_{K_{\varepsilon, R}}(u) +
(r')^{-d}\|u\|_{L^1}^2)$. -/
theorem exists_bandJumpKernel_nash (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_B > 0, ∀ {ε R r' : ℝ}, 0 < ε → ε ≤ 1 / 8 → 2 * ε ≤ r' → r' ≤ R →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable u → MemLp u 2 volume →
        Integrable u volume →
        ∫ x, u x ^ 2 ≤
          C_B * (stableLikeScale β α r' *
              (∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) +
            r' ^ (-(d : ℝ)) * (∫ x, |u x|) ^ 2) := by
  have hd := hadm.one_le_dim
  have hα₀ := hadm.alpha_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ_h, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C_J, _, _, hK_band⟩ := exists_isBoundedSymmetricKernel_truncJumpKernel hadm
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_unitBall_pos d
  let A₀_vol : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) \
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hA₀_vol : 0 < A₀_vol := by
    have hge := measureReal_annulus_ge hd (r₁ := 1 / 2) (r₂ := 3 / 4) (r_mid := 5 / 8)
      (by norm_num) (by norm_num) (by norm_num)
    have hpow : ((5 / 8 : ℝ) ^ d) < (3 / 4 : ℝ) ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hpow) hω) hge
  let M_ψ : ℝ := max 1 (L₂ * Real.exp γ₂)
  have hM_ψ_ge1 : 1 ≤ M_ψ := le_max_left _ _
  have hM_ψ : 0 < M_ψ := zero_lt_one.trans_le hM_ψ_ge1
  let C_small : ℝ := 4 * L₃ * M_ψ / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let C_big : ℝ := 100 * L₃ / A₀_vol
  let C_l1 : ℝ := 4 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  let C_B : ℝ := 2 * max (max C_small C_big) C_l1
  have hC_B : 0 < C_B := by
    have h1 : 0 < C_l1 := by dsimp only [C_l1]; positivity
    have h2 : 0 < max (max C_small C_big) C_l1 := lt_of_lt_of_le h1 (le_max_right _ _)
    linarith
  refine ⟨C_B, hC_B, fun {ε R r'} hε_pos hε8 h2ε hr'R {u} hu_meas hu_l2 hu_l1 ↦ ?_⟩
  have hr' : 0 < r' := by linarith
  have hR : 0 < R := hr'.trans_le hr'R
  have hK := hK_band ε hε_pos R hR
  have huJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * bandJumpKernel β α ψ κ ε R q.1 q.2) (volume.prod volume) :=
    integrable_sq_sub_mul_kernel hK hu_meas hu_l2
  let Ann : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r' \ Metric.closedBall 0 (r' / 2)
  have hAnn_meas : MeasurableSet Ann :=
    Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hAnn_fin : volume Ann < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt Metric.isBounded_ball.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ann) := ⟨by simp [hAnn_fin]⟩
  have hV_ge : (1 / 4 : ℝ) * r' ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume.real Ann := by
    have hge := measureReal_annulus_ge hd (r₁ := r' / 2) (r₂ := r') (r_mid := 3 * r' / 4)
      (by linarith) (by linarith) (by linarith)
    have hpow : (3 / 4 : ℝ) ^ d ≤ 3 / 4 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    have hpow_r : (3 * r' / 4) ^ d = (3 / 4 : ℝ) ^ d * r' ^ d := by
      rw [show (3 * r' / 4 : ℝ) = (3 / 4 : ℝ) * r' by ring, mul_pow]
    have hdiff : (1 / 4 : ℝ) * r' ^ d ≤ r' ^ d - (3 * r' / 4) ^ d := by
      rw [hpow_r]; nlinarith [pow_nonneg hr'.le d]
    exact (mul_le_mul_of_nonneg_right hdiff hω.le).trans hge
  have hV_pos : 0 < volume.real Ann := lt_of_lt_of_le (by positivity) hV_ge
  let Avg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (volume.real Ann)⁻¹ * ∫ z in Ann, u (x + z)
  have hprod_abs : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |u (q.1 + q.2)|) (volume.prod (volume.restrict Ann)) := by
    have hmeas_abs : Measurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ |u (q.1 + q.2)|) :=
      continuous_abs.measurable.comp (hu_meas.comp (measurable_fst.add measurable_snd))
    rw [integrable_prod_iff' hmeas_abs.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ hu_l1.abs.comp_add_right z, ?_⟩
    refine (integrableOn_const hAnn_fin.ne (C := ∫ x, |u x|)).mono'
      (hmeas_abs.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : ∫ x, ‖|u (x + z)|‖ = ∫ x, |u (x + z)| :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.norm_eq_abs, abs_abs])
    rw [heq, integral_add_right_eq_self (μ := volume) (fun x ↦ |u x|) z]
  have hAvg_meas : AEStronglyMeasurable Avg volume :=
    ((hu_meas.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume.restrict Ann)).const_mul _
  have hAvg_pt : ∀ x, |Avg x| ≤ (volume.real Ann)⁻¹ * ∫ y, |u y| := fun x ↦ by
    dsimp only [Avg]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
    calc |∫ z in Ann, u (x + z)|
        ≤ ∫ z in Ann, |u (x + z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, |u (x + z)| :=
          setIntegral_le_integral (hu_l1.abs.comp_add_left x) (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫ y, |u y| := integral_add_left_eq_self (μ := volume) (fun y ↦ |u y|) x
  have hAvg_dom_int : Integrable (fun x ↦ (volume.real Ann)⁻¹ * ∫ z in Ann, |u (x + z)|) volume :=
    hprod_abs.integral_prod_left.const_mul _
  have hAvg2_int : Integrable (fun x ↦ Avg x ^ 2) volume :=
    (hAvg_dom_int.const_mul ((volume.real Ann)⁻¹ * ∫ y, |u y|)).mono' (hAvg_meas.pow 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq]
        have h1 : |Avg x| ≤ (volume.real Ann)⁻¹ * ∫ z in Ann, |u (x + z)| := by
          dsimp only [Avg]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
          exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hV_pos.le)
        exact mul_le_mul (hAvg_pt x) h1 (abs_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hV_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _)))
  have hAvg2_le : ∫ x, Avg x ^ 2 ≤ (volume.real Ann)⁻¹ * (∫ y, |u y|) ^ 2 := by
    have hdom_eval : ∫ x, (volume.real Ann)⁻¹ * ∫ z in Ann, |u (x + z)| = ∫ y, |u y| := by
      rw [integral_const_mul, ← integral_prod _ hprod_abs, integral_prod_symm _ hprod_abs]
      have hconst : ∫ z in Ann, ∫ x, |u (x + z)| = volume.real Ann * ∫ y, |u y| := by
        have heq : (fun z ↦ ∫ x, |u (x + z)|) = fun _ ↦ ∫ y, |u y| := by
          ext z; exact integral_add_right_eq_self (μ := volume) (fun y ↦ |u y|) z
        rw [heq, setIntegral_const, smul_eq_mul]
      rw [hconst, inv_mul_cancel_left₀ hV_pos.ne']
    calc ∫ x, Avg x ^ 2
        ≤ ∫ x, ((volume.real Ann)⁻¹ * ∫ y, |u y|) *
            ((volume.real Ann)⁻¹ * ∫ z in Ann, |u (x + z)|) :=
          integral_mono hAvg2_int (hAvg_dom_int.const_mul _) fun x ↦ by
            rw [← sq_abs, sq]
            have h1 : |Avg x| ≤ (volume.real Ann)⁻¹ * ∫ z in Ann, |u (x + z)| := by
              dsimp only [Avg]
              rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
              exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
                (inv_nonneg.mpr hV_pos.le)
            exact mul_le_mul (hAvg_pt x) h1 (abs_nonneg _)
              (mul_nonneg (inv_nonneg.mpr hV_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _))
      _ = (volume.real Ann)⁻¹ * (∫ y, |u y|) ^ 2 := by
          rw [integral_const_mul, hdom_eval]; ring
  have hprod_sq := integrable_prod_translate_sub_sq_set hu_meas hu_l2 hAnn_fin
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  have huA_int : Integrable (fun x ↦ (u x - Avg x) ^ 2) volume :=
    ((hu2_int.add hAvg2_int).const_mul 2).mono'
      ((hu_l2.aestronglyMeasurable.sub hAvg_meas).pow 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u x + Avg x)])
  have huA_le : ∫ x, (u x - Avg x) ^ 2 ≤
      (volume.real Ann)⁻¹ * ∫ z in Ann, ∫ x, (u x - u (x + z)) ^ 2 := by
    have hpt_x : ∀ x, (u x - Avg x) ^ 2 ≤
        (volume.real Ann)⁻¹ * ∫ z in Ann, (u x - u (x + z)) ^ 2 := fun x ↦ by
      have hshift_l2 : MemLp (fun z ↦ u (x + z)) 2 (volume.restrict Ann) :=
        (hu_l2.comp_measurePreserving (measurePreserving_add_left volume x)).restrict Ann
      have hdiff_l2 : MemLp (fun z ↦ u x - u (x + z)) 2 (volume.restrict Ann) :=
        (memLp_const (u x)).sub hshift_l2
      have hdiff_eq : u x - Avg x = (volume.real Ann)⁻¹ * ∫ z in Ann, (u x - u (x + z)) := by
        rw [integral_sub (integrableOn_const hAnn_fin.ne) (hshift_l2.integrable one_le_two),
          setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hV_pos.ne']
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (μ := volume.restrict Ann) hdiff_l2 (memLp_const (1 : ℝ))
      simp only [mul_one, one_pow, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul] at hcs
      rw [hdiff_eq, mul_pow, inv_pow]
      calc ((volume.real Ann) ^ 2)⁻¹ * (∫ z in Ann, (u x - u (x + z))) ^ 2
          ≤ ((volume.real Ann) ^ 2)⁻¹ *
              ((∫ z in Ann, (u x - u (x + z)) ^ 2) * volume.real Ann) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (volume.real Ann)⁻¹ * ∫ z in Ann, (u x - u (x + z)) ^ 2 := by
            field_simp [hV_pos.ne']
    calc ∫ x, (u x - Avg x) ^ 2
        ≤ ∫ x, (volume.real Ann)⁻¹ * ∫ z in Ann, (u x - u (x + z)) ^ 2 :=
          integral_mono huA_int (hprod_sq.integral_prod_left.const_mul _) hpt_x
      _ = (volume.real Ann)⁻¹ * ∫ z in Ann, ∫ x, (u x - u (x + z)) ^ 2 := by
          rw [integral_const_mul, ← integral_prod _ hprod_sq, integral_prod_symm _ hprod_sq]
  have hE_band_nn : 0 ≤ ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y :=
    integral_nonneg fun x ↦ integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hK.nonneg x y)
  have hV_inv_le : (volume.real Ann)⁻¹ ≤ C_l1 * r' ^ (-(d : ℝ)) := by
    have h1 := inv_anti₀ (by positivity) hV_ge
    refine h1.trans_eq ?_
    rw [Real.rpow_neg hr'.le, Real.rpow_natCast]; dsimp only [C_l1]
    have hr'd : r' ^ d ≠ 0 := (pow_pos hr' d).ne'
    field_simp [hr'd, hω.ne']
  have hmain_diff : (volume.real Ann)⁻¹ * ∫ z in Ann, ∫ x, (u x - u (x + z)) ^ 2 ≤
      max C_small C_big *
        (stableLikeScale β α r' *
          ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := by
    by_cases hcase : r' ≤ 1 ∨ β = 0
    · have hΦ_eq : stableLikeScale β α r' = r' ^ α := by
        rcases hcase with hr'1 | hβ₀
        · exact stableLikeScale_of_mem_Ioc β α ⟨hr', hr'1⟩
        · rw [hβ₀, stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hr']
      let K_r : ℝ := L₃ * M_ψ * r' ^ ((d : ℝ) + α)
      have hKr : 0 < K_r := by positivity
      have hJ_ae_int : ∀ᵐ x ∂volume, Integrable (fun y ↦
          K_r * ((u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y)) volume :=
        ((integrable_prod_iff (huJ_int.const_mul K_r).aestronglyMeasurable).mp
          (huJ_int.const_mul K_r)).1
      have hAnn_ae_int : ∀ᵐ x ∂volume, IntegrableOn (fun z ↦ (u x - u (x + z)) ^ 2) Ann volume :=
        ((integrable_prod_iff hprod_sq.aestronglyMeasurable).mp hprod_sq).1
      have hdbl : ∫ z in Ann, ∫ x, (u x - u (x + z)) ^ 2 ≤
          K_r * ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y := by
        rw [← integral_prod_symm _ hprod_sq, integral_prod _ hprod_sq]
        have hle : ∫ x, ∫ z in Ann, (u x - u (x + z)) ^ 2 ≤
            ∫ x, ∫ y, K_r * ((u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := by
          refine integral_mono_ae hprod_sq.integral_prod_left
            (huJ_int.const_mul K_r).integral_prod_left ?_
          filter_upwards [hAnn_ae_int, hJ_ae_int] with x hxA hxJ
          have hind_int : Integrable (Ann.indicator fun z ↦ (u x - u (x + z)) ^ 2) volume :=
            (integrable_indicator_iff hAnn_meas).mpr hxA
          rw [← integral_indicator hAnn_meas, ← integral_sub_right_eq_self (μ := volume) _ x]
          refine integral_mono (hind_int.comp_sub_right x) hxJ fun y ↦ ?_
          by_cases hyA : y - x ∈ Ann
          · rw [Set.indicator_of_mem hyA, add_sub_cancel]
            simp only [Ann, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
              dist_zero_right, not_le] at hyA
            have hlt : ‖x - y‖ < r' := by rw [norm_sub_rev]; exact hyA.1
            have hgt : r' / 2 < ‖x - y‖ := by rw [norm_sub_rev]; exact hyA.2
            have hgtε : ε < ‖x - y‖ := by linarith
            have hleR : ‖x - y‖ ≤ R := hlt.le.trans hr'R
            have hpos : 0 < ‖x - y‖ := hε_pos.trans hgtε
            have hband_eq : bandJumpKernel β α ψ κ ε R x y = stableLikeJumpKernel β α ψ κ x y := by
              rw [bandJumpKernel_def, ite_eq_left_iff]; exact fun h ↦ absurd ⟨hgtε, hleR⟩ h
            have hrad_ge : M_ψ⁻¹ * r' ^ (-(d : ℝ) - α) ≤
                stableLikeRadialProfile β d α ψ ‖x - y‖ := by
              have hpow_ge : r' ^ (-(d : ℝ) - α) ≤ ‖x - y‖ ^ (-(d : ℝ) - α) :=
                Real.rpow_le_rpow_of_nonpos hpos hlt.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
              rcases hcase with hr'1 | hβ₀
              · have hle1 : ‖x - y‖ ≤ 1 := hlt.le.trans hr'1
                have hrad_eq : stableLikeRadialProfile β d α ψ ‖x - y‖ =
                    ‖x - y‖ ^ (-(d : ℝ) - α) := by
                  by_cases hβ : β = ⊤
                  · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, hle1⟩
                  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hpos,
                      hψ.hasTemperingProfile.eq_one_of_mem_Ioc ⟨hpos, hle1⟩, inv_one, mul_one]
                rw [hrad_eq]
                calc M_ψ⁻¹ * r' ^ (-(d : ℝ) - α)
                    ≤ 1 * r' ^ (-(d : ℝ) - α) :=
                      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM_ψ_ge1)
                        (Real.rpow_nonneg hr'.le _)
                  _ = r' ^ (-(d : ℝ) - α) := one_mul _
                  _ ≤ ‖x - y‖ ^ (-(d : ℝ) - α) := hpow_ge
              · subst hβ₀
                rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α ψ hpos]
                have hψ_le : ψ ‖x - y‖ ≤ M_ψ := by
                  by_cases h1 : ‖x - y‖ ≤ 1
                  · rw [hψ.eq_one_of_mem_Ioc ⟨hpos, h1⟩]; exact hM_ψ_ge1
                  · have hbd := (hψ.bounds_of_ne_top ENNReal.zero_ne_top (not_le.mp h1)).2
                    simp only [ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hbd
                    exact hbd.trans (le_max_right _ _)
                have hinv_ge : M_ψ⁻¹ ≤ (ψ ‖x - y‖)⁻¹ :=
                  (inv_le_inv₀ hM_ψ (hψ.pos_of_pos hpos)).mpr hψ_le
                rw [mul_comm (‖x - y‖ ^ _)]
                exact mul_le_mul hinv_ge hpow_ge (Real.rpow_nonneg hr'.le _)
                  (inv_nonneg.mpr (hψ.pos_of_pos hpos).le)
            have hJ_ge : 1 ≤ K_r * bandJumpKernel β α ψ κ ε R x y := by
              rw [hband_eq]
              have h1 := (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).1
              have h2 : L₃⁻¹ * (M_ψ⁻¹ * r' ^ (-(d : ℝ) - α)) ≤
                  stableLikeJumpKernel β α ψ κ x y :=
                (mul_le_mul_of_nonneg_left hrad_ge (inv_nonneg.mpr hL₃.le)).trans h1
              have h3 := mul_le_mul_of_nonneg_left h2 hKr.le
              refine le_trans ?_ h3
              have hneg : -(d : ℝ) - α = -((d : ℝ) + α) := by ring
              rw [hneg, Real.rpow_neg hr'.le]
              dsimp only [K_r]
              have hpow_ne : r' ^ ((d : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hr' _).ne'
              field_simp [hL₃.ne', hM_ψ.ne', hpow_ne]
              exact le_rfl
            calc (u x - u y) ^ 2 = (u x - u y) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (u x - u y) ^ 2 * (K_r * bandJumpKernel β α ψ κ ε R x y) :=
                  mul_le_mul_of_nonneg_left hJ_ge (sq_nonneg _)
              _ = K_r * ((u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := by ring
          · rw [Set.indicator_of_notMem hyA]
            exact mul_nonneg hKr.le (mul_nonneg (sq_nonneg _) (hK.nonneg x y))
        refine hle.trans_eq ?_
        rw [← integral_prod _ (huJ_int.const_mul K_r), integral_const_mul, integral_prod _ huJ_int]
      have hfactor : (volume.real Ann)⁻¹ * K_r ≤ C_small * stableLikeScale β α r' := by
        have h1 := mul_le_mul_of_nonneg_right hV_inv_le hKr.le
        refine h1.trans_eq ?_
        dsimp only [K_r, C_small, C_l1]
        rw [hΦ_eq, Real.rpow_add hr', Real.rpow_neg hr'.le]
        have hr'd : r' ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr' _).ne'
        field_simp [hr'd, hω.ne']
      calc (volume.real Ann)⁻¹ * ∫ z in Ann, ∫ x, (u x - u (x + z)) ^ 2
          ≤ (volume.real Ann)⁻¹ *
              (K_r * ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) :=
            mul_le_mul_of_nonneg_left hdbl (inv_nonneg.mpr hV_pos.le)
        _ = ((volume.real Ann)⁻¹ * K_r) *
              ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y := (mul_assoc _ _ _).symm
        _ ≤ (C_small * stableLikeScale β α r') *
              ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y :=
            mul_le_mul_of_nonneg_right hfactor hE_band_nn
        _ = C_small * (stableLikeScale β α r' *
              ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := mul_assoc _ _ _
        _ ≤ max C_small C_big * (stableLikeScale β α r' *
              ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg (stableLikeScale_nonneg β α r') hE_band_nn)
    · push Not at hcase
      obtain ⟨hr'1, hβ₀⟩ := hcase
      have hR1 : 1 < R := hr'1.trans_le hr'R
      have hΦ_eq : stableLikeScale β α r' = r' ^ 2 := by
        rw [stableLikeScale_of_one_lt β α hr'1,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ₀ α hr', Real.rpow_two]
      let m : ℕ := Nat.ceil (4 * r')
      have hm_ge : 4 * r' ≤ (m : ℝ) := Nat.le_ceil _
      have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_le : (m : ℝ) ≤ 5 * r' := by
        have hlt : (m : ℝ) < 4 * r' + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hpt_z : ∀ z ∈ Ann, ∫ x, (u x - u (x + z)) ^ 2 ≤
          C_big * (r' ^ 2 *
            ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := fun z hz ↦ by
        simp only [Ann, Set.mem_sdiff, Metric.mem_ball, dist_zero_right] at hz
        let v : EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • z
        have hv_norm : ‖v‖ ≤ 1 / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_real_pos.le),
            inv_mul_le_iff₀ hm_real_pos]
          linarith [hz.1]
        have hv_sum : (m : ℝ) • v = z := by
          dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hm_real_pos.ne', one_smul]
        have hslice : ∀ w : EuclideanSpace ℝ (Fin d), Integrable (fun x ↦ (u x - u (x + w)) ^ 2)
            volume := fun w ↦
          ((hu2_int.add (hu2_int.comp_add_right w)).const_mul 2).mono'
            (((hu_meas.sub (hu_meas.comp (measurable_id.add measurable_const))).pow_const
              2).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (u x + u (x + w))])
        have hpt_x : ∀ x, (u x - u (x + z)) ^ 2 ≤
            (m : ℝ) * ∑ k ∈ Finset.range m,
              (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 := fun x ↦ by
          have htelesc : u x - u (x + z) =
              ∑ k ∈ Finset.range m,
                (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) := by
            have h1 := Finset.sum_range_sub' (fun k : ℕ ↦ u (x + (k : ℝ) • v)) m
            simp only [Nat.cast_zero, zero_smul, add_zero, hv_sum] at h1
            exact h1.symm
          rw [htelesc]
          have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
            (f := fun k : ℕ ↦ u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v))
          simpa only [Finset.card_range] using hcs
        have hstep_int : ∀ k : ℕ, Integrable (fun x ↦
            (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) volume := fun k ↦ by
          have heq : (fun x ↦ (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) =
              fun x ↦ (u (x + (k : ℝ) • v) - u ((x + (k : ℝ) • v) + v)) ^ 2 := by
            ext x; congr 3; push_cast; rw [add_smul, one_smul, add_assoc]
          rw [heq]; exact (hslice v).comp_add_right ((k : ℝ) • v)
        have hstep_eq : ∀ k : ℕ, ∫ x,
            (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 =
            ∫ x, (u x - u (x + v)) ^ 2 := fun k ↦ by
          have heq : (fun x ↦ (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) =
              fun x ↦ (u (x + (k : ℝ) • v) - u ((x + (k : ℝ) • v) + v)) ^ 2 := by
            ext x; congr 3; push_cast; rw [add_smul, one_smul, add_assoc]
          rw [heq, integral_add_right_eq_self (μ := volume)
            (fun y ↦ (u y - u (y + v)) ^ 2) ((k : ℝ) • v)]
        have hsum_int : Integrable (fun x ↦ (m : ℝ) * ∑ k ∈ Finset.range m,
            (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) volume :=
          (integrable_finsetSum _ fun k _ ↦ hstep_int k).const_mul (m : ℝ)
        have hm2_le : (m : ℝ) ^ 2 ≤ 25 * r' ^ 2 := by nlinarith
        have hstep_le := integral_translate_sub_sq_le_band hd hα₀ hψ.hasTemperingProfile hκ hK
          hε_pos hε8 hR1 hu_meas hu_l2 hv_norm
        calc ∫ x, (u x - u (x + z)) ^ 2
            ≤ ∫ x, (m : ℝ) * ∑ k ∈ Finset.range m,
                (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 :=
              integral_mono (hslice z) hsum_int hpt_x
          _ = (m : ℝ) * ∑ k ∈ Finset.range m,
                ∫ x, (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 := by
              rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hstep_int k]
          _ = (m : ℝ) ^ 2 * ∫ x, (u x - u (x + v)) ^ 2 := by
              simp_rw [hstep_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (25 * r' ^ 2) * (4 * L₃ / A₀_vol *
                ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) :=
              mul_le_mul hm2_le hstep_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ = C_big * (r' ^ 2 *
                ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := by
              dsimp only [C_big]; ring
      have havg_z := setIntegral_mono_on hprod_sq.integral_prod_right
        (integrableOn_const hAnn_fin.ne) hAnn_meas hpt_z
      rw [setIntegral_const, smul_eq_mul] at havg_z
      calc (volume.real Ann)⁻¹ * ∫ z in Ann, ∫ x, (u x - u (x + z)) ^ 2
          ≤ (volume.real Ann)⁻¹ * (volume.real Ann * (C_big * (r' ^ 2 *
              ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y))) :=
            mul_le_mul_of_nonneg_left havg_z (inv_nonneg.mpr hV_pos.le)
        _ = C_big * (stableLikeScale β α r' *
              ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) := by
            rw [inv_mul_cancel_left₀ hV_pos.ne', hΦ_eq]
        _ ≤ max C_small C_big * (stableLikeScale β α r' *
              ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (stableLikeScale_nonneg β α r') hE_band_nn)
  have hAvg2_final : ∫ x, Avg x ^ 2 ≤ C_l1 * (r' ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2) :=
    hAvg2_le.trans ((mul_le_mul_of_nonneg_right hV_inv_le (sq_nonneg _)).trans_eq (mul_assoc _ _ _))
  have hsplit_u : ∫ x, u x ^ 2 ≤ 2 * (∫ x, (u x - Avg x) ^ 2) + 2 * (∫ x, Avg x ^ 2) := by
    calc ∫ x, u x ^ 2
        ≤ ∫ x, (2 * (u x - Avg x) ^ 2 + 2 * Avg x ^ 2) :=
          integral_mono hu2_int ((huA_int.const_mul 2).add (hAvg2_int.const_mul 2)) fun x ↦ by
            nlinarith [sq_nonneg (u x - 2 * Avg x)]
      _ = 2 * (∫ x, (u x - Avg x) ^ 2) + 2 * (∫ x, Avg x ^ 2) := by
          rw [integral_add (huA_int.const_mul 2) (hAvg2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hE_nn : 0 ≤ stableLikeScale β α r' *
      ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y :=
    mul_nonneg (stableLikeScale_nonneg β α r') hE_band_nn
  have hL1_nn : 0 ≤ r' ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hr'.le _) (sq_nonneg _)
  have h1 := huA_le.trans hmain_diff
  have h2 : max C_small C_big * (stableLikeScale β α r' *
        ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) ≤
      max (max C_small C_big) C_l1 * (stableLikeScale β α r' *
        ∫ x, ∫ y, (u x - u y) ^ 2 * bandJumpKernel β α ψ κ ε R x y) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn
  have h3 : C_l1 * (r' ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2) ≤
      max (max C_small C_big) C_l1 * (r' ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hL1_nn
  dsimp only [C_B]
  rw [mul_add, mul_assoc, mul_assoc]
  linarith only [hsplit_u, h1, h2, hAvg2_final, h3]

end BandNash

/-! ### 2. Shifted-Time CKS $L^2 \to L^{2^K}$ Iteration for the Tilted Band Semigroup -/

section TiltedCKS

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lower scaling bound $\mu^{1/\alpha}\,\Phi_{\beta, \alpha}^{-1}(t) \le
\Phi_{\beta, \alpha}^{-1}(\mu t)$ for $\mu \in (0, 1]$ and $t > 0$. -/
theorem stableLikeScaleInv_mul_ge (β : ℝ≥0∞) {α μ t : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (ht : 0 < t) :
    μ ^ α⁻¹ * stableLikeScaleInv β α t ≤ stableLikeScaleInv β α (μ * t) := by
  set u := stableLikeScaleInv β α (μ * t)
  have hu : 0 < u := stableLikeScaleInv_pos β α (mul_pos hμ₀ ht)
  have hinv_ge : 1 ≤ μ⁻¹ := one_le_inv₀ hμ₀ |>.mpr hμ₁
  have hlam_ge : 1 ≤ (μ⁻¹) ^ α⁻¹ := Real.one_le_rpow hinv_ge (inv_nonneg.mpr hα₀.le)
  have h1 : t = μ⁻¹ * stableLikeScale β α u := by
    rw [stableLikeScale_stableLikeScaleInv β hα₀ (mul_pos hμ₀ ht),
      inv_mul_cancel_left₀ hμ₀.ne']
  have h2 : t ≤ stableLikeScale β α ((μ⁻¹) ^ α⁻¹ * u) := by
    have hle := le_stableLikeScale_mul β hα₂ hlam_ge hu
    rw [← Real.rpow_mul (inv_nonneg.mpr hμ₀.le), inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at hle
    rwa [h1]
  have h3 := stableLikeScaleInv_mono β hα₀ h2
  rw [stableLikeScaleInv_stableLikeScale β hα₀
    (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hμ₀) _) hu)] at h3
  have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hμ₀.le α⁻¹)
  rw [← mul_assoc, ← Real.mul_rpow hμ₀.le (inv_nonneg.mpr hμ₀.le), mul_inv_cancel₀ hμ₀.ne',
    Real.one_rpow, one_mul] at hmul
  exact hmul

/-- Comparison $\tau^{-d/\alpha} \le \Phi_{\beta, \alpha}^{-1}(\tau)^{-d}$ for all $\tau > 0$. -/
theorem rpow_neg_div_alpha_le_scaleInv (β : ℝ≥0∞) {α τ : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2)
    (hτ : 0 < τ) :
    τ ^ (-(d : ℝ) / α) ≤ stableLikeScaleInv β α τ ^ (-(d : ℝ)) := by
  by_cases hτ1 : τ ≤ 1
  · have hinv : stableLikeScaleInv β α τ = τ ^ α⁻¹ := by
      have h1 : stableLikeScale β α (τ ^ α⁻¹) = τ := by
        rw [stableLikeScale_of_mem_Ioc β α ⟨Real.rpow_pos_of_pos hτ _,
          Real.rpow_le_one hτ.le hτ1 (inv_nonneg.mpr hα₀.le)⟩,
          ← Real.rpow_mul hτ.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
      have h2 := stableLikeScaleInv_stableLikeScale β hα₀ (Real.rpow_pos_of_pos hτ α⁻¹)
      rwa [h1] at h2
    rw [hinv, ← Real.rpow_mul hτ.le]
    exact le_of_eq (by congr 1; ring)
  · push Not at hτ1
    by_cases hβ : β = 0
    · subst hβ
      have hinv : stableLikeScaleInv 0 α τ = τ ^ α⁻¹ := by
        have h1 : stableLikeScale 0 α (τ ^ α⁻¹) = τ := by
          rw [stableLikeScale_zero_left,
            stableLikeAsymptoticScale_zero_of_pos α (Real.rpow_pos_of_pos hτ _),
            ← Real.rpow_mul hτ.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
        have h2 := stableLikeScaleInv_stableLikeScale 0 hα₀ (Real.rpow_pos_of_pos hτ α⁻¹)
        rwa [h1] at h2
      rw [hinv, ← Real.rpow_mul hτ.le]
      exact le_of_eq (by congr 1; ring)
    · have hinv : stableLikeScaleInv β α τ = τ ^ (2 : ℝ)⁻¹ := by
        have h1 : stableLikeScale β α (τ ^ (2 : ℝ)⁻¹) = τ := by
          rw [stableLikeScale_of_one_lt β α (Real.one_lt_rpow hτ1 (by norm_num)),
            stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α (Real.rpow_pos_of_pos hτ _),
            ← Real.rpow_mul hτ.le, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
        have h2 := stableLikeScaleInv_stableLikeScale β hα₀ (Real.rpow_pos_of_pos hτ (2 : ℝ)⁻¹)
        rwa [h1] at h2
      rw [hinv, ← Real.rpow_mul hτ.le]
      refine Real.rpow_le_rpow_of_exponent_le hτ1.le ?_
      have hdiv : (d : ℝ) / 2 ≤ (d : ℝ) / α :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d) hα₀ hα₂
      rw [show -(d : ℝ) / α = -((d : ℝ) / α) by ring,
        show (2 : ℝ)⁻¹ * -(d : ℝ) = -((d : ℝ) / 2) by ring]
      linarith

/-- Comparison $\tau^{-d/2} \le \Phi_{\beta, \alpha}^{-1}(\tau)^{-d}$ for $\beta \ne 0$ and
all $\tau > 0$. -/
theorem rpow_neg_div_two_le_scaleInv {β : ℝ≥0∞} (hβ : β ≠ 0) {α τ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hτ : 0 < τ) :
    τ ^ (-(d : ℝ) / 2) ≤ stableLikeScaleInv β α τ ^ (-(d : ℝ)) := by
  by_cases hτ1 : τ ≤ 1
  · have hinv : stableLikeScaleInv β α τ = τ ^ α⁻¹ := by
      have h1 : stableLikeScale β α (τ ^ α⁻¹) = τ := by
        rw [stableLikeScale_of_mem_Ioc β α ⟨Real.rpow_pos_of_pos hτ _,
          Real.rpow_le_one hτ.le hτ1 (inv_nonneg.mpr hα₀.le)⟩,
          ← Real.rpow_mul hτ.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
      have h2 := stableLikeScaleInv_stableLikeScale β hα₀ (Real.rpow_pos_of_pos hτ α⁻¹)
      rwa [h1] at h2
    rw [hinv, ← Real.rpow_mul hτ.le]
    refine Real.rpow_le_rpow_of_exponent_ge hτ hτ1 ?_
    have hdiv : (d : ℝ) / 2 ≤ (d : ℝ) / α :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg d) hα₀ hα₂
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      show α⁻¹ * -(d : ℝ) = -((d : ℝ) / α) by ring]
    linarith
  · push Not at hτ1
    have hinv : stableLikeScaleInv β α τ = τ ^ (2 : ℝ)⁻¹ := by
      have h1 : stableLikeScale β α (τ ^ (2 : ℝ)⁻¹) = τ := by
        rw [stableLikeScale_of_one_lt β α (Real.one_lt_rpow hτ1 (by norm_num)),
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α (Real.rpow_pos_of_pos hτ _),
          ← Real.rpow_mul hτ.le, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
      have h2 := stableLikeScaleInv_stableLikeScale β hα₀ (Real.rpow_pos_of_pos hτ (2 : ℝ)⁻¹)
      rwa [h1] at h2
    rw [hinv, ← Real.rpow_mul hτ.le]
    exact le_of_eq (by congr 1; ring)


end TiltedCKS

end ProbabilityTheory

end
