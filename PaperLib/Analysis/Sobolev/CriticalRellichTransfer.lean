module

public import PaperLib.Analysis.Sobolev.CriticalRellichSobolev

import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp-Constant Complex Transfer and Negative-Weight Sharpness for Rellich–Sobolev

This module transfers the sharp real optimal constant
`BiharmonicSchrodinger.rellichSobolevOptimalConst` from `BiharmonicSchrodinger.DotH2 E` to the
complex inhomogeneous Bessel-potential space `H^{2}(E, ℂ)` and establishes sharpness of the
weight range `0 ≤ b`:

1. **Sharp-constant complex transfer `K_opt(ℂ) = K_opt(ℝ)` via the elliptic maximum principle**:
   for compactly supported `φ : 𝓢(E, ℂ)` and `ε, δ > 0`, solving
   `(-Δ + ε) v = √(‖-Δ φ + ε φ‖² + δ²) - δ` via `SchwartzMap.laplacianResolvent` and applying
   the weak maximum principle yields `0 ≤ v`, `‖φ x‖ ≤ v x + δ / ε`, and
   `‖Δ v‖_{L²} ≤ ‖Δ φ‖_{L²} + ε ‖φ‖_{L²}`. Passing `δ → 0⁺` via Fatou's lemma and `ε → 0⁺`,
   then extending by continuity `continuous_weightedRellichSobolev_of_h2` and Schwartz density,
   yields `integral_weightedRellichSobolev_le_optimal_of_h2` with the exact optimal constant
   `rellichSobolevOptimalConst E b`.
2. **Negative-weight translation sharpness (`b < 0`)**:
   translating a nonzero compactly supported smooth bump function `x ↦ ψ(x - R e₀)` as `R → ∞`
   shows no finite constant bounds the weighted integral on either `DotH2 E` or `H^{2}(E, ℂ)`
   when `b < 0`.

## Main declarations

* `BiharmonicSchrodinger.integral_weightedRellichSobolev_le_optimal_of_h2`
* `BiharmonicSchrodinger.not_weightedRellichSobolev_of_neg`
* `BiharmonicSchrodinger.not_weightedRellichSobolev_of_neg_h2`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal InnerProductSpace Laplacian
  NNReal Real RealInnerProductSpace SchwartzMap Topology

private lemma rpow_eq_sq_rpow_half {a b p : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 = b) :
    a ^ p = b ^ (p / 2) := by
  rw [← hab, ← Real.rpow_two a, ← Real.rpow_mul ha]; congr 1; ring

section ComplexTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sqrt_sq_add_sq_sub_bounds {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    0 ≤ √(a ^ 2 + δ ^ 2) - δ ∧ √(a ^ 2 + δ ^ 2) - δ ≤ a ∧
      |√(a ^ 2 + δ ^ 2) - δ - a| ≤ δ := by
  have hlow : δ ≤ √(a ^ 2 + δ ^ 2) :=
    (Real.sqrt_sq hδ).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg a]))
  have hhigh : √(a ^ 2 + δ ^ 2) ≤ a + δ :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (add_nonneg ha hδ))
  have hge_a : a ≤ √(a ^ 2 + δ ^ 2) :=
    (Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
  exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

private lemma neg_integral_laplacian_mul_nonneg (w : 𝓢(E, ℝ)) :
    0 ≤ -∫ x : E, Δ (w : E → ℝ) x * w x := by
  let w_ℂ : 𝓢(E, ℂ) := w.postcompCLM Complex.ofRealCLM
  have hΔw_mem : MemLp (Δ (w_ℂ : E → ℂ)) 2 volume :=
    ((Δ w_ℂ).memLp 2 volume).ae_eq (.of_forall fun x ↦ SchwartzMap.laplacian_apply w_ℂ x)
  let u_w : H^{2}(E, ℂ) := ofContDiffMemLpH2 (w_ℂ.smooth 2) (w_ℂ.memLp 2 volume) hΔw_mem
  have hnonneg : 0 ≤ -(⟪sobolevH2Laplacian u_w, sobolevH2Value u_w⟫_ℂ).re := by
    rw [← sum_norm_sobolevH2Partial_sq_eq_neg_re_inner (stdOrthonormalBasis ℝ E) u_w]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hint_inner : Integrable
      (fun x : E ↦ ⟪sobolevH2Laplacian u_w x, sobolevH2Value u_w x⟫_ℂ) volume :=
    ((Complex.conjCLE.toContinuousLinearMap.comp_memLp'
      (Lp.memLp (sobolevH2Laplacian u_w))).integrable_mul (Lp.memLp (sobolevH2Value u_w))).congr
      (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  have hre_eq : (⟪sobolevH2Laplacian u_w, sobolevH2Value u_w⟫_ℂ).re =
      ∫ x : E, Δ (w : E → ℝ) x * w x := by
    rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_inner]
    refine integral_congr_ae ?_
    filter_upwards [sobolevH2Laplacian_ofContDiffMemLpH2_ae (w_ℂ.smooth 2) (w_ℂ.memLp 2 volume)
        hΔw_mem,
      sobolevH2Value_ofContDiffMemLpH2_ae (w_ℂ.smooth 2) (w_ℂ.memLp 2 volume) hΔw_mem]
      with x hlap hval
    have hΔ_real : Δ (w_ℂ : E → ℂ) x = (Δ (w : E → ℝ) x : ℂ) := by
      have hcomp : (w_ℂ : E → ℂ) = Complex.ofRealCLM ∘ w := by ext y; rfl
      rw [hcomp, ((w.smooth 2).contDiffAt (x := x)).laplacian_CLM_comp_left
        (l := Complex.ofRealCLM)]; rfl
    change (⟪sobolevH2Laplacian u_w x, sobolevH2Value u_w x⟫_ℂ).re = _
    rw [hlap, hval, hΔ_real]; change (⟪(Δ (w : E → ℝ) x : ℂ), (w x : ℂ)⟫_ℂ).re = _
    simp [RCLike.inner_apply, mul_comm]
  linarith

private lemma resolvent_laplacian_and_l2_le {ε : ℝ} (hε : 0 < ε) (w g : 𝓢(E, ℝ))
    (hw : -Δ w + ε • w = g) :
    (∫ x : E, (Δ (w : E → ℝ) x) ^ 2 ≤ ∫ x : E, (g x) ^ 2) ∧
    (ε ^ 2 * ∫ x : E, (w x) ^ 2 ≤ ∫ x : E, (g x) ^ 2) := by
  have hint_Δ : Integrable (fun x : E ↦ (Δ (w : E → ℝ) x) ^ 2) volume :=
    (((Δ w).memLp 2 volume).integrable_norm_pow two_ne_zero).congr (.of_forall fun x ↦ by
      dsimp only; rw [SchwartzMap.laplacian_apply, Real.norm_eq_abs, sq_abs])
  have hint_w : Integrable (fun x : E ↦ (w x) ^ 2) volume :=
    ((w.memLp 2 volume).integrable_norm_pow two_ne_zero).congr
      (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hint_cross : Integrable (fun x : E ↦ Δ (w : E → ℝ) x * w x) volume :=
    ((Δ w).memLp 2 volume).integrable_mul (w.memLp 2 volume) |>.congr
      (.of_forall fun x ↦ by simp [SchwartzMap.laplacian_apply])
  have hpt : (fun x : E ↦ (g x) ^ 2) = fun x : E ↦
      (Δ (w : E → ℝ) x) ^ 2 + (-2 * ε) * (Δ (w : E → ℝ) x * w x) + ε ^ 2 * (w x) ^ 2 := by
    ext x
    have hx := congrArg (fun ψ : 𝓢(E, ℝ) ↦ ψ x) hw
    change -(Δ w x) + ε * w x = g x at hx
    rw [SchwartzMap.laplacian_apply] at hx; rw [← hx]; ring
  have hid : ∫ x : E, (g x) ^ 2 =
      (∫ x : E, (Δ (w : E → ℝ) x) ^ 2) + 2 * ε * (-∫ x : E, Δ (w : E → ℝ) x * w x) +
        ε ^ 2 * ∫ x : E, (w x) ^ 2 := by
    rw [hpt]
    have h1 := integral_add (hint_Δ.add (hint_cross.const_mul (-2 * ε))) (hint_w.const_mul (ε ^ 2))
    have h2 := integral_add hint_Δ (hint_cross.const_mul (-2 * ε))
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]; ring
  have hcross_nn : 0 ≤ 2 * ε * (-∫ x : E, Δ (w : E → ℝ) x * w x) :=
    mul_nonneg (by positivity) (neg_integral_laplacian_mul_nonneg w)
  have hΔ_nn : 0 ≤ ∫ x : E, (Δ (w : E → ℝ) x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hw_nn : 0 ≤ ε ^ 2 * ∫ x : E, (w x) ^ 2 :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

private lemma schwartz_real_weightedRellichSobolev_bound (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (v : 𝓢(E, ℝ)) :
    Integrable (fun x : E ↦
      ‖x‖ ^ (-b) * |v x| ^ rellichSobolevExp (Module.finrank ℝ E) b) volume ∧
    ∫ x : E, ‖x‖ ^ (-b) * |v x| ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
      rellichSobolevOptimalConst E b *
        (∫ x : E, (Δ (v : E → ℝ) x) ^ 2) ^ (rellichSobolevExp (Module.finrank ℝ E) b / 2) := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hΔ_mem : MemLp (Δ (v : E → ℝ)) 2 volume :=
    ((Δ v).memLp 2 volume).ae_eq (.of_forall fun x ↦ SchwartzMap.laplacian_apply v x)
  obtain ⟨g, hg_val, hg_lap⟩ := TauCeti.LaplacianH2Space.exists_of_contDiff_memLp
    (v.smooth 2) (v.memLp 2 volume) hΔ_mem
  let w_v : DotH2 E := DotH2.ofWkp g.toWkp
  have hae_val : (DotH2.toCriticalLp hn w_v : E → ℝ) =ᵐ[volume] v :=
    (DotH2.toCriticalLp_ofWkp_ae hn g.toWkp).trans
      (TauCeti.LaplacianH2Space.toL2CLM_apply g ▸ hg_val)
  refine ⟨(DotH2.integrable_weightedRellichSobolev hn hb0 hb4 w_v).congr
    (hae_val.mono fun x hx ↦ by dsimp [w_v]; rw [hx]), ?_⟩
  have hlap_eq : TauCeti.Wkp.laplacianL2 g.toWkp = TauCeti.Wkp.weakLaplacianCLM g.toWkp := by
    refine Lp.ext ?_
    have h1 : (TauCeti.Wkp.laplacianL2 g.toWkp : E → ℝ) =ᵐ[(volume : Measure E).restrict
          ((⊤ : Opens E) : Set E)]
        fun x ↦ LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 g.toWkp x) := by
      have hae_eq : ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
          ae (volume : Measure E) := by
        rw [Opens.coe_top, Measure.restrict_univ]
      change Filter.Eventually _ (ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
      rw [hae_eq]
      exact TauCeti.Wkp.laplacianL2_ae g.toWkp
    exact h1.trans (TauCeti.Wkp.weakLaplacianCLM_ae_eq_trace_iteratedGradient g.toWkp).symm
  have hae_lap : (DotH2.laplacian w_v : E → ℝ) =ᵐ[volume] Δ (v : E → ℝ) :=
    (DotH2.laplacian_ofWkp_ae g.toWkp).trans
      (by rw [← hlap_eq, ← TauCeti.LaplacianH2Space.laplacianCLM_apply g]; exact hg_lap)
  have hnorm_sq : ‖w_v‖ ^ 2 = ∫ x : E, (Δ (v : E → ℝ) x) ^ 2 := by
    rw [← DotH2.norm_laplacian, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      (hae_lap.mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
  have hint_eq : ∫ x : E, ‖x‖ ^ (-b) * |v x| ^ p =
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn w_v x| ^ p :=
    integral_congr_ae (hae_val.mono fun x hx ↦ by dsimp [w_v]; rw [hx])
  rw [hint_eq, ← rpow_eq_sq_rpow_half (norm_nonneg w_v) hnorm_sq]
  exact DotH2.integral_weightedRellichSobolev_le_optimal hn hb0 hb4 w_v

private lemma schwartz_complex_pointwise_max_principle (hdim : 0 < Module.finrank ℝ E)
    (φ : 𝓢(E, ℂ)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (tilde_f : 𝓢(E, ℝ))
    (htilde_eq : ∀ x : E, tilde_f x = √(‖(-Δ φ + (ε : ℝ) • φ) x‖ ^ 2 + δ ^ 2) - δ) :
    let v := SchwartzMap.laplacianResolvent ε tilde_f
    (∀ x : E, 0 ≤ v x) ∧ (∀ x : E, ‖φ x‖ ≤ v x + δ / ε) := by
  let _ : Nontrivial E := Module.finrank_pos_iff.mp hdim
  set v : 𝓢(E, ℝ) := SchwartzMap.laplacianResolvent ε tilde_f
  have hv_pde : ∀ x : E, -(Δ (v : E → ℝ) x) + ε * v x = tilde_f x := fun x ↦ by
    have h := congrArg (fun ψ : 𝓢(E, ℝ) ↦ ψ x)
      (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hε tilde_f)
    change -(Δ v x) + ε * v x = tilde_f x at h; rwa [SchwartzMap.laplacian_apply] at h
  have htilde_nn : ∀ x : E, 0 ≤ tilde_f x := fun x ↦ by
    rw [htilde_eq x]; exact (sqrt_sq_add_sq_sub_bounds (norm_nonneg _) hδ.le).1
  have hv_nonneg : ∀ x : E, 0 ≤ v x := fun x ↦ by
    have hle := TauCeti.nonpos_of_tendsto_cocompact_of_laplacian_nonneg (f := fun y : E ↦ -v y)
      (v.smooth 2).neg
      (fun y hy ↦ by
        rw [show (fun z : E ↦ -v z) = -(v : E → ℝ) from rfl, InnerProductSpace.laplacian_neg,
          Pi.neg_apply]
        have h1 : 0 < -(ε * v y) := neg_pos.2 (mul_neg_of_pos_of_neg hε (neg_pos.1 hy))
        linarith [hv_pde y, htilde_nn y])
      (by simpa only [neg_zero] using v.tendsto_cocompact.neg) x
    linarith
  refine ⟨hv_nonneg, fun x ↦ ?_⟩
  rcases eq_or_ne (φ x) 0 with hφ0 | hφ0
  · rw [hφ0, norm_zero]; exact add_nonneg (hv_nonneg x) (div_pos hδ hε).le
  · set θ : ℂ := φ x / (‖φ x‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp [θ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_pos_iff.2 hφ0).ne']
    let L : ℂ →L[ℝ] ℝ :=
      ({ toFun := fun z : ℂ ↦ (starRingEnd ℂ θ * z).re
         map_add' := fun z₁ z₂ ↦ by simp [mul_add]
         map_smul' := fun r z ↦ by
           simp only [RingHom.id_apply, Complex.real_smul, smul_eq_mul]
           have : starRingEnd ℂ θ * ((r : ℂ) * z) = (r : ℂ) * (starRingEnd ℂ θ * z) := by ring
           rw [this, Complex.re_ofReal_mul] } : ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap
    let w : E → ℝ := fun y ↦ L (φ y) - v y
    have hw_cd : ContDiff ℝ 2 w := (L.contDiff.comp (φ.smooth 2)).sub (v.smooth 2)
    have hw_tendsto : Tendsto w (cocompact E) (𝓝 0) := by
      have h1 : Tendsto (fun y : E ↦ L (φ y)) (cocompact E) (𝓝 (L 0)) :=
        (L.continuous.tendsto 0).comp φ.tendsto_cocompact
      rw [map_zero] at h1; simpa only [sub_zero] using h1.sub v.tendsto_cocompact
    have hw_pde : ∀ y : E, -(Δ w y) + ε * w y ≤ δ := fun y ↦ by
      have hΔw : Δ w y = L (Δ (φ : E → ℂ) y) - Δ (v : E → ℝ) y := by
        have hsub := (L.contDiff.contDiffAt.comp y (φ.smooth 2).contDiffAt).laplacian_sub
          (v.smooth 2).contDiffAt
        rwa [((φ.smooth 2).contDiffAt (x := y)).laplacian_CLM_comp_left (l := L)] at hsub
      have hlin : -(Δ w y) + ε * w y =
          (starRingEnd ℂ θ * ((-Δ φ + (ε : ℝ) • φ) y)).re - tilde_f y := by
        rw [hΔw, show (-Δ φ + (ε : ℝ) • φ) y = -Δ (φ : E → ℂ) y + (ε : ℂ) * φ y by
          change -(Δ φ y) + (ε : ℝ) • φ y = _
          rw [SchwartzMap.laplacian_apply, Complex.real_smul], ← hv_pde y]
        dsimp [w, L]
        rw [show starRingEnd ℂ θ * (-Δ (φ : E → ℂ) y + (ε : ℂ) * φ y) =
            -(starRingEnd ℂ θ * Δ (φ : E → ℂ) y) + (ε : ℂ) * (starRingEnd ℂ θ * φ y) by ring,
          Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul]; ring
      rw [hlin, htilde_eq y]
      set fval : ℂ := (-Δ φ + (ε : ℝ) • φ) y
      have hre_le : (starRingEnd ℂ θ * fval).re ≤ ‖fval‖ :=
        (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, hθ_norm, one_mul])
      have hge : ‖fval‖ ≤ √(‖fval‖ ^ 2 + δ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg fval)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
      linarith
    obtain ⟨K, hK, hKδ⟩ :=
      Filter.mem_cocompact.1 (hw_tendsto (Metric.ball_mem_nhds 0 (div_pos hδ hε)))
    obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball 0).1 hK.isBounded
    set R : ℝ := max R₀ (‖x‖ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith [norm_nonneg x]) (le_max_right _ _)
    have hwx : w x ≤ δ / ε :=
      TauCeti.le_of_laplacian_nonneg_of_lt_le_frontier (isCompact_closedBall 0 R)
        hw_cd.continuous.continuousOn (fun _ _ _ ↦ hw_cd.contDiffAt)
        (fun y _ hlt ↦ by have h1 : δ < w y * ε := (div_lt_iff₀ hε).1 hlt; linarith [hw_pde y])
        (fun y hy ↦ by
          rw [frontier_closedBall (0 : E) hR_pos.ne', mem_sphere_zero_iff_norm] at hy
          have hyK : y ∉ K := fun h ↦ by
            have := hR₀ h; rw [Metric.mem_ball, dist_zero_right, hy] at this
            linarith [le_max_left R₀ (‖x‖ + 1)]
          have hyb := hKδ hyK
          rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hyb
          exact (le_abs_self _).trans hyb.le)
        (by rw [Metric.mem_closedBall, dist_zero_right]
            exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    have hθ_re : L (φ x) = ‖φ x‖ := by
      dsimp [L, θ]
      rw [show starRingEnd ℂ (φ x / (‖φ x‖ : ℂ)) * φ x = (‖φ x‖ : ℂ) by
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (φ x)),
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hφ0).ne')],
        Complex.ofReal_re]
    dsimp [w] at hwx; rw [hθ_re] at hwx; linarith

private lemma norm_toLp_sub_sq_schwartz (ψ₁ ψ₂ : 𝓢(E, ℝ)) :
    ‖ψ₁.toLp 2 volume - ψ₂.toLp 2 volume‖ ^ 2 = ∫ x : E, ((ψ₁ - ψ₂) x) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (ψ₁.toLp 2 volume) (ψ₂.toLp 2 volume),
    SchwartzMap.coeFn_toLp ψ₁ 2 volume, SchwartzMap.coeFn_toLp ψ₂ 2 volume] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3, Real.norm_eq_abs, sq_abs]; rfl

private lemma norm_toLp_sub_le_of_support_bound (g : 𝓢(E, ℝ)) {h : E → ℝ}
    (hh : MemLp h 2 volume) {S : Set E} (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {δ : ℝ} (hδ : 0 ≤ δ) (h_in : ∀ x ∈ S, |g x - h x| ≤ δ)
    (h_out : ∀ x ∉ S, g x = 0 ∧ h x = 0) :
    ‖g.toLp 2 volume - hh.toLp h‖ ≤ δ * √(volume.real S) := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (Real.sqrt_nonneg _))).1 ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hae : ∀ᵐ x : E ∂volume,
      ‖((g.toLp 2 volume - hh.toLp h : Lp ℝ 2 volume) : E → ℝ) x‖ ^ 2 ≤
        S.indicator (fun _ : E ↦ δ ^ 2) x := by
    filter_upwards [Lp.coeFn_sub (g.toLp 2 volume) (hh.toLp h),
      SchwartzMap.coeFn_toLp g 2 volume, hh.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3, Real.norm_eq_abs, sq_abs]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      simpa only [sq_abs] using sq_le_sq.2 (by rw [abs_of_nonneg hδ]; exact h_in x hxS)
    · rw [Set.indicator_of_notMem hxS]
      obtain ⟨hg0, hh0⟩ := h_out x hxS; simp [hg0, hh0]
  calc ∫ x : E, ‖((g.toLp 2 volume - hh.toLp h : Lp ℝ 2 volume) : E → ℝ) x‖ ^ 2
      ≤ ∫ x : E, S.indicator (fun _ : E ↦ δ ^ 2) x :=
        integral_mono_ae ((Lp.memLp (g.toLp 2 volume - hh.toLp h)).integrable_norm_pow two_ne_zero)
          ((integrableOn_const (hs := hS_fin)).integrable_indicator hS_meas) hae
    _ = δ ^ 2 * volume.real S := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]

private lemma regularized_schwartz_approx (φ : 𝓢(E, ℂ))
    (hφc : HasCompactSupport (φ : E → ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (tilde_f : ℕ → 𝓢(E, ℝ)) (v_lim : Lp ℝ 2 (volume : Measure E)),
      (∀ k : ℕ, ∀ x : E,
        tilde_f k x = √(‖(-Δ φ + (ε : ℝ) • φ) x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) -
          1 / ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, ∫ x : E, (tilde_f k x) ^ 2 ≤ ∫ x : E, ‖(-Δ φ + (ε : ℝ) • φ) x‖ ^ 2) ∧
      Tendsto (fun k : ℕ ↦ (SchwartzMap.laplacianResolvent ε (tilde_f k)).toLp 2 volume)
        atTop (𝓝 v_lim) := by
  let f : 𝓢(E, ℂ) := -Δ φ + (ε : ℝ) • φ
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hφ_vanish : ∀ x : E, x ∉ tsupport (φ : E → ℂ) → f x = 0 := fun x hxφ ↦ by
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxφ
    have hΔ0 : Δ (φ : E → ℂ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hxφ (TauCeti.tsupport_laplacian_subset _ h)
    change -(Δ φ x) + (ε : ℝ) • φ x = 0
    rw [SchwartzMap.laplacian_apply, hφ0, hΔ0]; simp
  have htilde_supp : ∀ k : ℕ,
      HasCompactSupport (fun x : E ↦ √(‖f x‖ ^ 2 + (δ k) ^ 2) - δ k) := fun k ↦
    hφc.mono' fun x hx ↦ by
      rw [Function.mem_support] at hx; by_contra hxφ
      exact hx (by simp [hφ_vanish x hxφ, Real.sqrt_sq (hδ_pos k).le])
  have htilde_cd : ∀ k : ℕ,
      ContDiff ℝ ∞ (fun x : E ↦ √(‖f x‖ ^ 2 + (δ k) ^ 2) - δ k) := fun k ↦ by
    have hnorm_sq_cd : ContDiff ℝ ∞ (fun x : E ↦ ‖f x‖ ^ 2) := by
      rw [show (fun x : E ↦ ‖f x‖ ^ 2) = fun x : E ↦ (f x).re ^ 2 + (f x).im ^ 2 by
        ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
      exact ((Complex.reCLM.contDiff.comp (f.smooth ⊤)).pow 2).add
        ((Complex.imCLM.contDiff.comp (f.smooth ⊤)).pow 2)
    exact ((hnorm_sq_cd.add contDiff_const).sqrt fun x ↦ by
      linarith [sq_nonneg ‖f x‖, sq_pos_of_pos (hδ_pos k)]).sub contDiff_const
  let tilde_f : ℕ → 𝓢(E, ℝ) := fun k ↦ (htilde_supp k).toSchwartzMap (htilde_cd k)
  let v : ℕ → 𝓢(E, ℝ) := fun k ↦ SchwartzMap.laplacianResolvent ε (tilde_f k)
  have htilde_le : ∀ k : ℕ, ∫ x : E, (tilde_f k x) ^ 2 ≤ ∫ x : E, ‖f x‖ ^ 2 := fun k ↦ by
    refine integral_mono ?_ (f.memLp 2 volume |>.integrable_norm_pow two_ne_zero) fun x ↦ ?_
    · simpa only [Real.norm_eq_abs, sq_abs] using
        ((tilde_f k).memLp 2 volume).integrable_norm_pow two_ne_zero
    · obtain ⟨h0, h1, _⟩ := sqrt_sq_add_sq_sub_bounds (norm_nonneg (f x)) (hδ_pos k).le
      change 0 ≤ tilde_f k x at h0; change tilde_f k x ≤ ‖f x‖ at h1
      exact sq_le_sq.2 (by rwa [abs_of_nonneg h0, abs_of_nonneg (norm_nonneg _)])
  have hg_l2 : MemLp (fun x : E ↦ ‖f x‖) 2 volume :=
    f.continuous.norm.memLp_of_hasCompactSupport (hφc.mono' fun x hx ↦ by
      rw [Function.mem_support, norm_ne_zero_iff] at hx
      by_contra hxφ; exact hx (hφ_vanish x hxφ))
  have htilde_tendsto : Tendsto (fun k : ℕ ↦ (tilde_f k).toLp 2 volume) atTop
      (𝓝 (hg_l2.toLp (fun x : E ↦ ‖f x‖))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_toLp_sub_le_of_support_bound (tilde_f k) hg_l2
        (IsClosed.measurableSet (isClosed_tsupport _)) hφc.isCompact.measure_lt_top.ne
        (hδ_pos k).le
        (fun x _ ↦ (sqrt_sq_add_sq_sub_bounds (norm_nonneg (f x)) (hδ_pos k).le).2.2)
        (fun x hxφ ↦ by
          have hf0 := hφ_vanish x hxφ
          exact ⟨by change √(‖f x‖ ^ 2 + (δ k) ^ 2) - δ k = 0
                    simp [hf0, Real.sqrt_sq (hδ_pos k).le], by simp [hf0]⟩))
      (by
        simpa only [δ, zero_mul] using
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
            (√(volume.real (tsupport (φ : E → ℂ)))))
  have hv_cauchy : CauchySeq (fun k : ℕ ↦ (v k).toLp 2 volume) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 htilde_tendsto.cauchySeq (ε * η) (mul_pos hε hη)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hkm := hN k hk m hm
    rw [dist_eq_norm] at hkm ⊢
    have hpde_diff : -Δ (v k - v m) + ε • (v k - v m) = tilde_f k - tilde_f m := by
      ext x
      have h1 := congrArg (fun ψ : 𝓢(E, ℝ) ↦ ψ x)
        (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hε (tilde_f k))
      have h2 := congrArg (fun ψ : 𝓢(E, ℝ) ↦ ψ x)
        (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hε (tilde_f m))
      change -(Δ (v k) x) + ε * v k x = tilde_f k x at h1
      change -(Δ (v m) x) + ε * v m x = tilde_f m x at h2
      change -(Δ (v k - v m) x) + ε * (v k x - v m x) = tilde_f k x - tilde_f m x
      have hsub : Δ (v k - v m) x = Δ (v k) x - Δ (v m) x := by
        rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply]
        exact ((v k).smooth 2).contDiffAt.laplacian_sub ((v m).smooth 2).contDiffAt
      rw [hsub]; linarith
    have hres_diff := (resolvent_laplacian_and_l2_le hε (v k - v m) (tilde_f k - tilde_f m)
      hpde_diff).2
    rw [← norm_toLp_sub_sq_schwartz (v k) (v m),
      ← norm_toLp_sub_sq_schwartz (tilde_f k) (tilde_f m)] at hres_diff
    have hlin_le : ε * ‖(v k).toLp 2 volume - (v m).toLp 2 volume‖ ≤
        ‖(tilde_f k).toLp 2 volume - (tilde_f m).toLp 2 volume‖ :=
      (sq_le_sq₀ (mul_nonneg hε.le (norm_nonneg _)) (norm_nonneg _)).1
        (by rw [mul_pow]; exact hres_diff)
    calc ‖(v k).toLp 2 volume - (v m).toLp 2 volume‖
        ≤ ‖(tilde_f k).toLp 2 volume - (tilde_f m).toLp 2 volume‖ / ε :=
          (le_div_iff₀' hε).2 hlin_le
      _ < (ε * η) / ε := div_lt_div_of_pos_right hkm hε
      _ = η := mul_div_cancel_left₀ η hε.ne'
  obtain ⟨v_lim, hv_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  exact ⟨tilde_f, v_lim, fun _ _ ↦ rfl, htilde_le, hv_lim⟩

private lemma lintegral_rpow_norm_le_of_tendsto_ae
    {b p B : ℝ} (hp : 0 < p) (φ : E → ℂ) (v : ℕ → E → ℝ) (v_lim : E → ℝ) (δ : ℕ → ℝ)
    (hv_cont : ∀ k : ℕ, Continuous (v k))
    (hv_nn : ∀ k : ℕ, ∀ x : E, 0 ≤ v k x)
    (hφ_le : ∀ k : ℕ, ∀ x : E, ‖φ x‖ ≤ v k x + δ k)
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hmeas_tendsto : TendstoInMeasure volume v atTop v_lim)
    (hv_int_bound : ∀ k : ℕ,
      ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-b) * |v k x| ^ p) ≤ ENNReal.ofReal B) :
    ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-b) * ‖φ x‖ ^ p) ≤ ENNReal.ofReal B := by
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  let g : ℕ → E → ℝ≥0∞ := fun j x ↦ ENNReal.ofReal (‖x‖ ^ (-b) * |v (ns j) x| ^ p)
  have hg_meas : ∀ j : ℕ, Measurable (g j) := fun j ↦
    ((continuous_norm.measurable.pow_const (-b)).mul
      ((hv_cont (ns j)).abs.measurable.pow_const p)).ennreal_ofReal
  have hae_liminf : ∀ᵐ x : E ∂volume,
      ENNReal.ofReal (‖x‖ ^ (-b) * ‖φ x‖ ^ p) ≤ liminf (fun j : ℕ ↦ g j x) atTop := by
    filter_upwards [hns_ae] with x hx
    have hvlim_nn : 0 ≤ v_lim x := ge_of_tendsto' hx fun j ↦ hv_nn (ns j) x
    have hφ_lim : ‖φ x‖ ≤ v_lim x := by
      have hsum := hx.add (hδ_zero.comp hns_mono.tendsto_atTop)
      rw [add_zero] at hsum
      exact ge_of_tendsto hsum (.of_forall fun j ↦ hφ_le (ns j) x)
    have hpt_le : ‖x‖ ^ (-b) * ‖φ x‖ ^ p ≤ ‖x‖ ^ (-b) * |v_lim x| ^ p := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg x) _)
      rw [abs_of_nonneg hvlim_nn]
      exact Real.rpow_le_rpow (norm_nonneg _) hφ_lim hp.le
    have hg_tendsto : Tendsto (fun j : ℕ ↦ g j x) atTop
        (𝓝 (ENNReal.ofReal (‖x‖ ^ (-b) * |v_lim x| ^ p))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul
          ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hx.abs))
    rw [hg_tendsto.liminf_eq]
    exact ENNReal.ofReal_le_ofReal hpt_le
  calc ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-b) * ‖φ x‖ ^ p)
      ≤ ∫⁻ x : E, liminf (fun j : ℕ ↦ g j x) atTop := lintegral_mono_ae hae_liminf
    _ ≤ liminf (fun j : ℕ ↦ ∫⁻ x : E, g j x) atTop := lintegral_liminf_le hg_meas
    _ ≤ ENNReal.ofReal B :=
        liminf_le_of_frequently_le' (Filter.Eventually.frequently (.of_forall fun j ↦
          hv_int_bound (ns j)))

private lemma lintegral_weightedRellichSobolev_schwartz_eps_le
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4)
    (φ : 𝓢(E, ℂ)) (hφc : HasCompactSupport (φ : E → ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x : E, ENNReal.ofReal
        (‖x‖ ^ (-b) * ‖φ x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) ≤
      ENNReal.ofReal (rellichSobolevOptimalConst E b *
        (‖(Δ φ).toLp 2 volume‖ + ε * ‖φ.toLp 2 volume‖) ^
          rellichSobolevExp (Module.finrank ℝ E) b) := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  set K : ℝ := rellichSobolevOptimalConst E b
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4
  have hK_pos : 0 < K := rellichSobolevOptimalConst_pos hn hb0 hb4
  obtain ⟨tilde_f, v_lim, htilde_eq, htilde_le, hv_lim⟩ := regularized_schwartz_approx φ hφc hε
  let v : ℕ → 𝓢(E, ℝ) := fun k ↦ SchwartzMap.laplacianResolvent ε (tilde_f k)
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hmax : ∀ k : ℕ, (∀ x : E, 0 ≤ v k x) ∧ (∀ x : E, ‖φ x‖ ≤ v k x + δ k / ε) := fun k ↦
    schwartz_complex_pointwise_max_principle (by omega) φ hε (by dsimp [δ]; positivity)
      (tilde_f k) (htilde_eq k)
  let f : 𝓢(E, ℂ) := -Δ φ + (ε : ℝ) • φ
  have hf_l2_le : ‖f.toLp 2 volume‖ ≤ ‖(Δ φ).toLp 2 volume‖ + ε * ‖φ.toLp 2 volume‖ := by
    have hf_lp : f.toLp 2 volume = -(Δ φ).toLp 2 volume + (ε : ℝ) • φ.toLp 2 volume := by
      refine Lp.ext ?_
      filter_upwards [SchwartzMap.coeFn_toLp f 2 volume,
        Lp.coeFn_add (-(Δ φ).toLp 2 volume) ((ε : ℝ) • φ.toLp 2 volume),
        Lp.coeFn_neg ((Δ φ).toLp 2 volume), Lp.coeFn_smul ε (φ.toLp 2 volume),
        SchwartzMap.coeFn_toLp (Δ φ) 2 volume, SchwartzMap.coeFn_toLp φ 2 volume]
        with x hx1 hx2 hx3 hx4 hx5 hx6
      rw [hx1, hx2, Pi.add_apply, hx3, Pi.neg_apply, hx4, Pi.smul_apply, hx5, hx6]; rfl
    have hsmul_norm : ‖(ε : ℝ) • φ.toLp 2 volume‖ = ε * ‖φ.toLp 2 volume‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg _))).1 ?_
      rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ε (φ.toLp 2 volume)] with x hx
      rw [hx, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε.le, mul_pow]
    rw [hf_lp]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg, hsmul_norm])
  have hf_int_eq : ‖f.toLp 2 volume‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((SchwartzMap.coeFn_toLp f 2 volume).mono fun x hx ↦ by
      dsimp [f]; rw [hx])
  have hv_bound : ∀ k : ℕ,
      ∫ x : E, ‖x‖ ^ (-b) * |v k x| ^ p ≤
        K * (‖(Δ φ).toLp 2 volume‖ + ε * ‖φ.toLp 2 volume‖) ^ p := fun k ↦ by
    have hres := (resolvent_laplacian_and_l2_le hε (v k) (tilde_f k)
      (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hε (tilde_f k))).1
    refine (schwartz_real_weightedRellichSobolev_bound hn hb0 hb4 (v k)).2.trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ sq_nonneg _) (hres.trans (htilde_le k)) (by positivity))
      hK_pos.le).trans ?_
    rw [← rpow_eq_sq_rpow_half (norm_nonneg _) hf_int_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hf_l2_le hp_pos.le) hK_pos.le
  have hmeas_tendsto : TendstoInMeasure volume (fun (k : ℕ) (x : E) ↦ v k x) atTop
      (v_lim : E → ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top two_ne_zero ENNReal.ofNat_ne_top ?_
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k : ℕ ↦ (v k).toLp 2 volume) v_lim).1
      hv_lim).congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (v k) 2 volume] with x hx; simp [hx]
  refine lintegral_rpow_norm_le_of_tendsto_ae hp_pos φ (fun k x ↦ v k x) v_lim
    (fun k ↦ δ k / ε) (fun k ↦ (v k).continuous) (fun k ↦ (hmax k).1) (fun k ↦ (hmax k).2)
    (by simpa only [δ, zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const ε)
    hmeas_tendsto fun k ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (schwartz_real_weightedRellichSobolev_bound hn hb0 hb4 (v k)).1
    (.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (Real.rpow_nonneg (abs_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal (hv_bound k)

private lemma integral_weightedRellichSobolev_schwartz_le (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (φ : 𝓢(E, ℂ))
    (hφc : HasCompactSupport (φ : E → ℂ)) :
    ∫ x : E, ‖x‖ ^ (-b) * ‖φ x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
      rellichSobolevOptimalConst E b *
        ‖(Δ φ).toLp 2 volume‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  set K : ℝ := rellichSobolevOptimalConst E b
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4
  have hK_pos : 0 < K := rellichSobolevOptimalConst_pos hn hb0 hb4
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hrhs_tendsto : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (K * (‖(Δ φ).toLp 2 volume‖ + ε m * ‖φ.toLp 2 volume‖) ^ p))
      atTop (𝓝 (ENNReal.ofReal (K * ‖(Δ φ).toLp 2 volume‖ ^ p))) := by
    have hinner : Tendsto (fun m : ℕ ↦ ‖(Δ φ).toLp 2 volume‖ + ε m * ‖φ.toLp 2 volume‖)
        atTop (𝓝 ‖(Δ φ).toLp 2 volume‖) := by
      simpa only [ε, zero_mul, add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖φ.toLp 2 volume‖)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp
        hinner))
  have hlint : ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-b) * ‖φ x‖ ^ p) ≤
      ENNReal.ofReal (K * ‖(Δ φ).toLp 2 volume‖ ^ p) :=
    ge_of_tendsto hrhs_tendsto (.of_forall fun m ↦
      lintegral_weightedRellichSobolev_schwartz_eps_le hn hb0 hb4 φ hφc (by dsimp [ε]; positivity))
  have hnn : ∀ x : E, 0 ≤ ‖x‖ ^ (-b) * ‖φ x‖ ^ p := fun x ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * ‖φ x‖ ^ p) volume :=
    ⟨((continuous_norm.aemeasurable.pow_const (-b)).mul
        (φ.continuous.norm.aemeasurable.pow_const p)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_pos.le
    (Real.rpow_nonneg (norm_nonneg _) _))).1 hlint

/-- **Sharp critical weighted Rellich–Sobolev inequality on `H^{2}(E, ℂ)`**:
for `5 ≤ finrank ℝ E`, `0 ≤ b ≤ 4`, and every `u : H^{2}(E, ℂ)`,
`∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p ≤ rellichSobolevOptimalConst E b * ‖Δ u‖ ^ p`,
with the **exact same** optimal constant `rellichSobolevOptimalConst E b` as on `DotH2 E`. -/
theorem integral_weightedRellichSobolev_le_optimal_of_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (u : H^{2}(E, ℂ)) :
    ∫ x : E,
      ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
        rellichSobolevOptimalConst E b *
          ‖sobolevH2Laplacian u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4
  let S : Set (H^{2}(E, ℂ)) := {v : H^{2}(E, ℂ) |
    ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p ≤
      rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian v‖ ^ p}
  have hS_closed : IsClosed S :=
    isClosed_le (continuous_weightedRellichSobolev_of_h2 hn hb0 hb4)
      (continuous_const.mul ((Real.continuous_rpow_const hp_pos.le).comp
        sobolevH2Laplacian.continuous.norm))
  let T : 𝓢(E, ℂ) →L[ℂ] H^{2}(E, ℂ) :=
    SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) 2 2
  have hT_dense : Dense (T '' {φ : 𝓢(E, ℂ) | HasCompactSupport (φ : E → ℂ)}) := by
    rw [dense_iff_closure_eq]
    have h1 : T '' Set.univ ⊆ closure (T '' {φ : 𝓢(E, ℂ) | HasCompactSupport (φ : E → ℂ)}) := by
      rw [← (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℂ)).closure_eq]
      exact image_closure_subset_closure_image T.continuous
    rw [Set.image_univ] at h1
    exact Set.univ_subset_iff.1 ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E)
      (F := ℂ) (p := 2) 2 ENNReal.ofNat_ne_top).closure_eq ▸ closure_minimal h1 isClosed_closure)
  suffices hsub : T '' {φ : 𝓢(E, ℂ) | HasCompactSupport (φ : E → ℂ)} ⊆ S by
    exact Set.mem_univ u |> (hT_dense.closure_eq ▸ closure_minimal hsub hS_closed :)
  rintro _ ⟨φ, hφc, rfl⟩
  change ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value (T φ) x‖ ^ p ≤
    rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian (T φ)‖ ^ p
  have hΔφ_mem : MemLp (Δ (φ : E → ℂ)) 2 volume :=
    ((Δ φ).memLp 2 volume).ae_eq (.of_forall fun x ↦ SchwartzMap.laplacian_apply φ x)
  let u_cd : H^{2}(E, ℂ) := ofContDiffMemLpH2 (φ.smooth 2) (φ.memLp 2 volume) hΔφ_mem
  have hT_eq : T φ = u_cd := by
    apply sobolevH2Value_injective; apply Lp.ext
    have hval1 : sobolevH2Value (T φ) = φ.toLp 2 volume := by
      refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure E)) (p := 2)) ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [toDistr_sobolevH2Value, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        Lp.toTemperedDistribution_toLp_eq]
    rw [hval1]
    exact (SchwartzMap.coeFn_toLp φ 2 volume).trans
      (sobolevH2Value_ofContDiffMemLpH2_ae (φ.smooth 2) (φ.memLp 2 volume) hΔφ_mem).symm
  have hval_ae : (sobolevH2Value (T φ) : E → ℂ) =ᵐ[volume] φ :=
    hT_eq ▸ sobolevH2Value_ofContDiffMemLpH2_ae (φ.smooth 2) (φ.memLp 2 volume) hΔφ_mem
  have hlap_eq : sobolevH2Laplacian (T φ) = (Δ φ).toLp 2 volume := by
    rw [hT_eq]; apply Lp.ext
    refine (sobolevH2Laplacian_ofContDiffMemLpH2_ae (φ.smooth 2) (φ.memLp 2 volume)
      hΔφ_mem).trans ?_
    filter_upwards [SchwartzMap.coeFn_toLp (Δ φ) 2 volume] with x hx
    rw [hx, SchwartzMap.laplacian_apply]
  rw [integral_congr_ae (hval_ae.mono fun x hx ↦ by rw [hx]), hlap_eq]
  exact integral_weightedRellichSobolev_schwartz_le hn hb0 hb4 φ hφc

end ComplexTransfer

section NegativeWeightSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_translated_bump_witness (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb : b < 0) (M : ℝ) :
    ∃ (ψ : E → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      M * (∫ x : E, (Δ ψ x) ^ 2) ^ (rellichSobolevExp (Module.finrank ℝ E) b / 2) <
        ∫ x : E, ‖x‖ ^ (-b) * |ψ x| ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hp_pos : 0 < p := by
    dsimp [p]; rw [rellichSobolevExp_def]; exact div_pos (by linarith) (by linarith)
  obtain ⟨e₀, he₀, -⟩ :=
    TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (E := E) ∅
      (by rw [Finset.card_empty]; exact Nat.lt_of_lt_of_le (by norm_num) hn)
  let bump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : ℝ → E → ℝ := fun R x ↦ bump (x + (-R • e₀))
  have hψ_cd : ∀ R : ℝ, ContDiff ℝ ∞ (ψ R) := fun R ↦
    bump.contDiff.comp (contDiff_id.add contDiff_const)
  have hψ_supp : ∀ R : ℝ, HasCompactSupport (ψ R) := fun R ↦
    bump.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-R • e₀))
  have hΔ_int : ∀ R : ℝ, ∫ x : E, (Δ (ψ R) x) ^ 2 = ∫ x : E, (Δ (bump : E → ℝ) x) ^ 2 := fun R ↦ by
    rw [show (fun x : E ↦ (Δ (ψ R) x) ^ 2) = fun x : E ↦ (Δ (bump : E → ℝ) (x + (-R • e₀))) ^ 2 by
      ext x; exact congrArg (· ^ 2)
        (congrFun (TauCeti.laplacian_comp_add_right (bump : E → ℝ) (-R • e₀)) x)]
    exact integral_add_right_eq_self (fun y : E ↦ (Δ (bump : E → ℝ) y) ^ 2) (-R • e₀)
  let B0 : Set E := Metric.closedBall (0 : E) 1
  have hB0_pos : 0 < volume.real B0 :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos (μ := volume) 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hint_R : ∀ R : ℝ, Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |ψ R x| ^ p) volume := fun R ↦
    ((continuous_norm.rpow_const fun _ ↦ Or.inr (neg_pos.2 hb).le).mul
      ((Real.continuous_rpow_const hp_pos.le).comp
        ((hψ_cd R).continuous.abs))).integrable_of_hasCompactSupport
      ((hψ_supp R).mono' fun x hx ↦ by
        rw [Function.mem_support] at hx; by_contra hxψ
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hxψ, Real.zero_rpow hp_pos.ne']))
  have hlower : ∀ R : ℝ, 3 ≤ R →
      (R - 1) ^ (-b) * volume.real B0 ≤ ∫ x : E, ‖x‖ ^ (-b) * |ψ R x| ^ p := fun R hR ↦ by
    let BR : Set E := Metric.closedBall (R • e₀) 1
    have hBR_vol : volume.real BR = volume.real B0 := by
      rw [show BR = (fun x : E ↦ x + (-R • e₀)) ⁻¹' B0 by
            ext x; simp [BR, B0, Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg],
        measureReal_def, measure_preimage_add_right, ← measureReal_def]
    have hset : ∫ x in BR, (R - 1) ^ (-b) ≤ ∫ x in BR, ‖x‖ ^ (-b) * |ψ R x| ^ p :=
      setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        (hint_R R).integrableOn Metric.isClosed_closedBall.measurableSet fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        have hψ1 : ψ R x = 1 := by
          dsimp [ψ]; apply bump.one_of_mem_closedBall; dsimp [bump]
          rwa [Metric.mem_closedBall, dist_zero_right, neg_smul, ← sub_eq_add_neg]
        rw [hψ1, abs_one, Real.one_rpow, mul_one]
        have hRe : ‖R • e₀‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
        exact Real.rpow_le_rpow (by linarith)
          (by linarith [norm_sub_norm_le (R • e₀) x, norm_sub_rev (R • e₀) x]) (neg_pos.2 hb).le
    rw [setIntegral_const, smul_eq_mul, hBR_vol, mul_comm] at hset
    exact hset.trans (setIntegral_le_integral (hint_R R) (.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (abs_nonneg _) _)))
  have htendsto : Tendsto (fun R : ℝ ↦ (R - 1) ^ (-b) * volume.real B0) atTop atTop :=
    ((tendsto_rpow_atTop (neg_pos.2 hb)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).atTop_mul_const hB0_pos
  obtain ⟨R, hR_gt, hR3⟩ := ((tendsto_atTop.1 htendsto
    (M * (∫ x : E, (Δ (bump : E → ℝ) x) ^ 2) ^ (p / 2) + 1)).and
    (Filter.eventually_ge_atTop (3 : ℝ))).exists
  refine ⟨ψ R, hψ_cd R, hψ_supp R, ?_⟩
  rw [hΔ_int R]; linarith [hlower R hR3]

/-- **Negative-weight translation sharpness on `DotH2 E`**: for `5 ≤ finrank ℝ E` and `b < 0`,
no finite constant `K` can bound `∫ x, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p ≤ K * ‖u‖ ^ p`
uniformly over `u : DotH2 E`. -/
theorem not_weightedRellichSobolev_of_neg (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb : b < 0) (K : ℝ) :
    ∃ u : DotH2 E,
      K * ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b <
        ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
          rellichSobolevExp (Module.finrank ℝ E) b := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  obtain ⟨ψ, hψ_cd, hψ_supp, hstrict⟩ := exists_translated_bump_witness (E := E) hn hb K
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, hψ_cd, hψ_supp, fun _ _ ↦ trivial⟩
  let u : DotH2 E := DotH2.ofTestFunctionₗ φ
  have hnorm_sq : ‖u‖ ^ 2 = ∫ x : E, (Δ ψ x) ^ 2 := by
    rw [DotH2.norm_ofTestFunctionₗ, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [laplacianTestFunctionLp_apply_ae φ] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]; rfl
  have hae_u : (fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p) =ᵐ[volume]
      fun x : E ↦ ‖x‖ ^ (-b) * |ψ x| ^ p :=
    (DotH2.toCriticalLp_ofTestFunctionₗ_ae hn φ).mono fun x hx ↦ by
      dsimp only [u]; rw [hx]; rfl
  refine ⟨u, ?_⟩
  rw [rpow_eq_sq_rpow_half (norm_nonneg u) hnorm_sq, integral_congr_ae hae_u]
  dsimp only [p]
  exact hstrict

/-- **Negative-weight translation sharpness on `H^{2}(E, ℂ)`**: for `5 ≤ finrank ℝ E` and `b < 0`,
no finite constant `K` can bound
`∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p ≤ K * ‖sobolevH2Laplacian u‖ ^ p`
uniformly over `u : H^{2}(E, ℂ)`. -/
theorem not_weightedRellichSobolev_of_neg_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb : b < 0) (K : ℝ) :
    ∃ u : H^{2}(E, ℂ),
      K * ‖sobolevH2Laplacian u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b <
        ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^
          rellichSobolevExp (Module.finrank ℝ E) b := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  obtain ⟨ψ, hψ_cd, hψ_supp, hstrict⟩ := exists_translated_bump_witness (E := E) hn hb K
  let ψ_ℂ : E → ℂ := fun x ↦ (ψ x : ℂ)
  have hψℂ_cd : ContDiff ℝ 2 ψ_ℂ := Complex.ofRealCLM.contDiff.comp (hψ_cd.of_le (by simp))
  have hψℂ_supp : HasCompactSupport ψ_ℂ := hψ_supp.comp_left Complex.ofReal_zero
  have hψℂ_l2 : MemLp ψ_ℂ 2 volume := hψℂ_cd.continuous.memLp_of_hasCompactSupport hψℂ_supp
  have hΔψℂ_l2 : MemLp (Δ ψ_ℂ) 2 volume :=
    hψℂ_cd.continuous_laplacian.memLp_of_hasCompactSupport hψℂ_supp.laplacian
  let u : H^{2}(E, ℂ) := ofContDiffMemLpH2 hψℂ_cd hψℂ_l2 hΔψℂ_l2
  have hnorm_sq : ‖sobolevH2Laplacian u‖ ^ 2 = ∫ x : E, (Δ ψ x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [sobolevH2Laplacian_ofContDiffMemLpH2_ae hψℂ_cd hψℂ_l2 hΔψℂ_l2] with x hx
    have hΔ_pt : Δ ψ_ℂ x = (Δ ψ x : ℂ) := by
      have hcomp : ψ_ℂ = Complex.ofRealCLM ∘ ψ := rfl
      rw [hcomp, ((hψ_cd.of_le (by simp)).contDiffAt (x := x)).laplacian_CLM_comp_left
        (l := Complex.ofRealCLM)]; rfl
    rw [hx, hΔ_pt, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hae_u : (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) =ᵐ[volume]
      fun x : E ↦ ‖x‖ ^ (-b) * |ψ x| ^ p :=
    (sobolevH2Value_ofContDiffMemLpH2_ae hψℂ_cd hψℂ_l2 hΔψℂ_l2).mono fun x hx ↦ by
      dsimp only; rw [hx]; simp [ψ_ℂ, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨u, ?_⟩
  rw [rpow_eq_sq_rpow_half (norm_nonneg _) hnorm_sq, integral_congr_ae hae_u]
  dsimp only [p]
  exact hstrict

end NegativeWeightSharpness

end BiharmonicSchrodinger
