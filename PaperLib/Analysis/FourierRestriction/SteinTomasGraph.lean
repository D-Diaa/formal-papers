module

public import PaperLib.Analysis.FourierRestriction.LevelHypersurface
public import PaperLib.Analysis.FourierRestriction.SteinTomasKernel
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Uniform Partial-Rank Graph Stationary Phase, `TT*` Duality, and Graph Fourier Restriction

This module provides the uniform-in-phase partial-rank graph oscillatory decay estimate, the exact
`TT*` duality identity, and the full-range (`1 ≤ p ≤ 2(k + 2)/(k + 4)`) uniform graph Fourier
restriction theorem on `WithLp 2 (E × ℝ)` and rotated/translated Euclidean graphs in `ℝ^N`.

## Main declarations

* `Microlocal.exists_norm_graphOscillatoryIntegral_le_uniform`: uniform-in-phase partial-rank
  graph oscillatory integral decay on a bounded `C^{k+2}` ball with uniform subspace Hessian bound.
* `Microlocal.integral_norm_fourier_sq_mul_eq_re_integral_conv`: exact `TT*` duality identity.
* `Microlocal.exists_graph_fourierRestriction_le`: uniform `L^p → L²` graph Fourier restriction.
* `Microlocal.appendCoordLI`: linear isometry equivalence `WithLp 2 (E' × ℝ) ≃ₗᵢ[ℝ] ℝ^N`.
* `Microlocal.exists_euclidean_graph_fourierRestriction_uniform`: uniform rotated/translated
  Euclidean graph Fourier restriction.
-/

@[expose] public section

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal FourierTransform Gradient InnerProductSpace NNReal Real
  Topology

namespace Microlocal

/-! ### Section 1: Uniform-in-Phase Partial-Rank Graph Oscillatory Decay -/

section UniformGraphOscillatory

private lemma integral_norm_le_of_tsupport_subset' {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V]
    {u : E → V} {K : Set E} (hu : Continuous u) (hK : IsCompact K) (hsupp : tsupport u ⊆ K)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ tsupport u, ‖u y‖ ≤ M) :
    ∫ y, ‖u y‖ ≤ M * volume.real K := by
  have hcpt := HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport u).trans hsupp)
  have hind_int : Integrable (K.indicator fun _ ↦ M) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  calc ∫ y, ‖u y‖
      ≤ ∫ y, K.indicator (fun _ ↦ M) y :=
        integral_mono (hu.norm.integrable_of_hasCompactSupport hcpt.norm) hind_int fun y ↦ by
          by_cases hy : y ∈ tsupport u
          · simpa [indicator_of_mem (hsupp hy)] using hM y hy
          · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
            exact indicator_apply_nonneg fun _ ↦ hM0
    _ = M * volume.real K := by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

private lemma norm_iteratedFDeriv_slice_le' {E W F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (j : W →L[ℝ] E) (hnorm : ‖j‖ ≤ 1)
    {n : ℕ} {f : E → F} (hf : ContDiffOn ℝ n f U) {q : E} {w : W} (hqw : q + j w ∈ U)
    {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun z : W ↦ f (q + j z)) w‖ ≤ ‖iteratedFDeriv ℝ i f (q + j w)‖ := by
  obtain ⟨g, hg, hgev⟩ := exists_contDiff_eq_nhds_of_contDiffOn hU hf hqw
  have hev : (fun z : W ↦ g (q + j z)) =ᶠ[𝓝 w] fun z : W ↦ f (q + j z) :=
    ((continuous_const.add j.continuous).continuousAt (x := w)).tendsto.eventually hgev
  let gq : E → F := fun y ↦ g (q + y)
  have hgq : ContDiff ℝ n gq := hg.comp (contDiff_const.add contDiff_id)
  rw [← (hev.iteratedFDeriv ℝ i).eq_of_nhds, ← (hgev.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (j.norm_iteratedFDeriv_comp_right_le hgq w (by exact_mod_cast hi)).trans ?_
  rw [show gq = fun y ↦ g (q + y) from rfl, iteratedFDeriv_comp_add_left i q (j w)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)

private lemma gradient_slice_eq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) {f : E → ℝ} {q : E} {w : W}
    (hf : DifferentiableAt ℝ f (q + w.1)) :
    ∇ (fun z : W ↦ f (q + z.1)) w = W.orthogonalProjectionOnto (∇ f (q + w.1)) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  have hcomp : HasFDerivAt (fun z : W ↦ f (q + z.1))
      (fderiv ℝ f (q + w.1) ∘L W.subtypeL) w :=
    hf.hasFDerivAt.comp w ((W.subtypeL.hasFDerivAt (x := w)).const_add q)
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  exact (W.inner_orthogonalProjectionOnto_eq_of_mem_right u (∇ f (q + w.1))).symm

private lemma norm_fderiv_gradient_sub_le' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → ℝ} {p z : E} {r r₀ M₃ : ℝ}
    (hr : 0 < r) (hr_lt : r < r₀) (hM₃ : 0 ≤ M₃) (hΦ : ContDiffOn ℝ (3 : ℕ) Φ (ball p r₀))
    (hΦ₃ : ∀ y ∈ ball p r₀, ‖iteratedFDeriv ℝ 3 Φ y‖ ≤ M₃) (hz : z ∈ closedBall p r) :
    ‖fderiv ℝ (∇ Φ) z - fderiv ℝ (∇ Φ) p‖ ≤ M₃ * r := by
  have hsub : closedBall p r ⊆ ball p r₀ := closedBall_subset_ball hr_lt
  have hgc2 : ContDiffOn ℝ (2 : ℕ) (∇ Φ) (ball p r₀) := fun y hy ↦
    ((hΦ.contDiffAt (isOpen_ball.mem_nhds hy)).gradient_right (by norm_cast)).contDiffWithinAt
  have hHd : ∀ y ∈ closedBall p r, DifferentiableAt ℝ (fderiv ℝ (∇ Φ)) y := fun y hy ↦
    ((hgc2.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).fderiv_right
      (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hmvt := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le hHd
    (fun w hw ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_gradient_eq]
      exact hΦ₃ w (hsub hw)) (mem_closedBall_self hr.le) hz
  exact hmvt.trans
    (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz) hM₃)

private lemma rpow_neg_le_of_le_mul' {s A B c : ℝ} (hs : 0 ≤ s) (hA : 0 < A) (hc : 0 < c)
    (hle : A ≤ c * B) : B ^ (-s) ≤ c ^ s * A ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hA hc) ((div_le_iff₀ hc).mpr (by linarith))
    (neg_nonpos.mpr hs)
  rwa [Real.div_rpow hA.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, neg_neg, mul_comm] at h1

/-- **Uniform-in-phase partial-rank graph oscillatory decay**: given a $k$-dimensional subspace
$W \le E$ ($k \ge 1$), radius $r_0 > 0$, derivative bound $B_\phi \ge 0$, and Hessian lower bound
$c_0 > 0$, there exists $r \in (0, r_0)$ such that for every amplitude jet bound $A > 0$ there
exists $C > 0$ valid uniformly for **all** phases $\phi \in C^{k+2}(B_{2 r_0}(0))$ with
$\|D^j \phi\| \le B_\phi$ on $\overline{B}_{r_0}(0)$ ($j \le k + 2$) and compressed Hessian lower
bound $c_0 \|w\| \le \|W.\mathrm{orthogonalProjectionOnto}(D(\nabla \phi)(0)\,w)\|$ on $W$, and
for **all** $a \in C^k(E, \mathbb{C})$ supported in $\overline{B}_r(0)$ with $\|D^j a\| \le A$
($j \le k$). -/
theorem exists_norm_graphOscillatoryIntegral_le_uniform {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (W : Submodule ℝ E) {k : ℕ} (hk : 1 ≤ k)
    (hW_dim : Module.finrank ℝ W = k) {r₀ Bϕ c₀ : ℝ} (hr₀ : 0 < r₀) (hBϕ : 0 ≤ Bϕ)
    (hc₀ : 0 < c₀) :
    ∃ r > 0, r < r₀ ∧
      ∀ A > 0, ∃ C > 0,
        ∀ (ϕ : E → ℝ),
          ContDiffOn ℝ (k + 2 : ℕ) ϕ (ball 0 (2 * r₀)) →
          (∀ j ≤ k + 2, ∀ y ∈ closedBall (0 : E) r₀, ‖iteratedFDeriv ℝ j ϕ y‖ ≤ Bϕ) →
          (∀ w : W, c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) 0 w)‖) →
          ∀ (a : E → ℂ),
            ContDiff ℝ k a → tsupport a ⊆ closedBall (0 : E) r →
            (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
            ∀ (x' : E) (xN : ℝ),
              ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤
                C * (1 + ‖x'‖ + |xN|) ^ (-(k : ℝ) / 2) := by
  let r : ℝ := min (r₀ / 4) (c₀ / (8 * Bϕ + 2))
  have hr_pos : 0 < r := lt_min (by positivity) (div_pos hc₀ (by positivity))
  have hr_lt_r₀ : 3 * r < r₀ := by have := min_le_left (r₀ / 4) (c₀ / (8 * Bϕ + 2)); linarith
  have hcb_r₀ : closedBall (0 : E) r₀ ⊆ ball (0 : E) (2 * r₀) :=
    closedBall_subset_ball (by linarith)
  have hcb_U : closedBall (0 : E) r ⊆ ball (0 : E) (2 * r₀) :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_r₀
  refine ⟨r, hr_pos, by linarith, fun A hA ↦ ?_⟩
  let M₁ : ℝ := Bϕ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨C_ns, hCns_pos, hCns⟩ := exists_norm_oscillatoryPhaseIntegral_le_of_gradient_lower_bound
    (E := E) k (B := Bϕ + 1) (c₀ := 1 / 2) (R := r) (A := A) (by positivity) (by positivity)
    hr_pos hA
  obtain ⟨C_sp, hCsp_pos, hCsp⟩ :=
    exists_norm_oscillatoryPhaseIntegral_le_of_linear_gradient_lower_bound (E := W) (hW_dim ▸ hk)
      (B := 2 * M₁ + Bϕ) (c₁ := c₀ / 8) (R := r) (A := A) (by positivity) (by positivity)
      hr_pos hA
  let volEr : ℝ := volume.real (closedBall (0 : E) r)
  let volWperp : ℝ := volume.real (closedBall (0 : Wᗮ) r)
  let s : ℝ := (k : ℝ) / 2
  have hs0 : 0 ≤ s := by positivity
  let C₁ : ℝ := (2 * M₁ + 1) ^ s * (A * volEr + 1)
  let C₂ : ℝ := (3 : ℝ) ^ s * C_ns
  let C₃ : ℝ := (2 * M₁ + 2) ^ s * (C_sp * volWperp + 1)
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, fun ϕ hϕ hϕB hHess a ha ha_supp ha_jet x' xN ↦ ?_⟩
  have hK : IsCompact (closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hexp_neg : -(k : ℝ) / 2 = -s := by dsimp [s]; ring
  rw [hexp_neg]
  have hfreq_pos : 0 < 1 + ‖x'‖ + |xN| := by positivity
  by_cases hlow : ‖x'‖ + |xN| ≤ 2 * M₁
  · have hI : ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤ A * volEr :=
      (norm_graphOscillatoryIntegral_le_integral_norm ϕ a x' xN).trans
        (integral_norm_le_of_tsupport_subset' ha.continuous hK ha_supp hA.le fun y _ ↦ by
          simpa using ha_jet 0 (Nat.zero_le k) y)
    have hrpow := rpow_neg_le_of_le_mul' hs0 hfreq_pos (by positivity : 0 < 2 * M₁ + 1)
      (by linarith : 1 + ‖x'‖ + |xN| ≤ (2 * M₁ + 1) * 1)
    rw [Real.one_rpow] at hrpow
    calc ‖graphOscillatoryIntegral ϕ a x' xN‖
        ≤ (A * volEr + 1) * ((2 * M₁ + 1) ^ s * (1 + ‖x'‖ + |xN|) ^ (-s)) :=
          (by linarith : _ ≤ (A * volEr + 1) * 1).trans
            (mul_le_mul_of_nonneg_left hrpow (by positivity))
      _ = C₁ * (1 + ‖x'‖ + |xN|) ^ (-s) := by dsimp [C₁]; ring
      _ ≤ (C₁ + C₂ + C₃) * (1 + ‖x'‖ + |xN|) ^ (-s) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push Not at hlow
    by_cases hns : 2 * M₁ * |xN| < ‖x'‖
    · have hw1 : 1 < ‖x'‖ := by
        by_contra hc; push Not at hc
        have : 2 * |xN| ≤ 2 * M₁ * |xN| :=
          mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) (abs_nonneg _)
        linarith [show 1 ≤ M₁ by dsimp [M₁]; linarith]
      have hw_ne : ‖x'‖ ≠ 0 := (zero_lt_one.trans hw1).ne'
      let u : E := ‖x'‖⁻¹ • x'
      let t : ℝ := ‖x'‖⁻¹ * xN
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw_ne]
      have ht_abs : |t| ≤ 1 / (2 * M₁) := by
        rw [abs_mul, abs_inv, abs_norm, ← div_eq_inv_mul,
          div_le_div_iff₀ (zero_lt_one.trans hw1) (by positivity)]; linarith
      let Φp : E → ℝ := fun z ↦ ⟪u, z⟫_ℝ + t * ϕ z
      have htrans : graphOscillatoryIntegral ϕ a x' xN = oscillatoryPhaseIntegral Φp a ‖x'‖ :=
        graphOscillatoryIntegral_eq_oscillatoryPhaseIntegral ϕ a x' xN hw_ne
      have hϕ_ball : ContDiffOn ℝ (k + 1 : ℕ) ϕ (ball 0 r₀) :=
        (hϕ.mono (ball_subset_ball (by linarith))).of_le
          (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
      have hΦp_smooth : ContDiffOn ℝ (k + 1 : ℕ) Φp (ball 0 r₀) :=
        (innerSL ℝ u).contDiff.contDiffOn.add (contDiffOn_const.mul hϕ_ball)
      have ht_le_one : |t| ≤ 1 :=
        ht_abs.trans (by rw [div_le_one (by positivity)]; dsimp [M₁]; linarith)
      have hΦp_B : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ z ∈ ball (0 : E) r₀,
          ‖iteratedFDeriv ℝ j Φp z‖ ≤ Bϕ + 1 := fun j hj1 hj2 z hz ↦ by
        have hϕz_at : ContDiffAt ℝ (j : ℕ) ϕ z :=
          (hϕ_ball.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hj2)
        change ‖iteratedFDeriv ℝ j (⇑(innerSL ℝ u) + fun w ↦ t * ϕ w) z‖ ≤ _
        rw [iteratedFDeriv_add_apply (i := j) ((innerSL ℝ u).contDiff.contDiffAt (x := z))
          (contDiffAt_const.mul hϕz_at)]
        have hlin_j : ‖iteratedFDeriv ℝ j (⇑(innerSL ℝ u)) z‖ ≤ 1 :=
          ((innerSL ℝ u).norm_iteratedFDeriv_le_norm hj1 z).trans
            (((innerSL ℝ).le_opNorm u).trans ((mul_le_of_le_one_left (norm_nonneg u)
              (norm_innerSL_le ℝ)).trans hu_norm.le))
        have hϕ_j : ‖iteratedFDeriv ℝ j (fun w ↦ t * ϕ w) z‖ ≤ Bϕ := by
          change ‖iteratedFDeriv ℝ j (t • ϕ) z‖ ≤ Bϕ
          rw [iteratedFDeriv_const_smul_apply hϕz_at, norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht_le_one).trans
            (hϕB j (by omega) z (ball_subset_closedBall hz))
        exact (norm_add_le _ _).trans (by linarith)
      have hΦp_grad : ∀ z ∈ closedBall (0 : E) r, 1 / 2 ≤ ‖∇ Φp z‖ := fun z hz ↦ by
        have hϕd : DifferentiableAt ℝ ϕ z :=
          (hϕ.contDiffAt (isOpen_ball.mem_nhds (hcb_U hz))).differentiableAt
            (by norm_cast : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0)
        have hgz : ∇ Φp z = u + t • ∇ ϕ z := (hasGradientAt_iff_hasFDerivAt.mpr <|
          (((innerSL ℝ u).hasFDerivAt (x := z)).add (hϕd.hasGradientAt.hasFDerivAt.const_mul t)
            |>.congr_fderiv (by ext w; simp))).gradient
        have hgB : ‖∇ ϕ z‖ ≤ Bϕ := by
          have h0 := norm_iteratedFDeriv_gradient_eq ϕ 0 z
          rw [norm_iteratedFDeriv_zero] at h0
          exact h0 ▸ hϕB 1 (by omega) z
            (closedBall_subset_closedBall (by linarith : r ≤ r₀) hz)
        have hgnorm : ‖t • ∇ ϕ z‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs]
          refine (mul_le_mul ht_abs hgB (norm_nonneg _) (by positivity)).trans ?_
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]; dsimp [M₁]; linarith
        have htri : ‖u‖ - ‖t • ∇ ϕ z‖ ≤ ‖u + t • ∇ ϕ z‖ := by
          simpa using norm_sub_norm_le u (-t • ∇ ϕ z)
        rw [hgz]; linarith [hu_norm]
      have hbd := hCns isOpen_ball (closedBall_subset_ball (by linarith)) hΦp_smooth hΦp_B
        hΦp_grad ha ha_supp ha_jet ‖x'‖
      rw [abs_norm] at hbd
      have hrpow1 : (1 + ‖x'‖) ^ (-(k : ℝ)) ≤ (1 + ‖x'‖) ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) k])
      have hfreq3 : 1 + ‖x'‖ + |xN| ≤ 3 * (1 + ‖x'‖) := by
        have : 1 * |xN| ≤ 2 * M₁ * |xN| :=
          mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) (abs_nonneg _)
        linarith
      have hrpow2 := rpow_neg_le_of_le_mul' hs0 hfreq_pos (by norm_num : (0 : ℝ) < 3) hfreq3
      calc ‖graphOscillatoryIntegral ϕ a x' xN‖
          = ‖oscillatoryPhaseIntegral Φp a ‖x'‖‖ := congrArg norm htrans
        _ ≤ C_ns * ((3 : ℝ) ^ s * (1 + ‖x'‖ + |xN|) ^ (-s)) :=
            hbd.trans (mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) hCns_pos.le)
        _ = C₂ * (1 + ‖x'‖ + |xN|) ^ (-s) := by dsimp [C₂]; ring
        _ ≤ (C₁ + C₂ + C₃) * (1 + ‖x'‖ + |xN|) ^ (-s) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · push Not at hns
      have hxN_pos : 0 < |xN| := by
        by_contra hc; push Not at hc
        rw [le_antisymm hc (abs_nonneg _), mul_zero] at hns; linarith
      have hxN_ne : xN ≠ 0 := abs_pos.mp hxN_pos
      let v : E := xN⁻¹ • x'
      have hv_norm : ‖v‖ ≤ 2 * M₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]; exact (inv_mul_le_iff₀ hxN_pos).mpr (by linarith)
      let T : WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] E := W.orthogonalDecomposition.symm
      let sliceMap : W × Wᗮ → E := fun q ↦ T (WithLp.toLp 2 q)
      let sliceHomeo : W × Wᗮ ≃ₜ E :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ W Wᗮ).symm.toHomeomorph.trans T.toHomeomorph
      have hmp : MeasurePreserving sliceMap (volume.prod volume) volume :=
        T.measurePreserving.comp (WithLp.volume_preserving_toLp W Wᗮ)
      have hslice_eq : ∀ q : W × Wᗮ, sliceMap q = q.2.1 + q.1.1 := fun q ↦ by
        simp [sliceMap, T, add_comm]
      have hslice_mem : ∀ {z₁ : W} {z₂ : Wᗮ}, z₂.1 + z₁.1 ∈ closedBall (0 : E) r →
          ‖z₁‖ ≤ r ∧ ‖z₂‖ ≤ r := fun {z₁ z₂} hmem ↦ by
        rw [← hslice_eq (z₁, z₂), mem_closedBall_zero_iff] at hmem
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hmem 2
        simp only [sliceMap, T.norm_map, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.toLp_fst, WithLp.toLp_snd] at hsq
        exact ⟨(sq_le_sq₀ (norm_nonneg z₁) hr_pos.le).mp (by nlinarith [sq_nonneg ‖z₂‖]),
          (sq_le_sq₀ (norm_nonneg z₂) hr_pos.le).mp (by nlinarith [sq_nonneg ‖z₁‖])⟩
      let ψE : E → ℂ := fun y ↦ Complex.exp (Complex.I * (xN : ℂ) * ((⟪v, y⟫_ℝ + ϕ y : ℝ) : ℂ))
      let Ψ : E → ℂ := fun y ↦ ψE y • a y
      have hΨ_cont : Continuous Ψ :=
        (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (((innerSL ℝ v).continuous.continuousOn).add hϕ.continuousOn))).cexp).smul
          ha.continuous.continuousOn).continuous_of_tsupport_subset isOpen_ball
          ((tsupport_smul_subset_right ψE a).trans (ha_supp.trans hcb_U))
      have hΨ_int : Integrable Ψ volume := hΨ_cont.integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact hK
          ((subset_tsupport a).trans ha_supp)).mono (Function.support_smul_subset_right ψE a))
      let I_slice : Wᗮ → ℂ := fun z₂ ↦ oscillatoryPhaseIntegral
        (fun z₁ : W ↦ ⟪v, z₂.1 + z₁.1⟫_ℝ + ϕ (z₂.1 + z₁.1))
        (fun z₁ : W ↦ a (z₂.1 + z₁.1)) xN
      have hfubini : graphOscillatoryIntegral ϕ a x' xN = ∫ z₂ : Wᗮ, I_slice z₂ := by
        rw [graphOscillatoryIntegral_eq_oscillatoryPhaseIntegral ϕ a x' xN hxN_ne,
          oscillatoryPhaseIntegral_def, show (fun y ↦ Complex.exp (Complex.I * (xN : ℂ) *
            ((⟪v, y⟫_ℝ + (xN⁻¹ * xN) * ϕ y : ℝ) : ℂ)) • a y) = Ψ by
            ext y; simp [Ψ, ψE, inv_mul_cancel₀ hxN_ne],
          ← hmp.integral_comp sliceHomeo.measurableEmbedding Ψ,
          integral_prod_symm (fun q : W × Wᗮ ↦ Ψ (sliceMap q))
            (hmp.integrable_comp_of_integrable hΨ_int)]
        congr 1; ext z₂; dsimp only [I_slice]; rw [oscillatoryPhaseIntegral_def]
        congr 1; ext z₁; simp [Ψ, ψE, hslice_eq (z₁, z₂)]
      have hslice_int : Integrable (fun z₂ : Wᗮ ↦ ‖I_slice z₂‖) :=
        (hmp.integrable_comp_of_integrable hΨ_int).swap.integral_prod_left.norm.congr
          (ae_of_all _ fun z₂ ↦ by
            dsimp only [Function.comp_apply, Prod.swap_prod_mk, I_slice]
            rw [oscillatoryPhaseIntegral_def]; congr 1; congr 1; ext z₁
            simp [Ψ, ψE, hslice_eq (z₁, z₂)])
      have hsub_norm : ‖W.subtypeL‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
      have hslice_bound : ∀ z₂ : Wᗮ, ‖I_slice z₂‖ ≤
          (closedBall (0 : Wᗮ) r).indicator (fun _ ↦ C_sp * (1 + |xN|) ^ (-s)) z₂ := fun z₂ ↦ by
        by_cases hz₂ : z₂ ∈ closedBall (0 : Wᗮ) r
        · rw [indicator_of_mem hz₂]
          let q : E := z₂.1
          let Φ₀ : W → ℝ := fun z₁ ↦ ϕ (q + z₁.1)
          let vw : W := W.orthogonalProjectionOnto v
          let cv : ℝ := ⟪v, q⟫_ℝ
          let Φw : W → ℝ := fun z₁ ↦ Φ₀ z₁ + ⟪vw, z₁⟫_ℝ
          let aw : W → ℂ := fun z₁ ↦ a (q + z₁.1)
          have hphase_eq : (fun z₁ : W ↦ ⟪v, z₂.1 + z₁.1⟫_ℝ + ϕ (z₂.1 + z₁.1)) =
              fun z₁ : W ↦ Φw z₁ + cv := funext fun z₁ ↦ by
            have h0 : ⟪vw, z₁⟫_ℝ = ⟪v, z₁.1⟫_ℝ :=
              W.inner_orthogonalProjectionOnto_eq_of_mem_right z₁ v
            simp only [Φw, Φ₀, q, cv, inner_add_right, h0]; ring
          have hconst_phase : ‖I_slice z₂‖ = ‖oscillatoryPhaseIntegral Φw aw xN‖ := by
            dsimp only [I_slice]
            rw [hphase_eq, oscillatoryPhaseIntegral_def, oscillatoryPhaseIntegral_def]
            have hfac : (fun z₁ : W ↦ Complex.exp
                (Complex.I * (xN : ℂ) * ((Φw z₁ + cv : ℝ) : ℂ)) • aw z₁) =
                fun z₁ ↦ Complex.exp (Complex.I * (xN : ℂ) * (cv : ℂ)) •
                  (Complex.exp (Complex.I * (xN : ℂ) * ((Φw z₁ : ℝ) : ℂ)) • aw z₁) := by
              ext z₁; rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [hfac, integral_smul, norm_smul,
              show Complex.I * (xN : ℂ) * (cv : ℂ) = ((xN * cv : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
          rw [hconst_phase]
          have hz₂_norm : ‖z₂‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hz₂
          let rW : ℝ := 2 * r
          have hrW_pos : 0 < rW := by positivity
          have hq_ball : ∀ z₁ ∈ ball (0 : W) rW, q + z₁.1 ∈ closedBall (0 : E) r₀ :=
            fun z₁ hz₁ ↦ by
              have hz₁_lt : ‖z₁‖ < 2 * r := by simpa [mem_ball_zero_iff, rW] using hz₁
              have htri : ‖q + z₁.1‖ ≤ ‖z₂‖ + ‖z₁‖ := norm_add_le z₂.1 z₁.1
              rw [mem_closedBall_zero_iff]; linarith
          have hΦ₀_c3 : ContDiffOn ℝ (3 : ℕ) Φ₀ (ball 0 rW) :=
            ((hϕ.of_le (by exact_mod_cast (by omega : 3 ≤ k + 2))).comp
              (contDiff_const.add W.subtypeL.contDiff).contDiffOn fun z₁ hz₁ ↦
                hcb_r₀ (hq_ball z₁ hz₁))
          have hΦ₀_3 : ∀ z₁ ∈ ball (0 : W) rW, ‖iteratedFDeriv ℝ 3 Φ₀ z₁‖ ≤ Bϕ := fun z₁ hz₁ ↦
            (norm_iteratedFDeriv_slice_le' isOpen_ball W.subtypeL hsub_norm hϕ
              (hcb_r₀ (hq_ball z₁ hz₁)) (by omega)).trans (hϕB 3 (by omega) _ (hq_ball z₁ hz₁))
          have hHess_q : ∀ w : W, (c₀ / 2) * ‖w‖ ≤ ‖fderiv ℝ (∇ Φ₀) 0 w‖ := fun w ↦ by
            have hgrad_ev : ∇ Φ₀ =ᶠ[𝓝 (0 : W)]
                fun z₁ ↦ W.orthogonalProjectionOnto (∇ ϕ (q + z₁.1)) := by
              filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrW_pos)] with z₁ hz₁
              exact gradient_slice_eq' W ((hϕ.contDiffAt (isOpen_ball.mem_nhds
                (hcb_r₀ (hq_ball z₁ hz₁)))).differentiableAt
                  (by norm_cast : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0))
            have hq_r₀ : q ∈ closedBall (0 : E) r₀ := by
              simpa [add_zero] using hq_ball 0 (mem_ball_self hrW_pos)
            have hq_gdiff : DifferentiableAt ℝ (∇ ϕ) q :=
              ((hϕ.contDiffAt (isOpen_ball.mem_nhds (hcb_r₀ hq_r₀))).gradient_right
                (m := 1) (by exact_mod_cast (by omega : 2 ≤ k + 2))).differentiableAt one_ne_zero
            have hfd_eq : fderiv ℝ (∇ Φ₀) 0 =
                W.orthogonalProjectionOnto ∘L fderiv ℝ (∇ ϕ) q ∘L W.subtypeL := by
              rw [hgrad_ev.fderiv.eq_of_nhds]
              have hq_g0 : HasFDerivAt (∇ ϕ) (fderiv ℝ (∇ ϕ) q) (q + W.subtypeL 0) := by
                simpa using hq_gdiff.hasFDerivAt
              exact (W.orthogonalProjectionOnto.hasFDerivAt.comp (0 : W)
                (hq_g0.comp (0 : W) ((W.subtypeL.hasFDerivAt (x := 0)).const_add q))).fderiv
            rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
            have hball_sub : ball (0 : E) (2 * r) ⊆ closedBall (0 : E) r₀ := fun y hy ↦
              ball_subset_closedBall (ball_subset_ball (by linarith) hy)
            have hϕ_ball3 : ContDiffOn ℝ (3 : ℕ) ϕ (ball (0 : E) (2 * r)) :=
              (hϕ.mono (hball_sub.trans hcb_r₀)).of_le (by exact_mod_cast (by omega : 3 ≤ k + 2))
            have hdiff_H : ‖fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) 0‖ ≤ c₀ / 2 := by
              refine (norm_fderiv_gradient_sub_le' hr_pos (by linarith : r < 2 * r) hBϕ hϕ_ball3
                (fun y hy ↦ hϕB 3 (by omega) y (hball_sub hy))
                (by simpa [q, mem_closedBall_zero_iff] using hz₂_norm)).trans ?_
              calc Bϕ * r ≤ Bϕ * (c₀ / (8 * Bϕ + 2)) :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) hBϕ
                _ = (Bϕ / (8 * Bϕ + 2)) * c₀ := by ring
                _ ≤ (1 / 2) * c₀ := mul_le_mul_of_nonneg_right
                    ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)) hc₀.le
                _ = c₀ / 2 := by ring
            have herr_w : ‖W.orthogonalProjectionOnto ((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) 0) w)‖ ≤
                (c₀ / 2) * ‖w‖ :=
              (W.norm_orthogonalProjectionOnto_apply_le _).trans
                (((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) 0).le_opNorm w.1).trans
                  ((mul_le_mul_of_nonneg_right hdiff_H (norm_nonneg _)).trans_eq (by simp)))
            have htri : ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) 0 w)‖ ≤
                ‖W.orthogonalProjectionOnto ((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) 0) w)‖ +
                  ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) q w)‖ := by
              have heq : W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) 0 w) =
                  -W.orthogonalProjectionOnto ((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) 0) w) +
                    W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) q w) := by simp [map_sub]
              exact (congrArg norm heq).le.trans ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
            have hp_lb := hHess w
            change (c₀ / 2) * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) q w)‖
            linarith
          have ⟨_, _, hlin_all⟩ := exists_linear_gradient_lower_bound_of_hessian_lower_bound
            (E := W) (Φ := Φ₀) (p := 0) (r₀ := rW) (M₃ := Bϕ) (c₀ := c₀ / 2)
            hrW_pos hBϕ (half_pos hc₀) hΦ₀_c3 hΦ₀_3 hHess_q
          obtain ⟨z₁_0, _, hgrad_lb_W⟩ := hlin_all vw
          have hr_eq : min (rW / 2) ((c₀ / 2) / (4 * Bϕ + 1)) = r := by
            dsimp [r, rW]; rw [mul_div_cancel_left₀ _ two_ne_zero,
              show (c₀ / 2) / (4 * Bϕ + 1) = c₀ / (8 * Bϕ + 2) by field_simp; ring,
              min_assoc, min_self]
          rw [hr_eq] at hgrad_lb_W
          have hΦw_smooth : ContDiffOn ℝ (Module.finrank ℝ W + 1 : ℕ) Φw (ball 0 rW) := by
            rw [hW_dim]
            exact ((hϕ.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))).comp
              (contDiff_const.add W.subtypeL.contDiff).contDiffOn
              (fun z₁ hz₁ ↦ hcb_r₀ (hq_ball z₁ hz₁))).add (innerSL ℝ vw).contDiff.contDiffOn
          have hvw_norm : ‖vw‖ ≤ 2 * M₁ :=
            (W.norm_orthogonalProjectionOnto_apply_le v).trans hv_norm
          have hΦw_B : ∀ j, 1 ≤ j → j ≤ Module.finrank ℝ W + 1 → ∀ z₁ ∈ ball (0 : W) rW,
              ‖iteratedFDeriv ℝ j Φw z₁‖ ≤ 2 * M₁ + Bϕ := fun j hj1 hj2 z₁ hz₁ ↦ by
            rw [hW_dim] at hj2
            have hΦ₀_at : ContDiffAt ℝ (j : ℕ) Φ₀ z₁ :=
              (((hϕ.of_le (by exact_mod_cast (by omega : j ≤ k + 2))).comp
                (contDiff_const.add W.subtypeL.contDiff).contDiffOn
                fun y hy ↦ hcb_r₀ (hq_ball y hy)).contDiffAt (isOpen_ball.mem_nhds hz₁))
            change ‖iteratedFDeriv ℝ j (Φ₀ + ⇑(innerSL ℝ vw)) z₁‖ ≤ _
            rw [iteratedFDeriv_add_apply (i := j) hΦ₀_at
              ((innerSL ℝ vw).contDiff.contDiffAt (x := z₁))]
            have h1 : ‖iteratedFDeriv ℝ j Φ₀ z₁‖ ≤ Bϕ :=
              (norm_iteratedFDeriv_slice_le' isOpen_ball W.subtypeL hsub_norm hϕ
                (hcb_r₀ (hq_ball z₁ hz₁)) (by omega)).trans (hϕB j (by omega) _ (hq_ball z₁ hz₁))
            have h2 := ((innerSL ℝ vw).norm_iteratedFDeriv_le_norm hj1 z₁).trans
              (((innerSL ℝ).le_opNorm vw).trans ((mul_le_of_le_one_left (norm_nonneg vw)
                (norm_innerSL_le ℝ)).trans hvw_norm))
            exact (norm_add_le _ _).trans (by linarith)
          have haw_smooth : ContDiff ℝ (Module.finrank ℝ W) aw := by
            rw [hW_dim]; exact ha.comp (contDiff_const.add W.subtypeL.contDiff)
          have haw_supp : tsupport aw ⊆ closedBall 0 r :=
            (tsupport_comp_subset_preimage a (continuous_const.add W.subtypeL.continuous)).trans
              fun z₁ hz₁ ↦ mem_closedBall_zero_iff.mpr (hslice_mem (ha_supp hz₁)).1
          have haw_jet : ∀ j ≤ Module.finrank ℝ W, ∀ z₁, ‖iteratedFDeriv ℝ j aw z₁‖ ≤ A :=
            fun j hj z₁ ↦ by
              rw [hW_dim] at hj
              exact (norm_iteratedFDeriv_slice_le' isOpen_univ W.subtypeL hsub_norm ha.contDiffOn
                (mem_univ _) hj).trans (ha_jet j hj (q + z₁.1))
          have hgrad_W' : ∀ z₁ ∈ closedBall (0 : W) r, c₀ / 8 * ‖z₁ - z₁_0‖ ≤ ‖∇ Φw z₁‖ :=
            fun z₁ hz₁ ↦ by
              have h := hgrad_lb_W z₁ hz₁
              rw [show (c₀ / 2) / 4 = c₀ / 8 by ring] at h
              exact h
          have hres := hCsp isOpen_ball (closedBall_subset_ball (by dsimp [rW]; linarith))
            z₁_0 hΦw_smooth hΦw_B hgrad_W' haw_smooth haw_supp haw_jet xN
          rwa [hW_dim, hexp_neg] at hres
        · rw [indicator_of_notMem hz₂]
          have hz₂_gt : r < ‖z₂‖ := by simpa [mem_closedBall_zero_iff] using hz₂
          have haw_zero : (fun z₁ : W ↦ a (z₂.1 + z₁.1)) = 0 := by
            ext z₁; by_contra hne
            exact (not_le_of_gt hz₂_gt) (hslice_mem (ha_supp (subset_tsupport a hne))).2
          dsimp [I_slice]; rw [haw_zero, oscillatoryPhaseIntegral_zero_amp, norm_zero]
      have hind_Wp : Integrable ((closedBall (0 : Wᗮ) r).indicator
          fun _ ↦ C_sp * (1 + |xN|) ^ (-s)) :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrableOn_const (isCompact_closedBall (0 : Wᗮ) r).measure_lt_top.ne)
      have hint_Wperp : ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤
          (C_sp * volWperp) * (1 + |xN|) ^ (-s) := by
        rw [hfubini]
        refine ((norm_integral_le_integral_norm I_slice).trans
          (integral_mono hslice_int hind_Wp hslice_bound)).trans_eq ?_
        rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul]
        dsimp [volWperp]; ring
      have hrpow_xN := rpow_neg_le_of_le_mul' hs0 hfreq_pos (by positivity : 0 < 2 * M₁ + 2)
        (by nlinarith [hM₁_pos, abs_nonneg xN] : 1 + ‖x'‖ + |xN| ≤ (2 * M₁ + 2) * (1 + |xN|))
      calc ‖graphOscillatoryIntegral ϕ a x' xN‖
          ≤ (C_sp * volWperp + 1) * ((2 * M₁ + 2) ^ s * (1 + ‖x'‖ + |xN|) ^ (-s)) :=
            (hint_Wperp.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans
              (mul_le_mul_of_nonneg_left hrpow_xN (by positivity))
        _ = C₃ * (1 + ‖x'‖ + |xN|) ^ (-s) := by dsimp [C₃]; ring
        _ ≤ (C₁ + C₂ + C₃) * (1 + ‖x'‖ + |xN|) ^ (-s) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end UniformGraphOscillatory

/-! ### Section 2: `TT*` Duality and Graph Fourier Restriction -/

section GraphRestriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact `TT*` duality identity** on `X = WithLp 2 (E × ℝ)`: for any measurable phase
`ϕ : E → ℝ`, nonnegative integrable weight `a : E → ℝ`, and integrable `f : X → ℂ`,
`∫ y : E, ‖𝓕 f (y, ϕ y)‖ ^ 2 * a y = Re ∫ x, conj (f x) * (graphFourierKernel ϕ a ⋆ f) x`. -/
theorem integral_norm_fourier_sq_mul_eq_re_integral_conv {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℝ} (ha : Integrable a volume) {f : WithLp 2 (E × ℝ) → ℂ} (hf : Integrable f volume) :
    ∫ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y =
      (∫ x : WithLp 2 (E × ℝ),
        starRingEnd ℂ (f x) *
          (graphFourierKernel ϕ (fun y ↦ (a y : ℂ)) ⋆[mul ℂ ℂ] f) x).re := by
  let X := WithLp 2 (E × ℝ)
  let aC : E → ℂ := fun y ↦ (a y : ℂ)
  have haC : Integrable aC volume := Complex.ofRealCLM.integrable_comp ha
  -- Express both sides via the triple Fubini integral on `E × X × X`.
  let G : E → X → X → ℂ := fun y x z ↦
    aC y * starRingEnd ℂ (f x) * f z *
      Complex.exp (Complex.I * ((2 * π * ⟪x - z, WithLp.toLp 2 (y, ϕ y)⟫_ℝ : ℝ) : ℂ))
  have hG_phase_cont : Measurable (fun p : E × X × X ↦
      Complex.exp (Complex.I *
        ((2 * π * ⟪p.2.1 - p.2.2, WithLp.toLp 2 (p.1, ϕ p.1)⟫_ℝ : ℝ) : ℂ))) := by
    have hmap : Measurable (fun p : E × X × X ↦
        (p.2.1 - p.2.2, WithLp.toLp 2 (p.1, ϕ p.1))) :=
      (measurable_fst.comp measurable_snd |>.sub (measurable_snd.comp measurable_snd)).prodMk
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.measurable.comp
          (measurable_fst.prodMk (hϕ.comp measurable_fst)))
    have hinner : Measurable (fun p : E × X × X ↦
        ⟪p.2.1 - p.2.2, WithLp.toLp 2 (p.1, ϕ p.1)⟫_ℝ) :=
      (continuous_fst.inner continuous_snd).measurable.comp hmap
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hinner)))
  have hG_int : Integrable (fun p : E × X × X ↦ G p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume)) := by
    have hdom : Integrable (fun p : E × X × X ↦ ‖aC p.1‖ * (‖f p.2.1‖ * ‖f p.2.2‖))
        (volume.prod (volume.prod volume)) :=
      haC.norm.mul_prod (hf.norm.mul_prod hf.norm)
    refine hdom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have h1 : AEStronglyMeasurable (fun p : E × X × X ↦ aC p.1)
          (volume.prod (volume.prod volume)) := haC.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun p : E × X × X ↦ starRingEnd ℂ (f p.2.1))
          (volume.prod (volume.prod volume)) :=
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable
          hf.aestronglyMeasurable).comp_fst.comp_snd
      have h3 : AEStronglyMeasurable (fun p : E × X × X ↦ f p.2.2)
          (volume.prod (volume.prod volume)) :=
        hf.aestronglyMeasurable.comp_snd.comp_snd
      exact ((h1.mul h2).mul h3).mul hG_phase_cont.aestronglyMeasurable
    · simp only [G, norm_mul, Complex.norm_conj]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc]
  -- LHS as real part of the `y`-outer integral of `G`.
  have hlhs_eq : ((∫ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y : ℝ) : ℂ) =
      ∫ y : E, ∫ q : X × X, G y q.1 q.2 := by
    have hlhs_int : Integrable (fun y : E ↦ ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y) volume := by
      refine (ha.norm.const_mul ((∫ x : X, ‖f x‖) ^ 2)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · have hfc : Continuous (𝓕 f) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ hf
        have hm : Measurable (fun y : E ↦ WithLp.toLp 2 (y, ϕ y)) :=
          (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.measurable.comp
            (measurable_id.prodMk hϕ)
        exact ((hfc.norm.pow 2).measurable.comp hm).aestronglyMeasurable.mul ha.aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _)
            (Real.norm_fourier_le_integral_norm f (WithLp.toLp 2 (y, ϕ y))) 2)
          (norm_nonneg (a y))
    change Complex.ofRealCLM (∫ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hlhs_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    let ξ : X := WithLp.toLp 2 (y, ϕ y)
    have hprod_val : (‖𝓕 f ξ‖ ^ 2 : ℂ) = starRingEnd ℂ (𝓕 f ξ) * 𝓕 f ξ := by
      rw [Complex.conj_mul']
    have hconj_f : starRingEnd ℂ (𝓕 f ξ) = ∫ x : X, starRingEnd ℂ (f x) *
        Complex.exp (((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      change Complex.conjCLE (𝓕 f ξ) = _
      rw [Real.fourier_eq', ← Complex.conjCLE.integral_comp_comm]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Complex.conjCLE_apply, smul_eq_mul, map_mul, ← Complex.exp_conj,
        Complex.conj_I, Complex.conj_ofReal]
      rw [mul_comm]; congr 2; push_cast; ring
    have hf_eq : 𝓕 f ξ = ∫ z : X, f z *
        Complex.exp (((-2 * π * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    change (((‖𝓕 f ξ‖ ^ 2 * a y : ℝ) : ℂ)) = ∫ q : X × X, G y q.1 q.2
    rw [Complex.ofReal_mul, Complex.ofReal_pow, hprod_val, hconj_f, hf_eq,
      ← integral_prod_mul (μ := volume) (ν := volume), mul_comm _ (a y : ℂ), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp only [G, aC, ξ]
    have hexp : Complex.exp (((2 * π * ⟪q.1, WithLp.toLp 2 (y, ϕ y)⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-2 * π * ⟪q.2, WithLp.toLp 2 (y, ϕ y)⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I *
          ((2 * π * ⟪q.1 - q.2, WithLp.toLp 2 (y, ϕ y)⟫_ℝ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [inner_sub_left]; push_cast; ring
    linear_combination (a y : ℂ) * starRingEnd ℂ (f q.1) * f q.2 * hexp
  -- Swap `y` and `q = (x, z)` via Fubini, then shift `z = x - t`.
  have hswap : ∫ y : E, ∫ q : X × X, G y q.1 q.2 =
      ∫ x : X, starRingEnd ℂ (f x) * (graphFourierKernel ϕ aC ⋆[mul ℂ ℂ] f) x := by
    rw [integral_integral_swap hG_int]
    have hsp : Integrable (fun q : X × X ↦ ∫ y : E, G y q.1 q.2) (volume.prod volume) :=
      hG_int.swap.integral_prod_left
    rw [show (∫ q : X × X, ∫ y : E, G y q.1 q.2) =
        ∫ x : X, ∫ z : X, ∫ y : E, G y x z from integral_prod _ hsp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    -- Evaluate `∫ z, ∫ y, G y x z = starRingEnd ℂ (f x) * (K ⋆ f) x`.
    have hinner : ∀ z : X, ∫ y : E, G y x z =
        starRingEnd ℂ (f x) * (graphFourierKernel ϕ aC (x - z) * f z) := fun z ↦ by
      have hfactor : (fun y : E ↦ G y x z) = fun y : E ↦
          (starRingEnd ℂ (f x) * f z) *
            (Complex.exp (Complex.I *
              ((2 * π * (⟪(x - z).fst, y⟫_ℝ + (x - z).snd * ϕ y) : ℝ) : ℂ)) * aC y) := by
        ext y
        have hi : ⟪x - z, WithLp.toLp 2 (y, ϕ y)⟫_ℝ =
            ⟪(x - z).fst, y⟫_ℝ + (x - z).snd * ϕ y := by
          rw [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
          dsimp only [WithLp.fst, WithLp.snd]; ring
        dsimp only [G]
        rw [hi]; ring
      rw [hfactor, integral_const_mul, ← graphFourierKernel_def ϕ aC (x - z)]
      ring
    simp_rw [hinner]
    rw [integral_const_mul]
    congr 1
    rw [convolution_def, ← (Measure.measurePreserving_sub_left volume x).integral_comp
      (measurableEmbedding_subLeft x)
      (fun t : X ↦ graphFourierKernel ϕ aC (x - t) * f t)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [mul_apply']
  have hre := congrArg Complex.re (hlhs_eq.trans hswap)
  simpa [aC] using hre

/-- **Uniform graph Fourier restriction theorem** on `WithLp 2 (E × ℝ)`: for `k ≥ 1`, `C₀ ≥ 0`,
`A₀ ≥ 0`, and `1 ≤ p ≤ steinTomasExponent k`, there exists `C > 0` (uniform over all measurable
phases `ϕ` and nonnegative integrable weights `a ≤ A₀` whose graph Fourier kernel satisfies the
`O((1 + 2π ‖x'‖ + 2π |x_N|)^{-k/2})` decay bound) such that for every integrable `f`,
`(∫⁻ y, ‖𝓕 f (y, ϕ y)‖ₑ ^ 2 * ENNReal.ofReal (a y)) ^ (1 / 2 : ℝ) ≤`
`ENNReal.ofReal C * eLpNorm f p`. -/
theorem exists_graph_fourierRestriction_le {k : ℕ} (hk : 1 ≤ k) {C₀ A₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ C > 0, ∀ {ϕ : E → ℝ} {a : E → ℝ}, Measurable ϕ → Integrable a volume →
      (∀ y, 0 ≤ a y) → (∀ y, a y ≤ A₀) →
      (∀ x : WithLp 2 (E × ℝ),
        ‖graphFourierKernel ϕ (fun y ↦ (a y : ℂ)) x‖ ≤
          C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2)) →
      ∀ {f : WithLp 2 (E × ℝ) → ℂ}, Integrable f volume →
        (∫⁻ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ₑ ^ 2 * ENNReal.ofReal (a y)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨M, hM_pos, hM⟩ := exists_eLpNorm_graphFourierKernel_conv_le (E := E) hk hC₀ hA₀ hp1 hpc
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, fun {ϕ a} hϕ ha ha0 haA hdecay {f} hf ↦ ?_⟩
  let X := WithLp 2 (E × ℝ)
  let aC : E → ℂ := fun y ↦ (a y : ℂ)
  have haC : Integrable aC volume := Complex.ofRealCLM.integrable_comp ha
  have haCA : ∀ y, ‖aC y‖ ≤ A₀ := fun y ↦ by
    rw [show ‖aC y‖ = |a y| from Complex.norm_real _, abs_of_nonneg (ha0 y)]; exact haA y
  let K : X → ℂ := graphFourierKernel ϕ aC
  have hconv_bd : eLpNorm (K ⋆[mul ℂ ℂ] f) p.conjExponent volume ≤
      ENNReal.ofReal M * eLpNorm f p volume := hM hϕ haC haCA hdecay hf
  have hK_bd : ∀ x : X, ‖K x‖ ≤ C₀ := fun x ↦
    (hdecay x).trans (mul_le_of_le_one_right hC₀ (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [show (0 : ℝ) ≤ 2 * π * ‖x.fst‖ by positivity,
        show (0 : ℝ) ≤ 2 * π * |x.snd| by positivity])
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)))
  have hK_cont : Continuous K := continuous_graphFourierKernel hϕ haC
  have hKf_bd : ∀ x : X, ‖(K ⋆[mul ℂ ℂ] f) x‖ ≤ C₀ * ∫ t : X, ‖f t‖ := fun x ↦ by
    rw [convolution_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t : X, ‖K t * f (x - t)‖
        ≤ ∫ t : X, C₀ * ‖f (x - t)‖ :=
          integral_mono (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
            (measurableEmbedding_subLeft x) |>.mpr hf.norm).const_mul C₀ |>.mono'
            (hK_cont.aestronglyMeasurable.mul
              (hf.aestronglyMeasurable.comp_measurePreserving
                (Measure.measurePreserving_sub_left volume x))).norm
            (ae_of_all _ fun t ↦ by
              rw [norm_norm, norm_mul]
              exact mul_le_mul_of_nonneg_right (hK_bd t) (norm_nonneg _)))
            (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
              (measurableEmbedding_subLeft x) |>.mpr hf.norm).const_mul C₀)
            (fun t ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK_bd t) (norm_nonneg _))
      _ = C₀ * ∫ t : X, ‖f t‖ := by
          rw [integral_const_mul, (Measure.measurePreserving_sub_left volume x).integral_comp
            (measurableEmbedding_subLeft x) (fun t : X ↦ ‖f t‖)]
  have hprod_int : Integrable (fun x : X ↦ starRingEnd ℂ (f x) * (K ⋆[mul ℂ ℂ] f) x) volume := by
    refine (hf.norm.mul_const (C₀ * ∫ t : X, ‖f t‖)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        (hK_cont.aestronglyMeasurable.convolution (mul ℂ ℂ) hf.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hKf_bd x) (norm_nonneg _)
  have hlhs_int : Integrable (fun y : E ↦ ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y) volume := by
    refine (ha.norm.const_mul ((∫ t : X, ‖f t‖) ^ 2)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · have hfc : Continuous (𝓕 f) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hf
      have hm : Measurable (fun y : E ↦ WithLp.toLp 2 (y, ϕ y)) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.measurable.comp
          (measurable_id.prodMk hϕ)
      exact ((hfc.norm.pow 2).measurable.comp hm).aestronglyMeasurable.mul ha.aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _)
          (Real.norm_fourier_le_integral_norm f (WithLp.toLp 2 (y, ϕ y))) 2)
        (norm_nonneg (a y))
  -- Step 1: Bound the squared `lintegral` via `TT*` duality + Hölder's inequality.
  have hsq_le : ∫⁻ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ₑ ^ 2 * ENNReal.ofReal (a y) ≤
      ENNReal.ofReal M * (eLpNorm f p volume) ^ 2 := by
    have hlhs_ofReal :
        ∫⁻ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ₑ ^ 2 * ENNReal.ofReal (a y) =
          ENNReal.ofReal (∫ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y) := by
      rw [ofReal_integral_eq_lintegral_ofReal hlhs_int
        (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (ha0 y))]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hre_le : ∫ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y ≤
        ∫ x : X, ‖starRingEnd ℂ (f x) * (K ⋆[mul ℂ ℂ] f) x‖ := by
      rw [integral_norm_fourier_sq_mul_eq_re_integral_conv hϕ ha hf]
      exact (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
    have hrhs_ofReal :
        ENNReal.ofReal (∫ x : X, ‖starRingEnd ℂ (f x) * (K ⋆[mul ℂ ℂ] f) x‖) =
          eLpNorm ((fun x : X ↦ starRingEnd ℂ (f x)) • (K ⋆[mul ℂ ℂ] f)) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm,
        ofReal_integral_eq_lintegral_ofReal hprod_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
      · refine lintegral_congr fun x ↦ ?_
        exact ofReal_norm (starRingEnd ℂ (f x) * (K ⋆[mul ℂ ℂ] f) x)
      · exact hprod_int.aestronglyMeasurable
    have hholder : eLpNorm ((fun x : X ↦ starRingEnd ℂ (f x)) • (K ⋆[mul ℂ ℂ] f)) 1 volume ≤
        eLpNorm (fun x : X ↦ starRingEnd ℂ (f x)) p volume *
          eLpNorm (K ⋆[mul ℂ ℂ] f) p.conjExponent volume :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos one_pos
        (hpqr := ⟨by simpa using (ENNReal.HolderConjugate.conjExponent hp1).inv_add_inv_eq_one⟩)
    have hconj_eLp : eLpNorm (fun x : X ↦ starRingEnd ℂ (f x)) p volume = eLpNorm f p volume :=
      eLpNorm_congr_norm_ae
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
        hf.aestronglyMeasurable (ae_of_all _ fun x ↦ Complex.norm_conj (f x))
    calc ∫⁻ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ₑ ^ 2 * ENNReal.ofReal (a y)
        = ENNReal.ofReal (∫ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ ^ 2 * a y) := hlhs_ofReal
      _ ≤ ENNReal.ofReal (∫ x : X, ‖starRingEnd ℂ (f x) * (K ⋆[mul ℂ ℂ] f) x‖) :=
          ENNReal.ofReal_le_ofReal hre_le
      _ = eLpNorm ((fun x : X ↦ starRingEnd ℂ (f x)) • (K ⋆[mul ℂ ℂ] f)) 1 volume := hrhs_ofReal
      _ ≤ eLpNorm f p volume * eLpNorm (K ⋆[mul ℂ ℂ] f) p.conjExponent volume := by
          rwa [hconj_eLp] at hholder
      _ ≤ eLpNorm f p volume * (ENNReal.ofReal M * eLpNorm f p volume) := by gcongr
      _ = ENNReal.ofReal M * (eLpNorm f p volume) ^ 2 := by rw [sq]; ring
  -- Step 2: Take the `(1 / 2)`-th power.
  calc (∫⁻ y : E, ‖𝓕 f (WithLp.toLp 2 (y, ϕ y))‖ₑ ^ 2 * ENNReal.ofReal (a y)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal M * (eLpNorm f p volume) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_le (by positivity)
    _ = (ENNReal.ofReal M) ^ (1 / 2 : ℝ) * ((eLpNorm f p volume) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt M) * eLpNorm f p volume := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM_pos.le (by positivity), ← Real.sqrt_eq_rpow,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- Isometric equivalence `WithLp 2 (E' × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)` sending
`(y, s) ↦ appendCoord y s`. -/
noncomputable def appendCoordLI {N : ℕ} (hN : 1 ≤ N) :
    WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)).trans
      (EuclideanSpace.appendCoordEquiv hN).toLinearEquiv
  norm_map' p := by
    have hsq : ‖EuclideanSpace.appendCoord (N := N) p.fst p.snd‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [Fin.sum_univ_castSucc]
      have hlast : EuclideanSpace.appendCoord (N := m + 1) p.fst p.snd (Fin.last m) = p.snd :=
        EuclideanSpace.appendCoord_apply_last (Nat.succ_pos m) p.fst p.snd
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖EuclideanSpace.appendCoord (N := m + 1) p.fst p.snd j.castSucc‖ ^ 2 =
        ‖p.fst j‖ ^ 2
      rw [EuclideanSpace.appendCoord_apply_of_lt p.fst p.snd j.castSucc j.isLt]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem appendCoordLI_apply {N : ℕ} (hN : 1 ≤ N)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)) :
    appendCoordLI hN p = EuclideanSpace.appendCoord (N := N) p.fst p.snd := rfl

/-- **Uniform rotated/translated Euclidean graph Fourier restriction**: given `N ≥ 2`, `k ≥ 1`,
`1 ≤ p ≤ steinTomasExponent k`, orthogonal `Q`, basepoint `ξ₀`, `r₀ > 0`, `Bϕ ≥ 0`, `c₀ > 0`, and
a `k`-dimensional subspace `W ≤ E'`, there exist `r ∈ (0, r₀)` and `C > 0` such that for every
phase `ϕ` satisfying the uniform `C^{k+2}` and rank-`k` Hessian hypotheses and every integrable
`f : EuclideanSpace ℝ (Fin N) → ℂ`, the `L²` Fourier restriction over `closedBall 0 (r / 2)` is
bounded by `C * eLpNorm f p volume`. -/
theorem exists_euclidean_graph_fourierRestriction_uniform {N : ℕ} (hN : 2 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k)
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ξ₀ : EuclideanSpace ℝ (Fin N)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin (N - 1))))
    (hW_dim : Module.finrank ℝ W = k) {r₀ Bϕ c₀ : ℝ} (hr₀ : 0 < r₀) (hBϕ : 0 ≤ Bϕ)
    (hc₀ : 0 < c₀) :
    ∃ r > 0, r < r₀ ∧ ∃ C > 0,
      ∀ (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ),
        ContDiffOn ℝ (k + 2 : ℕ) ϕ (ball 0 (2 * r₀)) →
        (∀ j ≤ k + 2, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) r₀,
          ‖iteratedFDeriv ℝ j ϕ y‖ ≤ Bϕ) →
        (∀ w : W, c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) 0 w)‖) →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
          (∫⁻ y in closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) (r / 2),
              ‖𝓕 f (ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y (ϕ y)))‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal C * eLpNorm f p volume := by
  have hN1 : 1 ≤ N := by omega
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  let X := WithLp 2 (E' × ℝ)
  obtain ⟨r, hr_pos, hr_lt, hstat⟩ :=
    exists_norm_graphOscillatoryIntegral_le_uniform W hk hW_dim hr₀ hBϕ hc₀
  let b : ContDiffBump (0 : E') := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let a : E' → ℝ := fun y ↦ b y
  let aC : E' → ℂ := fun y ↦ (a y : ℂ)
  have haC_smooth : ContDiff ℝ k aC :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff (n := k))
  have haC_supp : tsupport aC ⊆ closedBall (0 : E') r := by
    have h1 : tsupport aC ⊆ tsupport a :=
      tsupport_comp_subset (map_zero Complex.ofRealCLM) a
    exact h1.trans (by simp [a, b.tsupport_eq, b])
  have haC_cpt : HasCompactSupport aC :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
      ((subset_tsupport aC).trans haC_supp)
  obtain ⟨A₀, hA₀0, hA₀⟩ := haC_cpt.exists_bound_iteratedFDeriv_of_contDiff haC_smooth
  obtain ⟨C_dec, hCdec_pos, hCdec⟩ := hstat (A₀ + 1) (by positivity)
  obtain ⟨C, hC_pos, hC⟩ := exists_graph_fourierRestriction_le (E := E') hk hCdec_pos.le
    zero_le_one hp1 hpc
  refine ⟨r, hr_pos, hr_lt, C, hC_pos, fun ϕ hϕ hϕB hHess {f} hf ↦ ?_⟩
  have hdec_2pi : ∀ x : X, ‖graphFourierKernel ϕ aC x‖ ≤
      C_dec * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2) := fun x ↦ by
    have h0 := hCdec ϕ hϕ hϕB hHess aC haC_smooth haC_supp
      (fun j hj y ↦ (hA₀ j hj y).trans (by linarith)) ((2 * π) • x.fst) (2 * π * x.snd)
    have h1 : ‖(2 * π) • x.fst‖ = 2 * π * ‖x.fst‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : |2 * π * x.snd| = 2 * π * |x.snd| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [← h1, ← h2]
    exact h0
  -- Pull back `f` along the isometry `L := Q ∘ appendCoordLI` with frequency shift `-ξ₀`.
  let L : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := (appendCoordLI hN1).trans Q
  let g : X → ℂ := fun x ↦
    Complex.exp (((-2 * π * ⟪L x, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (L x)
  have hL_mp : MeasurePreserving L volume volume := L.measurePreserving
  have hfL_int : Integrable (fun x : X ↦ f (L x)) volume :=
    (hL_mp.integrable_comp_emb L.toHomeomorph.measurableEmbedding).mpr hf
  have hg_norm : ∀ x : X, ‖g x‖ = ‖f (L x)‖ := fun x ↦ by
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hg_int : Integrable g volume :=
    hfL_int.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (L.continuous.inner continuous_const))).mul
      continuous_const)).aestronglyMeasurable.mul hfL_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (hg_norm x).le)
  have hg_eLp : eLpNorm g p volume = eLpNorm f p volume := by
    calc eLpNorm g p volume
        = eLpNorm (fun x : X ↦ f (L x)) p volume :=
          eLpNorm_congr_norm_ae hg_int.aestronglyMeasurable hfL_int.aestronglyMeasurable
            (ae_of_all _ hg_norm)
      _ = eLpNorm f p volume :=
          eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hL_mp
  have hfourier_eq : ∀ y : E',
      𝓕 g (WithLp.toLp 2 (y, ϕ y)) =
        𝓕 f (ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y (ϕ y))) := fun y ↦ by
    rw [Real.fourier_eq', Real.fourier_eq',
      ← hL_mp.integral_comp L.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [g, smul_eq_mul]
    have hinner : ⟪L x, ξ₀ + L (WithLp.toLp 2 (y, ϕ y))⟫_ℝ =
        ⟪L x, ξ₀⟫_ℝ + ⟪x, WithLp.toLp 2 (y, ϕ y)⟫_ℝ := by
      rw [inner_add_right, L.inner_map_map]
    have hL_pt : L (WithLp.toLp 2 (y, ϕ y)) =
        Q (EuclideanSpace.appendCoord (N := N) y (ϕ y)) := rfl
    rw [← hL_pt, hinner]
    have hexp : Complex.exp (((-2 * π * ⟪x, WithLp.toLp 2 (y, ϕ y)⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-2 * π * ⟪L x, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-2 * π * (⟪L x, ξ₀⟫_ℝ + ⟪x, WithLp.toLp 2 (y, ϕ y)⟫_ℝ) : ℝ) : ℂ) *
          Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination f (L x) * hexp
  -- Restrict to `ϕ0` equal to `ϕ` on `ball 0 (2 * r₀)` and `0` outside, so `ϕ0` is globally
  -- measurable.
  let ϕ0 : E' → ℝ := (ball (0 : E') (2 * r₀)).indicator ϕ
  have hϕ0_meas : Measurable ϕ0 := by
    let U : Set E' := ball (0 : E') (2 * r₀)
    have hU : MeasurableSet U := isOpen_ball.measurableSet
    have hmeas_on : Measurable (U.domRestrict ϕ) :=
      (continuousOn_iff_continuous_domRestrict.mp hϕ.continuousOn).measurable
    intro t ht
    classical
    have hpre : ϕ0 ⁻¹' t =
        ((↑) '' (U.domRestrict ϕ ⁻¹' t)) ∪ if (0 : ℝ) ∈ t then Uᶜ else ∅ := by
      ext y
      by_cases hy : y ∈ U
      · have hy' : ‖y‖ < 2 * r₀ := by simpa [U, mem_ball_zero_iff] using hy
        by_cases h0 : (0 : ℝ) ∈ t <;> simp [ϕ0, U, hy, hy', h0]
      · have hy' : ¬ ‖y‖ < 2 * r₀ := by simpa [U, mem_ball_zero_iff] using hy
        by_cases h0 : (0 : ℝ) ∈ t <;> simp [ϕ0, U, hy, hy', h0]
    rw [hpre]
    refine ((MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr (hmeas_on ht)).union ?_
    split_ifs
    · exact hU.compl
    · exact MeasurableSet.empty
  have hϕ0_eq : ∀ y ∈ closedBall (0 : E') r, ϕ0 y = ϕ y := fun y hy ↦
    indicator_of_mem (closedBall_subset_ball (by linarith) hy) ϕ
  have hker_eq : graphFourierKernel ϕ0 aC = graphFourierKernel ϕ aC := by
    ext x
    rw [graphFourierKernel_def, graphFourierKernel_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : E') r
    · rw [hϕ0_eq y hy]
    · have ha0 : aC y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (haC_supp h))
      simp [ha0]
  have ha_int : Integrable a volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hrest := hC hϕ0_meas ha_int (fun y ↦ b.nonneg) (fun y ↦ b.le_one)
    (fun x ↦ hker_eq.symm ▸ hdec_2pi x) hg_int
  rw [hg_eLp] at hrest
  refine (ENNReal.rpow_le_rpow ?_ (by positivity)).trans hrest
  have hsub : closedBall (0 : E') (r / 2) ⊆ closedBall (0 : E') r :=
    closedBall_subset_closedBall (by linarith)
  calc ∫⁻ y in closedBall (0 : E') (r / 2),
          ‖𝓕 f (ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y (ϕ y)))‖ₑ ^ 2
      = ∫⁻ y in closedBall (0 : E') (r / 2),
          ‖𝓕 g (WithLp.toLp 2 (y, ϕ0 y))‖ₑ ^ 2 * ENNReal.ofReal (a y) := by
        refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun y hy ↦ ?_
        have h1 : a y = 1 := b.one_of_mem_closedBall (by simpa [b] using hy)
        rw [h1, ENNReal.ofReal_one, mul_one, hϕ0_eq y (hsub hy), hfourier_eq y]
    _ ≤ ∫⁻ y : E', ‖𝓕 g (WithLp.toLp 2 (y, ϕ0 y))‖ₑ ^ 2 * ENNReal.ofReal (a y) :=
        setLIntegral_le_lintegral _ _

end GraphRestriction


end Microlocal
