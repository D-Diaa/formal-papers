module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Canard Fast-Nullcline Local Root and Surrogate Quadratic Jet

This module constructs the local $C^3$ fast-nullcline root $\varphi(x, (\lambda, \varepsilon))$
near a nondegenerate folded singularity of a planar slow-fast system in Krupa--Szmolyan normal
form, establishes its singular $\varepsilon = 0$ $C^3$ parabolic factorization
$\varphi(x, (0, 0)) = x^2 \psi(x)$, and derives the third-order $x$-jet and parameter-shift
expansion of the $C^2$ surrogate shooting defect $\tilde{f}(x, (\lambda, \varepsilon))$ under $C^3$
regularity alone.

## Main declarations

* `Dynamics.exists_canardNullclineLocalRoot_and_surrogateJet`: existence of the local $C^3$
  fast-nullcline root $\varphi$ with $|\varphi(x, (\lambda, \varepsilon))| \le C_0(x^2 +
  |\varepsilon|)$, uniform transverse derivative bounds along vertical segments, and quadratic
  Taylor expansion of the $C^2$ surrogate defect $\tilde{f}$.
* `Dynamics.canardNullclineLocalRoot_parabola_witness`: exact specialization to the canonical
  normal form ($h_1 = h_2 = h_4 = h_5 = 1$, $h_3 = h_6 = 0$), verifying $\varphi(x, (\lambda,
  \varepsilon)) = x^2$ and $\tilde{f}(x, (\lambda, \varepsilon)) = 2 \lambda$.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology

/-! ### Private norm, Taylor, and local IFT helpers -/

section Helpers

private lemma mem_closedBall_prod3 {δ x lam ε : ℝ}
    (hx : x ∈ Icc (-δ) δ) (hl : lam ∈ Icc (-δ) δ) (he : ε ∈ Icc (-δ) δ) :
    (x, (lam, ε)) ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr hx) (max_le (abs_le.mpr hl) (abs_le.mpr he))

private lemma mem_ball_prod3_of_lt {δ δ₀ x lam ε : ℝ} (hδ : δ < δ₀)
    (hx : x ∈ Icc (-δ) δ) (hl : lam ∈ Icc (-δ) δ) (he : ε ∈ Icc (-δ) δ) :
    (x, (lam, ε)) ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀ :=
  Metric.closedBall_subset_ball hδ (mem_closedBall_prod3 hx hl he)

private lemma mul_mem_Icc_symm {t a δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a ∈ Icc (-δ) δ) :
    t * a ∈ Icc (-δ) δ := by
  rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_nonneg ht0]
  exact (mul_le_of_le_one_left (abs_nonneg a) ht1).trans (abs_le.mpr ha)

private lemma norm_prod3_le_sum (x lam ε : ℝ) :
    ‖(x, (lam, ε))‖ ≤ |x| + |lam| + |ε| := by
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by linarith [abs_nonneg lam, abs_nonneg ε])
    (max_le (by linarith [abs_nonneg x, abs_nonneg ε]) (by linarith [abs_nonneg x, abs_nonneg lam]))

private lemma norm_prod4_le_sum (x y lam ε : ℝ) :
    ‖((x, y), (lam, ε))‖ ≤ |x| + |y| + |lam| + |ε| := by
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le
    (max_le (by linarith [abs_nonneg y, abs_nonneg lam, abs_nonneg ε])
      (by linarith [abs_nonneg x, abs_nonneg lam, abs_nonneg ε]))
    (max_le (by linarith [abs_nonneg x, abs_nonneg y, abs_nonneg ε])
      (by linarith [abs_nonneg x, abs_nonneg y, abs_nonneg lam]))

private lemma diffAt_of_cdOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} {n : WithTop ℕ∞} {x : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt hn

private lemma contDiffOn_fderiv_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (m : WithTop ℕ∞)
    {n : WithTop ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fderiv ℝ f) U :=
  fun x hx ↦ (((hf x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right hmn).contDiffWithinAt

private lemma contDiffOn_fderiv_apply_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E}
    (m : WithTop ℕ∞) {n : WithTop ℕ∞} (v : E) (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun x ↦ fderiv ℝ f x v) U :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn
    (contDiffOn_fderiv_of_isOpen m hU hf hmn)

private lemma exists_lip_and_sup_on_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {n : WithTop ℕ∞} {r : ℝ} (hr : 0 < r)
    (hn : n ≠ 0) (hf : ContDiffOn ℝ n f (Metric.closedBall 0 r)) :
    ∃ L ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
      (∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
        ‖f x - f y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall (0 : E) r, ‖f x‖ ≤ B) := by
  obtain ⟨K, hK⟩ :=
    hf.exists_lipschitzOnWith hn (convex_closedBall 0 r) (isCompact_closedBall 0 r)
  have hlip : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
      ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    simpa [dist_eq_norm] using hK.dist_le_mul x hx y hy
  refine ⟨(K : ℝ), K.coe_nonneg, ‖f 0‖ + (K : ℝ) * r, by positivity, hlip, fun x hx ↦ ?_⟩
  have h0 : (0 : E) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
  have hl := hlip x hx 0 h0
  rw [sub_zero] at hl
  have hnx : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have htri := norm_sub_norm_le (f x) (f 0)
  have hKr : (K : ℝ) * ‖x‖ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hnx K.coe_nonneg
  linarith


private lemma c2_taylor1d_bound {δ δ₀ : ℝ} (hδ_pos : 0 < δ) (hδ : δ < δ₀)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo (-δ₀) δ₀)) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc (-δ) δ,
      |f x - (f 0 + deriv f 0 * x)| ≤ C * x ^ 2 := by
  have hsub : Icc (-δ) δ ⊆ Ioo (-δ₀) δ₀ := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdf : ContDiffOn ℝ 1 (deriv f) (Ioo (-δ₀) δ₀) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨K, hK⟩ := (hdf.mono hsub).exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-δ) δ) isCompact_Icc
  refine ⟨(K : ℝ), K.coe_nonneg, fun x hx ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun t ↦ f (t * x) - t * (deriv f 0 * x)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((deriv f (t * x) - deriv f 0) * x) (Icc 0 1) t := by
    intro t ht
    have htx : t * x ∈ Icc (-δ) δ := mul_mem_Icc_symm ht.1 ht.2 hx
    have hdf_at := diffAt_of_cdOn isOpen_Ioo hf (by norm_num) (hsub htx)
    have h_inner : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have h1 : HasDerivAt (fun s : ℝ ↦ f (s * x)) (deriv f (t * x) * x) t :=
      (hdf_at.hasDerivAt.scomp t h_inner).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have h2 : HasDerivAt (fun s : ℝ ↦ s * (deriv f 0 * x)) (deriv f 0 * x) t := by
      simpa using (hasDerivAt_id t).mul_const (deriv f 0 * x)
    exact ((h1.fun_sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hg_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(deriv f (t * x) - deriv f 0) * x‖ ≤ (K : ℝ) * x ^ 2 := by
    intro t ht
    have htx : t * x ∈ Icc (-δ) δ := mul_mem_Icc_symm ht.1 (le_of_lt ht.2) hx
    have hlip : |deriv f (t * x) - deriv f 0| ≤ (K : ℝ) * |t * x| := by
      simpa [Real.dist_eq] using hK.dist_le_mul (t * x) htx 0 h0_mem
    have htx_abs : |t * x| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg x) (le_of_lt ht.2)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |deriv f (t * x) - deriv f 0| * |x| ≤ ((K : ℝ) * |x|) * |x| :=
        mul_le_mul_of_nonneg_right
          (hlip.trans (mul_le_mul_of_nonneg_left htx_abs K.coe_nonneg)) (abs_nonneg x)
      _ = (K : ℝ) * x ^ 2 := by rw [mul_assoc, ← sq_abs, sq]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound
  have hval : g 1 - g 0 = f x - (f 0 + deriv f 0 * x) := by
    simp [g]
    ring
  rwa [Real.norm_eq_abs, hval] at hmvt

private lemma c2_param_shift_bound {δ δ₀ : ℝ} (hδ_pos : 0 < δ) (hδ : δ < δ₀)
    {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F (Metric.ball 0 δ₀)) :
    let b₁ := deriv (fun s ↦ F (0, (s, 0))) 0
    let b₂ := deriv (fun s ↦ F (0, (0, s))) 0
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      |F (x, (lam, ε)) - F (x, (0, 0)) - (b₁ * lam + b₂ * ε)| ≤
        C * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2) := by
  intro b₁ b₂
  have hsub : Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ ⊆ Metric.ball 0 δ₀ :=
    Metric.closedBall_subset_ball hδ
  have hdF := contDiffOn_fderiv_of_isOpen 1 Metric.isOpen_ball hF (by norm_num)
  obtain ⟨K, hK_nn, _, _, hK, _⟩ :=
    exists_lip_and_sup_on_closedBall hδ_pos one_ne_zero (hdF.mono hsub)
  have hF_diff0 := diffAt_of_cdOn Metric.isOpen_ball hF (by norm_num)
    (Metric.mem_ball_self (lt_trans hδ_pos hδ))
  have hb₁ : fderiv ℝ F 0 (0, (1, 0)) = b₁ :=
    ((hF_diff0.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 0).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)))).deriv).symm
  have hb₂ : fderiv ℝ F 0 (0, (0, 1)) = b₂ :=
    ((hF_diff0.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 0).prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)))).deriv).symm
  refine ⟨2 * K, by positivity, fun x hx lam hl ε he ↦ ?_⟩
  have hlin : fderiv ℝ F 0 (0, (lam, ε)) = b₁ * lam + b₂ * ε := by
    have hsp : ((0 : ℝ), (lam, ε)) =
        lam • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + ε • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext
      · simp
      · simp
      · simp
    rw [hsp, map_add, map_smul, map_smul, hb₁, hb₂, smul_eq_mul, smul_eq_mul]
    ring
  let g : ℝ → ℝ := fun t ↦ F (x, (t * lam, t * ε)) - t * (b₁ * lam + b₂ * ε)
  have h0_cb : (0 : ℝ × (ℝ × ℝ)) ∈ Metric.closedBall 0 δ := Metric.mem_closedBall_self hδ_pos.le
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      ((fderiv ℝ F (x, (t * lam, t * ε)) - fderiv ℝ F 0) (0, (lam, ε))) (Icc 0 1) t := by
    intro t ht
    have hpt_b := mem_ball_prod3_of_lt hδ hx
      (mul_mem_Icc_symm ht.1 ht.2 hl) (mul_mem_Icc_symm ht.1 ht.2 he)
    have hF_d := diffAt_of_cdOn Metric.isOpen_ball hF (by norm_num) hpt_b
    have hdl : HasDerivAt (fun s : ℝ ↦ s * lam) lam t := by
      simpa using (hasDerivAt_id t).mul_const lam
    have hde : HasDerivAt (fun s : ℝ ↦ s * ε) ε t := by
      simpa using (hasDerivAt_id t).mul_const ε
    have h1 := hF_d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hdl.prodMk hde))
    have h2 : HasDerivAt (fun s : ℝ ↦ s * (b₁ * lam + b₂ * ε)) (b₁ * lam + b₂ * ε) t := by
      simpa using (hasDerivAt_id t).mul_const (b₁ * lam + b₂ * ε)
    rw [FunLike.coe_sub, Pi.sub_apply, hlin]
    exact (h1.fun_sub h2).hasDerivWithinAt
  have hg_bound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(fderiv ℝ F (x, (t * lam, t * ε)) - fderiv ℝ F 0) (0, (lam, ε))‖ ≤
        (2 * K) * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2) := by
    intro t ht
    have hpt_cb := mem_closedBall_prod3 hx
      (mul_mem_Icc_symm ht.1 (le_of_lt ht.2) hl) (mul_mem_Icc_symm ht.1 (le_of_lt ht.2) he)
    have hlip := hK (x, (t * lam, t * ε)) hpt_cb 0 h0_cb
    rw [sub_zero] at hlip
    have hn1 : ‖(x, (t * lam, t * ε))‖ ≤ |x| + |lam| + |ε| := by
      have hb := norm_prod3_le_sum x (t * lam) (t * ε)
      have htl : |t * lam| ≤ |lam| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg lam) (le_of_lt ht.2)
      have hte : |t * ε| ≤ |ε| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg ε) (le_of_lt ht.2)
      linarith
    have hn2 : ‖((0 : ℝ), (lam, ε))‖ ≤ |lam| + |ε| := by
      have hb := norm_prod3_le_sum 0 lam ε
      simp only [abs_zero, zero_add] at hb
      exact hb
    have hquad : (|x| + |lam| + |ε|) * (|lam| + |ε|) ≤
        2 * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2) := by
      nlinarith [sq_nonneg (|lam| - |ε|), sq_abs lam, sq_abs ε,
        abs_nonneg x, abs_nonneg lam, abs_nonneg ε]
    calc
      ‖(fderiv ℝ F (x, (t * lam, t * ε)) - fderiv ℝ F 0) (0, (lam, ε))‖ ≤
          (K * ‖(x, (t * lam, t * ε))‖) * ‖((0 : ℝ), (lam, ε))‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
      _ ≤ (K * (|x| + |lam| + |ε|)) * (|lam| + |ε|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn1 hK_nn) hn2 (norm_nonneg _)
          (mul_nonneg hK_nn (by positivity))
      _ = K * ((|x| + |lam| + |ε|) * (|lam| + |ε|)) := by ring
      _ ≤ (2 * K) * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hquad hK_nn
        linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound
  have hval : g 1 - g 0 = F (x, (lam, ε)) - F (x, (0, 0)) - (b₁ * lam + b₂ * ε) := by
    simp [g]
    ring
  rwa [Real.norm_eq_abs, hval] at hmvt

/-! ### Fast-nullcline field, local IFT root, and divided-difference structure -/

private noncomputable def nullclineField
    (h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  -p.1.2 * h₁ p + p.1.1 ^ 2 * h₂ p + p.2.2 * h₃ p

private noncomputable def slowNumerator
    (h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.1.1 * h₄ p - p.2.1 * h₅ p + p.1.2 * h₆ p

private noncomputable def nullclineGy
    (h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  -fderiv ℝ (nullclineField h₁ h₂ h₃) p ((0, 1), (0, 0))


private lemma contDiffOn_nullclineField
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω) :
    ContDiffOn ℝ 3 (nullclineField h₁ h₂ h₃) Ω := by
  have hpx : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) Ω :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hpy : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) Ω :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hpe : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) Ω :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  exact ((hpy.neg.mul hh₁).add ((hpx.pow 2).mul hh₂)).add (hpe.mul hh₃)

private lemma contDiffOn_slowNumerator
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hh₄ : ContDiffOn ℝ 3 h₄ Ω) (hh₅ : ContDiffOn ℝ 3 h₅ Ω) (hh₆ : ContDiffOn ℝ 3 h₆ Ω) :
    ContDiffOn ℝ 3 (slowNumerator h₄ h₅ h₆) Ω := by
  have hpx : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) Ω :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hpy : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) Ω :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hpl : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) Ω :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  exact ((hpx.mul hh₄).sub (hpl.mul hh₅)).add (hpy.mul hh₆)

private lemma hasFDerivAt_nullclineField_zero
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hΩ : IsOpen Ω) (h0 : ((0, 0), (0, 0)) ∈ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hh₁0 : h₁ ((0, 0), (0, 0)) = 1) (hh₃0 : h₃ ((0, 0), (0, 0)) = 0) :
    HasFDerivAt (nullclineField h₁ h₂ h₃)
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))))
      ((0, 0), (0, 0)) := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (0, 0))
  have hd₁ := diffAt_of_cdOn hΩ hh₁ (by norm_num) h0
  have hd₂ := diffAt_of_cdOn hΩ hh₂ (by norm_num) h0
  have hd₃ := diffAt_of_cdOn hΩ hh₃ (by norm_num) h0
  let πx : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let πy : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let πε : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have ht₁ : HasFDerivAt (fun p ↦ -p.1.2 * h₁ p) (-πy) p₀ := by
    have hm := (πy.hasFDerivAt.fun_neg).fun_mul hd₁.hasFDerivAt
    simpa [p₀, πy, hh₁0] using hm
  have ht₂ : HasFDerivAt (fun p ↦ p.1.1 ^ 2 * h₂ p) (0 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ) p₀ := by
    have hsq : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1 ^ 2)
        (0 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ) p₀ := by
      have hm := (πx.hasFDerivAt (x := p₀)).fun_mul (πx.hasFDerivAt (x := p₀))
      have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1 ^ 2) = (fun p ↦ πx p * πx p) :=
        funext fun p ↦ sq p.1.1
      rw [heq]
      simpa [p₀, πx] using hm
    simpa [p₀] using hsq.fun_mul hd₂.hasFDerivAt
  have ht₃ : HasFDerivAt (fun p ↦ p.2.2 * h₃ p) (0 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ) p₀ := by
    simpa [p₀, πε, hh₃0] using πε.hasFDerivAt.fun_mul hd₃.hasFDerivAt
  exact ((ht₁.fun_add ht₂).fun_add ht₃).congr_fderiv (by simp [πy])

private lemma exists_nullcline_local_root
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hΩ : IsOpen Ω) (h0 : ((0, 0), (0, 0)) ∈ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hh₁0 : h₁ ((0, 0), (0, 0)) = 1) (hh₂0 : h₂ ((0, 0), (0, 0)) = 1)
    (hh₃0 : h₃ ((0, 0), (0, 0)) = 0) :
    let a₂ : ℝ := deriv (fun x ↦ h₁ ((x, 0), (0, 0))) 0
    let a₃ : ℝ := deriv (fun x ↦ h₂ ((x, 0), (0, 0))) 0
    ∃ ρΩ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ φ : ℝ × (ℝ × ℝ) → ℝ, ∃ ψ : ℝ → ℝ,
      Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ ⊆ Ω ∧
      φ (0, (0, 0)) = 0 ∧
      HasFDerivAt φ (0 : ℝ × (ℝ × ℝ) →L[ℝ] ℝ) (0, (0, 0)) ∧
      ContDiffOn ℝ 3 φ (Metric.ball 0 δ₀) ∧
      ψ 0 = 1 ∧
      deriv ψ 0 = a₃ - a₂ ∧
      ContDiffOn ℝ 3 ψ (Ioo (-δ₀) δ₀) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
        nullclineField h₁ h₂ h₃ ((q.1, φ q), q.2) = 0 ∧
        1 / 2 ≤ h₁ ((q.1, φ q), q.2) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ ∧
          3 / 4 ≤ nullclineGy h₁ h₂ h₃ ((q.1, φ q - s * q.2.2), q.2) ∧
          nullclineGy h₁ h₂ h₃ ((q.1, φ q - s * q.2.2), q.2) ≤ 5 / 4) ∧
      (∀ x ∈ Ioo (-δ₀) δ₀, φ (x, (0, 0)) = x ^ 2 * ψ x) := by
  intro a₂ a₃
  let G := nullclineField h₁ h₂ h₃
  let G_y := nullclineGy h₁ h₂ h₃
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (0, 0))
  have hp₀_zero : p₀ = 0 := rfl
  have h0' : p₀ ∈ Ω := h0
  obtain ⟨rΩ, hrΩ_pos, hrΩ_sub⟩ := Metric.isOpen_iff.mp hΩ p₀ h0'
  let ρΩ : ℝ := rΩ / 2
  have hρΩ_pos : 0 < ρΩ := half_pos hrΩ_pos
  have hρΩ_sub : Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ ⊆ Ω :=
    hp₀_zero ▸ (Metric.closedBall_subset_ball (half_lt_self hrΩ_pos)).trans hrΩ_sub
  have hG_cd : ContDiffOn ℝ 3 G Ω := contDiffOn_nullclineField hh₁ hh₂ hh₃
  have hGy_cd : ContDiffOn ℝ 2 G_y Ω :=
    (contDiffOn_fderiv_apply_of_isOpen 2 ((0, 1), (0, 0)) hΩ hG_cd (by norm_num)).neg
  have hG_fd0 := hasFDerivAt_nullclineField_zero hΩ h0 hh₁ hh₂ hh₃ hh₁0 hh₃0
  have hGy0 : G_y p₀ = 1 := by simp [G_y, nullclineGy, p₀, hG_fd0.fderiv]
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ ((p.1.1, G p), p.2)
  have hΨ0 : Ψ p₀ = p₀ := by simp [Ψ, G, nullclineField, p₀, hh₃0]
  have hΨ_cd0 : ContDiffAt ℝ 3 Ψ p₀ :=
    (((contDiff_fst.comp contDiff_fst).contDiffAt).prodMk
      ((hG_cd p₀ h0').contDiffAt (hΩ.mem_nhds h0'))).prodMk contDiff_snd.contDiffAt
  let L₀ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let e₀ : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ContinuousLinearEquiv.equivOfInverse L₀ L₀
      (fun ⟨⟨dx, dy⟩, ⟨dl, de⟩⟩ ↦ by simp [L₀])
      (fun ⟨⟨dx, dy⟩, ⟨dl, de⟩⟩ ↦ by simp [L₀])
  have hΨ_fd0 : HasFDerivAt Ψ (e₀ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) p₀ :=
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt).prodMk hG_fd0).prodMk
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
  have h3_ne : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hΨ_strict := hΨ_cd0.hasStrictFDerivAt hΨ_fd0 h3_ne
  let Ψ_inv := hΨ_strict.localInverse
  have hΨ_inv_cd0 : ContDiffAt ℝ 3 Ψ_inv p₀ := by
    have hc : ContDiffAt ℝ 3 Ψ_inv (Ψ p₀) := hΨ_cd0.to_localInverse hΨ_fd0 h3_ne
    rwa [hΨ0] at hc
  have hΨ_inv0 : Ψ_inv p₀ = p₀ := by
    have hi : Ψ_inv (Ψ p₀) = p₀ := hΨ_strict.localInverse_apply_image
    rwa [hΨ0] at hi
  have hΨ_inv_fd0 : HasFDerivAt Ψ_inv (e₀.symm : _ →L[ℝ] _) p₀ := by
    have hf := hΨ_strict.to_localInverse.hasFDerivAt
    rwa [hΨ0] at hf
  let ι₃ : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod 0).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₂ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let φ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ π₂ (Ψ_inv (ι₃ q))
  have hι₃0 : ι₃ 0 = p₀ := by simp [ι₃, p₀, Prod.ext_iff]
  have hφ0 : φ (0, (0, 0)) = 0 := by
    change π₂ (Ψ_inv (ι₃ 0)) = 0
    simp [hι₃0, hΨ_inv0, p₀, π₂]
  have hφ_cd0 : ContDiffAt ℝ 3 φ 0 := by
    have hcd_ι : ContDiffAt ℝ 3 Ψ_inv (ι₃ 0) := by rwa [hι₃0]
    have hc1 : ContDiffAt ℝ 3 (Ψ_inv ∘ ι₃) 0 :=
      hcd_ι.comp (0 : ℝ × (ℝ × ℝ)) (ι₃.contDiff.contDiffAt (x := 0))
    exact (π₂.contDiff.contDiffAt (x := Ψ_inv (ι₃ 0))).comp (0 : ℝ × (ℝ × ℝ)) hc1
  have hφ_fd0 : HasFDerivAt φ (0 : ℝ × (ℝ × ℝ) →L[ℝ] ℝ) (0, (0, 0)) := by
    have hfd_ι : HasFDerivAt Ψ_inv (e₀.symm : _ →L[ℝ] _) (ι₃ 0) := by rwa [hι₃0]
    have h1 : HasFDerivAt (fun q ↦ Ψ_inv (ι₃ q)) ((e₀.symm : _ →L[ℝ] _).comp ι₃) 0 :=
      hfd_ι.comp (0 : ℝ × (ℝ × ℝ)) ι₃.hasFDerivAt
    have hcomp := π₂.hasFDerivAt.comp (0 : ℝ × (ℝ × ℝ)) h1
    have hzero : π₂.comp ((e₀.symm : _ →L[ℝ] _).comp ι₃) = 0 :=
      ContinuousLinearMap.ext fun ⟨dx, ⟨dl, de⟩⟩ ↦ by simp [π₂, e₀, L₀, ι₃]
    rw [hzero] at hcomp
    exact hcomp
  let emb₂ : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ ((p.1, p.1 ^ 2 * p.2), (0, 0))
  have hemb₂_01 : emb₂ (0, 1) = p₀ := by simp [emb₂, p₀]
  have hemb₂_cd : ContDiff ℝ 3 emb₂ :=
    (contDiff_fst.prodMk ((contDiff_fst.pow 2).mul contDiff_snd)).prodMk contDiff_const
  let jx : ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ((ContinuousLinearMap.id ℝ ℝ).prod 0).prod 0
  have hemb₂_fd : HasFDerivAt emb₂ (jx.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 1) := by
    let π₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 1) := by
      have hm := (π₁.hasFDerivAt (x := (0, 1))).fun_mul (π₁.hasFDerivAt (x := (0, 1)))
      have heq : (fun p : ℝ × ℝ ↦ p.1 ^ 2) = (fun p ↦ π₁ p * π₁ p) := funext fun p ↦ sq p.1
      rw [heq]
      simpa [π₁] using hm
    have hsqw : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 1) := by
      simpa using hsq.fun_mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hprod := ((π₁.hasFDerivAt.prodMk hsqw).prodMk
      (hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))))
    exact hprod.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dw⟩ ↦ by simp [jx, π₁])
  have hjx_d : HasDerivAt (fun x : ℝ ↦ ((x, (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))) ((1, 0), (0, 0)) 0 :=
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)).prodMk (hasDerivAt_const 0 (0, 0))
  have ha₂_eq : fderiv ℝ h₁ p₀ ((1, 0), (0, 0)) = a₂ :=
    (((diffAt_of_cdOn hΩ hh₁ (by norm_num) h0').hasFDerivAt.comp_hasDerivAt 0 hjx_d).deriv).symm
  have ha₃_eq : fderiv ℝ h₂ p₀ ((1, 0), (0, 0)) = a₃ :=
    (((diffAt_of_cdOn hΩ hh₂ (by norm_num) h0').hasFDerivAt.comp_hasDerivAt 0 hjx_d).deriv).symm
  let Fψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2 * h₁ (emb₂ p) + h₂ (emb₂ p))
  have hFψ0 : Fψ (0, 1) = (0, 0) := by simp [Fψ, hemb₂_01, p₀, hh₁0, hh₂0]
  have hFψ_cd : ContDiffAt ℝ 3 Fψ (0, 1) := by
    have h₁_at : ContDiffAt ℝ 3 h₁ (emb₂ (0, 1)) :=
      hemb₂_01.symm ▸ (hh₁ p₀ h0').contDiffAt (hΩ.mem_nhds h0')
    have h₂_at : ContDiffAt ℝ 3 h₂ (emb₂ (0, 1)) :=
      hemb₂_01.symm ▸ (hh₂ p₀ h0').contDiffAt (hΩ.mem_nhds h0')
    exact contDiffAt_fst.prodMk
      ((contDiffAt_snd.neg.mul (h₁_at.comp (0, 1) hemb₂_cd.contDiffAt)).add
        (h₂_at.comp (0, 1) hemb₂_cd.contDiffAt))
  let Lψ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((a₃ - a₂) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLψ_inv : ∀ p : ℝ × ℝ, Lψ (Lψ p) = p := fun ⟨dx, dw⟩ ↦ by simp [Lψ]
  let eψ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse Lψ Lψ hLψ_inv hLψ_inv
  have hFψ_fd : HasFDerivAt Fψ (eψ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 1) := by
    have hjx_eq : ∀ dx : ℝ, jx dx = dx • (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) :=
      fun dx ↦ by simp [jx, Prod.ext_iff]
    have hd₁ : HasFDerivAt h₁ (fderiv ℝ h₁ p₀) (emb₂ (0, 1)) := by
      rw [hemb₂_01]
      exact (diffAt_of_cdOn hΩ hh₁ (by norm_num) h0').hasFDerivAt
    have hd₂ : HasFDerivAt h₂ (fderiv ℝ h₂ p₀) (emb₂ (0, 1)) := by
      rw [hemb₂_01]
      exact (diffAt_of_cdOn hΩ hh₂ (by norm_num) h0').hasFDerivAt
    have hc₁ : HasFDerivAt (fun p ↦ h₁ (emb₂ p)) (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) :=
      (hd₁.comp (0, 1) hemb₂_fd).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dw⟩ ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_apply]
        rw [hjx_eq dx, map_smul, ha₂_eq, smul_eq_mul, smul_eq_mul]
        ring)
    have hc₂ : HasFDerivAt (fun p ↦ h₂ (emb₂ p)) (a₃ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) :=
      (hd₂.comp (0, 1) hemb₂_fd).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dw⟩ ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_apply]
        rw [hjx_eq dx, map_smul, ha₃_eq, smul_eq_mul, smul_eq_mul]
        ring)
    have hgψ : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 * h₁ (emb₂ p) + h₂ (emb₂ p))
        ((a₃ - a₂) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := by
      refine ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_neg).fun_mul hc₁).fun_add
        hc₂).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dw⟩ ↦ ?_)
      simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', hemb₂_01, p₀, hh₁0, smul_eq_mul]
      ring
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk hgψ
  have hFψ_strict := hFψ_cd.hasStrictFDerivAt hFψ_fd h3_ne
  let Fψ_inv := hFψ_strict.localInverse
  have hFψ_inv_cd : ContDiffAt ℝ 3 Fψ_inv (0, 0) := by
    have hc : ContDiffAt ℝ 3 Fψ_inv (Fψ (0, 1)) := hFψ_cd.to_localInverse hFψ_fd h3_ne
    rwa [hFψ0] at hc
  have hFψ_inv0 : Fψ_inv (0, 0) = (0, 1) := by
    have hi : Fψ_inv (Fψ (0, 1)) = (0, 1) := hFψ_strict.localInverse_apply_image
    rwa [hFψ0] at hi
  have hFψ_inv_fd : HasFDerivAt Fψ_inv (eψ.symm : _ →L[ℝ] _) (0, 0) := by
    have hf := hFψ_strict.to_localInverse.hasFDerivAt
    rwa [hFψ0] at hf
  let ψ : ℝ → ℝ := fun x ↦ (Fψ_inv (x, 0)).2
  have hψ0 : ψ 0 = 1 := by simp [ψ, hFψ_inv0]
  have hψ_cd0 : ContDiffAt ℝ 3 ψ 0 := by
    have hc_emb : ContDiffAt ℝ 3 (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (contDiff_snd.contDiffAt (x := Fψ_inv (0, 0))).comp (0 : ℝ)
      (hFψ_inv_cd.comp (f := fun x : ℝ ↦ (x, (0 : ℝ))) (0 : ℝ) hc_emb)
  have hψ_deriv0 : deriv ψ 0 = a₃ - a₂ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hFψ_inv_fd.comp_hasDerivAt (f := fun x : ℝ ↦ (x, (0 : ℝ))) 0 h1)
    exact h2.deriv.trans (by simp [eψ, Lψ])
  have hGy_cont0 := ((hGy_cd p₀ h0').contDiffAt (hΩ.mem_nhds h0')).continuousAt
  have hh₁_cont0 := ((hh₁ p₀ h0').contDiffAt (hΩ.mem_nhds h0')).continuousAt
  have hev_p : ∀ᶠ p in 𝓝 p₀,
      3 / 4 ≤ G_y p ∧ G_y p ≤ 5 / 4 ∧ 1 / 2 ≤ h₁ p ∧ Ψ_inv (Ψ p) = p := by
    have hGy_in : G_y p₀ ∈ Ioo (3 / 4 : ℝ) (5 / 4) := by
      rw [hGy0]
      exact ⟨by norm_num, by norm_num⟩
    have hh₁_in : h₁ p₀ ∈ Ioi (1 / 2 : ℝ) := by
      rw [show h₁ p₀ = 1 from hh₁0]
      norm_num
    filter_upwards [hGy_cont0.eventually (isOpen_Ioo.mem_nhds hGy_in),
      hh₁_cont0.eventually (isOpen_Ioi.mem_nhds hh₁_in),
      hΨ_strict.eventually_left_inverse] with p hp1 hp2 hp3
    exact ⟨le_of_lt hp1.1, le_of_lt hp1.2, le_of_lt hp2, hp3⟩
  obtain ⟨ρ₁', hρ₁'_pos, hρ₁'_sub⟩ := Metric.mem_nhds_iff.mp hev_p
  let ρ₁ : ℝ := min ρΩ ρ₁'
  have hρ₁_pos : 0 < ρ₁ := lt_min hρΩ_pos hρ₁'_pos
  have hev_q : ∀ᶠ q in 𝓝 (0 : ℝ × (ℝ × ℝ)),
      ContDiffAt ℝ 3 φ q ∧ Ψ (Ψ_inv (ι₃ q)) = ι₃ q ∧ |φ q| < ρ₁ / 3 := by
    have hr : ∀ᶠ r in 𝓝 (ι₃ 0), Ψ (Ψ_inv r) = r := by
      rw [hι₃0, ← hΨ0]
      exact hΨ_strict.eventually_right_inverse
    have hm : Ioo (-(ρ₁ / 3)) (ρ₁ / 3) ∈ 𝓝 (φ 0) := by
      rw [show φ 0 = 0 from hφ0]
      exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [hφ_cd0.eventually (by simp), ι₃.continuous.continuousAt.eventually hr,
      hφ_cd0.continuousAt.eventually hm] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, abs_lt.mpr hq3⟩
  obtain ⟨δq, hδq_pos, hδq⟩ := Metric.mem_nhds_iff.mp hev_q
  have hev_x : ∀ᶠ x in 𝓝 (0 : ℝ),
      ContDiffAt ℝ 3 ψ x ∧ Fψ (Fψ_inv (x, 0)) = (x, 0) ∧
      ((x, x ^ 2 * ψ x), (0, 0)) ∈ Metric.ball p₀ ρ₁ := by
    have hr : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), Fψ (Fψ_inv p) = p := by
      rw [← hFψ0]
      exact hFψ_strict.eventually_right_inverse
    have hc : ContinuousAt (fun x : ℝ ↦ ((x, x ^ 2 * ψ x), ((0 : ℝ), (0 : ℝ)))) 0 :=
      (continuousAt_id.prodMk ((continuousAt_id.pow 2).mul hψ_cd0.continuousAt)).prodMk
        continuousAt_const
    have hm : Metric.ball p₀ ρ₁ ∈ 𝓝 (((0 : ℝ), (0 : ℝ) ^ 2 * ψ 0), ((0 : ℝ), (0 : ℝ))) := by
      simpa [p₀] using Metric.ball_mem_nhds p₀ hρ₁_pos
    filter_upwards [hψ_cd0.eventually (by simp),
      ((continuous_id.prodMk continuous_const).continuousAt (x := 0)).eventually hr,
      hc.eventually hm] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  obtain ⟨δx, hδx_pos, hδx⟩ := Metric.mem_nhds_iff.mp hev_x
  let δ₀ : ℝ := min (ρ₁ / 3) (min δq δx)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (lt_min hδq_pos hδx_pos)
  refine ⟨ρΩ, hρΩ_pos, δ₀, hδ₀_pos, φ, ψ, hρΩ_sub, hφ0, hφ_fd0, ?_, hψ0, hψ_deriv0, ?_, ?_, ?_⟩
  · exact fun q hq ↦ (hδq (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hq)).1.contDiffWithinAt
  · intro x hx
    have hle : δ₀ ≤ δx := (min_le_right _ _).trans (min_le_right _ _)
    have hx_b : x ∈ Metric.ball (0 : ℝ) δx := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hδx hx_b).1.contDiffWithinAt
  · intro q hq
    obtain ⟨_, hΨ_eq, hφ_lt⟩ :=
      hδq (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq)
    have hq_norm : ‖q‖ < ρ₁ / 3 := (mem_ball_zero_iff.mp hq).trans_le (min_le_left _ _)
    have hx_eq : (Ψ_inv (ι₃ q)).1.1 = q.1 := congrArg (fun p ↦ p.1.1) hΨ_eq
    have h2_eq : (Ψ_inv (ι₃ q)).2 = q.2 := congrArg Prod.snd hΨ_eq
    have hy_eq : (Ψ_inv (ι₃ q)).1.2 = φ q := rfl
    have hinv_eq : Ψ_inv (ι₃ q) = ((q.1, φ q), q.2) := Prod.ext (Prod.ext hx_eq hy_eq) h2_eq
    have hG_zero : G ((q.1, φ q), q.2) = 0 := by
      have hg : G (Ψ_inv (ι₃ q)) = 0 := congrArg (fun p ↦ p.1.2) hΨ_eq
      rwa [hinv_eq] at hg
    have h_in_ball : ∀ s ∈ Icc (0 : ℝ) 1, ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.ball p₀ ρ₁ := by
      intro s hs
      rw [hp₀_zero, mem_ball_zero_iff]
      have hqx_le : |q.1| ≤ ‖q‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact le_max_left _ _
      have hq2_le : ‖q.2‖ ≤ ‖q‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _
      have hqe_le : |q.2.2| ≤ ‖q.2‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact le_max_right _ _
      have hqx : |q.1| < ρ₁ / 3 := hqx_le.trans_lt hq_norm
      have hq2 : ‖q.2‖ < ρ₁ / 3 := hq2_le.trans_lt hq_norm
      have hqe : |q.2.2| < ρ₁ / 3 := hqe_le.trans_lt hq2
      have hs_le : |s * q.2.2| ≤ |q.2.2| := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hs.2
      have hsy : |φ q - s * q.2.2| < ρ₁ := by linarith [abs_sub (φ q) (s * q.2.2)]
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt (max_lt (hqx.trans (by linarith)) hsy) (hq2.trans (by linarith))
    have h0_b : ((q.1, φ q), q.2) ∈ Metric.ball p₀ ρ₁ := by
      have hb := h_in_ball 0 ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul, sub_zero] at hb
    refine ⟨hG_zero, (hρ₁'_sub (Metric.ball_subset_ball (min_le_right _ _) h0_b)).2.2.1,
      fun s hs ↦ ?_⟩
    have hs_b := h_in_ball s hs
    have hs_pr := hρ₁'_sub (Metric.ball_subset_ball (min_le_right _ _) hs_b)
    exact ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hs_b),
      hs_pr.1, hs_pr.2.1⟩
  · intro x hx
    have hle : δ₀ ≤ δx := (min_le_right _ _).trans (min_le_right _ _)
    have hx_b : x ∈ Metric.ball (0 : ℝ) δx := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨_, hFψ_eq, hp_ball⟩ := hδx hx_b
    rcases hpair : Fψ_inv (x, 0) with ⟨x', w'⟩
    have hw' : w' = ψ x := by simp [ψ, hpair]
    have hx' : x' = x := congrArg Prod.fst (hpair ▸ hFψ_eq)
    have hroot : -ψ x * h₁ ((x, x ^ 2 * ψ x), (0, 0)) + h₂ ((x, x ^ 2 * ψ x), (0, 0)) = 0 := by
      rw [hpair, hx', hw'] at hFψ_eq
      simpa [Fψ, emb₂] using congrArg Prod.snd hFψ_eq
    have hG_x : G ((x, x ^ 2 * ψ x), (0, 0)) = 0 := by
      calc
        G ((x, x ^ 2 * ψ x), (0, 0)) =
            x ^ 2 * (-ψ x * h₁ ((x, x ^ 2 * ψ x), (0, 0)) + h₂ ((x, x ^ 2 * ψ x), (0, 0))) := by
          simp [G, nullclineField]
          ring
        _ = 0 := by rw [hroot, mul_zero]
    have hΨ_x : Ψ ((x, x ^ 2 * ψ x), (0, 0)) = ι₃ (x, (0, 0)) := by simp [Ψ, ι₃, hG_x]
    have hleft := (hρ₁'_sub (Metric.ball_subset_ball (min_le_right _ _) hp_ball)).2.2.2
    rw [hΨ_x] at hleft
    exact congrArg π₂ hleft

private noncomputable def surrogateH0 (h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (φ : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * nullclineGy h₁ h₂ h₃ ((q.1, φ q), q.2)

private noncomputable def surrogateQhalf (h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (φ : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  slowNumerator h₄ h₅ h₆ ((q.1, φ q - q.2.2 / 2), q.2)

private noncomputable def surrogateDefect (h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (φ : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ φ q (1, (0, 0)) - surrogateQhalf h₄ h₅ h₆ φ q / surrogateH0 h₁ h₂ h₃ φ q

private lemma surrogate_slice_jet
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    {h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {ρΩ δ₀ δ C₀ : ℝ} {φ : ℝ × (ℝ × ℝ) → ℝ} {ψ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω)
    (hh₃ : ContDiffOn ℝ 3 h₃ Ω) (hh₄ : ContDiffOn ℝ 3 h₄ Ω) (hh₆ : ContDiffOn ℝ 3 h₆ Ω)
    (hh₁0 : h₁ ((0, 0), (0, 0)) = 1) (hh₄0 : h₄ ((0, 0), (0, 0)) = 1)
    (hρΩ_pos : 0 < ρΩ) (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀) (hC₀_pos : 0 < C₀)
    (hρΩ_sub : Metric.closedBall 0 ρΩ ⊆ Ω)
    (hφ_cd : ContDiffOn ℝ 3 φ (Metric.ball 0 δ₀))
    (hψ0 : ψ 0 = 1)
    (hψ_deriv0 : deriv ψ 0 =
      deriv (fun x ↦ h₂ ((x, 0), (0, 0))) 0 - deriv (fun x ↦ h₁ ((x, 0), (0, 0))) 0)
    (hψ_cd : ContDiffOn ℝ 3 ψ (Ioo (-δ₀) δ₀))
    (hφ_psi : ∀ x ∈ Ioo (-δ₀) δ₀, φ (x, (0, 0)) = x ^ 2 * ψ x)
    (hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hH₀_ge : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, 3 / 8 ≤ surrogateH0 h₁ h₂ h₃ φ q)
    (hφ_bound : ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      |φ (x, (lam, ε))| ≤ C₀ * (x ^ 2 + |ε|) ∧
        nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε))), (lam, ε)) = 0) :
    let a₂ : ℝ := deriv (fun x ↦ h₁ ((x, 0), (0, 0))) 0
    let a₃ : ℝ := deriv (fun x ↦ h₂ ((x, 0), (0, 0))) 0
    let a₄ : ℝ := deriv (fun x ↦ h₄ ((x, 0), (0, 0))) 0
    let a₅ : ℝ := h₆ ((0, 0), (0, 0))
    ∃ C_j1 ≥ (0 : ℝ), ∃ C_φx ≥ (0 : ℝ), ∀ x ∈ Icc (-δ) δ,
      |surrogateDefect h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) -
        (3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2| ≤ C_j1 * |x| ^ 3 ∧
      |fderiv ℝ φ (x, (0, 0)) (1, (0, 0)) - 2 * x| ≤ C_φx * x ^ 2 := by
  intro a₂ a₃ a₄ a₅
  let G := nullclineField h₁ h₂ h₃
  let G_y := nullclineGy h₁ h₂ h₃
  let Qraw := slowNumerator h₄ h₅ h₆
  let φ_x : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ φ q (1, (0, 0))
  let H₀ := surrogateH0 h₁ h₂ h₃ φ
  let Q_half := surrogateQhalf h₄ h₅ h₆ φ
  let f_tilde := surrogateDefect h₁ h₂ h₃ h₄ h₅ h₆ φ
  have hG_cd := contDiffOn_nullclineField hh₁ hh₂ hh₃
  have hGy_cd : ContDiffOn ℝ 2 G_y Ω :=
    (contDiffOn_fderiv_apply_of_isOpen 2 ((0, 1), (0, 0)) hΩ hG_cd (by norm_num)).neg
  obtain ⟨L_h₄, hLh₄_nn, _, _, hLip_h₄, _⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hh₄.mono hρΩ_sub)
  obtain ⟨L_h₆, hLh₆_nn, _, _, hLip_h₆, _⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hh₆.mono hρΩ_sub)
  obtain ⟨L_Gy, hLGy_nn, _, _, hLip_Gy, _⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hGy_cd.mono hρΩ_sub)
  have h0_cb4 : (0 : (ℝ × ℝ) × (ℝ × ℝ)) ∈ Metric.closedBall 0 ρΩ :=
    Metric.mem_closedBall_self hρΩ_pos.le
  have hφ_x_eq : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, deriv (fun s ↦ φ (s, q.2)) q.1 = φ_x q :=
    fun q hq ↦
      ((diffAt_of_cdOn Metric.isOpen_ball hφ_cd (by norm_num) hq).hasFDerivAt.comp_hasDerivAt
        q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hh₂y_cd := contDiffOn_fderiv_apply_of_isOpen 2 ((0, 1), (0, 0)) hΩ hh₂ (by norm_num)
  obtain ⟨_, _, M_h2y, hMh2y_nn, _, hSup_h2y⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hh₂y_cd.mono hρΩ_sub)
  have h_x0_cb : ∀ x ∈ Ioo (-δ₀) δ₀, ((x, (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∈
      Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ := by
    intro x hx
    have hq : (x, ((0 : ℝ), (0 : ℝ))) ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
      simp [Real.norm_eq_abs, abs_lt.mpr hx]
    have hcb := hφ_in (x, (0, 0)) hq 0 ⟨le_rfl, zero_le_one⟩
    rw [mem_closedBall_zero_iff] at hcb ⊢
    exact (by simp [Prod.norm_def, Real.norm_eq_abs, abs_nonneg] :
      ‖((x, (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))‖ ≤ _).trans hcb
  obtain ⟨C_ψ, hCψ_nn, hTay_ψ⟩ := c2_taylor1d_bound hδ_pos hδ_lt (hψ_cd.of_le (by norm_num))
  have hsub_x : Icc (-δ) δ ⊆ Ioo (-δ₀) δ₀ := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdψ_cd : ContDiffOn ℝ 1 (deriv ψ) (Ioo (-δ₀) δ₀) :=
    hψ_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨K_dψ, hKdψ⟩ :=
    (hdψ_cd.mono hsub_x).exists_lipschitzOnWith one_ne_zero (convex_Icc (-δ) δ) isCompact_Icc
  have hjx_cd : ContDiffOn ℝ 2 (fun x : ℝ ↦ ((x, (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))) (Ioo (-δ₀) δ₀) :=
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
  obtain ⟨C_h1x, hCh1x_nn, hTay_h1x⟩ := c2_taylor1d_bound hδ_pos hδ_lt
    ((hh₁.of_le (by norm_num)).comp hjx_cd fun x hx ↦ hρΩ_sub (h_x0_cb x hx))
  obtain ⟨C_h4x, hCh4x_nn, hTay_h4x⟩ := c2_taylor1d_bound hδ_pos hδ_lt
    ((hh₄.of_le (by norm_num)).comp hjx_cd fun x hx ↦ hρΩ_sub (h_x0_cb x hx))
  let C_k := L_Gy * C₀ + C_h1x + M_h2y
  have hCk_nn : 0 ≤ C_k := by positivity
  let C_φ3 := |a₃ - a₂| + C_ψ * δ
  have hCφ3_nn : 0 ≤ C_φ3 := by positivity
  let C_Q0 := L_h₄ * C₀ + C_h4x + C₀ * L_h₆ * (1 + C₀ * δ) + |a₅| * C_φ3
  have hCQ0_nn : 0 ≤ C_Q0 := by positivity
  let C_P := 2 + |2 * a₂ - 2 * a₄ - 2 * a₅| * δ
  have hCP_nn : 0 ≤ C_P := by positivity
  refine ⟨(2 * C_ψ + (K_dψ : ℝ)) +
      (4 / 3 : ℝ) * (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|), by positivity,
    3 * |a₃ - a₂| + (2 * C_ψ + (K_dψ : ℝ)) * δ, by positivity, fun x hx ↦ ?_⟩
  have hx_oo : x ∈ Ioo (-δ₀) δ₀ := hsub_x hx
  have h0_cc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hx_abs : |x| ≤ δ := abs_le.mpr hx
  have hq0_b := mem_ball_prod3_of_lt hδ_lt hx h0_cc h0_cc
  have hx3_eq : |x| * x ^ 2 = |x| ^ 3 := by
    rw [← sq_abs]
    ring
  have hx2_le : x ^ 2 ≤ δ * |x| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hx_abs (abs_nonneg x)
  have hφx0_val : φ_x (x, (0, 0)) = 2 * x * ψ x + x ^ 2 * deriv ψ x := by
    have hev : (fun s ↦ φ (s, (0, 0))) =ᶠ[𝓝 x] (fun s ↦ s ^ 2 * ψ s) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_oo) fun s hs ↦ hφ_psi s hs
    have hd_psi := diffAt_of_cdOn isOpen_Ioo hψ_cd (by norm_num) hx_oo
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    exact (hφ_x_eq (x, (0, 0)) hq0_b).symm.trans
      ((hd_sq.fun_mul hd_psi.hasDerivAt).congr_of_eventuallyEq hev).deriv
  have hφx0_jet : |φ_x (x, (0, 0)) - (2 * x + 3 * (a₃ - a₂) * x ^ 2)| ≤
      (2 * C_ψ + (K_dψ : ℝ)) * |x| ^ 3 := by
    have ht1 := hTay_ψ x hx
    rw [hψ0, hψ_deriv0] at ht1
    have ht2 : |deriv ψ x - (a₃ - a₂)| ≤ (K_dψ : ℝ) * |x| := by
      have hd := hKdψ.dist_le_mul x hx 0 h0_cc
      rwa [Real.dist_eq, Real.dist_eq, sub_zero, hψ_deriv0] at hd
    have hid : φ_x (x, (0, 0)) - (2 * x + 3 * (a₃ - a₂) * x ^ 2) =
        2 * x * (ψ x - (1 + (a₃ - a₂) * x)) + x ^ 2 * (deriv ψ x - (a₃ - a₂)) := by
      rw [hφx0_val]
      ring
    rw [hid]
    have htri := abs_add_le
      (2 * x * (ψ x - (1 + (a₃ - a₂) * x))) (x ^ 2 * (deriv ψ x - (a₃ - a₂)))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg x), mul_comm (x ^ 2) |deriv ψ x - (a₃ - a₂)|] at htri
    have hm1 : |x| * |ψ x - (1 + (a₃ - a₂) * x)| ≤ C_ψ * |x| ^ 3 := by
      calc
        |x| * |ψ x - (1 + (a₃ - a₂) * x)| ≤ |x| * (C_ψ * x ^ 2) :=
          mul_le_mul_of_nonneg_left ht1 (abs_nonneg x)
        _ = C_ψ * (|x| * x ^ 2) := by ring
        _ = C_ψ * |x| ^ 3 := by rw [hx3_eq]
    have hm2 : |deriv ψ x - (a₃ - a₂)| * x ^ 2 ≤ (K_dψ : ℝ) * |x| ^ 3 := by
      calc
        |deriv ψ x - (a₃ - a₂)| * x ^ 2 ≤ ((K_dψ : ℝ) * |x|) * x ^ 2 :=
          mul_le_mul_of_nonneg_right ht2 (sq_nonneg x)
        _ = (K_dψ : ℝ) * (|x| * x ^ 2) := by ring
        _ = (K_dψ : ℝ) * |x| ^ 3 := by rw [hx3_eq]
    linarith
  have hφ0_le : |φ (x, (0, 0))| ≤ C₀ * x ^ 2 := by
    simpa using (hφ_bound x hx 0 h0_cc 0 h0_cc).1
  have hp_xφ_cb := hφ_in (x, (0, 0)) hq0_b 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_mul, sub_zero] at hp_xφ_cb
  have hp_x0_cb := h_x0_cb x hx_oo
  have hGy_x0 : G_y ((x, 0), (0, 0)) =
      h₁ ((x, 0), (0, 0)) - x ^ 2 * fderiv ℝ h₂ ((x, 0), (0, 0)) ((0, 1), (0, 0)) := by
    have hp_Ω := hρΩ_sub hp_x0_cb
    have hpath : HasDerivAt (fun y : ℝ ↦ ((x, y), ((0 : ℝ), (0 : ℝ)))) ((0, 1), (0, 0)) 0 :=
      ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 (0, 0))
    have h_lhs := (diffAt_of_cdOn hΩ hG_cd (by norm_num) hp_Ω).hasFDerivAt.comp_hasDerivAt
      (f := fun y : ℝ ↦ ((x, y), ((0 : ℝ), (0 : ℝ)))) 0 hpath
    have ht1 := (((hasDerivAt_id (0 : ℝ)).fun_neg).fun_mul
      ((diffAt_of_cdOn hΩ hh₁ (by norm_num) hp_Ω).hasFDerivAt.comp_hasDerivAt
        (f := fun y : ℝ ↦ ((x, y), ((0 : ℝ), (0 : ℝ)))) 0 hpath)).congr_deriv
          (show (-1 : ℝ) * _ + (-(0 : ℝ)) * _ = -h₁ ((x, 0), (0, 0)) by
            dsimp only [Function.comp_apply]
            ring)
    have ht2 := (((diffAt_of_cdOn hΩ hh₂ (by norm_num) hp_Ω).hasFDerivAt.comp_hasDerivAt
      (f := fun y : ℝ ↦ ((x, y), ((0 : ℝ), (0 : ℝ)))) 0 hpath).const_mul (x ^ 2))
    have h_ev : (G ∘ fun y : ℝ ↦ ((x, y), ((0 : ℝ), (0 : ℝ)))) =ᶠ[𝓝 0]
        fun y : ℝ ↦ -id y * (h₁ ∘ fun y : ℝ ↦ ((x, y), ((0 : ℝ), (0 : ℝ)))) y +
          x ^ 2 * (h₂ ∘ fun y : ℝ ↦ ((x, y), ((0 : ℝ), (0 : ℝ)))) y :=
      Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Function.comp_apply, id_eq, G, nullclineField]
        ring
    have h_rhs := (ht1.fun_add ht2).congr_of_eventuallyEq h_ev
    have heq := h_lhs.unique h_rhs
    dsimp only [G_y, nullclineGy]
    linarith
  have hk0_jet : |2 * H₀ (x, (0, 0)) - (1 + a₂ * x)| ≤ C_k * x ^ 2 := by
    have h2H : 2 * H₀ (x, (0, 0)) = G_y ((x, φ (x, (0, 0))), (0, 0)) := by
      dsimp only [H₀, surrogateH0]
      ring
    have hlip := hLip_Gy _ hp_xφ_cb _ hp_x0_cb
    have hnd : ‖((x, φ (x, (0, 0))), ((0 : ℝ), (0 : ℝ))) - ((x, (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))‖ =
        |φ (x, (0, 0))| := by simp [Prod.norm_def, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, hnd] at hlip
    have hlip_b : |G_y ((x, φ (x, (0, 0))), (0, 0)) - G_y ((x, 0), (0, 0))| ≤
        L_Gy * C₀ * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hφ0_le hLGy_nn
      have hl' : |G_y ((x, φ (x, (0, 0))), (0, 0)) - G_y ((x, 0), (0, 0))| ≤
          L_Gy * |φ (x, (0, 0))| := hlip
      linarith
    have ht_h1 := hTay_h1x x hx
    dsimp only [Function.comp_apply] at ht_h1
    rw [hh₁0] at ht_h1
    change |h₁ ((x, 0), (0, 0)) - (1 + a₂ * x)| ≤ C_h1x * x ^ 2 at ht_h1
    have hb2y : |fderiv ℝ h₂ ((x, 0), (0, 0)) ((0, 1), (0, 0))| ≤ M_h2y := by
      simpa [Real.norm_eq_abs] using hSup_h2y _ hp_x0_cb
    have hx2_b : |x ^ 2 * fderiv ℝ h₂ ((x, 0), (0, 0)) ((0, 1), (0, 0))| ≤ M_h2y * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), mul_comm]
      exact mul_le_mul_of_nonneg_right hb2y (sq_nonneg x)
    rw [h2H, abs_le]
    obtain ⟨l1, u1⟩ := abs_le.mp hlip_b
    obtain ⟨l2, u2⟩ := abs_le.mp ht_h1
    obtain ⟨l3, u3⟩ := abs_le.mp hx2_b
    dsimp only [C_k]
    exact ⟨by linarith [hGy_x0], by linarith [hGy_x0]⟩
  have hφ0_diff : |φ (x, (0, 0)) - x ^ 2| ≤ C_φ3 * |x| ^ 3 := by
    have ht_ψ := hTay_ψ x hx
    rw [hψ0, hψ_deriv0] at ht_ψ
    have hpsi1 : |ψ x - 1| ≤ C_φ3 * |x| := by
      have htri := abs_add_le (ψ x - (1 + (a₃ - a₂) * x)) ((a₃ - a₂) * x)
      rw [show ψ x - 1 = (ψ x - (1 + (a₃ - a₂) * x)) + (a₃ - a₂) * x by ring]
      rw [abs_mul] at htri
      have hm := ht_ψ.trans (mul_le_mul_of_nonneg_left hx2_le hCψ_nn)
      dsimp only [C_φ3]
      linarith
    have hid : φ (x, (0, 0)) - x ^ 2 = x ^ 2 * (ψ x - 1) := by
      rw [hφ_psi x hx_oo]
      ring
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg x), mul_comm]
    calc
      |ψ x - 1| * x ^ 2 ≤ (C_φ3 * |x|) * x ^ 2 :=
        mul_le_mul_of_nonneg_right hpsi1 (sq_nonneg x)
      _ = C_φ3 * (|x| * x ^ 2) := by ring
      _ = C_φ3 * |x| ^ 3 := by rw [hx3_eq]
  have hQ0_jet : |Q_half (x, (0, 0)) - (x + (a₄ + a₅) * x ^ 2)| ≤ C_Q0 * |x| ^ 3 := by
    have hlip4 := hLip_h₄ _ hp_xφ_cb _ hp_x0_cb
    have hnd : ‖((x, φ (x, (0, 0))), ((0 : ℝ), (0 : ℝ))) - ((x, (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))‖ =
        |φ (x, (0, 0))| := by simp [Prod.norm_def, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, hnd] at hlip4
    have ht_h4 := hTay_h4x x hx
    dsimp only [Function.comp_apply] at ht_h4
    rw [hh₄0] at ht_h4
    change |h₄ ((x, 0), (0, 0)) - (1 + a₄ * x)| ≤ C_h4x * x ^ 2 at ht_h4
    have hlip6 := hLip_h₆ _ hp_xφ_cb 0 h0_cb4
    rw [sub_zero, Real.norm_eq_abs] at hlip6
    have hn_xφ : ‖((x, φ (x, (0, 0))), ((0 : ℝ), (0 : ℝ)))‖ ≤ (1 + C₀ * δ) * |x| := by
      have hn := norm_prod4_le_sum x (φ (x, (0, 0))) 0 0
      simp only [abs_zero, add_zero] at hn
      have hm := hφ0_le.trans (mul_le_mul_of_nonneg_left hx2_le hC₀_pos.le)
      linarith
    have hh6_d : |h₆ ((x, φ (x, (0, 0))), (0, 0)) - a₅| ≤ L_h₆ * (1 + C₀ * δ) * |x| := by
      change |h₆ ((x, φ (x, (0, 0))), (0, 0)) - h₆ 0| ≤ _
      linarith [hlip6.trans (mul_le_mul_of_nonneg_left hn_xφ hLh₆_nn)]
    have hta : |x * (h₄ ((x, φ (x, (0, 0))), (0, 0)) - h₄ ((x, 0), (0, 0)))| ≤
        L_h₄ * C₀ * |x| ^ 3 := by
      rw [abs_mul]
      have hb : |h₄ ((x, φ (x, (0, 0))), (0, 0)) - h₄ ((x, 0), (0, 0))| ≤ L_h₄ * C₀ * x ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hφ0_le hLh₄_nn
        have hl4' : |h₄ ((x, φ (x, (0, 0))), (0, 0)) - h₄ ((x, 0), (0, 0))| ≤
            L_h₄ * |φ (x, (0, 0))| := hlip4
        linarith
      calc
        |x| * |h₄ ((x, φ (x, (0, 0))), (0, 0)) - h₄ ((x, 0), (0, 0))| ≤
            |x| * (L_h₄ * C₀ * x ^ 2) := mul_le_mul_of_nonneg_left hb (abs_nonneg x)
        _ = L_h₄ * C₀ * (|x| * x ^ 2) := by ring
        _ = L_h₄ * C₀ * |x| ^ 3 := by rw [hx3_eq]
    have htb : |x * (h₄ ((x, 0), (0, 0)) - (1 + a₄ * x))| ≤ C_h4x * |x| ^ 3 := by
      rw [abs_mul]
      calc
        |x| * |h₄ ((x, 0), (0, 0)) - (1 + a₄ * x)| ≤ |x| * (C_h4x * x ^ 2) :=
          mul_le_mul_of_nonneg_left ht_h4 (abs_nonneg x)
        _ = C_h4x * (|x| * x ^ 2) := by ring
        _ = C_h4x * |x| ^ 3 := by rw [hx3_eq]
    have htc : |φ (x, (0, 0)) * (h₆ ((x, φ (x, (0, 0))), (0, 0)) - a₅)| ≤
        C₀ * L_h₆ * (1 + C₀ * δ) * |x| ^ 3 := by
      rw [abs_mul]
      calc
        |φ (x, (0, 0))| * |h₆ ((x, φ (x, (0, 0))), (0, 0)) - a₅| ≤
            (C₀ * x ^ 2) * (L_h₆ * (1 + C₀ * δ) * |x|) :=
          mul_le_mul hφ0_le hh6_d (abs_nonneg _) (by positivity)
        _ = C₀ * L_h₆ * (1 + C₀ * δ) * (|x| * x ^ 2) := by ring
        _ = C₀ * L_h₆ * (1 + C₀ * δ) * |x| ^ 3 := by rw [hx3_eq]
    have htd : |a₅ * (φ (x, (0, 0)) - x ^ 2)| ≤ |a₅| * C_φ3 * |x| ^ 3 := by
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left hφ0_diff (abs_nonneg a₅)]
    have hQh_eq : Q_half (x, (0, 0)) = x * h₄ ((x, φ (x, (0, 0))), (0, 0)) +
        φ (x, (0, 0)) * h₆ ((x, φ (x, (0, 0))), (0, 0)) := by
      dsimp only [Q_half, surrogateQhalf, slowNumerator]
      rw [zero_div, sub_zero]
      ring
    rw [hQh_eq, abs_le]
    obtain ⟨la, ua⟩ := abs_le.mp hta
    obtain ⟨lb, ub⟩ := abs_le.mp htb
    obtain ⟨lc, uc⟩ := abs_le.mp htc
    obtain ⟨ld, ud⟩ := abs_le.mp htd
    dsimp only [C_Q0]
    exact ⟨by linarith, by linarith⟩
  let P_x : ℝ := -2 * x + (2 * a₂ - 2 * a₄ - 2 * a₅) * x ^ 2
  have hP_le : |P_x| ≤ C_P * |x| := by
    rw [show P_x = x * (-2 + (2 * a₂ - 2 * a₄ - 2 * a₅) * x) by ring, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
    have htri := abs_add_le (-2 : ℝ) ((2 * a₂ - 2 * a₄ - 2 * a₅) * x)
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul] at htri
    have hm := mul_le_mul_of_nonneg_left hx_abs (abs_nonneg (2 * a₂ - 2 * a₄ - 2 * a₅))
    dsimp only [C_P]
    linarith
  have hquot_jet : |-Q_half (x, (0, 0)) / H₀ (x, (0, 0)) - P_x| ≤
      (4 / 3 : ℝ) * (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|) * |x| ^ 3 := by
    have hk_ge : (3 / 4 : ℝ) ≤ 2 * H₀ (x, (0, 0)) := by linarith [hH₀_ge (x, (0, 0)) hq0_b]
    have hk_pos : 0 < 2 * H₀ (x, (0, 0)) := by linarith
    have hrew : -Q_half (x, (0, 0)) / H₀ (x, (0, 0)) - P_x =
        (-2 * Q_half (x, (0, 0)) - P_x * (2 * H₀ (x, (0, 0)))) / (2 * H₀ (x, (0, 0))) := by
      field_simp [ne_of_gt (by linarith : 0 < H₀ (x, (0, 0)))]
    have hpk : |P_x * (2 * H₀ (x, (0, 0)) - (1 + a₂ * x))| ≤ C_P * C_k * |x| ^ 3 := by
      rw [abs_mul]
      calc
        |P_x| * |2 * H₀ (x, (0, 0)) - (1 + a₂ * x)| ≤ (C_P * |x|) * (C_k * x ^ 2) :=
          mul_le_mul hP_le hk0_jet (abs_nonneg _) (mul_nonneg hCP_nn (abs_nonneg x))
        _ = C_P * C_k * (|x| * x ^ 2) := by ring
        _ = C_P * C_k * |x| ^ 3 := by rw [hx3_eq]
    have hx3_cub : |(2 * a₂ * (a₂ - a₄ - a₅)) * x ^ 3| =
        |2 * a₂ * (a₂ - a₄ - a₅)| * |x| ^ 3 := by rw [abs_mul, abs_pow]
    have hnum_le : |-2 * Q_half (x, (0, 0)) - P_x * (2 * H₀ (x, (0, 0)))| ≤
        (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|) * |x| ^ 3 := by
      let A := Q_half (x, (0, 0)) - (x + (a₄ + a₅) * x ^ 2)
      let B := P_x * (2 * H₀ (x, (0, 0)) - (1 + a₂ * x))
      let D := (2 * a₂ * (a₂ - a₄ - a₅)) * x ^ 3
      have hid : -2 * Q_half (x, (0, 0)) - P_x * (2 * H₀ (x, (0, 0))) = (-2 * A - B) - D := by
        dsimp only [A, B, D, P_x]
        ring
      have hA2 : |-2 * A| ≤ 2 * (C_Q0 * |x| ^ 3) := by
        rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left hQ0_jet zero_le_two
      calc
        |-2 * Q_half (x, (0, 0)) - P_x * (2 * H₀ (x, (0, 0)))| = |(-2 * A - B) - D| := by
          rw [hid]
        _ ≤ |-2 * A - B| + |D| := abs_sub (-2 * A - B) D
        _ ≤ (|-2 * A| + |B|) + |D| := add_le_add (abs_sub (-2 * A) B) le_rfl
        _ ≤ (2 * (C_Q0 * |x| ^ 3) + C_P * C_k * |x| ^ 3) +
            |2 * a₂ * (a₂ - a₄ - a₅)| * |x| ^ 3 :=
          add_le_add (add_le_add hA2 hpk) (le_of_eq hx3_cub)
        _ = (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|) * |x| ^ 3 := by ring
    rw [hrew, abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
    have hCnum_nn : 0 ≤ 2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)| :=
      add_nonneg (add_nonneg (mul_nonneg zero_le_two hCQ0_nn) (mul_nonneg hCP_nn hCk_nn))
        (abs_nonneg _)
    have hprod_nn : 0 ≤ (4 / 3 : ℝ) * (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|) *
        |x| ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) hCnum_nn) (pow_nonneg (abs_nonneg x) 3)
    calc
      |-2 * Q_half (x, (0, 0)) - P_x * (2 * H₀ (x, (0, 0)))| ≤
          (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|) * |x| ^ 3 := hnum_le
      _ = ((4 / 3 : ℝ) * (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|) * |x| ^ 3) *
          (3 / 4) := by ring
      _ ≤ ((4 / 3 : ℝ) * (2 * C_Q0 + C_P * C_k + |2 * a₂ * (a₂ - a₄ - a₅)|) * |x| ^ 3) *
          (2 * H₀ (x, (0, 0))) := mul_le_mul_of_nonneg_left hk_ge hprod_nn
  refine ⟨?_, ?_⟩
  · have hft_split : f_tilde (x, (0, 0)) - (3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 =
        (φ_x (x, (0, 0)) - (2 * x + 3 * (a₃ - a₂) * x ^ 2)) +
        (-Q_half (x, (0, 0)) / H₀ (x, (0, 0)) - P_x) := by
      dsimp only [f_tilde, surrogateDefect, φ_x, Q_half, H₀, P_x]
      ring
    rw [hft_split]
    exact (abs_add_le _ _).trans ((add_le_add hφx0_jet hquot_jet).trans (le_of_eq (by ring)))
  · rw [show φ_x (x, (0, 0)) - 2 * x =
        (φ_x (x, (0, 0)) - (2 * x + 3 * (a₃ - a₂) * x ^ 2)) + 3 * (a₃ - a₂) * x ^ 2 by ring]
    have htri := abs_add_le
      (φ_x (x, (0, 0)) - (2 * x + 3 * (a₃ - a₂) * x ^ 2)) (3 * (a₃ - a₂) * x ^ 2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (sq_nonneg x)] at htri
    have hx3 : |x| ^ 3 ≤ δ * x ^ 2 := by
      rw [← hx3_eq]
      exact mul_le_mul_of_nonneg_right hx_abs (sq_nonneg x)
    have hm := hφx0_jet.trans (mul_le_mul_of_nonneg_left hx3 (by positivity))
    exact htri.trans ((add_le_add hm le_rfl).trans (le_of_eq (by ring)))

private lemma surrogate_param_shift_jet
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    {h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {ρΩ δ₀ δ C₀ : ℝ} {φ : ℝ × (ℝ × ℝ) → ℝ}
    (hΩ : IsOpen Ω) (h0 : ((0, 0), (0, 0)) ∈ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hh₅ : ContDiffOn ℝ 3 h₅ Ω) (hh₆ : ContDiffOn ℝ 3 h₆ Ω)
    (hh₁0 : h₁ ((0, 0), (0, 0)) = 1) (hh₃0 : h₃ ((0, 0), (0, 0)) = 0)
    (hh₅0 : h₅ ((0, 0), (0, 0)) = 1)
    (hδ₀_pos : 0 < δ₀) (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀)
    (hρΩ_sub : Metric.closedBall 0 ρΩ ⊆ Ω)
    (hφ0 : φ (0, (0, 0)) = 0)
    (hφ_fd0 : HasFDerivAt φ (0 : ℝ × (ℝ × ℝ) →L[ℝ] ℝ) (0, (0, 0)))
    (hφ_cd : ContDiffOn ℝ 3 φ (Metric.ball 0 δ₀))
    (hH₀_cd : ContDiffOn ℝ 2 (surrogateH0 h₁ h₂ h₃ φ) (Metric.ball 0 δ₀))
    (hftilde_cd : ContDiffOn ℝ 2 (surrogateDefect h₁ h₂ h₃ h₄ h₅ h₆ φ) (Metric.ball 0 δ₀))
    (hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hGy_ge_on : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
      3 / 4 ≤ nullclineGy h₁ h₂ h₃ ((q.1, φ q), q.2))
    (hφ_bound : ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      |φ (x, (lam, ε))| ≤ C₀ * (x ^ 2 + |ε|) ∧
        nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε))), (lam, ε)) = 0) :
    let a₁ : ℝ := deriv (fun x ↦ h₃ ((x, 0), (0, 0))) 0
    let a₅ : ℝ := h₆ ((0, 0), (0, 0))
    ∃ C_j2 ≥ (0 : ℝ), ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      |surrogateDefect h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, ε)) -
        surrogateDefect h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) - (2 * lam + (a₁ + a₅) * ε)| ≤
        C_j2 * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2) := by
  intro a₁ a₅
  let G := nullclineField h₁ h₂ h₃
  let G_y := nullclineGy h₁ h₂ h₃
  let φ_x : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ φ q (1, (0, 0))
  let H₀ := surrogateH0 h₁ h₂ h₃ φ
  let Q_half := surrogateQhalf h₄ h₅ h₆ φ
  let f_tilde := surrogateDefect h₁ h₂ h₃ h₄ h₅ h₆ φ
  have hG_cd := contDiffOn_nullclineField hh₁ hh₂ hh₃
  have hGy_cd : ContDiffOn ℝ 2 G_y Ω :=
    (contDiffOn_fderiv_apply_of_isOpen 2 ((0, 1), (0, 0)) hΩ hG_cd (by norm_num)).neg
  let h₁_x : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ fderiv ℝ h₁ p ((1, 0), (0, 0))
  let h₃_x : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ fderiv ℝ h₃ p ((1, 0), (0, 0))
  have h0_cc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hφx_0_formula : ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      φ_x (0, (lam, ε)) =
        (ε * h₃_x ((0, φ (0, (lam, ε))), (lam, ε)) -
          φ (0, (lam, ε)) * h₁_x ((0, φ (0, (lam, ε))), (lam, ε))) /
          G_y ((0, φ (0, (lam, ε))), (lam, ε)) := by
    intro lam hl ε he
    have hq_b := mem_ball_prod3_of_lt hδ_lt h0_cc hl he
    let y₀ := φ (0, (lam, ε))
    let p_0 : (ℝ × ℝ) × (ℝ × ℝ) := ((0, y₀), (lam, ε))
    have hcb := hφ_in (0, (lam, ε)) hq_b 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_mul, sub_zero] at hcb
    have hp_Ω : p_0 ∈ Ω := hρΩ_sub hcb
    have hGy_ge : 3 / 4 ≤ G_y p_0 := hGy_ge_on (0, (lam, ε)) hq_b
    have hev_G : (fun s ↦ G ((s, φ (s, (lam, ε))), (lam, ε))) =ᶠ[𝓝 0] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩] with s hs
      exact (hφ_bound s ⟨le_of_lt hs.1, le_of_lt hs.2⟩ lam hl ε he).2
    have hconst_le : HasDerivAt (fun _ : ℝ ↦ (lam, ε)) (0, 0) 0 :=
      (hasDerivAt_const 0 lam).prodMk (hasDerivAt_const 0 ε)
    have hd_φs :=
      (diffAt_of_cdOn Metric.isOpen_ball hφ_cd (by norm_num) hq_b).hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ ↦ (s, (lam, ε))) 0 ((hasDerivAt_id 0).prodMk hconst_le)
    have hdG := diffAt_of_cdOn hΩ hG_cd (by norm_num) hp_Ω
    have ht_G := hdG.hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ ((s, φ (s, (lam, ε))), (lam, ε))) 0
      (((hasDerivAt_id 0).prodMk hd_φs).prodMk hconst_le)
    have hfd0 : fderiv ℝ G p_0 ((1, φ_x (0, (lam, ε))), (0, 0)) = 0 :=
      ht_G.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_G)
    have hsp : (((1 : ℝ), φ_x (0, (lam, ε))), ((0 : ℝ), (0 : ℝ))) =
        (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) +
        φ_x (0, (lam, ε)) • (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))) := by simp
    rw [hsp, map_add, map_smul, smul_eq_mul] at hfd0
    have hpx : HasDerivAt (fun s : ℝ ↦ ((s, y₀), (lam, ε))) ((1, 0), (0, 0)) 0 :=
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y₀)).prodMk hconst_le
    have ht1 := (((diffAt_of_cdOn hΩ hh₁ (by norm_num) hp_Ω).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ ((s, y₀), (lam, ε))) 0 hpx).const_mul (-y₀))
    have hsq0 := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).congr_deriv (show _ = (0 : ℝ) by norm_num)
    have ht2 := (hsq0.fun_mul
      ((diffAt_of_cdOn hΩ hh₂ (by norm_num) hp_Ω).hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ ↦ ((s, y₀), (lam, ε))) 0 hpx)).congr_deriv (show _ = (0 : ℝ) by
          change (0 : ℝ) * _ + (0 : ℝ) ^ 2 * _ = 0
          rw [zero_mul, zero_pow two_ne_zero, zero_mul, add_zero])
    have ht3 := (((diffAt_of_cdOn hΩ hh₃ (by norm_num) hp_Ω).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ ((s, y₀), (lam, ε))) 0 hpx).const_mul ε)
    have hGx : fderiv ℝ G p_0 ((1, 0), (0, 0)) = ε * h₃_x p_0 - y₀ * h₁_x p_0 := by
      have hlhs := hdG.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((s, y₀), (lam, ε))) 0 hpx
      have hev_r : (G ∘ fun s : ℝ ↦ ((s, y₀), (lam, ε))) =ᶠ[𝓝 0]
          fun s : ℝ ↦ -y₀ * (h₁ ∘ fun s : ℝ ↦ ((s, y₀), (lam, ε))) s +
            (id s ^ 2 * (h₂ ∘ fun s : ℝ ↦ ((s, y₀), (lam, ε))) s) +
            ε * (h₃ ∘ fun s : ℝ ↦ ((s, y₀), (lam, ε))) s :=
        Filter.Eventually.of_forall fun _ ↦ rfl
      have hrhs := (((ht1.fun_add ht2).fun_add ht3)).congr_of_eventuallyEq hev_r
      have hu := hlhs.unique hrhs
      dsimp only [h₁_x, h₃_x] at hu ⊢
      linarith
    have hGy_def : fderiv ℝ G p_0 ((0, 1), (0, 0)) = -G_y p_0 := by
      dsimp only [G, G_y, nullclineGy]
      rw [neg_neg]
    rw [hGx, hGy_def] at hfd0
    rw [eq_div_iff (by linarith : G_y p_0 ≠ 0)]
    linarith
  have hG_fd0 := hasFDerivAt_nullclineField_zero hΩ h0 hh₁ hh₂ hh₃ hh₁0 hh₃0
  have hGy0 : nullclineGy h₁ h₂ h₃ ((0, 0), (0, 0)) = 1 := by
    simp [nullclineGy, hG_fd0.fderiv]
  have hGy0' : G_y ((0, 0), (0, 0)) = 1 := hGy0
  have hH0_0 : surrogateH0 h₁ h₂ h₃ φ (0, (0, 0)) = 1 / 2 := by
    dsimp only [surrogateH0]
    rw [hφ0, hGy0, mul_one]
  have h00b : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ Metric.ball 0 δ₀ := Metric.mem_ball_self hδ₀_pos
  have hderiv_lam0 : deriv (fun lam ↦ f_tilde (0, (lam, 0))) 0 = 2 := by
    have hev : (fun lam ↦ f_tilde (0, (lam, 0))) =ᶠ[𝓝 0]
        fun lam : ℝ ↦ id lam * ((h₅ ∘ fun lam : ℝ ↦ (((0 : ℝ), (0 : ℝ)), (lam, (0 : ℝ)))) lam /
          (H₀ ∘ fun lam : ℝ ↦ ((0 : ℝ), (lam, (0 : ℝ)))) lam) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩] with lam hlam
      have hl_cc : lam ∈ Icc (-δ) δ := ⟨le_of_lt hlam.1, le_of_lt hlam.2⟩
      have hφ_l0 : φ (0, (lam, 0)) = 0 := by
        have hb := (hφ_bound 0 h0_cc lam hl_cc 0 h0_cc).1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero, add_zero,
          mul_zero, abs_nonpos_iff] at hb
        exact hb
      have hφx_l0 := hφx_0_formula lam hl_cc 0 h0_cc
      rw [hφ_l0, zero_mul, zero_mul, sub_zero, zero_div] at hφx_l0
      dsimp only [Function.comp_apply, id_eq, f_tilde, surrogateDefect, Q_half, surrogateQhalf,
        slowNumerator]
      change φ_x (0, (lam, 0)) - _ / H₀ (0, (lam, 0)) = _
      rw [hφx_l0, hφ_l0, zero_div, sub_zero]
      ring
    have hpath_l : HasDerivAt (fun lam : ℝ ↦ (((0 : ℝ), (0 : ℝ)), (lam, (0 : ℝ))))
        ((0, 0), (1, 0)) 0 :=
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))).prodMk
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ)))
    have hpath_l3 : HasDerivAt (fun lam : ℝ ↦ ((0 : ℝ), (lam, (0 : ℝ)))) (0, (1, 0)) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ)))
    have hd5 := (diffAt_of_cdOn hΩ hh₅ (by norm_num) h0).hasFDerivAt.comp_hasDerivAt
      (f := fun lam : ℝ ↦ (((0 : ℝ), (0 : ℝ)), (lam, (0 : ℝ)))) 0 hpath_l
    have hdH := (diffAt_of_cdOn Metric.isOpen_ball hH₀_cd (by norm_num)
      h00b).hasFDerivAt.comp_hasDerivAt (f := fun lam : ℝ ↦ ((0 : ℝ), (lam, (0 : ℝ)))) 0 hpath_l3
    have hdH_ne0 : (H₀ ∘ fun lam : ℝ ↦ ((0 : ℝ), (lam, (0 : ℝ)))) 0 ≠ 0 := by
      dsimp only [Function.comp_apply, H₀]
      linarith [hH0_0]
    have hd_q := hd5.fun_div hdH hdH_ne0
    have hd_p := ((hasDerivAt_id (0 : ℝ)).fun_mul hd_q).congr_deriv (show _ = (2 : ℝ) by
      dsimp only [Function.comp_apply, id_eq]
      rw [hh₅0, hH0_0, zero_mul, add_zero]
      norm_num)
    exact (hd_p.congr_of_eventuallyEq hev).deriv
  have hderiv_eps0 : deriv (fun ε ↦ f_tilde (0, (0, ε))) 0 = a₁ + a₅ := by
    have hp_e3 : HasDerivAt (fun ε : ℝ ↦ ((0 : ℝ), ((0 : ℝ), ε))) (0, (0, 1)) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
    have hy_eps_d := (hφ_fd0.comp_hasDerivAt
      (f := fun ε : ℝ ↦ ((0 : ℝ), ((0 : ℝ), ε))) 0 hp_e3).congr_deriv
      (show _ = (0 : ℝ) from zero_apply _)
    have hh₁x_cd := contDiffOn_fderiv_apply_of_isOpen 2 ((1, 0), (0, 0)) hΩ hh₁ (by norm_num)
    have hh₃x_cd := contDiffOn_fderiv_apply_of_isOpen 2 ((1, 0), (0, 0)) hΩ hh₃ (by norm_num)
    have hh₃x_0 : fderiv ℝ h₃ ((0, 0), (0, 0)) ((1, 0), (0, 0)) = a₁ :=
      (((diffAt_of_cdOn hΩ hh₃ (by norm_num) h0).hasFDerivAt.comp_hasDerivAt 0
        (((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ))).prodMk
          (hasDerivAt_const 0 ((0 : ℝ), (0 : ℝ))))).deriv).symm
    have hp_d : HasDerivAt (fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε)))
        ((0, 0), (0, 1)) 0 :=
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk hy_eps_d).prodMk
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
    have hp_0 : ((0, φ (0, (0, 0))), (0, 0)) ∈ Ω := by rwa [hφ0]
    have hd_h3 := (diffAt_of_cdOn hΩ hh₃x_cd (by norm_num) hp_0).hasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε))) 0 hp_d
    have hd_h1 := (diffAt_of_cdOn hΩ hh₁x_cd (by norm_num) hp_0).hasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε))) 0 hp_d
    have hd_Gy := (diffAt_of_cdOn hΩ hGy_cd (by norm_num) hp_0).hasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε))) 0 hp_d
    have ht1 := ((hasDerivAt_id (0 : ℝ)).fun_mul hd_h3).congr_deriv (show _ = a₁ by
      dsimp only [Function.comp_apply, id_eq]
      rw [hφ0, hh₃x_0, zero_mul, one_mul, add_zero])
    have ht2 := (hy_eps_d.fun_mul hd_h1).congr_deriv (show _ = (0 : ℝ) by
      dsimp only [Function.comp_apply]
      rw [hφ0, zero_mul, zero_mul, add_zero])
    have hGy_ne0 : (G_y ∘ fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε))) 0 ≠ 0 := by
      dsimp only [Function.comp_apply]
      rw [hφ0, hGy0']
      norm_num
    have hev_φx : (fun ε ↦ φ_x (0, (0, ε))) =ᶠ[𝓝 0]
        fun ε : ℝ ↦ (id ε * (h₃_x ∘ fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε))) ε -
          (φ ∘ fun ε : ℝ ↦ ((0 : ℝ), ((0 : ℝ), ε))) ε *
            (h₁_x ∘ fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε))) ε) /
          (G_y ∘ fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε))), ((0 : ℝ), ε))) ε := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩] with ε hε
      exact hφx_0_formula 0 h0_cc ε ⟨le_of_lt hε.1, le_of_lt hε.2⟩
    have hd_φx_eps :=
      (((ht1.fun_sub ht2).fun_div hd_Gy hGy_ne0).congr_deriv (show _ = a₁ by
        dsimp only [Function.comp_apply, id_eq]
        rw [hφ0, hGy0', zero_mul, zero_mul, sub_zero, sub_zero, zero_mul]
        ring)).congr_of_eventuallyEq hev_φx
    have hy_half_d := (hy_eps_d.fun_sub ((hasDerivAt_id (0 : ℝ)).div_const 2)).congr_deriv
      (show _ = -(1 / 2 : ℝ) by norm_num)
    have hp_half_0 : (((0 : ℝ), φ (0, (0, 0)) - (0 : ℝ) / 2), ((0 : ℝ), (0 : ℝ))) ∈ Ω := by
      rwa [hφ0, zero_div, sub_zero]
    have hp_half_d : HasDerivAt (fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε)) - ε / 2), ((0 : ℝ), ε)))
        ((0, -(1 / 2 : ℝ)), (0, 1)) 0 :=
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk hy_half_d).prodMk
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
    have hd_h6 := (diffAt_of_cdOn hΩ hh₆ (by norm_num) hp_half_0).hasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε)) - ε / 2), ((0 : ℝ), ε))) 0 hp_half_d
    have hev_Q : (fun ε ↦ Q_half (0, (0, ε))) =ᶠ[𝓝 0]
        fun ε : ℝ ↦ ((φ ∘ fun ε : ℝ ↦ ((0 : ℝ), ((0 : ℝ), ε))) ε - id ε / 2) *
          (h₆ ∘ fun ε : ℝ ↦ (((0 : ℝ), φ (0, (0, ε)) - ε / 2), ((0 : ℝ), ε))) ε :=
      Filter.Eventually.of_forall fun ε ↦ by
        dsimp only [Function.comp_apply, id_eq, Q_half, surrogateQhalf, slowNumerator]
        ring
    have hd_Q := ((hy_half_d.fun_mul hd_h6).congr_deriv (show _ = -(1 / 2 : ℝ) * a₅ by
      dsimp only [Function.comp_apply, id_eq]
      rw [hφ0, zero_div, sub_zero, zero_mul, add_zero])).congr_of_eventuallyEq hev_Q
    have hd_H0 := (diffAt_of_cdOn Metric.isOpen_ball hH₀_cd (by norm_num)
      h00b).hasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ ↦ ((0 : ℝ), ((0 : ℝ), ε))) 0 hp_e3
    have hQ0_0 : Q_half (0, (0, 0)) = 0 := by
      dsimp only [Q_half, surrogateQhalf, slowNumerator]
      rw [hφ0]
      ring
    have hH0_ne0 : (H₀ ∘ fun ε : ℝ ↦ ((0 : ℝ), ((0 : ℝ), ε))) 0 ≠ 0 := by
      dsimp only [Function.comp_apply, H₀]
      linarith [hH0_0]
    have hd_quot := (hd_Q.fun_div hd_H0 hH0_ne0).congr_deriv (show _ = -a₅ by
      dsimp only [Function.comp_apply]
      rw [hQ0_0, hH0_0, zero_mul, sub_zero]
      ring)
    exact ((hd_φx_eps.fun_sub hd_quot).congr_deriv (show _ = a₁ + a₅ by ring)).deriv
  obtain ⟨C_j2, hCj2_nn, hPiece2⟩ := c2_param_shift_bound hδ_pos hδ_lt hftilde_cd
  rw [hderiv_lam0, hderiv_eps0] at hPiece2
  exact ⟨C_j2, hCj2_nn, hPiece2⟩

end Helpers

/-! ### Local Fast-Nullcline Root and Surrogate Jet Theorem -/

/-- **Local Fast-Nullcline Root and $C^2$ Surrogate Jet Expansion**: for any $C^3$ planar slow-fast
family in Krupa--Szmolyan normal form with $h_1(0) = h_2(0) = h_4(0) = h_5(0) = 1$ and
$h_3(0) = 0$, there exist $\rho_\Omega > 0$, $\delta_0 > 0$, $C_0 > 0$, non-negative constants
$C_{j1}, C_{\varphi x}, C_{j2}$, and a $C^3$ nullcline root $\varphi$ on $B(0, \delta_0)$ satisfying
the quadratic bound $|\varphi(x, (\lambda, \varepsilon))| \le C_0(x^2 + |\varepsilon|)$, uniform
transverse derivative bounds on vertical segments, and the quadratic jet expansion of the $C^2$
surrogate defect $\tilde{f}$ on $[-\delta_0/2, \delta_0/2]^3$. -/
theorem exists_canardNullclineLocalRoot_and_surrogateJet
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    {h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hΩ : IsOpen Ω) (h0 : ((0, 0), (0, 0)) ∈ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hh₄ : ContDiffOn ℝ 3 h₄ Ω) (hh₅ : ContDiffOn ℝ 3 h₅ Ω) (hh₆ : ContDiffOn ℝ 3 h₆ Ω)
    (hh₁0 : h₁ ((0, 0), (0, 0)) = 1) (hh₂0 : h₂ ((0, 0), (0, 0)) = 1)
    (hh₃0 : h₃ ((0, 0), (0, 0)) = 0)
    (hh₄0 : h₄ ((0, 0), (0, 0)) = 1) (hh₅0 : h₅ ((0, 0), (0, 0)) = 1) :
    let a₁ : ℝ := deriv (fun x ↦ h₃ ((x, 0), (0, 0))) 0
    let a₂ : ℝ := deriv (fun x ↦ h₁ ((x, 0), (0, 0))) 0
    let a₃ : ℝ := deriv (fun x ↦ h₂ ((x, 0), (0, 0))) 0
    let a₄ : ℝ := deriv (fun x ↦ h₄ ((x, 0), (0, 0))) 0
    let a₅ : ℝ := h₆ ((0, 0), (0, 0))
    let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ -p.1.2 * h₁ p + p.1.1 ^ 2 * h₂ p + p.2.2 * h₃ p
    let G_y : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ -fderiv ℝ G p ((0, 1), (0, 0))
    let Qraw : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ p.1.1 * h₄ p - p.2.1 * h₅ p + p.1.2 * h₆ p
    ∃ ρΩ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
      ∃ C_j1 ≥ (0 : ℝ), ∃ C_φx ≥ (0 : ℝ), ∃ C_j2 ≥ (0 : ℝ),
      ∃ φ : ℝ × (ℝ × ℝ) → ℝ,
        let δ := δ₀ / 2
        Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ ⊆ Ω ∧
        φ (0, (0, 0)) = 0 ∧
        ContDiffOn ℝ 3 φ (Metric.ball 0 δ₀) ∧
        (∀ x ∈ Set.Icc (-δ) δ, ∀ lam ∈ Set.Icc (-δ) δ, ∀ ε ∈ Set.Icc (-δ) δ,
          |φ (x, (lam, ε))| ≤ C₀ * (x ^ 2 + |ε|) ∧ G ((x, φ (x, (lam, ε))), (lam, ε)) = 0) ∧
        (∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
          G ((q.1, φ q), q.2) = 0 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ ∧
            3 / 4 ≤ G_y ((q.1, φ q - s * q.2.2), q.2) ∧
            G_y ((q.1, φ q - s * q.2.2), q.2) ≤ 5 / 4) ∧
        (∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
          (3 / 8 : ℝ) ≤ (1 / 2 : ℝ) * G_y ((q.1, φ q), q.2)) ∧
        (∀ x ∈ Set.Icc (-δ) δ,
          |fderiv ℝ φ (x, (0, 0)) (1, (0, 0)) - 2 * x| ≤ C_φx * x ^ 2) ∧
        (∀ x ∈ Set.Icc (-δ) δ, ∀ lam ∈ Set.Icc (-δ) δ, ∀ ε ∈ Set.Icc (-δ) δ,
          let f_tilde := fun q : ℝ × (ℝ × ℝ) ↦
            fderiv ℝ φ q (1, (0, 0)) -
              Qraw ((q.1, φ q - q.2.2 / 2), q.2) / ((1 / 2 : ℝ) * G_y ((q.1, φ q), q.2))
          |f_tilde (x, (0, 0)) - (3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2| ≤ C_j1 * |x| ^ 3 ∧
          |f_tilde (x, (lam, ε)) - f_tilde (x, (0, 0)) - (2 * lam + (a₁ + a₅) * ε)| ≤
            C_j2 * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2)) := by
  intro a₁ a₂ a₃ a₄ a₅
  dsimp only
  let G := nullclineField h₁ h₂ h₃
  let G_y := nullclineGy h₁ h₂ h₃
  let Qraw := slowNumerator h₄ h₅ h₆
  obtain ⟨ρΩ, hρΩ_pos, δ₀, hδ₀_pos, φ, ψ, hρΩ_sub, hφ0, hφ_fd0, hφ_cd,
    hψ0, hψ_deriv0, hψ_cd, hφ_props, hφ_psi⟩ :=
    exists_nullcline_local_root hΩ h0 hh₁ hh₂ hh₃ hh₁0 hh₂0 hh₃0
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀_pos
  have hG_cd := contDiffOn_nullclineField hh₁ hh₂ hh₃
  have hQraw_cd := contDiffOn_slowNumerator hh₄ hh₅ hh₆
  have hGy_cd : ContDiffOn ℝ 2 G_y Ω :=
    (contDiffOn_fderiv_apply_of_isOpen 2 ((0, 1), (0, 0)) hΩ hG_cd (by norm_num)).neg
  obtain ⟨_, _, B_h₂, hBh₂_nn, _, hSup_h₂⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hh₂.mono hρΩ_sub)
  obtain ⟨_, _, B_h₃, hBh₃_nn, _, hSup_h₃⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hh₃.mono hρΩ_sub)
  have hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ :=
    fun q hq s hs ↦ ((hφ_props q hq).2.2 s hs).1
  obtain ⟨C₀, hC₀_pos, hφ_bound⟩ : ∃ C₀ > (0 : ℝ),
      ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
        |φ (x, (lam, ε))| ≤ C₀ * (x ^ 2 + |ε|) ∧ G ((x, φ (x, (lam, ε))), (lam, ε)) = 0 := by
    refine ⟨2 * (B_h₂ + B_h₃) + 1, by positivity, fun x hx lam hl ε he ↦ ?_⟩
    have hq_b := mem_ball_prod3_of_lt hδ_lt hx hl he
    obtain ⟨hG0, hh₁_ge, hs_all⟩ := hφ_props (x, (lam, ε)) hq_b
    have hp_cb := (hs_all 0 ⟨le_rfl, zero_le_one⟩).1
    rw [zero_mul, sub_zero] at hp_cb
    have heq : φ (x, (lam, ε)) * h₁ ((x, φ (x, (lam, ε))), (lam, ε)) =
        x ^ 2 * h₂ ((x, φ (x, (lam, ε))), (lam, ε)) + ε * h₃ ((x, φ (x, (lam, ε))), (lam, ε)) := by
      have hG0' : -φ (x, (lam, ε)) * h₁ ((x, φ (x, (lam, ε))), (lam, ε)) +
          x ^ 2 * h₂ ((x, φ (x, (lam, ε))), (lam, ε)) +
          ε * h₃ ((x, φ (x, (lam, ε))), (lam, ε)) = 0 := hG0
      linarith
    have hlhs : (1 / 2 : ℝ) * |φ (x, (lam, ε))| ≤
        |φ (x, (lam, ε)) * h₁ ((x, φ (x, (lam, ε))), (lam, ε))| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < h₁ ((x, φ (x, (lam, ε))), (lam, ε)))]
      nlinarith [abs_nonneg (φ (x, (lam, ε)))]
    have hb2 : |h₂ ((x, φ (x, (lam, ε))), (lam, ε))| ≤ B_h₂ := by
      simpa [Real.norm_eq_abs] using hSup_h₂ _ hp_cb
    have hb3 : |h₃ ((x, φ (x, (lam, ε))), (lam, ε))| ≤ B_h₃ := by
      simpa [Real.norm_eq_abs] using hSup_h₃ _ hp_cb
    have htri := abs_add_le (x ^ 2 * h₂ ((x, φ (x, (lam, ε))), (lam, ε)))
      (ε * h₃ ((x, φ (x, (lam, ε))), (lam, ε)))
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), ← heq] at htri
    exact ⟨by nlinarith [sq_nonneg x, abs_nonneg ε], hG0⟩
  have hφ_x_cd : ContDiffOn ℝ 2 (fun q ↦ fderiv ℝ φ q (1, (0, 0))) (Metric.ball 0 δ₀) :=
    contDiffOn_fderiv_apply_of_isOpen 2 (1, (0, 0)) Metric.isOpen_ball hφ_cd (by norm_num)
  let H₀ := surrogateH0 h₁ h₂ h₃ φ
  let Q_half := surrogateQhalf h₄ h₅ h₆ φ
  let f_tilde := surrogateDefect h₁ h₂ h₃ h₄ h₅ h₆ φ
  have hH₀_cd : ContDiffOn ℝ 2 H₀ (Metric.ball 0 δ₀) := by
    have hemb : ContDiffOn ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ ((q.1, φ q), q.2)) (Metric.ball 0 δ₀) :=
      (contDiffOn_fst.prodMk (hφ_cd.of_le (by norm_num))).prodMk contDiffOn_snd
    refine contDiffOn_const.mul (hGy_cd.comp hemb fun q hq ↦ ?_)
    have hcb := hφ_in q hq 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_mul, sub_zero] at hcb
    exact hρΩ_sub hcb
  have hQhalf_cd : ContDiffOn ℝ 2 Q_half (Metric.ball 0 δ₀) := by
    have hq22 : ContDiffOn ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2 / 2) (Metric.ball 0 δ₀) :=
      ((contDiff_snd.comp contDiff_snd).contDiffOn).div_const 2
    have hemb : ContDiffOn ℝ 2
        (fun q : ℝ × (ℝ × ℝ) ↦ ((q.1, φ q - q.2.2 / 2), q.2)) (Metric.ball 0 δ₀) :=
      (contDiffOn_fst.prodMk ((hφ_cd.of_le (by norm_num)).sub hq22)).prodMk contDiffOn_snd
    refine (hQraw_cd.of_le (by norm_num)).comp hemb fun q hq ↦ ?_
    have hcb := hφ_in q hq (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show φ q - (1 / 2 : ℝ) * q.2.2 = φ q - q.2.2 / 2 by ring] at hcb
    exact hρΩ_sub hcb
  have hGy_ge_on : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, 3 / 4 ≤ G_y ((q.1, φ q), q.2) := by
    intro q hq
    have hgy := ((hφ_props q hq).2.2 0 ⟨le_rfl, zero_le_one⟩).2.1
    rwa [zero_mul, sub_zero] at hgy
  have hH₀_ge : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, 3 / 8 ≤ H₀ q := by
    intro q hq
    have hgy := hGy_ge_on q hq
    dsimp only [H₀, surrogateH0]
    linarith
  have hftilde_cd : ContDiffOn ℝ 2 f_tilde (Metric.ball 0 δ₀) :=
    hφ_x_cd.sub (hQhalf_cd.fun_div hH₀_cd fun q hq ↦ by linarith [hH₀_ge q hq])
  obtain ⟨C_j1, hCj1_nn, C_φx, hCφx_nn, hJet1⟩ :=
    surrogate_slice_jet hΩ hh₁ hh₂ hh₃ hh₄ hh₆ hh₁0 hh₄0 hρΩ_pos hδ_pos hδ_lt hC₀_pos
      hρΩ_sub hφ_cd hψ0 hψ_deriv0 hψ_cd hφ_psi hφ_in hH₀_ge hφ_bound
  obtain ⟨C_j2, hCj2_nn, hPiece2⟩ :=
    surrogate_param_shift_jet hΩ h0 hh₁ hh₂ hh₃ hh₅ hh₆ hh₁0 hh₃0 hh₅0
      hδ₀_pos hδ_pos hδ_lt hρΩ_sub hφ0 hφ_fd0 hφ_cd hH₀_cd hftilde_cd hφ_in hGy_ge_on hφ_bound
  exact ⟨ρΩ, hρΩ_pos, δ₀, hδ₀_pos, C₀, hC₀_pos, C_j1, hCj1_nn, C_φx, hCφx_nn, C_j2, hCj2_nn,
    φ, hρΩ_sub, hφ0, hφ_cd, hφ_bound, fun q hq ↦ ⟨(hφ_props q hq).1, (hφ_props q hq).2.2⟩,
    hH₀_ge, fun x hx ↦ (hJet1 x hx).2,
    fun x hx lam hl ε he ↦ ⟨(hJet1 x hx).1, hPiece2 x hx lam hl ε he⟩⟩

/-- **Canonical Parabola Witness for the Local Nullcline Root**: for the canonical normal form
$h_1 = h_2 = h_4 = h_5 = 1$ and $h_3 = h_6 = 0$ on $\mathbb{R}^4$, the local root $\varphi$
constructed by `Dynamics.exists_canardNullclineLocalRoot_and_surrogateJet` coincides identically
with $x^2$ on $[-\delta_0/2, \delta_0/2]^3$. -/
theorem canardNullclineLocalRoot_parabola_witness :
    ∃ δ > (0 : ℝ), ∃ φ : ℝ × (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 3 φ (Metric.ball 0 (2 * δ)) ∧
      ∀ x ∈ Set.Icc (-δ) δ, ∀ lam ∈ Set.Icc (-δ) δ, ∀ ε ∈ Set.Icc (-δ) δ,
        φ (x, (lam, ε)) = x ^ 2 := by
  obtain ⟨_, _, δ₀, hδ₀_pos, _, _, _, _, _, _, _, _, φ, _, _, hφ_cd, hφ_bound, _, _, _, _⟩ :=
    exists_canardNullclineLocalRoot_and_surrogateJet (Ω := Set.univ)
      (h₁ := fun _ ↦ 1) (h₂ := fun _ ↦ 1) (h₃ := fun _ ↦ 0)
      (h₄ := fun _ ↦ 1) (h₅ := fun _ ↦ 1) (h₆ := fun _ ↦ 0)
      isOpen_univ trivial contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const rfl rfl rfl rfl rfl
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, φ, ?_, fun x hx lam hl ε he ↦ ?_⟩
  · rwa [show 2 * (δ₀ / 2) = δ₀ by ring]
  · linarith [(hφ_bound x hx lam hl ε he).2]

end Dynamics
