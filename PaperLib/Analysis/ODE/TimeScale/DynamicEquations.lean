module

public import PaperLib.Analysis.ODE.TimeScale.Calculus
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Linear Dynamic Equations on Compact Time Scales: Uniqueness and Local Solvers

Foundational uniqueness and local Picard-Lindelöf integral solver with complex parameter
analyticity for second-order linear dynamic initial value problems
`-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))` (`t ∈ 𝕋.kappaTop2`) on compact `_root_.TimeScale`s under
standard Lean axioms:

1. **Second-order dynamic solution predicate and linearity**
   (`TimeScale.IsSecondOrderDynamicSol`, `TimeScale.isSecondOrderDynamicSol_def`,
   `TimeScale.IsSecondOrderDynamicSol.sub`, `TimeScale.IsSecondOrderDynamicSol.linearComb`):
   exact specification of `Δ`-differentiability on `𝕋.kappaTop`, twice `Δ`-differentiability on
   `𝕋.kappaTop2`, and `-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))`.
2. **Unconditional global uniqueness on arbitrary compact time scales**
   (`TimeScale.eq_zero_of_isSecondOrderDynamicSol_zero`,
   `TimeScale.eq_on_of_isSecondOrderDynamicSol_eq_ivp`):
   unconditional uniqueness from initial data `(y(a), y^Δ(a))` at any `a ∈ 𝕋.kappaTop` without
   requiring `σ(𝕋.kappaTop2) ⊆ 𝕋.kappaTop` or regressivity assumptions.
3. **Weighted Picard iteration on small-graininess compact pieces** (`TimeScale.exists_pieceSol`):
   local contraction solver on compact time scales with graininess `< (2 max 1 R e)⁻¹`,
   producing continuous solutions `(y, v)` in `t` and analytic in `λ ∈ ball 0 R`.

Global assembly across large jumps, global entireness in `λ`, and the `[0, 1] ∪ {2}`
right-endpoint sharpness counterexample are in
`PaperLib.Analysis.ODE.TimeScale.GlobalExistence`.

## Main declarations

* `TimeScale.IsSecondOrderDynamicSol`, `TimeScale.isSecondOrderDynamicSol_def`,
  `TimeScale.IsSecondOrderDynamicSol.sub`, `TimeScale.IsSecondOrderDynamicSol.linearComb`.
* `TimeScale.eq_zero_of_isSecondOrderDynamicSol_zero`,
  `TimeScale.eq_on_of_isSecondOrderDynamicSol_eq_ivp`.
* `TimeScale.exists_pieceSol`.
-/

public section

namespace TimeScale

/-! ### 1. Second-Order Linear Dynamic Equation Predicate and Linearity -/

section Predicate

/-- A function `y : ℝ → ℂ` solves the second-order linear dynamic equation
`-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))` on `𝕋` if `y` is `Δ`-differentiable on `𝕋.kappaTop`,
`𝕋.vectorDeltaDeriv y` is `Δ`-differentiable on `𝕋.kappaTop2`, and the equation holds on
`𝕋.kappaTop2`. -/
def IsSecondOrderDynamicSol (𝕋 : TimeScale) (g : ℝ → ℂ) (lam : ℂ) (y : ℝ → ℂ) : Prop :=
  (∀ t ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt y t) ∧
    (∀ hne : 𝕋.kappaTop.Nonempty, ∀ t ∈ 𝕋.kappaTop2,
      (𝕋.kappa hne).VectorDeltaDifferentiableAt (𝕋.vectorDeltaDeriv y) t) ∧
    (∀ t ∈ 𝕋.kappaTop2, -𝕋.vectorDeltaDeriv2 y t + g t = lam * y (𝕋.sigma t))

/-- Definitional unfolding of `TimeScale.IsSecondOrderDynamicSol`. -/
theorem isSecondOrderDynamicSol_def (𝕋 : TimeScale) (g : ℝ → ℂ) (lam : ℂ) (y : ℝ → ℂ) :
    𝕋.IsSecondOrderDynamicSol g lam y =
      ((∀ t ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt y t) ∧
        (∀ hne : 𝕋.kappaTop.Nonempty, ∀ t ∈ 𝕋.kappaTop2,
          (𝕋.kappa hne).VectorDeltaDifferentiableAt (𝕋.vectorDeltaDeriv y) t) ∧
        (∀ t ∈ 𝕋.kappaTop2, -𝕋.vectorDeltaDeriv2 y t + g t = lam * y (𝕋.sigma t))) := by rfl

private theorem vectorDeltaDifferentiableAt_linearComb {𝕋 : TimeScale} {y₁ y₂ : ℝ → ℂ}
    (c₁ c₂ : ℂ) {t : ℝ} (h₁ : 𝕋.VectorDeltaDifferentiableAt y₁ t)
    (h₂ : 𝕋.VectorDeltaDifferentiableAt y₂ t) :
    𝕋.VectorDeltaDifferentiableAt (fun s ↦ c₁ * y₁ s + c₂ * y₂ s) t :=
  ((h₁.hasVectorDeltaDerivAt.const_smul_rclike c₁).add
    (h₂.hasVectorDeltaDerivAt.const_smul_rclike c₂)).vectorDeltaDifferentiableAt

private theorem vectorDeltaDeriv_linearComb_eq {𝕋 : TimeScale} {y₁ y₂ : ℝ → ℂ} (c₁ c₂ : ℂ)
    {t : ℝ} (h₁ : 𝕋.VectorDeltaDifferentiableAt y₁ t)
    (h₂ : 𝕋.VectorDeltaDifferentiableAt y₂ t) :
    𝕋.vectorDeltaDeriv (fun s ↦ c₁ * y₁ s + c₂ * y₂ s) t =
      c₁ * 𝕋.vectorDeltaDeriv y₁ t + c₂ * 𝕋.vectorDeltaDeriv y₂ t :=
  ((h₁.hasVectorDeltaDerivAt.const_smul_rclike c₁).add
    (h₂.hasVectorDeltaDerivAt.const_smul_rclike c₂)).vectorDeltaDeriv_eq

/-- Linear combinations of second-order linear dynamic solutions solve the linear combination
equation with inhomogeneous term `c₁ * g₁ + c₂ * g₂`. -/
theorem IsSecondOrderDynamicSol.linearComb {𝕋 : TimeScale} {g₁ g₂ : ℝ → ℂ} {lam c₁ c₂ : ℂ}
    {y₁ y₂ : ℝ → ℂ} (h₁ : 𝕋.IsSecondOrderDynamicSol g₁ lam y₁)
    (h₂ : 𝕋.IsSecondOrderDynamicSol g₂ lam y₂) :
    𝕋.IsSecondOrderDynamicSol (fun t ↦ c₁ * g₁ t + c₂ * g₂ t) lam
      (fun t ↦ c₁ * y₁ t + c₂ * y₂ t) := by
  have hdiff1 : ∀ t ∈ 𝕋.kappaTop,
      𝕋.VectorDeltaDifferentiableAt (fun s ↦ c₁ * y₁ s + c₂ * y₂ s) t :=
    fun t ht ↦ vectorDeltaDifferentiableAt_linearComb c₁ c₂ (h₁.1 t ht) (h₂.1 t ht)
  have hEq_kappa : ∀ hne : 𝕋.kappaTop.Nonempty, ∀ t ∈ 𝕋.kappa hne,
      c₁ * 𝕋.vectorDeltaDeriv y₁ t + c₂ * 𝕋.vectorDeltaDeriv y₂ t =
        𝕋.vectorDeltaDeriv (fun s ↦ c₁ * y₁ s + c₂ * y₂ s) t := by
    intro hne t ht
    rw [mem_kappa] at ht
    exact (vectorDeltaDeriv_linearComb_eq c₁ c₂ (h₁.1 t ht) (h₂.1 t ht)).symm
  have hhas2 : ∀ (hne : 𝕋.kappaTop.Nonempty) (t : ℝ), t ∈ 𝕋.kappaTop2 →
      (𝕋.kappa hne).HasVectorDeltaDerivAt
        (𝕋.vectorDeltaDeriv (fun s ↦ c₁ * y₁ s + c₂ * y₂ s))
        (c₁ * (𝕋.kappa hne).vectorDeltaDeriv (𝕋.vectorDeltaDeriv y₁) t +
          c₂ * (𝕋.kappa hne).vectorDeltaDeriv (𝕋.vectorDeltaDeriv y₂) t) t := fun hne t ht ↦
    (((h₁.2.1 hne t ht).hasVectorDeltaDerivAt.const_smul_rclike c₁).add
      ((h₂.2.1 hne t ht).hasVectorDeltaDerivAt.const_smul_rclike c₂)).congr_on
        (hEq_kappa hne)
  refine ⟨hdiff1, fun hne t ht ↦ (hhas2 hne t ht).vectorDeltaDifferentiableAt, fun t ht ↦ ?_⟩
  have hne : 𝕋.kappaTop.Nonempty := ⟨t, 𝕋.kappaTop2_subset_kappaTop ht⟩
  have hdd : 𝕋.vectorDeltaDeriv2 (fun s ↦ c₁ * y₁ s + c₂ * y₂ s) t =
      c₁ * 𝕋.vectorDeltaDeriv2 y₁ t + c₂ * 𝕋.vectorDeltaDeriv2 y₂ t := by
    rw [vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne,
      vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne,
      vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne, (hhas2 hne t ht).vectorDeltaDeriv_eq]
  have heq1 := h₁.2.2 t ht
  have heq2 := h₂.2.2 t ht
  rw [hdd]
  linear_combination c₁ * heq1 + c₂ * heq2

/-- The difference of two solutions with the same inhomogeneous term `g` solves the homogeneous
second-order dynamic equation (`g = 0`). -/
theorem IsSecondOrderDynamicSol.sub {𝕋 : TimeScale} {g : ℝ → ℂ} {lam : ℂ} {y₁ y₂ : ℝ → ℂ}
    (h₁ : 𝕋.IsSecondOrderDynamicSol g lam y₁) (h₂ : 𝕋.IsSecondOrderDynamicSol g lam y₂) :
    𝕋.IsSecondOrderDynamicSol 0 lam (fun t ↦ y₁ t - y₂ t) := by
  have hlin := h₁.linearComb (c₁ := 1) (c₂ := -1) h₂
  have hfn : (fun t ↦ (1 : ℂ) * y₁ t + (-1 : ℂ) * y₂ t) = (fun t ↦ y₁ t - y₂ t) := by
    ext t; ring
  have hg : (fun t ↦ (1 : ℂ) * g t + (-1 : ℂ) * g t) = (0 : ℝ → ℂ) := by
    ext t; simp
  rwa [hfn, hg] at hlin

end Predicate

/-! ### 2. Unconditional Global Uniqueness on Compact Time Scales -/

section Uniqueness

private theorem mem_kappaTop2_of_lt_kappa {𝕋 : TimeScale} (hne : 𝕋.kappaTop.Nonempty)
    {s t : ℝ} (hs : s ∈ 𝕋.kappaTop) (ht : t ∈ 𝕋.kappaTop) (hst : s < t) :
    s ∈ 𝕋.kappaTop2 := by
  rw [kappaTop2_eq_kappa_kappaTop hne]
  exact mem_kappaTop_of_lt_mem (𝕋 := 𝕋.kappa hne) (mem_kappa.mpr hs) (mem_kappa.mpr ht) hst

private theorem sigma_kappa_eq_of_mem_of_lt_kappa {𝕋 : TimeScale}
    {hne : 𝕋.kappaTop.Nonempty} {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop) (hst : s < t) :
    (𝕋.kappa hne).sigma s = 𝕋.sigma s := by
  have hmem : 𝕋.sigma s ∈ 𝕋.kappaTop := by
    have hle := sigma_le_of_mem_of_lt (𝕋.kappaTop_subset_carrier ht) hst
    rcases hle.eq_or_lt with heq | hlt
    · rwa [heq]
    · exact mem_kappaTop_of_lt_mem (sigma_mem hs) (𝕋.kappaTop_subset_carrier ht) hlt
  exact sigma_kappa_eq hmem

private theorem continuousOn_max_norm {w v : ℝ → ℂ} {S : Set ℝ}
    (hw : ContinuousOn w S) (hv : ContinuousOn v S) :
    ContinuousOn (fun u ↦ max ‖w u‖ ‖v u‖) S :=
  fun u hu ↦ (hw.norm u hu).sup (hv.norm u hu)

private theorem eq_zero_on_Icc_of_small_step {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    (hne : 𝕋.kappaTop.Nonempty) {lam : ℂ} {w : ℝ → ℂ} (hy : 𝕋.IsSecondOrderDynamicSol 0 lam w)
    {t0 t1 : ℝ} (ht0K : t0 ∈ 𝕋.kappaTop) (ht1K : t1 ∈ 𝕋.kappaTop) (hle : t0 ≤ t1)
    (hstep : max 1 ‖lam‖ * (t1 - t0) ≤ 1 / 3)
    (hzero : (w t0 = 0 ∧ 𝕋.vectorDeltaDeriv w t0 = 0) ∨
      (w t1 = 0 ∧ 𝕋.vectorDeltaDeriv w t1 = 0)) :
    ∀ u ∈ (𝕋 : Set ℝ) ∩ Set.Icc t0 t1, w u = 0 ∧ 𝕋.vectorDeltaDeriv w u = 0 := by
  let 𝕋₁ : TimeScale := 𝕋.kappa hne
  let v : ℝ → ℂ := 𝕋.vectorDeltaDeriv w
  have hK1 : IsCompact (𝕋₁ : Set ℝ) := by rw [coe_kappa]; exact isCompact_kappaTop hK
  have hcont_w : ContinuousOn w (𝕋 : Set ℝ) := continuousOn_of_vectorDeltaDifferentiable hK hy.1
  have hcont_v : ContinuousOn v (𝕋₁ : Set ℝ) :=
    continuousOn_of_vectorDeltaDifferentiable hK1 fun t htK2 ↦
      hy.2.1 hne t (by rwa [kappaTop2_eq_kappa_kappaTop hne])
  let S : Set ℝ := (𝕋 : Set ℝ) ∩ Set.Icc t0 t1
  have hS1 : S ⊆ (𝕋₁ : Set ℝ) := fun u ⟨huT, _, hut1⟩ ↦ by
    rw [SetLike.mem_coe, mem_kappa]
    rcases hut1.eq_or_lt with rfl | hlt
    · exact ht1K
    · exact mem_kappaTop_of_lt_mem huT (𝕋.kappaTop_subset_carrier ht1K) hlt
  obtain ⟨um, humS, humMax⟩ := (hK.inter_right _root_.isClosed_Icc).exists_isMaxOn
    ⟨t0, 𝕋.kappaTop_subset_carrier ht0K, le_rfl, hle⟩
    (continuousOn_max_norm (hcont_w.mono Set.inter_subset_left) (hcont_v.mono hS1))
  let M : ℝ := max ‖w um‖ ‖v um‖
  have hM_nn : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have h_bd : ∀ u ∈ S, ‖w u‖ ≤ M / 3 ∧ ‖v u‖ ≤ M / 3 := by
    intro u huS
    have huK : u ∈ 𝕋.kappaTop := mem_kappa.mp (hS1 huS)
    have hstep_le : ∀ {c d : ℝ}, 0 ≤ c → c ≤ max 1 ‖lam‖ → 0 ≤ d → d ≤ t1 - t0 →
        c * M * d ≤ M / 3 := fun {c d} hc hcm hd hdt ↦ by
      have hcd := mul_le_mul hcm hdt hd (by positivity)
      calc c * M * d = (c * d) * M := by ring
        _ ≤ (max 1 ‖lam‖ * (t1 - t0)) * M := mul_le_mul_of_nonneg_right hcd hM_nn
        _ ≤ (1 / 3) * M := mul_le_mul_of_nonneg_right hstep hM_nn
        _ = M / 3 := by ring
    have hbd_v : ∀ s ∈ (𝕋₁ : Set ℝ), t0 ≤ s → s < t1 →
        ‖𝕋₁.vectorDeltaDeriv v s‖ ≤ ‖lam‖ * M := by
      intro s hs hts hst1
      have hsK : s ∈ 𝕋.kappaTop := mem_kappa.mp hs
      have hfw_S : 𝕋.sigma s ∈ S :=
        ⟨𝕋.sigma_mem (𝕋.kappaTop_subset_carrier hsK), hts.trans (𝕋.le_sigma s),
          sigma_le_of_mem_of_lt (𝕋.kappaTop_subset_carrier ht1K) hst1⟩
      have heq := hy.2.2 s (mem_kappaTop2_of_lt_kappa hne hsK ht1K hst1)
      simp only [Pi.zero_apply, add_zero] at heq
      have hdd : 𝕋₁.vectorDeltaDeriv v s = -lam * w (𝕋.sigma s) := by
        have hdv := vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne w s
        change 𝕋.vectorDeltaDeriv2 w s = 𝕋₁.vectorDeltaDeriv v s at hdv
        rw [← hdv]; exact eq_of_sub_eq_zero (by linear_combination -heq)
      rw [hdd, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left ((le_max_left ‖w _‖ ‖v _‖).trans (humMax hfw_S))
        (norm_nonneg lam)
    rcases hzero with ⟨hw0, hv0⟩ | ⟨hw1, hv1⟩
    · change v t0 = 0 at hv0
      have hmvt_w := norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc
        (𝕋.kappaTop_subset_carrier ht0K) huS.1 huS.2.1 (hcont_w.mono fun s hs ↦ hs.1)
        (fun s hs ↦ hy.1 s (mem_kappaTop_of_lt_mem hs.1 (𝕋.kappaTop_subset_carrier ht1K)
          (hs.2.2.trans_le huS.2.2))) hM_nn
        (fun s hs ↦ (le_max_right ‖w s‖ ‖v s‖).trans
          (humMax ⟨hs.1, hs.2.1, hs.2.2.le.trans huS.2.2⟩))
      rw [hw0, sub_zero] at hmvt_w
      have hmvt_v := norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc (𝕋 := 𝕋₁) (M := ‖lam‖ * M)
        (mem_kappa.mpr ht0K) (mem_kappa.mpr huK) huS.2.1 (hcont_v.mono Set.inter_subset_left)
        (fun s hs ↦ hy.2.1 hne s
          (mem_kappaTop2_of_lt_kappa hne (mem_kappa.mp hs.1) ht1K (hs.2.2.trans_le huS.2.2)))
        (by positivity) (fun s hs ↦ hbd_v s hs.1 hs.2.1 (hs.2.2.trans_le huS.2.2))
      rw [hv0, sub_zero] at hmvt_v; rw [← one_mul M] at hmvt_w
      exact ⟨hmvt_w.trans (hstep_le zero_le_one (le_max_left _ _) (sub_nonneg.mpr huS.2.1)
          (by linarith [huS.2.2])),
        hmvt_v.trans (hstep_le (norm_nonneg _) (le_max_right _ _) (sub_nonneg.mpr huS.2.1)
          (by linarith [huS.2.2]))⟩
    · change v t1 = 0 at hv1
      have hmvt_w := norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc huS.1
        (𝕋.kappaTop_subset_carrier ht1K) huS.2.2 (hcont_w.mono fun s hs ↦ hs.1)
        (fun s hs ↦ hy.1 s (mem_kappaTop_of_lt_mem hs.1 (𝕋.kappaTop_subset_carrier ht1K) hs.2.2))
        hM_nn (fun s hs ↦ (le_max_right ‖w s‖ ‖v s‖).trans
          (humMax ⟨hs.1, huS.2.1.trans hs.2.1, hs.2.2.le⟩))
      rw [hw1, zero_sub, norm_neg] at hmvt_w
      have hmvt_v := norm_sub_le_of_norm_vectorDeltaDeriv_le_on_Icc (𝕋 := 𝕋₁) (M := ‖lam‖ * M)
        (mem_kappa.mpr huK) (mem_kappa.mpr ht1K) huS.2.2 (hcont_v.mono Set.inter_subset_left)
        (fun s hs ↦ hy.2.1 hne s
          (mem_kappaTop2_of_lt_kappa hne (mem_kappa.mp hs.1) ht1K hs.2.2))
        (by positivity) (fun s hs ↦ hbd_v s hs.1 (huS.2.1.trans hs.2.1) hs.2.2)
      rw [hv1, zero_sub, norm_neg] at hmvt_v; rw [← one_mul M] at hmvt_w
      exact ⟨hmvt_w.trans (hstep_le zero_le_one (le_max_left _ _) (sub_nonneg.mpr huS.2.2)
          (by linarith [huS.2.1])),
        hmvt_v.trans (hstep_le (norm_nonneg _) (le_max_right _ _) (sub_nonneg.mpr huS.2.2)
          (by linarith [huS.2.1]))⟩
  have hM_le : M ≤ M / 3 := max_le (h_bd um humS).1 (h_bd um humS).2
  have hM_zero : M = 0 := by linarith
  intro u huS
  have hFu : max ‖w u‖ ‖v u‖ ≤ 0 := (humMax huS).trans hM_zero.le
  exact ⟨norm_le_zero_iff.mp ((le_max_left _ _).trans hFu),
    norm_le_zero_iff.mp ((le_max_right _ _).trans hFu)⟩

private theorem eq_zero_on_kappaTop_of_isSecondOrderDynamicSol_zero {𝕋 : TimeScale}
    (hK : IsCompact (𝕋 : Set ℝ)) {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {lam : ℂ} {w : ℝ → ℂ}
    (hy : 𝕋.IsSecondOrderDynamicSol 0 lam w) (hwa : w a = 0)
    (hw'a : 𝕋.vectorDeltaDeriv w a = 0) :
    ∀ t ∈ 𝕋.kappaTop, w t = 0 ∧ 𝕋.vectorDeltaDeriv w t = 0 := by
  let hne : 𝕋.kappaTop.Nonempty := ⟨a, ha⟩
  let 𝕋₁ : TimeScale := 𝕋.kappa hne
  let v : ℝ → ℂ := 𝕋.vectorDeltaDeriv w
  have hK1 : IsCompact (𝕋₁ : Set ℝ) := by rw [coe_kappa]; exact isCompact_kappaTop hK
  have hcont_w : ContinuousOn w (𝕋 : Set ℝ) := continuousOn_of_vectorDeltaDifferentiable hK hy.1
  have hcont_v : ContinuousOn v (𝕋₁ : Set ℝ) :=
    continuousOn_of_vectorDeltaDifferentiable hK1 fun t htK2 ↦
      hy.2.1 hne t (by rwa [kappaTop2_eq_kappa_kappaTop hne])
  let Z : Set ℝ := {t ∈ 𝕋.kappaTop | w t = 0 ∧ v t = 0}
  have haZ : a ∈ Z := ⟨ha, hwa, hw'a⟩
  have hZ_closed : IsClosed Z := by
    have hZ_eq : Z = {t ∈ (𝕋₁ : Set ℝ) | w t = 0} ∩ {t ∈ (𝕋₁ : Set ℝ) | v t = 0} := by
      ext t; simp only [Z, 𝕋₁, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_kappa]
      exact ⟨fun ⟨ht, hw0, hv0⟩ ↦ ⟨⟨ht, hw0⟩, ⟨ht, hv0⟩⟩,
        fun ⟨⟨ht, hw0⟩, ⟨_, hv0⟩⟩ ↦ ⟨ht, hw0, hv0⟩⟩
    rw [hZ_eq]
    exact ((hcont_w.mono
      (by rw [coe_kappa]; exact 𝕋.kappaTop_subset_carrier)).preimage_isClosed_of_isClosed
      𝕋₁.isClosed isClosed_singleton).inter
      (hcont_v.preimage_isClosed_of_isClosed 𝕋₁.isClosed isClosed_singleton)
  have hC_pos : 0 < max 1 ‖lam‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖lam‖)
  have hright : ∀ t ∈ 𝕋.kappaTop, a ≤ t → t ∈ Z := by
    by_contra! hbad
    rcases hbad with ⟨tb, htb, hatb, htbZ⟩
    let B : Set ℝ := {t ∈ 𝕋.kappaTop | a < t ∧ t ∉ Z}
    have hBne : B.Nonempty := ⟨tb, htb, lt_of_le_of_ne hatb (fun heq ↦ htbZ (heq ▸ haZ)), htbZ⟩
    have hBbdd : BddBelow B := ⟨a, fun _ hu ↦ hu.2.1.le⟩
    let t0 : ℝ := sInf B
    have ht0K : t0 ∈ 𝕋.kappaTop := ((closure_mono (fun _ (hu : _ ∈ B) ↦ hu.1)).trans
      𝕋.isClosed_kappaTop.closure_eq.le) (csInf_mem_closure hBne hBbdd)
    have ha_le_t0 : a ≤ t0 := le_csInf hBne fun _ hu ↦ hu.2.1.le
    by_cases ht0Z : t0 ∈ Z
    · have ht0_notB : t0 ∉ B := fun hu ↦ hu.2.2 ht0Z
      have hrd1 : 𝕋₁.IsRightDense t0 := by
        rw [isRightDense_iff_forall_exists]
        refine ⟨mem_kappa.mpr ht0K, fun ε hε ↦ ?_⟩
        obtain ⟨u, huB, hult⟩ := exists_lt_of_csInf_lt hBne (by linarith : sInf B < t0 + ε)
        exact ⟨u, mem_kappa.mpr huB.1,
          lt_of_le_of_ne (csInf_le hBbdd huB) (fun (heq : t0 = u) ↦ ht0_notB (heq ▸ huB)), hult⟩
      obtain ⟨t1, ht1K1, ht0t1, ht1lt⟩ :=
        (isRightDense_iff_forall_exists.mp hrd1).2 (1 / (3 * max 1 ‖lam‖)) (by positivity)
      have hstep : max 1 ‖lam‖ * (t1 - t0) ≤ 1 / 3 := by
        have h1 : t1 - t0 < 1 / (3 * max 1 ‖lam‖) := by linarith
        calc max 1 ‖lam‖ * (t1 - t0) ≤ max 1 ‖lam‖ * (1 / (3 * max 1 ‖lam‖)) :=
              mul_le_mul_of_nonneg_left h1.le hC_pos.le
          _ = 1 / 3 := by field_simp [hC_pos.ne']
      have hzero_Icc := eq_zero_on_Icc_of_small_step hK hne hy ht0K (mem_kappa.mp ht1K1) ht0t1.le
        hstep (Or.inl ht0Z.2)
      obtain ⟨u, huB, hult⟩ := exists_lt_of_csInf_lt hBne (by linarith : sInf B < t1)
      have ht0u : t0 < u :=
        lt_of_le_of_ne (csInf_le hBbdd huB) (fun (heq : t0 = u) ↦ ht0_notB (heq ▸ huB))
      exact huB.2.2 ⟨huB.1, hzero_Icc u ⟨𝕋.kappaTop_subset_carrier huB.1, ht0u.le, hult.le⟩⟩
    · have ha_lt_t0 : a < t0 := lt_of_le_of_ne ha_le_t0 (fun heq ↦ ht0Z (heq ▸ haZ))
      have hnld : ¬ 𝕋₁.IsLeftDense t0 := fun hld ↦ by
        have hcls : t0 ∈ closure (Z ∩ Set.Iio t0) := by
          rw [Metric.mem_closure_iff]; intro ε hε
          obtain ⟨u, hu1, hugt, hult⟩ :=
            (isLeftDense_iff_forall_exists.mp hld).2 (min ε (t0 - a))
              (lt_min hε (sub_pos.mpr ha_lt_t0))
          have hau : a < u := by linarith [min_le_right ε (t0 - a)]
          have huZ : u ∈ Z := Classical.byContradiction fun hu_notZ ↦
            hult.not_ge (csInf_le hBbdd ⟨mem_kappa.mp hu1, hau, hu_notZ⟩)
          refine ⟨u, ⟨huZ, hult⟩, ?_⟩
          rw [Real.dist_eq, abs_sub_comm, abs_of_neg (sub_neg.mpr hult)]
          linarith [min_le_left ε (t0 - a)]
        exact ht0Z (hZ_closed.closure_subset_iff.mpr Set.inter_subset_left hcls)
      have hls : 𝕋₁.rho t0 < t0 :=
        lt_of_le_of_ne (𝕋₁.rho_le t0) (fun heq ↦
          hnld (isLeftDense_iff.mpr ⟨mem_kappa.mpr ht0K, ⟨a, mem_kappa.mpr ha, ha_lt_t0⟩, heq⟩))
      let s : ℝ := 𝕋₁.rho t0
      have hsK : s ∈ 𝕋.kappaTop := mem_kappa.mp (𝕋₁.rho_mem (mem_kappa.mpr ht0K))
      have has : a ≤ s := le_rho_of_mem_of_lt (𝕋 := 𝕋₁) (mem_kappa.mpr ha) ha_lt_t0
      have hsZ : s ∈ Z := by
        by_contra hs_notZ
        rcases has.eq_or_lt with heq | has_lt
        · exact hs_notZ (heq ▸ haZ)
        · exact hls.not_ge (csInf_le hBbdd ⟨hsK, has_lt, hs_notZ⟩)
      have hfw1 : 𝕋₁.sigma s = t0 := IsLeftScattered.sigma_rho ⟨mem_kappa.mpr ht0K, hls⟩
      have hfw_T : 𝕋.sigma s = t0 :=
        (sigma_kappa_eq_of_mem_of_lt_kappa (𝕋.kappaTop_subset_carrier hsK) ht0K hls).symm.trans hfw1
      have hshift_w := (hy.1 s hsK).sigma_eq
      change w (𝕋.sigma s) = w s + 𝕋.mu s • v s at hshift_w
      rw [hfw_T, hsZ.2.1, hsZ.2.2, smul_zero, add_zero] at hshift_w
      have hsK2 : s ∈ 𝕋.kappaTop2 := mem_kappaTop2_of_lt_kappa hne hsK ht0K hls
      have hshift_v := (hy.2.1 hne s hsK2).sigma_eq
      have heq_s := hy.2.2 s hsK2
      simp only [Pi.zero_apply, add_zero] at heq_s
      have hv_deriv : 𝕋₁.vectorDeltaDeriv v s = -lam * w (𝕋.sigma s) := by
        have h2 : -𝕋₁.vectorDeltaDeriv v s = lam * w (𝕋.sigma s) := by
          simpa [vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne, 𝕋₁, v] using heq_s
        exact eq_of_sub_eq_zero (by linear_combination -h2)
      change v (𝕋₁.sigma s) = v s + 𝕋₁.mu s • 𝕋₁.vectorDeltaDeriv v s at hshift_v
      rw [hfw1, hv_deriv, hfw_T, hshift_w, mul_zero, smul_zero, add_zero, hsZ.2.2] at hshift_v
      exact ht0Z ⟨ht0K, hshift_w, hshift_v⟩
  have hleft : ∀ t ∈ 𝕋.kappaTop, t ≤ a → t ∈ Z := by
    by_contra! hbad
    rcases hbad with ⟨tb, htb, htba, htbZ⟩
    let B : Set ℝ := {t ∈ 𝕋.kappaTop | t < a ∧ t ∉ Z}
    have hBne : B.Nonempty := ⟨tb, htb, lt_of_le_of_ne htba (fun heq ↦ htbZ (heq ▸ haZ)), htbZ⟩
    have hBbdd : BddAbove B := ⟨a, fun _ hu ↦ hu.2.1.le⟩
    let t0 : ℝ := sSup B
    have ht0K : t0 ∈ 𝕋.kappaTop := ((closure_mono (fun _ (hu : _ ∈ B) ↦ hu.1)).trans
      𝕋.isClosed_kappaTop.closure_eq.le) (csSup_mem_closure hBne hBbdd)
    have ht0_le_a : t0 ≤ a := csSup_le hBne fun _ hu ↦ hu.2.1.le
    by_cases ht0Z : t0 ∈ Z
    · have ht0_notB : t0 ∉ B := fun hu ↦ hu.2.2 ht0Z
      have hld1 : 𝕋₁.IsLeftDense t0 := by
        rw [isLeftDense_iff_forall_exists]
        refine ⟨mem_kappa.mpr ht0K, fun ε hε ↦ ?_⟩
        obtain ⟨u, huB, hugt⟩ := exists_lt_of_lt_csSup hBne (by linarith : t0 - ε < sSup B)
        exact ⟨u, mem_kappa.mpr huB.1, hugt,
          lt_of_le_of_ne (le_csSup hBbdd huB) (fun (heq : u = t0) ↦ ht0_notB (heq ▸ huB))⟩
      obtain ⟨t1, ht1K1, ht1gt, ht1t0⟩ :=
        (isLeftDense_iff_forall_exists.mp hld1).2 (1 / (3 * max 1 ‖lam‖)) (by positivity)
      have hstep : max 1 ‖lam‖ * (t0 - t1) ≤ 1 / 3 := by
        have h1 : t0 - t1 < 1 / (3 * max 1 ‖lam‖) := by linarith
        calc max 1 ‖lam‖ * (t0 - t1) ≤ max 1 ‖lam‖ * (1 / (3 * max 1 ‖lam‖)) :=
              mul_le_mul_of_nonneg_left h1.le hC_pos.le
          _ = 1 / 3 := by field_simp [hC_pos.ne']
      have hzero_Icc := eq_zero_on_Icc_of_small_step hK hne hy (mem_kappa.mp ht1K1) ht0K ht1t0.le
        hstep (Or.inr ht0Z.2)
      obtain ⟨u, huB, hugt⟩ := exists_lt_of_lt_csSup hBne (by linarith : t1 < sSup B)
      have hut0 : u < t0 :=
        lt_of_le_of_ne (le_csSup hBbdd huB) (fun (heq : u = t0) ↦ ht0_notB (heq ▸ huB))
      exact huB.2.2 ⟨huB.1, hzero_Icc u ⟨𝕋.kappaTop_subset_carrier huB.1, hugt.le, hut0.le⟩⟩
    · have ht0_lt_a : t0 < a := lt_of_le_of_ne ht0_le_a (fun heq ↦ ht0Z (heq ▸ haZ))
      have hnrd : ¬ 𝕋₁.IsRightDense t0 := fun hrd ↦ by
        have hcls : t0 ∈ closure (Z ∩ Set.Ioi t0) := by
          rw [Metric.mem_closure_iff]; intro ε hε
          obtain ⟨u, hu1, hut0, hult⟩ :=
            (isRightDense_iff_forall_exists.mp hrd).2 (min ε (a - t0))
              (lt_min hε (sub_pos.mpr ht0_lt_a))
          have hua : u < a := by linarith [min_le_right ε (a - t0)]
          have huZ : u ∈ Z := Classical.byContradiction fun hu_notZ ↦
            hut0.not_ge (le_csSup hBbdd ⟨mem_kappa.mp hu1, hua, hu_notZ⟩)
          refine ⟨u, ⟨huZ, hut0⟩, ?_⟩
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hut0)]
          linarith [min_le_left ε (a - t0)]
        exact ht0Z (hZ_closed.closure_subset_iff.mpr Set.inter_subset_left hcls)
      have hrs : t0 < 𝕋₁.sigma t0 :=
        lt_of_le_of_ne (𝕋₁.le_sigma t0) (fun heq ↦
          hnrd (isRightDense_iff.mpr
            ⟨mem_kappa.mpr ht0K, ⟨a, mem_kappa.mpr ha, ht0_lt_a⟩, heq.symm⟩))
      let s : ℝ := 𝕋₁.sigma t0
      have hsK : s ∈ 𝕋.kappaTop := mem_kappa.mp (𝕋₁.sigma_mem (mem_kappa.mpr ht0K))
      have hsa : s ≤ a := sigma_le_of_mem_of_lt (𝕋 := 𝕋₁) (mem_kappa.mpr ha) ht0_lt_a
      have hsZ : s ∈ Z := by
        by_contra hs_notZ
        rcases hsa.eq_or_lt with heq | hsa_lt
        · exact hs_notZ (heq ▸ haZ)
        · exact hrs.not_ge (le_csSup hBbdd ⟨hsK, hsa_lt, hs_notZ⟩)
      have hfw_T : 𝕋.sigma t0 = s :=
        (sigma_kappa_eq_of_mem_of_lt_kappa (𝕋.kappaTop_subset_carrier ht0K) ha ht0_lt_a).symm
      have ht0K2 : t0 ∈ 𝕋.kappaTop2 := mem_kappaTop2_of_lt_kappa hne ht0K hsK hrs
      have hshift_v := (hy.2.1 hne t0 ht0K2).sigma_eq
      have heq_t0 := hy.2.2 t0 ht0K2
      simp only [Pi.zero_apply, add_zero] at heq_t0
      have hv_deriv : 𝕋₁.vectorDeltaDeriv v t0 = -lam * w (𝕋.sigma t0) := by
        have h2 : -𝕋₁.vectorDeltaDeriv v t0 = lam * w (𝕋.sigma t0) := by
          simpa [vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne, 𝕋₁, v] using heq_t0
        exact eq_of_sub_eq_zero (by linear_combination -h2)
      change v (𝕋₁.sigma t0) = v t0 + 𝕋₁.mu t0 • 𝕋₁.vectorDeltaDeriv v t0 at hshift_v
      rw [hv_deriv, hfw_T, hsZ.2.1, mul_zero, smul_zero, add_zero] at hshift_v
      have hv_t0 : v t0 = 0 := hshift_v.symm.trans hsZ.2.2
      have hshift_w := (hy.1 t0 ht0K).sigma_eq
      change w (𝕋.sigma t0) = w t0 + 𝕋.mu t0 • v t0 at hshift_w
      rw [hfw_T, hsZ.2.1, hv_t0, smul_zero, add_zero] at hshift_w
      exact ht0Z ⟨ht0K, hshift_w.symm, hv_t0⟩
  intro t ht
  rcases le_total a t with hat | hta
  · exact (hright t ht hat).2
  · exact (hleft t ht hta).2

/-- Global uniqueness on an arbitrary compact time scale `𝕋`: if `w` solves
`-w^{ΔΔ}(t) = λ * w(σ(t))` on `𝕋.kappaTop2` with `w(a) = 0` and `w^Δ(a) = 0` at some
`a ∈ 𝕋.kappaTop`, then `w t = 0` for all `t ∈ 𝕋` and `𝕋.vectorDeltaDeriv w t = 0` for all
`t ∈ 𝕋.kappaTop`. -/
theorem eq_zero_of_isSecondOrderDynamicSol_zero {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {lam : ℂ} {w : ℝ → ℂ}
    (hy : 𝕋.IsSecondOrderDynamicSol 0 lam w) (hwa : w a = 0)
    (hw'a : 𝕋.vectorDeltaDeriv w a = 0) :
    (∀ t ∈ 𝕋, w t = 0) ∧ (∀ t ∈ 𝕋.kappaTop, 𝕋.vectorDeltaDeriv w t = 0) := by
  have hKset := eq_zero_on_kappaTop_of_isSecondOrderDynamicSol_zero hK ha hy hwa hw'a
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ (hKset t ht).2⟩
  by_cases htK : t ∈ 𝕋.kappaTop
  · exact (hKset t htK).1
  · have hmax : IsGreatest (𝕋 : Set ℝ) t ∧ ¬ 𝕋.IsLeftDense t := by
      by_contra h
      exact htK (mem_kappaTop_iff_not_isGreatest.mpr ⟨ht, h⟩)
    have hlow : ∃ s ∈ 𝕋, s < t :=
      ⟨a, 𝕋.kappaTop_subset_carrier ha, lt_of_le_of_ne (hmax.1.2 (𝕋.kappaTop_subset_carrier ha))
        (fun heq ↦ htK (heq ▸ ha))⟩
    have hls : 𝕋.rho t < t :=
      lt_of_le_of_ne (𝕋.rho_le t) (fun heq ↦ hmax.2 (isLeftDense_iff.mpr ⟨ht, hlow, heq⟩))
    let p : ℝ := 𝕋.rho t
    have hpK : p ∈ 𝕋.kappaTop := mem_kappaTop_of_lt_mem (𝕋.rho_mem ht) ht hls
    have hfw : 𝕋.sigma p = t := IsLeftScattered.sigma_rho ⟨ht, hls⟩
    have hshift := (hy.1 p hpK).sigma_eq
    rw [hfw, (hKset p hpK).1, (hKset p hpK).2, smul_zero, add_zero] at hshift
    exact hshift

/-- Uniqueness for two solutions of `-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))` sharing initial data at
`a ∈ 𝕋.kappaTop`. -/
theorem eq_on_of_isSecondOrderDynamicSol_eq_ivp {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {g : ℝ → ℂ} {lam : ℂ} {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {y₁ y₂ : ℝ → ℂ}
    (h₁ : 𝕋.IsSecondOrderDynamicSol g lam y₁) (h₂ : 𝕋.IsSecondOrderDynamicSol g lam y₂)
    (hya : y₁ a = y₂ a) (hy'a : 𝕋.vectorDeltaDeriv y₁ a = 𝕋.vectorDeltaDeriv y₂ a) :
    (∀ t ∈ 𝕋, y₁ t = y₂ t) ∧
      (∀ t ∈ 𝕋.kappaTop, 𝕋.vectorDeltaDeriv y₁ t = 𝕋.vectorDeltaDeriv y₂ t) := by
  have hsub := h₁.sub h₂
  have hw0 : (fun t ↦ y₁ t - y₂ t) a = 0 := sub_eq_zero.mpr hya
  have hw'0 : 𝕋.vectorDeltaDeriv (fun t ↦ y₁ t - y₂ t) a = 0 := by
    rw [vectorDeltaDeriv_sub (h₁.1 a ha) (h₂.1 a ha), hy'a, sub_self]
  obtain ⟨hw, hw'⟩ := eq_zero_of_isSecondOrderDynamicSol_zero hK ha hsub hw0 hw'0
  refine ⟨fun t ht ↦ sub_eq_zero.mp (hw t ht), fun t ht ↦ ?_⟩
  have h0 := hw' t ht
  rwa [vectorDeltaDeriv_sub (h₁.1 t ht) (h₂.1 t ht), sub_eq_zero] at h0

end Uniqueness

/-! ### 3. Local Weighted-Picard Contraction Solver -/

section Existence

open scoped Topology

private theorem abs_sub_floorPoint_le_of_mu {J : TimeScale} (hKJ : IsCompact (J : Set ℝ))
    {a₀ t x δ : ℝ} (ha₀ : a₀ ∈ J) (ht : t ∈ J) (hx : x ∈ Set.uIoc a₀ t) (hx_ne : x ≠ J.maxPoint)
    (hgrain : ∀ u ∈ J, J.mu u < δ) :
    |J.floorPoint x - a₀| ≤ |x - a₀| + δ ∧
      |J.sigma (J.floorPoint x) - a₀| ≤ |x - a₀| + δ := by
  have hx_ge : J.minPoint ≤ x :=
    (le_min (minPoint_le_of_mem hKJ ha₀) (minPoint_le_of_mem hKJ ht)).trans hx.1.le
  have hx_lt : x < J.maxPoint :=
    lt_of_le_of_ne (hx.2.trans (max_le (le_maxPoint_of_mem hKJ ha₀) (le_maxPoint_of_mem hKJ ht)))
      hx_ne
  let u : ℝ := J.floorPoint x
  have huJ : u ∈ J := floorPoint_mem hKJ x
  have hux : u ≤ x := floorPoint_le_of_ge_minPoint hKJ hx_ge
  have hδ : 0 < δ := (J.mu_nonneg a₀).trans_lt (hgrain a₀ ha₀)
  have hx_sub_u : x - u < δ := by
    by_cases hxJ : x ∈ J
    · have hueq : u = x := floorPoint_eq_self hxJ; linarith
    · have hIoo := mem_Ioo_floorPoint_sigma_of_notMem hKJ hx_ge hx_lt hxJ
      have hg := hgrain u huJ; rw [mu_def] at hg; linarith [hIoo.2]
  have hfw_sub : |J.sigma u - u| < δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (J.le_sigma u)), ← mu_def]; exact hgrain u huJ
  have h1 : |u - a₀| ≤ |x - a₀| + δ := by
    rcases le_total a₀ x with hax | hxa
    · have hau : a₀ ≤ u := le_floorPoint_of_mem ha₀ hax
      rw [abs_of_nonneg (sub_nonneg.mpr hau), abs_of_nonneg (sub_nonneg.mpr hax)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (hux.trans hxa)), abs_of_nonpos (sub_nonpos.mpr hxa)]
      linarith
  have h2 : |J.sigma u - a₀| ≤ |x - a₀| + δ := by
    have htri : |J.sigma u - a₀| ≤ |J.sigma u - u| + |u - a₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le (J.sigma u - u) (u - a₀)
    rcases le_total a₀ x with hax | hxa
    · have hau : a₀ ≤ u := le_floorPoint_of_mem ha₀ hax
      rw [abs_of_nonneg (sub_nonneg.mpr hau)] at htri
      rw [abs_of_nonneg (sub_nonneg.mpr hax)]; linarith
    · by_cases hxJ : x ∈ J
      · have hueq : u = x := floorPoint_eq_self hxJ
        rw [← hueq]; linarith
      · have hIoo := mem_Ioo_floorPoint_sigma_of_notMem hKJ hx_ge hx_lt hxJ
        have hfw_le : J.sigma u ≤ a₀ := sigma_le_of_mem_of_lt ha₀ (hIoo.1.trans_le hxa)
        rw [abs_of_nonpos (sub_nonpos.mpr hfw_le), abs_of_nonpos (sub_nonpos.mpr hxa)]
        linarith [hIoo.2]
  exact ⟨h1, h2⟩

private theorem norm_integral_exp_bound {a₀ t L δ M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {F : ℝ → ℂ} (_hint : IntervalIntegrable F MeasureTheory.volume a₀ t)
    (hF : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a₀ t →
      ‖F x‖ ≤ M * Real.exp (L * (|x - a₀| + δ))) :
    ‖∫ x in a₀..t, F x‖ ≤ M * (Real.exp (L * δ) / L) * Real.exp (L * |t - a₀|) := by
  rcases le_total a₀ t with hat | hta
  · have hbi : IntervalIntegrable (fun x ↦ M * Real.exp (L * (x - a₀ + δ)))
        MeasureTheory.volume a₀ t :=
      (((continuous_id.sub continuous_const).add continuous_const).const_mul L).rexp.const_mul
        M |>.intervalIntegrable a₀ t
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hat (by
      filter_upwards [hF] with x hx hm
      have hx' := hx (by rwa [Set.uIoc_of_le hat])
      rwa [abs_of_nonneg (sub_nonneg.mpr hm.1.le)] at hx') hbi
    have hd : ∀ x ∈ Set.uIcc a₀ t, HasDerivAt (fun s ↦ M * Real.exp (L * (s - a₀ + δ)) / L)
        (M * Real.exp (L * (x - a₀ + δ))) x := fun x _ ↦ by
      have hd1 := ((((hasDerivAt_id x).sub_const a₀).add_const δ).const_mul L).exp.const_mul M
        |>.div_const L
      convert hd1 using 1
      · simp only [id_eq]
      · simp only [id_eq]; field_simp [hL.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hbi, sub_self, zero_add,
      show L * (t - a₀ + δ) = L * δ + L * (t - a₀) by ring, Real.exp_add] at hnorm
    rw [abs_of_nonneg (sub_nonneg.mpr hat)]
    have h0 : 0 ≤ M * Real.exp (L * δ) / L := by positivity
    linarith [hnorm, show M * (Real.exp (L * δ) * Real.exp (L * (t - a₀))) / L =
      M * (Real.exp (L * δ) / L) * Real.exp (L * (t - a₀)) by ring]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hbi : IntervalIntegrable (fun x ↦ M * Real.exp (L * (a₀ - x + δ)))
        MeasureTheory.volume t a₀ :=
      ((continuous_const.sub continuous_id).add continuous_const |>.const_mul L).rexp.const_mul
        M |>.intervalIntegrable t a₀
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hta (by
      filter_upwards [hF] with x hx hm
      have hm' : x ∈ Set.uIoc a₀ t := by rwa [Set.uIoc_of_ge hta]
      have hx' := hx hm'
      rwa [abs_of_nonpos (sub_nonpos.mpr hm.2), neg_sub] at hx') hbi
    have hd : ∀ x ∈ Set.uIcc t a₀, HasDerivAt (fun s ↦ -(M * Real.exp (L * (a₀ - s + δ)) / L))
        (M * Real.exp (L * (a₀ - x + δ))) x := fun x _ ↦ by
      have hd1 := (((((hasDerivAt_id x).const_sub a₀).add_const δ).const_mul L).exp.const_mul M
        |>.div_const L).neg
      convert hd1 using 1
      · funext s; simp only [Pi.neg_apply, id_eq]
      · simp only [id_eq, mul_neg, mul_one]; field_simp [hL.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hbi, sub_self, zero_add,
      show L * (a₀ - t + δ) = L * δ + L * (a₀ - t) by ring, Real.exp_add] at hnorm
    rw [abs_of_nonpos (sub_nonpos.mpr hta), neg_sub]
    have h0 : 0 ≤ M * Real.exp (L * δ) / L := by positivity
    linarith [hnorm, show -(M * Real.exp (L * δ) / L) -
        -(M * (Real.exp (L * δ) * Real.exp (L * (a₀ - t))) / L) =
      M * (Real.exp (L * δ) / L) * Real.exp (L * (a₀ - t)) -
        M * Real.exp (L * δ) / L by ring]

private theorem sigma_integrand_bdd_cont {J : TimeScale} (hKJ : IsCompact (J : Set ℝ))
    {g : ℝ → ℂ} (hg_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g u‖ ≤ Cg)
    (hg_cont : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g J.kappaTop u)
    {u : ℝ → ℂ} (hu_cont : ContinuousOn u (J : Set ℝ)) (lam : ℂ) :
    (∃ C, ∀ s ∈ J.kappaTop, ‖g s - lam * u (J.sigma s)‖ ≤ C) ∧
      (∀ s ∈ J.kappaTop, J.sigma s = s →
        ContinuousWithinAt (fun r ↦ g r - lam * u (J.sigma r)) J.kappaTop s) := by
  rcases hg_bdd with ⟨Cg, hCg⟩
  rcases hKJ.exists_bound_of_continuousOn hu_cont with ⟨Cu, hCu⟩
  refine ⟨⟨Cg + ‖lam‖ * Cu, fun s hs ↦ ?_⟩, fun s hs hfw ↦ ?_⟩
  · calc ‖g s - lam * u (J.sigma s)‖ ≤ ‖g s‖ + ‖lam‖ * ‖u (J.sigma s)‖ := by
          rw [← norm_mul lam]; exact norm_sub_le _ _
      _ ≤ Cg + ‖lam‖ * Cu := add_le_add (hCg s hs) (mul_le_mul_of_nonneg_left
          (hCu _ (J.sigma_mem (J.kappaTop_subset_carrier hs))) (norm_nonneg lam))
  · have hcomp : ContinuousWithinAt (fun r ↦ u (J.sigma r)) J.kappaTop s :=
      (hu_cont _ (J.sigma_mem (J.kappaTop_subset_carrier hs))).comp
        ((continuousWithinAt_sigma (J.kappaTop_subset_carrier hs) hfw).mono
          J.kappaTop_subset_carrier)
        (fun r hr ↦ J.sigma_mem (J.kappaTop_subset_carrier hr))
    exact (hg_cont s hs hfw).sub (continuousWithinAt_const.mul hcomp)

private noncomputable def picardIter (J : TimeScale) (a₀ : ℝ) (η ζ : ℂ → ℂ) (g : ℝ → ℂ) :
    ℕ → ℂ → ℝ → ℂ × ℂ
  | 0, lam, _ => (η lam, ζ lam)
  | m + 1, lam, t =>
      (η lam + J.deltaAntideriv (fun s ↦ (picardIter J a₀ η ζ g m lam s).2) a₀ t,
        ζ lam + J.deltaAntideriv
          (fun s ↦ g s - lam * (picardIter J a₀ η ζ g m lam (J.sigma s)).1) a₀ t)

private theorem picardIter_continuousOn {J : TimeScale} (hKJ : IsCompact (J : Set ℝ))
    {a₀ : ℝ} (ha₀ : a₀ ∈ J) (η ζ : ℂ → ℂ) {g : ℝ → ℂ}
    (hg_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g u‖ ≤ Cg)
    (hg_cont : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g J.kappaTop u)
    (m : ℕ) (lam : ℂ) :
    ContinuousOn (fun t ↦ (picardIter J a₀ η ζ g m lam t).1) (J : Set ℝ) ∧
      ContinuousOn (fun t ↦ (picardIter J a₀ η ζ g m lam t).2) (J : Set ℝ) := by
  induction m with
  | zero => exact ⟨continuousOn_const, continuousOn_const⟩
  | succ m ih =>
    have hb1 :=
      (isCompact_kappaTop hKJ).exists_bound_of_continuousOn (ih.2.mono J.kappaTop_subset_carrier)
    have hc1 : ∀ u ∈ J.kappaTop, J.sigma u = u →
        ContinuousWithinAt (fun s ↦ (picardIter J a₀ η ζ g m lam s).2) J.kappaTop u :=
      fun u hu _ ↦ (ih.2 u (J.kappaTop_subset_carrier hu)).mono J.kappaTop_subset_carrier
    obtain ⟨hb2, hc2⟩ := sigma_integrand_bdd_cont hKJ hg_bdd hg_cont ih.1 lam
    exact ⟨continuousOn_const.add (continuousOn_deltaAntideriv hKJ hb1 hc1 ha₀),
      continuousOn_const.add (continuousOn_deltaAntideriv hKJ hb2 hc2 ha₀)⟩

private theorem picardIter_const_poly {J : TimeScale} (hKJ : IsCompact (J : Set ℝ))
    {a₀ : ℝ} (ha₀ : a₀ ∈ J) (c_y c_v : ℂ) {g₀ : ℝ → ℂ}
    (hg_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g₀ u‖ ≤ Cg)
    (hg_cont : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g₀ J.kappaTop u)
    (m : ℕ) :
    ∃ P Q : ℕ → ℝ → ℂ,
      (∀ d, ContinuousOn (P d) (J : Set ℝ) ∧ ContinuousOn (Q d) (J : Set ℝ)) ∧
      (∀ lam : ℂ, ∀ t ∈ J,
        picardIter J a₀ (fun _ ↦ c_y) (fun _ ↦ c_v) g₀ m lam t =
          (∑ d ∈ Finset.range (m + 1), P d t * lam ^ d,
            ∑ d ∈ Finset.range (m + 1), Q d t * lam ^ d)) := by
  induction m with
  | zero =>
    refine ⟨fun _ _ ↦ c_y, fun _ _ ↦ c_v, fun _ ↦ ⟨continuousOn_const, continuousOn_const⟩, ?_⟩
    intro lam t _; simp [picardIter]
  | succ m ih =>
    rcases ih with ⟨P, Q, hPQ_cont, hPQ_eq⟩
    let P' : ℕ → ℝ → ℂ := fun d t ↦
      (if d = 0 then c_y else 0) + if d ≤ m then J.deltaAntideriv (Q d) a₀ t else 0
    let Q' : ℕ → ℝ → ℂ := fun d t ↦ match d with
      | 0 => c_v + J.deltaAntideriv g₀ a₀ t
      | k + 1 => if k ≤ m then -J.deltaAntideriv (fun s ↦ P k (J.sigma s)) a₀ t else 0
    have hfw_bc : ∀ d, (∃ C, ∀ s ∈ J.kappaTop, ‖P d (J.sigma s)‖ ≤ C) ∧
        (∀ s ∈ J.kappaTop, J.sigma s = s →
          ContinuousWithinAt (fun r ↦ P d (J.sigma r)) J.kappaTop s) := fun d ↦ by
      rcases hKJ.exists_bound_of_continuousOn (hPQ_cont d).1 with ⟨C, hC⟩
      refine ⟨⟨C, fun s hs ↦ hC _ (J.sigma_mem (J.kappaTop_subset_carrier hs))⟩, fun s hs hfw ↦ ?_⟩
      exact ((hPQ_cont d).1 _ (J.sigma_mem (J.kappaTop_subset_carrier hs))).comp
        ((continuousWithinAt_sigma (J.kappaTop_subset_carrier hs) hfw).mono
          J.kappaTop_subset_carrier)
        (fun r hr ↦ J.sigma_mem (J.kappaTop_subset_carrier hr))
    have hP'_cont : ∀ d, ContinuousOn (P' d) (J : Set ℝ) := fun d ↦ by
      refine continuousOn_const.add ?_
      split_ifs with hdm
      · exact continuousOn_deltaAntideriv hKJ
          ((isCompact_kappaTop hKJ).exists_bound_of_continuousOn
            ((hPQ_cont d).2.mono J.kappaTop_subset_carrier))
          (fun u hu _ ↦ ((hPQ_cont d).2 u (J.kappaTop_subset_carrier hu)).mono
            J.kappaTop_subset_carrier) ha₀
      · exact continuousOn_const
    have hQ'_cont : ∀ d, ContinuousOn (Q' d) (J : Set ℝ) := fun d ↦ by
      cases d with
      | zero => exact continuousOn_const.add (continuousOn_deltaAntideriv hKJ hg_bdd hg_cont ha₀)
      | succ k =>
        dsimp [Q']; split_ifs with hkm
        · exact (continuousOn_deltaAntideriv hKJ (hfw_bc k).1 (hfw_bc k).2 ha₀).neg
        · exact continuousOn_const
    refine ⟨P', Q', fun d ↦ ⟨hP'_cont d, hQ'_cont d⟩, fun lam t ht ↦ ?_⟩
    have h1 : (picardIter J a₀ (fun _ ↦ c_y) (fun _ ↦ c_v) g₀ (m + 1) lam t).1 =
        ∑ d ∈ Finset.range (m + 2), P' d t * lam ^ d := by
      have hcongr1 : J.deltaAntideriv
            (fun s ↦ (picardIter J a₀ (fun _ ↦ c_y) (fun _ ↦ c_v) g₀ m lam s).2) a₀ t =
          J.deltaAntideriv (fun s ↦ ∑ d ∈ Finset.range (m + 1), Q d s * lam ^ d) a₀ t := by
        simp only [deltaAntideriv_def]
        exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦
          congrArg Prod.snd (hPQ_eq lam (J.floorPoint x) (floorPoint_mem hKJ x)))
      have hint_Q : ∀ d ∈ Finset.range (m + 1),
          IntervalIntegrable (fun x ↦ Q d (J.floorPoint x) * lam ^ d) MeasureTheory.volume a₀ t :=
        fun d _ ↦ (intervalIntegrable_comp_floorPoint hKJ
          ((isCompact_kappaTop hKJ).exists_bound_of_continuousOn
            ((hPQ_cont d).2.mono J.kappaTop_subset_carrier))
          (fun u hu _ ↦ ((hPQ_cont d).2 u (J.kappaTop_subset_carrier hu)).mono
            J.kappaTop_subset_carrier)
          ha₀ ht).mul_const _
      change c_y + J.deltaAntideriv _ a₀ t = _
      rw [hcongr1, deltaAntideriv_def]
      simp_rw [intervalIntegral.integral_finsetSum hint_Q, intervalIntegral.integral_mul_const]
      rw [Finset.sum_range_succ (f := fun d ↦ P' d t * lam ^ d) (m + 1),
        show P' (m + 1) t * lam ^ (m + 1) = 0 by simp [P'], add_zero]
      have hsplit : ∑ d ∈ Finset.range (m + 1), P' d t * lam ^ d =
          (∑ d ∈ Finset.range (m + 1), (if d = 0 then c_y else 0) * lam ^ d) +
            ∑ d ∈ Finset.range (m + 1),
              (if d ≤ m then J.deltaAntideriv (Q d) a₀ t else 0) * lam ^ d := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ by dsimp [P']; ring
      rw [hsplit]
      congr 1
      · simp
      · exact (Finset.sum_congr rfl fun d hd ↦ by
          simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hd), deltaAntideriv_def]).symm
    have h2 : (picardIter J a₀ (fun _ ↦ c_y) (fun _ ↦ c_v) g₀ (m + 1) lam t).2 =
        ∑ d ∈ Finset.range (m + 2), Q' d t * lam ^ d := by
      have hcongr2 : J.deltaAntideriv
            (fun s ↦ g₀ s - lam * (picardIter J a₀ (fun _ ↦ c_y) (fun _ ↦ c_v) g₀ m lam
              (J.sigma s)).1) a₀ t =
          J.deltaAntideriv
            (fun s ↦ g₀ s - ∑ d ∈ Finset.range (m + 1), P d (J.sigma s) * lam ^ (d + 1))
            a₀ t := by
        simp only [deltaAntideriv_def]
        exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ by
          rw [congrArg Prod.fst (hPQ_eq lam (J.sigma (J.floorPoint x))
            (J.sigma_mem (floorPoint_mem hKJ x))), Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_succ']; ring)
      have hint_g : IntervalIntegrable (fun x ↦ g₀ (J.floorPoint x)) MeasureTheory.volume a₀ t :=
        intervalIntegrable_comp_floorPoint hKJ hg_bdd hg_cont ha₀ ht
      have hint_P : ∀ d ∈ Finset.range (m + 1),
          IntervalIntegrable (fun x ↦ P d (J.sigma (J.floorPoint x)) * lam ^ (d + 1))
            MeasureTheory.volume a₀ t := fun d _ ↦
        (intervalIntegrable_comp_floorPoint hKJ (hfw_bc d).1 (hfw_bc d).2 ha₀ ht).mul_const _
      change c_v + J.deltaAntideriv _ a₀ t = _
      rw [hcongr2, deltaAntideriv_def]
      have hsub_int : ∫ x in a₀..t,
            g₀ (J.floorPoint x) -
              ∑ d ∈ Finset.range (m + 1), P d (J.sigma (J.floorPoint x)) * lam ^ (d + 1) =
          (∫ x in a₀..t, g₀ (J.floorPoint x)) -
            ∑ d ∈ Finset.range (m + 1),
              (∫ x in a₀..t, P d (J.sigma (J.floorPoint x))) * lam ^ (d + 1) := by
        have hsum_fn : (fun x ↦ g₀ (J.floorPoint x) - ∑ d ∈ Finset.range (m + 1),
              P d (J.sigma (J.floorPoint x)) * lam ^ (d + 1)) =
            fun x ↦ g₀ (J.floorPoint x) - (∑ d ∈ Finset.range (m + 1),
              fun y ↦ P d (J.sigma (J.floorPoint y)) * lam ^ (d + 1)) x := by
          ext x; simp
        rw [hsum_fn, intervalIntegral.integral_sub hint_g
            (IntervalIntegrable.sum (Finset.range (m + 1)) hint_P)]
        simp_rw [Finset.sum_apply, intervalIntegral.integral_finsetSum hint_P,
          intervalIntegral.integral_mul_const]
      rw [hsub_int, Finset.sum_range_succ' (f := fun d ↦ Q' d t * lam ^ d) (m + 1), pow_zero,
        mul_one, add_comm]
      have hsum_eq : ∑ d ∈ Finset.range (m + 1), Q' (d + 1) t * lam ^ (d + 1) =
          -∑ d ∈ Finset.range (m + 1),
            (∫ x in a₀..t, P d (J.sigma (J.floorPoint x))) * lam ^ (d + 1) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun d hd ↦ by
          dsimp [Q']; simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hd), deltaAntideriv_def]
      rw [hsum_eq, ← deltaAntideriv_def, sub_eq_add_neg, add_assoc]
      dsimp [Q']; ring
    exact Prod.ext h1 h2

private theorem picardIter_affine {J : TimeScale} (hKJ : IsCompact (J : Set ℝ))
    {a₀ : ℝ} (ha₀ : a₀ ∈ J) (η ζ : ℂ → ℂ) {g : ℝ → ℂ}
    (hg_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g u‖ ≤ Cg)
    (hg_cont : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g J.kappaTop u)
    (m : ℕ) (lam : ℂ) {t : ℝ} (ht : t ∈ J) :
    picardIter J a₀ η ζ g m lam t =
      (η lam * (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 m lam t).1 +
        ζ lam * (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 m lam t).1 +
        (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g m lam t).1,
       η lam * (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 m lam t).2 +
        ζ lam * (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 m lam t).2 +
        (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g m lam t).2) := by
  induction m generalizing t with
  | zero => ext <;> simp [picardIter]
  | succ m ih =>
    have h0_bdd : ∃ C : ℝ, ∀ u ∈ J.kappaTop, ‖(0 : ℝ → ℂ) u‖ ≤ C := ⟨0, fun _ _ ↦ by simp⟩
    have h0_cont : ∀ u ∈ J.kappaTop, J.sigma u = u →
        ContinuousWithinAt (0 : ℝ → ℂ) J.kappaTop u := fun _ _ _ ↦ continuousWithinAt_const
    have hcA := picardIter_continuousOn hKJ ha₀ (fun _ ↦ 1) (fun _ ↦ 0) h0_bdd h0_cont m lam
    have hcB := picardIter_continuousOn hKJ ha₀ (fun _ ↦ 0) (fun _ ↦ 1) h0_bdd h0_cont m lam
    have hcC := picardIter_continuousOn hKJ ha₀ (fun _ ↦ 0) (fun _ ↦ 0) hg_bdd hg_cont m lam
    have intV : ∀ {v : ℝ → ℂ}, ContinuousOn v (J : Set ℝ) →
        IntervalIntegrable (fun x ↦ v (J.floorPoint x)) MeasureTheory.volume a₀ t :=
      fun hv ↦ intervalIntegrable_comp_floorPoint hKJ
        ((isCompact_kappaTop hKJ).exists_bound_of_continuousOn (hv.mono J.kappaTop_subset_carrier))
        (fun u hu _ ↦ (hv u (J.kappaTop_subset_carrier hu)).mono J.kappaTop_subset_carrier) ha₀ ht
    have intU : ∀ {g' u : ℝ → ℂ}, (∃ C, ∀ s ∈ J.kappaTop, ‖g' s‖ ≤ C) →
        (∀ s ∈ J.kappaTop, J.sigma s = s → ContinuousWithinAt g' J.kappaTop s) →
        ContinuousOn u (J : Set ℝ) →
        IntervalIntegrable (fun x ↦ g' (J.floorPoint x) - lam * u (J.sigma (J.floorPoint x)))
          MeasureTheory.volume a₀ t := fun hgb hgc hu ↦ by
      obtain ⟨hb, hc⟩ := sigma_integrand_bdd_cont hKJ hgb hgc hu lam
      exact intervalIntegrable_comp_floorPoint hKJ hb hc ha₀ ht
    have h1 : (picardIter J a₀ η ζ g (m + 1) lam t).1 =
        η lam * (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 (m + 1) lam t).1 +
          ζ lam * (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 (m + 1) lam t).1 +
          (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g (m + 1) lam t).1 := by
      have heq_fn : (fun x ↦ (picardIter J a₀ η ζ g m lam (J.floorPoint x)).2) =
          (fun x ↦ η lam * (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 m lam (J.floorPoint x)).2 +
            ζ lam * (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 m lam (J.floorPoint x)).2 +
            (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g m lam (J.floorPoint x)).2) := by
        ext x; exact congrArg Prod.snd (ih (floorPoint_mem hKJ x))
      have hint_eq : J.deltaAntideriv (fun s ↦ (picardIter J a₀ η ζ g m lam s).2) a₀ t =
          η lam * J.deltaAntideriv
              (fun s ↦ (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 m lam s).2) a₀ t +
            ζ lam * J.deltaAntideriv
              (fun s ↦ (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 m lam s).2) a₀ t +
            J.deltaAntideriv
              (fun s ↦ (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g m lam s).2) a₀ t := by
        simp only [deltaAntideriv_def, heq_fn]
        rw [intervalIntegral.integral_add
            (((intV hcA.2).const_mul _).add ((intV hcB.2).const_mul _)) (intV hcC.2),
          intervalIntegral.integral_add ((intV hcA.2).const_mul _) ((intV hcB.2).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change η lam + J.deltaAntideriv _ a₀ t = _
      rw [hint_eq]; simp [picardIter]; ring
    have h2 : (picardIter J a₀ η ζ g (m + 1) lam t).2 =
        η lam * (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 (m + 1) lam t).2 +
          ζ lam * (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 (m + 1) lam t).2 +
          (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g (m + 1) lam t).2 := by
      have heq_fn : (fun x ↦ g (J.floorPoint x) -
            lam * (picardIter J a₀ η ζ g m lam (J.sigma (J.floorPoint x))).1) =
          (fun x ↦ η lam * ((0 : ℝ → ℂ) (J.floorPoint x) - lam *
              (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 m lam
                (J.sigma (J.floorPoint x))).1) +
            ζ lam * ((0 : ℝ → ℂ) (J.floorPoint x) - lam *
              (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 m lam
                (J.sigma (J.floorPoint x))).1) +
            (g (J.floorPoint x) - lam *
              (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g m lam
                (J.sigma (J.floorPoint x))).1)) := by
        ext x; rw [congrArg Prod.fst (ih (J.sigma_mem (floorPoint_mem hKJ x)))]; simp; ring
      have hIA := intU h0_bdd h0_cont hcA.1
      have hIB := intU h0_bdd h0_cont hcB.1
      have hIC := intU hg_bdd hg_cont hcC.1
      have hint_eq : J.deltaAntideriv
            (fun s ↦ g s - lam * (picardIter J a₀ η ζ g m lam (J.sigma s)).1) a₀ t =
          η lam * J.deltaAntideriv (fun s ↦ (0 : ℝ → ℂ) s - lam *
              (picardIter J a₀ (fun _ ↦ 1) (fun _ ↦ 0) 0 m lam (J.sigma s)).1) a₀ t +
            ζ lam * J.deltaAntideriv (fun s ↦ (0 : ℝ → ℂ) s - lam *
              (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 m lam (J.sigma s)).1) a₀ t +
            J.deltaAntideriv (fun s ↦ g s - lam *
              (picardIter J a₀ (fun _ ↦ 0) (fun _ ↦ 0) g m lam (J.sigma s)).1) a₀ t := by
        simp only [deltaAntideriv_def, heq_fn]
        rw [intervalIntegral.integral_add ((hIA.const_mul _).add (hIB.const_mul _)) hIC,
          intervalIntegral.integral_add (hIA.const_mul _) (hIB.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change ζ lam + J.deltaAntideriv _ a₀ t = _
      rw [hint_eq]; simp [picardIter]; ring
    exact Prod.ext h1 h2

private theorem picardIter_diff_bound {J : TimeScale} (hKJ : IsCompact (J : Set ℝ))
    {a₀ R : ℝ} (ha₀ : a₀ ∈ J) (hR : 0 < R)
    {g : ℝ → ℂ} (hg_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g u‖ ≤ Cg)
    (hg_cont : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g J.kappaTop u)
    (hgrain : ∀ u ∈ J, J.mu u < (2 * max 1 R * Real.exp 1)⁻¹)
    (η ζ : ℂ → ℂ) (hη_cont : ContinuousOn η (Metric.closedBall 0 R))
    (hζ_cont : ContinuousOn ζ (Metric.closedBall 0 R)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (m : ℕ) (lam : ℂ), lam ∈ Metric.closedBall (0 : ℂ) R → ∀ t ∈ J,
      let L : ℝ := 2 * max 1 R * Real.exp 1
      ‖(picardIter J a₀ η ζ g (m + 1) lam t).1 - (picardIter J a₀ η ζ g m lam t).1‖ ≤
        M₀ * (1 / 2 : ℝ) ^ m * Real.exp (L * |t - a₀|) ∧
      ‖(picardIter J a₀ η ζ g (m + 1) lam t).2 - (picardIter J a₀ η ζ g m lam t).2‖ ≤
        M₀ * (1 / 2 : ℝ) ^ m * Real.exp (L * |t - a₀|) := by
  let L : ℝ := 2 * max 1 R * Real.exp 1
  let δ : ℝ := L⁻¹
  have hL : 0 < L := by positivity
  rcases hg_bdd with ⟨Cg, hCg⟩
  rcases (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hη_cont with ⟨Cη, hCη⟩
  rcases (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hζ_cont with ⟨Cζ, hCζ⟩
  let D : ℝ := J.maxPoint - J.minPoint
  have hD : 0 ≤ D := sub_nonneg.mpr (minPoint_le_of_mem hKJ (maxPoint_mem hKJ))
  let M₀ : ℝ := max (max Cζ 0 * D) ((max Cg 0 + R * max Cη 0) * D)
  have hM₀ : 0 ≤ M₀ := le_max_of_le_left (mul_nonneg (le_max_right Cζ 0) hD)
  refine ⟨M₀, hM₀, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro lam hlam t ht
    have hta : |t - a₀| ≤ D := abs_le.mpr
      ⟨by linarith [minPoint_le_of_mem hKJ ht, le_maxPoint_of_mem hKJ ha₀],
       by linarith [le_maxPoint_of_mem hKJ ht, minPoint_le_of_mem hKJ ha₀]⟩
    have hexp_ge : 1 ≤ Real.exp (L * |t - a₀|) := Real.one_le_exp (by positivity)
    have hlam_le : ‖lam‖ ≤ R := by simpa using hlam
    have hlip1 := norm_deltaAntideriv_sub_le hKJ (C := max Cζ 0)
      (fun _ _ ↦ (hCζ lam hlam).trans (le_max_left _ _))
      (fun _ _ _ ↦ continuousWithinAt_const) ha₀ ha₀ ht
    rw [deltaAntideriv_self, sub_zero] at hlip1
    have h1 : ‖(picardIter J a₀ η ζ g 1 lam t).1 - (picardIter J a₀ η ζ g 0 lam t).1‖ ≤
        M₀ * (1 / 2 : ℝ) ^ 0 * Real.exp (L * |t - a₀|) := by
      rw [show (picardIter J a₀ η ζ g 1 lam t).1 - (picardIter J a₀ η ζ g 0 lam t).1 =
        J.deltaAntideriv (fun _ ↦ ζ lam) a₀ t by simp [picardIter]]
      calc ‖J.deltaAntideriv (fun _ ↦ ζ lam) a₀ t‖ ≤ max Cζ 0 * |t - a₀| := hlip1
        _ ≤ max Cζ 0 * D := mul_le_mul_of_nonneg_left hta (le_max_right _ _)
        _ ≤ M₀ := le_max_left _ _
        _ ≤ M₀ * (1 / 2 : ℝ) ^ 0 * Real.exp (L * |t - a₀|) := by
            simpa using mul_le_mul_of_nonneg_left hexp_ge hM₀
    have hlip2 := norm_deltaAntideriv_sub_le hKJ (C := max Cg 0 + R * max Cη 0)
      (fun u hu ↦ by
        calc ‖g u - lam * η lam‖ ≤ ‖g u‖ + ‖lam‖ * ‖η lam‖ := by
              rw [← norm_mul lam]; exact norm_sub_le _ _
          _ ≤ max Cg 0 + R * max Cη 0 := add_le_add ((hCg u hu).trans (le_max_left _ _))
              (mul_le_mul hlam_le ((hCη lam hlam).trans (le_max_left _ _))
                (norm_nonneg _) (le_trans (norm_nonneg lam) hlam_le)))
      (fun u hu hfw ↦ (hg_cont u hu hfw).sub continuousWithinAt_const) ha₀ ha₀ ht
    rw [deltaAntideriv_self, sub_zero] at hlip2
    have h2 : ‖(picardIter J a₀ η ζ g 1 lam t).2 - (picardIter J a₀ η ζ g 0 lam t).2‖ ≤
        M₀ * (1 / 2 : ℝ) ^ 0 * Real.exp (L * |t - a₀|) := by
      rw [show (picardIter J a₀ η ζ g 1 lam t).2 - (picardIter J a₀ η ζ g 0 lam t).2 =
        J.deltaAntideriv (fun s ↦ g s - lam * η lam) a₀ t by simp [picardIter]]
      calc ‖J.deltaAntideriv (fun s ↦ g s - lam * η lam) a₀ t‖
          ≤ (max Cg 0 + R * max Cη 0) * |t - a₀| := hlip2
        _ ≤ (max Cg 0 + R * max Cη 0) * D := mul_le_mul_of_nonneg_left hta (by positivity)
        _ ≤ M₀ := le_max_right _ _
        _ ≤ M₀ * (1 / 2 : ℝ) ^ 0 * Real.exp (L * |t - a₀|) := by
            simpa using mul_le_mul_of_nonneg_left hexp_ge hM₀
    exact ⟨h1, h2⟩
  | succ m ih =>
    intro lam hlam t ht
    have hc_m := picardIter_continuousOn hKJ ha₀ η ζ ⟨Cg, hCg⟩ hg_cont m lam
    have hc_m1 := picardIter_continuousOn hKJ ha₀ η ζ ⟨Cg, hCg⟩ hg_cont (m + 1) lam
    have hLδ : Real.exp (L * δ) / L = 1 / (2 * max 1 R) := by
      rw [mul_inv_cancel₀ hL.ne']; dsimp [L]; field_simp
    have hhalf : Real.exp (L * δ) / L ≤ 1 / 2 := by
      rw [hLδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [le_max_left 1 R])
    have hRhalf : R * (Real.exp (L * δ) / L) ≤ 1 / 2 := by
      rw [hLδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_max_right 1 R]
    have hint_v : ∀ {v : ℝ → ℂ}, ContinuousOn v (J : Set ℝ) →
        IntervalIntegrable (fun x ↦ v (J.floorPoint x)) MeasureTheory.volume a₀ t :=
      fun hv ↦ intervalIntegrable_comp_floorPoint hKJ
        ((isCompact_kappaTop hKJ).exists_bound_of_continuousOn (hv.mono J.kappaTop_subset_carrier))
        (fun u hu _ ↦ (hv u (J.kappaTop_subset_carrier hu)).mono J.kappaTop_subset_carrier) ha₀ ht
    have h1 : ‖(picardIter J a₀ η ζ g (m + 2) lam t).1 -
          (picardIter J a₀ η ζ g (m + 1) lam t).1‖ ≤
        M₀ * (1 / 2 : ℝ) ^ (m + 1) * Real.exp (L * |t - a₀|) := by
      change ‖(η lam + J.deltaAntideriv (fun s ↦ (picardIter J a₀ η ζ g (m + 1) lam s).2) a₀ t) -
        (η lam + J.deltaAntideriv (fun s ↦ (picardIter J a₀ η ζ g m lam s).2) a₀ t)‖ ≤ _
      rw [add_sub_add_left_eq_sub, deltaAntideriv_def, deltaAntideriv_def,
        ← intervalIntegral.integral_sub (hint_v hc_m1.2) (hint_v hc_m.2)]
      have hbd := norm_integral_exp_bound (a₀ := a₀) (t := t) (δ := δ) (M := M₀ * (1 / 2 : ℝ) ^ m)
        hL (by positivity) ((hint_v hc_m1.2).sub (hint_v hc_m.2)) (by
          filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume J.maxPoint]
            with x hx_ne hx_mem
          have hfloor := (abs_sub_floorPoint_le_of_mu hKJ ha₀ ht hx_mem hx_ne hgrain).1
          exact (ih lam hlam _ (floorPoint_mem hKJ x)).2.trans
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfloor hL.le)) (by positivity)))
      calc _ ≤ M₀ * (1 / 2 : ℝ) ^ m * (Real.exp (L * δ) / L) * Real.exp (L * |t - a₀|) := hbd
        _ ≤ M₀ * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) * Real.exp (L * |t - a₀|) := by gcongr
        _ = M₀ * (1 / 2 : ℝ) ^ (m + 1) * Real.exp (L * |t - a₀|) := by rw [pow_succ]; ring
    have h2 : ‖(picardIter J a₀ η ζ g (m + 2) lam t).2 -
          (picardIter J a₀ η ζ g (m + 1) lam t).2‖ ≤
        M₀ * (1 / 2 : ℝ) ^ (m + 1) * Real.exp (L * |t - a₀|) := by
      have hintU : ∀ {u : ℝ → ℂ}, ContinuousOn u (J : Set ℝ) →
          IntervalIntegrable
            (fun x ↦ g (J.floorPoint x) - lam * u (J.sigma (J.floorPoint x)))
            MeasureTheory.volume a₀ t := fun hu ↦ by
        obtain ⟨hb, hc⟩ := sigma_integrand_bdd_cont hKJ ⟨Cg, hCg⟩ hg_cont hu lam
        exact intervalIntegrable_comp_floorPoint hKJ hb hc ha₀ ht
      change ‖(ζ lam + J.deltaAntideriv (fun s ↦
          g s - lam * (picardIter J a₀ η ζ g (m + 1) lam (J.sigma s)).1) a₀ t) -
        (ζ lam + J.deltaAntideriv (fun s ↦
          g s - lam * (picardIter J a₀ η ζ g m lam (J.sigma s)).1) a₀ t)‖ ≤ _
      rw [add_sub_add_left_eq_sub, deltaAntideriv_def, deltaAntideriv_def,
        ← intervalIntegral.integral_sub (hintU hc_m1.1) (hintU hc_m.1)]
      have hbd := norm_integral_exp_bound (a₀ := a₀) (t := t) (δ := δ)
        (M := R * (M₀ * (1 / 2 : ℝ) ^ m)) hL (by positivity) ((hintU hc_m1.1).sub (hintU hc_m.1))
        (by
          filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume J.maxPoint]
            with x hx_ne hx_mem
          have hfw_sub := (abs_sub_floorPoint_le_of_mu hKJ ha₀ ht hx_mem hx_ne hgrain).2
          have hIH := (ih lam hlam _ (J.sigma_mem (floorPoint_mem hKJ x))).1
          have hlam_le : ‖lam‖ ≤ R := by simpa using hlam
          rw [show (g (J.floorPoint x) - lam * (picardIter J a₀ η ζ g (m + 1) lam
              (J.sigma (J.floorPoint x))).1) -
            (g (J.floorPoint x) - lam * (picardIter J a₀ η ζ g m lam
              (J.sigma (J.floorPoint x))).1) =
            -lam * ((picardIter J a₀ η ζ g (m + 1) lam (J.sigma (J.floorPoint x))).1 -
              (picardIter J a₀ η ζ g m lam (J.sigma (J.floorPoint x))).1) by ring,
            norm_mul, norm_neg]
          calc ‖lam‖ * ‖(picardIter J a₀ η ζ g (m + 1) lam (J.sigma (J.floorPoint x))).1 -
                  (picardIter J a₀ η ζ g m lam (J.sigma (J.floorPoint x))).1‖
              ≤ R * (M₀ * (1 / 2 : ℝ) ^ m *
                  Real.exp (L * |J.sigma (J.floorPoint x) - a₀|)) :=
                mul_le_mul hlam_le hIH (norm_nonneg _) hR.le
            _ ≤ R * (M₀ * (1 / 2 : ℝ) ^ m * Real.exp (L * (|x - a₀| + δ))) := by gcongr
            _ = (R * (M₀ * (1 / 2 : ℝ) ^ m)) * Real.exp (L * (|x - a₀| + δ)) := by ring)
      calc _ ≤ (R * (M₀ * (1 / 2 : ℝ) ^ m)) * (Real.exp (L * δ) / L) *
            Real.exp (L * |t - a₀|) := hbd
        _ = M₀ * (1 / 2 : ℝ) ^ m * (R * (Real.exp (L * δ) / L)) * Real.exp (L * |t - a₀|) := by ring
        _ ≤ M₀ * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) * Real.exp (L * |t - a₀|) := by gcongr
        _ = M₀ * (1 / 2 : ℝ) ^ (m + 1) * Real.exp (L * |t - a₀|) := by rw [pow_succ]; ring
    exact ⟨h1, h2⟩

private theorem sum_range_sub_eq {f : ℕ → ℂ} (N : ℕ) :
    (∑ m ∈ Finset.range N, (f (m + 1) - f m)) + f 0 = f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, add_right_comm, ih]; ring

private theorem picardIter_lam_props {J : TimeScale} (hKJ : IsCompact (J : Set ℝ))
    {a₀ R : ℝ} (ha₀ : a₀ ∈ J) {g : ℝ → ℂ}
    (hg_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g u‖ ≤ Cg)
    (hg_cont : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g J.kappaTop u)
    {η ζ : ℂ → ℂ}
    (hη_cont : ContinuousOn η (Metric.closedBall 0 R))
    (hζ_cont : ContinuousOn ζ (Metric.closedBall 0 R))
    (hη_diff : DifferentiableOn ℂ η (Metric.ball 0 R))
    (hζ_diff : DifferentiableOn ℂ ζ (Metric.ball 0 R))
    (m : ℕ) {t : ℝ} (ht : t ∈ J) :
    ContinuousOn (fun lam ↦ (picardIter J a₀ η ζ g m lam t).1) (Metric.closedBall 0 R) ∧
      ContinuousOn (fun lam ↦ (picardIter J a₀ η ζ g m lam t).2) (Metric.closedBall 0 R) ∧
      DifferentiableOn ℂ (fun lam ↦ (picardIter J a₀ η ζ g m lam t).1) (Metric.ball 0 R) ∧
      DifferentiableOn ℂ (fun lam ↦ (picardIter J a₀ η ζ g m lam t).2) (Metric.ball 0 R) := by
  have h0_bdd : ∃ C : ℝ, ∀ u ∈ J.kappaTop, ‖(0 : ℝ → ℂ) u‖ ≤ C := ⟨0, fun _ _ ↦ by simp⟩
  have h0_cont : ∀ u ∈ J.kappaTop, J.sigma u = u →
      ContinuousWithinAt (0 : ℝ → ℂ) J.kappaTop u := fun _ _ _ ↦ continuousWithinAt_const
  obtain ⟨PA, QA, _, hA⟩ := picardIter_const_poly hKJ ha₀ 1 0 h0_bdd h0_cont m
  obtain ⟨PB, QB, _, hB⟩ := picardIter_const_poly hKJ ha₀ 0 1 h0_bdd h0_cont m
  obtain ⟨PC, QC, _, hC⟩ := picardIter_const_poly hKJ ha₀ 0 0 hg_bdd hg_cont m
  have hpd : ∀ (P : ℕ → ℝ → ℂ) (U : Set ℂ), DifferentiableOn ℂ
      (fun lam : ℂ ↦ ∑ d ∈ Finset.range (m + 1), P d t * lam ^ d) U :=
    fun P _ ↦ DifferentiableOn.fun_sum fun d _ ↦
      (differentiable_const _).differentiableOn.mul (differentiable_pow d).differentiableOn
  have heq1 : ∀ lam : ℂ,
      (η lam * (∑ d ∈ Finset.range (m + 1), PA d t * lam ^ d) +
        ζ lam * (∑ d ∈ Finset.range (m + 1), PB d t * lam ^ d) +
        ∑ d ∈ Finset.range (m + 1), PC d t * lam ^ d) =
      (picardIter J a₀ η ζ g m lam t).1 := fun lam ↦ by
    simp only [picardIter_affine hKJ ha₀ η ζ hg_bdd hg_cont m lam ht,
      hA lam t ht, hB lam t ht, hC lam t ht]
  have heq2 : ∀ lam : ℂ,
      (η lam * (∑ d ∈ Finset.range (m + 1), QA d t * lam ^ d) +
        ζ lam * (∑ d ∈ Finset.range (m + 1), QB d t * lam ^ d) +
        ∑ d ∈ Finset.range (m + 1), QC d t * lam ^ d) =
      (picardIter J a₀ η ζ g m lam t).2 := fun lam ↦ by
    simp only [picardIter_affine hKJ ha₀ η ζ hg_bdd hg_cont m lam ht,
      hA lam t ht, hB lam t ht, hC lam t ht]
  exact ⟨(((hη_cont.mul (hpd PA _).continuousOn).add
        (hζ_cont.mul (hpd PB _).continuousOn)).add (hpd PC _).continuousOn).congr
      (fun lam _ ↦ (heq1 lam).symm),
    (((hη_cont.mul (hpd QA _).continuousOn).add
        (hζ_cont.mul (hpd QB _).continuousOn)).add (hpd QC _).continuousOn).congr
      (fun lam _ ↦ (heq2 lam).symm),
    (((hη_diff.mul (hpd PA _)).add (hζ_diff.mul (hpd PB _))).add (hpd PC _)).congr
      (fun lam _ ↦ (heq1 lam).symm),
    (((hη_diff.mul (hpd QA _)).add (hζ_diff.mul (hpd QB _))).add (hpd QC _)).congr
      (fun lam _ ↦ (heq2 lam).symm)⟩

/-- Local weighted-Picard solver on a compact time scale `J` whose graininess is strictly bounded
above by `(2 * max 1 R * Real.exp 1)⁻¹`. Given initial functions `η, ζ : ℂ → ℂ` continuous on
`closedBall 0 R` and holomorphic on `ball 0 R`, produces `(y, v)` continuous in `t ∈ J`, continuous
in `λ ∈ closedBall 0 R`, holomorphic in `λ ∈ ball 0 R`, and solving the coupled `Δ`-antiderivative
system from `a₀ ∈ J`. -/
theorem exists_pieceSol (J : TimeScale) (hKJ : IsCompact (J : Set ℝ))
    {a₀ R : ℝ} (ha₀ : a₀ ∈ J) (hR : 0 < R)
    {g : ℝ → ℂ} (hg_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g u‖ ≤ Cg)
    (hg_cont : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g J.kappaTop u)
    (hgrain : ∀ u ∈ J, J.mu u < (2 * max 1 R * Real.exp 1)⁻¹)
    {η ζ : ℂ → ℂ}
    (hη_cont : ContinuousOn η (Metric.closedBall 0 R))
    (hζ_cont : ContinuousOn ζ (Metric.closedBall 0 R))
    (hη_diff : DifferentiableOn ℂ η (Metric.ball 0 R))
    (hζ_diff : DifferentiableOn ℂ ζ (Metric.ball 0 R)) :
    ∃ y v : ℂ → ℝ → ℂ,
      (∀ lam ∈ Metric.closedBall (0 : ℂ) R, ContinuousOn (y lam) (J : Set ℝ)) ∧
      (∀ lam ∈ Metric.closedBall (0 : ℂ) R, ContinuousOn (v lam) (J : Set ℝ)) ∧
      (∀ t ∈ J, ContinuousOn (fun lam ↦ y lam t) (Metric.closedBall 0 R)) ∧
      (∀ t ∈ J, ContinuousOn (fun lam ↦ v lam t) (Metric.closedBall 0 R)) ∧
      (∀ t ∈ J, DifferentiableOn ℂ (fun lam ↦ y lam t) (Metric.ball 0 R)) ∧
      (∀ t ∈ J, DifferentiableOn ℂ (fun lam ↦ v lam t) (Metric.ball 0 R)) ∧
      (∀ lam ∈ Metric.closedBall (0 : ℂ) R, ∀ t ∈ J,
        y lam t = η lam + J.deltaAntideriv (v lam) a₀ t) ∧
      (∀ lam ∈ Metric.closedBall (0 : ℂ) R, ∀ t ∈ J,
        v lam t = ζ lam +
          J.deltaAntideriv (fun s ↦ g s - lam * y lam (J.sigma s)) a₀ t) := by
  let L : ℝ := 2 * max 1 R * Real.exp 1
  let D : ℝ := J.maxPoint - J.minPoint
  obtain ⟨M₀, hM₀, hdiff_bd⟩ :=
    picardIter_diff_bound hKJ ha₀ hR hg_bdd hg_cont hgrain η ζ hη_cont hζ_cont
  let C_unif : ℝ := M₀ * Real.exp (L * D)
  have hC_unif : 0 ≤ C_unif := mul_nonneg hM₀ (Real.exp_pos _).le
  let bound : ℕ → ℝ := fun m ↦ C_unif * (1 / 2 : ℝ) ^ m
  have hbound_sum : Summable bound :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_unif
  have hL : 0 < L := by positivity
  have hterm_bd : ∀ (m : ℕ) (lam : ℂ), lam ∈ Metric.closedBall (0 : ℂ) R → ∀ t ∈ J,
      ‖(picardIter J a₀ η ζ g (m + 1) lam t).1 - (picardIter J a₀ η ζ g m lam t).1‖ ≤ bound m ∧
      ‖(picardIter J a₀ η ζ g (m + 1) lam t).2 - (picardIter J a₀ η ζ g m lam t).2‖ ≤ bound m := by
    intro m lam hlam t ht
    obtain ⟨hb1, hb2⟩ := hdiff_bd m lam hlam t ht
    have hta : |t - a₀| ≤ D := abs_le.mpr
      ⟨by linarith [minPoint_le_of_mem hKJ ht, le_maxPoint_of_mem hKJ ha₀],
       by linarith [le_maxPoint_of_mem hKJ ht, minPoint_le_of_mem hKJ ha₀]⟩
    have hexp : Real.exp (L * |t - a₀|) ≤ Real.exp (L * D) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hta hL.le)
    refine ⟨hb1.trans ?_, hb2.trans ?_⟩ <;>
      calc M₀ * (1 / 2 : ℝ) ^ m * Real.exp (L * |t - a₀|)
          ≤ M₀ * (1 / 2 : ℝ) ^ m * Real.exp (L * D) := by gcongr
        _ = bound m := by dsimp [bound, C_unif]; ring
  let y : ℂ → ℝ → ℂ := fun lam t ↦
    η lam + ∑' m : ℕ, ((picardIter J a₀ η ζ g (m + 1) lam t).1 - (picardIter J a₀ η ζ g m lam t).1)
  let v : ℂ → ℝ → ℂ := fun lam t ↦
    ζ lam + ∑' m : ℕ, ((picardIter J a₀ η ζ g (m + 1) lam t).2 - (picardIter J a₀ η ζ g m lam t).2)
  have hp : ∀ (m : ℕ) {t : ℝ}, t ∈ J →
      ContinuousOn (fun lam ↦ (picardIter J a₀ η ζ g m lam t).1) (Metric.closedBall 0 R) ∧
      ContinuousOn (fun lam ↦ (picardIter J a₀ η ζ g m lam t).2) (Metric.closedBall 0 R) ∧
      DifferentiableOn ℂ (fun lam ↦ (picardIter J a₀ η ζ g m lam t).1) (Metric.ball 0 R) ∧
      DifferentiableOn ℂ (fun lam ↦ (picardIter J a₀ η ζ g m lam t).2) (Metric.ball 0 R) :=
    fun m {t} ht ↦ picardIter_lam_props hKJ ha₀ hg_bdd hg_cont hη_cont hζ_cont
      hη_diff hζ_diff m ht
  have hy_cont_t : ∀ lam ∈ Metric.closedBall (0 : ℂ) R, ContinuousOn (y lam) (J : Set ℝ) :=
    fun lam hlam ↦ continuousOn_const.add (continuousOn_tsum
      (fun m ↦ (picardIter_continuousOn hKJ ha₀ η ζ hg_bdd hg_cont (m + 1) lam).1.sub
        (picardIter_continuousOn hKJ ha₀ η ζ hg_bdd hg_cont m lam).1)
      hbound_sum fun m t ht ↦ (hterm_bd m lam hlam t ht).1)
  have hv_cont_t : ∀ lam ∈ Metric.closedBall (0 : ℂ) R, ContinuousOn (v lam) (J : Set ℝ) :=
    fun lam hlam ↦ continuousOn_const.add (continuousOn_tsum
      (fun m ↦ (picardIter_continuousOn hKJ ha₀ η ζ hg_bdd hg_cont (m + 1) lam).2.sub
        (picardIter_continuousOn hKJ ha₀ η ζ hg_bdd hg_cont m lam).2)
      hbound_sum fun m t ht ↦ (hterm_bd m lam hlam t ht).2)
  have hy_cont_lam : ∀ t ∈ J, ContinuousOn (fun lam ↦ y lam t) (Metric.closedBall 0 R) :=
    fun t ht ↦ hη_cont.add (continuousOn_tsum
      (fun m ↦ (hp (m + 1) ht).1.sub (hp m ht).1)
      hbound_sum fun m lam hlam ↦ (hterm_bd m lam hlam t ht).1)
  have hv_cont_lam : ∀ t ∈ J, ContinuousOn (fun lam ↦ v lam t) (Metric.closedBall 0 R) :=
    fun t ht ↦ hζ_cont.add (continuousOn_tsum
      (fun m ↦ (hp (m + 1) ht).2.1.sub (hp m ht).2.1)
      hbound_sum fun m lam hlam ↦ (hterm_bd m lam hlam t ht).2)
  have hy_diff_lam : ∀ t ∈ J, DifferentiableOn ℂ (fun lam ↦ y lam t) (Metric.ball 0 R) :=
    fun t ht ↦ hη_diff.add (Complex.differentiableOn_tsum_of_summable_norm hbound_sum
      (fun m ↦ (hp (m + 1) ht).2.2.1.sub (hp m ht).2.2.1) Metric.isOpen_ball
      fun m lam hlam ↦ (hterm_bd m lam (Metric.ball_subset_closedBall hlam) t ht).1)
  have hv_diff_lam : ∀ t ∈ J, DifferentiableOn ℂ (fun lam ↦ v lam t) (Metric.ball 0 R) :=
    fun t ht ↦ hζ_diff.add (Complex.differentiableOn_tsum_of_summable_norm hbound_sum
      (fun m ↦ (hp (m + 1) ht).2.2.2.sub (hp m ht).2.2.2) Metric.isOpen_ball
      fun m lam hlam ↦ (hterm_bd m lam (Metric.ball_subset_closedBall hlam) t ht).2)
  have htend_1 : ∀ lam ∈ Metric.closedBall (0 : ℂ) R, ∀ s ∈ J,
      Filter.Tendsto (fun N ↦ (picardIter J a₀ η ζ g N lam s).1) Filter.atTop (𝓝 (y lam s)) :=
    fun lam hlam s hs ↦ ((hbound_sum.of_norm_bounded fun m ↦
      (hterm_bd m lam hlam s hs).1).hasSum.tendsto_sum_nat.const_add (η lam)).congr
      (fun N ↦ by
        rw [add_comm]
        exact sum_range_sub_eq (f := fun m ↦ (picardIter J a₀ η ζ g m lam s).1) N)
  have htend_2 : ∀ lam ∈ Metric.closedBall (0 : ℂ) R, ∀ s ∈ J,
      Filter.Tendsto (fun N ↦ (picardIter J a₀ η ζ g N lam s).2) Filter.atTop (𝓝 (v lam s)) :=
    fun lam hlam s hs ↦ ((hbound_sum.of_norm_bounded fun m ↦
      (hterm_bd m lam hlam s hs).2).hasSum.tendsto_sum_nat.const_add (ζ lam)).congr
      (fun N ↦ by
        rw [add_comm]
        exact sum_range_sub_eq (f := fun m ↦ (picardIter J a₀ η ζ g m lam s).2) N)
  have heq_y : ∀ lam ∈ Metric.closedBall (0 : ℂ) R, ∀ t ∈ J,
      y lam t = η lam + J.deltaAntideriv (v lam) a₀ t := by
    intro lam hlam t ht
    have hbd_N : ∀ N s, s ∈ J → ‖(picardIter J a₀ η ζ g N lam s).2‖ ≤
        ‖ζ lam‖ + ∑' m : ℕ, bound m := fun N s hs ↦ by
      rw [← sum_range_sub_eq (f := fun m ↦ (picardIter J a₀ η ζ g m lam s).2) N, add_comm]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun m _ ↦ (hterm_bd m lam hlam s hs).2).trans
          (hbound_sum.sum_le_tsum _ (fun _ _ ↦ mul_nonneg hC_unif (by positivity))))))
    have hmeas : ∀ N, MeasureTheory.AEStronglyMeasurable
        (fun x ↦ (picardIter J a₀ η ζ g N lam (J.floorPoint x)).2)
        (MeasureTheory.volume.restrict (Set.uIoc a₀ t)) := fun N ↦
      (intervalIntegrable_comp_floorPoint hKJ
        ((isCompact_kappaTop hKJ).exists_bound_of_continuousOn
          ((picardIter_continuousOn hKJ ha₀ η ζ hg_bdd hg_cont N lam).2.mono
            J.kappaTop_subset_carrier))
        (fun u hu _ ↦ ((picardIter_continuousOn hKJ ha₀ η ζ hg_bdd hg_cont N lam).2 u
          (J.kappaTop_subset_carrier hu)).mono J.kappaTop_subset_carrier)
        ha₀ ht).aestronglyMeasurable_restrict_uIoc
    have hint_lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖ζ lam‖ + ∑' m : ℕ, bound m) (Filter.Eventually.of_forall hmeas)
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun x _ ↦
        hbd_N N (J.floorPoint x) (floorPoint_mem hKJ x))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ ↦ htend_2 lam hlam _ (floorPoint_mem hKJ x))
    have hrhs : Filter.Tendsto (fun N ↦ (picardIter J a₀ η ζ g (N + 1) lam t).1) Filter.atTop
        (𝓝 (η lam + J.deltaAntideriv (v lam) a₀ t)) := by
      simpa only [picardIter, deltaAntideriv_def] using hint_lim.const_add (η lam)
    exact tendsto_nhds_unique ((htend_1 lam hlam t ht).comp (Filter.tendsto_add_atTop_nat 1)) hrhs
  have heq_v : ∀ lam ∈ Metric.closedBall (0 : ℂ) R, ∀ t ∈ J,
      v lam t = ζ lam + J.deltaAntideriv (fun s ↦ g s - lam * y lam (J.sigma s)) a₀ t := by
    intro lam hlam t ht
    rcases hg_bdd with ⟨Cg, hCg⟩
    let M_bnd : ℝ := max Cg 0 + R * (‖η lam‖ + ∑' m : ℕ, bound m)
    have hbd_N : ∀ N s, s ∈ J.kappaTop →
        ‖g s - lam * (picardIter J a₀ η ζ g N lam (J.sigma s)).1‖ ≤ M_bnd := by
      intro N s hs
      have hu_bd : ‖(picardIter J a₀ η ζ g N lam (J.sigma s)).1‖ ≤
          ‖η lam‖ + ∑' m : ℕ, bound m := by
        rw [← sum_range_sub_eq
          (f := fun m ↦ (picardIter J a₀ η ζ g m lam (J.sigma s)).1) N, add_comm]
        exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun m _ ↦
              (hterm_bd m lam hlam _ (J.sigma_mem (J.kappaTop_subset_carrier hs))).1).trans
            (hbound_sum.sum_le_tsum _ (fun _ _ ↦ mul_nonneg hC_unif (by positivity))))))
      have hlam_le : ‖lam‖ ≤ R := by simpa using hlam
      calc ‖g s - lam * (picardIter J a₀ η ζ g N lam (J.sigma s)).1‖
          ≤ ‖g s‖ + ‖lam‖ * ‖(picardIter J a₀ η ζ g N lam (J.sigma s)).1‖ := by
            rw [← norm_mul lam]; exact norm_sub_le _ _
        _ ≤ M_bnd := add_le_add ((hCg s hs).trans (le_max_left _ _))
            (mul_le_mul hlam_le hu_bd (norm_nonneg _) hR.le)
    have hmeas : ∀ N, MeasureTheory.AEStronglyMeasurable
        (fun x ↦ g (J.floorPoint x) -
          lam * (picardIter J a₀ η ζ g N lam (J.sigma (J.floorPoint x))).1)
        (MeasureTheory.volume.restrict (Set.uIoc a₀ t)) := fun N ↦ by
      obtain ⟨hb, hc⟩ := sigma_integrand_bdd_cont hKJ ⟨Cg, hCg⟩ hg_cont
        (picardIter_continuousOn hKJ ha₀ η ζ ⟨Cg, hCg⟩ hg_cont N lam).1 lam
      exact (intervalIntegrable_comp_floorPoint hKJ hb hc ha₀ ht).aestronglyMeasurable_restrict_uIoc
    have hbd_ae : ∀ N, ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a₀ t →
        ‖g (J.floorPoint x) -
          lam * (picardIter J a₀ η ζ g N lam (J.sigma (J.floorPoint x))).1‖ ≤ M_bnd :=
      fun N ↦ by
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume J.maxPoint]
          with x hx_ne hx_mem
        have hx_min : J.minPoint ≤ x :=
          (le_min (minPoint_le_of_mem hKJ ha₀) (minPoint_le_of_mem hKJ ht)).trans hx_mem.1.le
        have hx_max : x < J.maxPoint := lt_of_le_of_ne
          (hx_mem.2.trans (max_le (le_maxPoint_of_mem hKJ ha₀) (le_maxPoint_of_mem hKJ ht)))
          hx_ne
        exact hbd_N N _ (floorPoint_mem_kappaTop_of_lt_maxPoint hKJ hx_min hx_max)
    have hlim_ae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a₀ t →
        Filter.Tendsto (fun N ↦ g (J.floorPoint x) -
          lam * (picardIter J a₀ η ζ g N lam (J.sigma (J.floorPoint x))).1)
          Filter.atTop (𝓝 (g (J.floorPoint x) - lam * y lam (J.sigma (J.floorPoint x)))) :=
      Filter.Eventually.of_forall fun x _ ↦ tendsto_const_nhds.sub
        ((htend_1 lam hlam _ (J.sigma_mem (floorPoint_mem hKJ x))).const_mul lam)
    have hint_lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M_bnd) (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hbd_ae)
      intervalIntegrable_const hlim_ae
    have hrhs : Filter.Tendsto (fun N ↦ (picardIter J a₀ η ζ g (N + 1) lam t).2) Filter.atTop
        (𝓝 (ζ lam + J.deltaAntideriv (fun s ↦ g s - lam * y lam (J.sigma s)) a₀ t)) := by
      simpa only [picardIter, deltaAntideriv_def] using hint_lim.const_add (ζ lam)
    exact tendsto_nhds_unique ((htend_2 lam hlam t ht).comp (Filter.tendsto_add_atTop_nat 1)) hrhs
  exact ⟨y, v, hy_cont_t, hv_cont_t, hy_cont_lam, hv_cont_lam, hy_diff_lam, hv_diff_lam,
    heq_y, heq_v⟩

end Existence

end TimeScale
