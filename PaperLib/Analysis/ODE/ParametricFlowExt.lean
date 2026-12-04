module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.SmoothParameter

/-!
# Local Smooth Parametric Flows and Joint Differentiability Criterion

This module develops (under standard Lean axioms) joint Fréchet differentiability and `C^1`
regularity on product Banach spaces from continuous partial Fréchet derivatives, together with
local `C^(n+1)` smooth dependence on parameters and initial conditions for nonautonomous ordinary
differential equations `x'(t) = F p t (x t)`, `x t₀ = x₀`, on real Banach spaces.

## Main declarations

- `ODE.hasFDerivAt_prod_of_hasFDerivAt_partial`, `ODE.contDiffOn_one_of_hasFDerivAt_partial`:
  joint Fréchet differentiability and `C^1` regularity on product Banach spaces from continuous
  partial Fréchet derivatives.
- `ODE.exists_contDiffOn_parametricFlow_local`: local Picard-Volterra implicit function theorem on
  `C(Icc 0 1, ℝ × E)`, yielding a `C^(n+1)` family of integral and differential solutions around
  a base point `(p₀, t₀, x₀₀)` inside an open domain `Ω`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Joint `C¹` Criterion from Continuous Partial Fréchet Derivatives -/

section PartialFDeriv

/-- **Joint Fréchet differentiability from partial derivatives**: if `Φ : E₁ × E₂ → G` admits
partial Fréchet derivatives `D₁ (x, y)` in the first variable throughout `U ×ˢ V` (`U` open,
`V ∈ 𝓝 y₀`) with `D₁` continuous at `(x₀, y₀)`, and admits a partial Fréchet derivative
`D₂ (x₀, y₀)` in the second variable at `(x₀, y₀)`, then `Φ` is jointly Fréchet differentiable
at `(x₀, y₀)` with derivative `D₁ (x₀, y₀) ∘L fst + D₂ (x₀, y₀) ∘L snd`. -/
theorem hasFDerivAt_prod_of_hasFDerivAt_partial
    {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E₁ × E₂ → G} {D₁ : E₁ × E₂ → E₁ →L[ℝ] G} {D₂ : E₁ × E₂ → E₂ →L[ℝ] G}
    {U : Set E₁} {V : Set E₂} {x₀ : E₁} {y₀ : E₂}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V) (hV : V ∈ 𝓝 y₀)
    (hD₁ : ∀ x ∈ U, ∀ y ∈ V, HasFDerivAt (fun x' ↦ Φ (x', y)) (D₁ (x, y)) x)
    (hD₁_cont : ContinuousAt D₁ (x₀, y₀))
    (hD₂ : HasFDerivAt (fun y' ↦ Φ (x₀, y')) (D₂ (x₀, y₀)) y₀) :
    HasFDerivAt Φ
      ((D₁ (x₀, y₀)).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
        (D₂ (x₀, y₀)).comp (ContinuousLinearMap.snd ℝ E₁ E₂))
      (x₀, y₀) := by
  have _ := hy₀
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.continuousAt_iff.mp hD₁_cont (c / 2) hc2
  have hD₂_ev : ∀ᶠ y in 𝓝 y₀,
      ‖Φ (x₀, y) - Φ (x₀, y₀) - D₂ (x₀, y₀) (y - y₀)‖ ≤ (c / 2) * ‖y - y₀‖ :=
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hD₂)) hc2
  obtain ⟨r₄, hr₄, hball₄⟩ := Metric.mem_nhds_iff.mp hD₂_ev
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδ₃, hδ₄⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₁ ∧ δ ≤ r₂ ∧ δ ≤ r₃ ∧ δ ≤ r₄ :=
    ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun z hz ↦ ?_⟩
  rcases z with ⟨x, y⟩
  rw [Prod.dist_eq, max_lt_iff] at hz
  have hx_lt : dist x x₀ < δ := hz.1
  have hy_lt : dist y y₀ < δ := hz.2
  have hyV : y ∈ V := hball₂ (hy_lt.trans_le hδ₂)
  have hseg_bound : ∀ w ∈ segment ℝ x₀ x,
      ‖D₁ (w, y) - D₁ (x₀, y₀)‖ ≤ c / 2 := fun w hw ↦ by
    have hw_dist : dist w x₀ < δ := by
      rw [dist_eq_norm] at hx_lt ⊢
      exact (norm_sub_le_of_mem_segment hw).trans_lt hx_lt
    have hpair_dist : dist (w, y) (x₀, y₀) < r₃ := by
      rw [Prod.dist_eq]
      exact (max_lt hw_dist hy_lt).trans_le hδ₃
    simpa only [dist_eq_norm] using (hball₃ hpair_dist).le
  have hdiff₁ : ∀ w ∈ segment ℝ x₀ x,
      HasFDerivAt (fun w' ↦ Φ (w', y) - D₁ (x₀, y₀) w') (D₁ (w, y) - D₁ (x₀, y₀)) w := by
    intro w hw
    have hw_dist : dist w x₀ < r₁ := by
      rw [dist_eq_norm] at hx_lt ⊢
      exact ((norm_sub_le_of_mem_segment hw).trans_lt hx_lt).trans_le hδ₁
    exact (hD₁ w (hball₁ hw_dist) y hyV).sub (D₁ (x₀, y₀)).hasFDerivAt
  have hmvt := (convex_segment (𝕜 := ℝ) x₀ x).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hdiff₁ w hw).differentiableAt)
    (fun w hw ↦ by rw [(hdiff₁ w hw).fderiv]; exact hseg_bound w hw)
    (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)
  have hterm₁ : ‖Φ (x, y) - Φ (x₀, y) - D₁ (x₀, y₀) (x - x₀)‖ ≤
      (c / 2) * ‖(x, y) - (x₀, y₀)‖ := by
    have heq : (Φ (x, y) - D₁ (x₀, y₀) x) - (Φ (x₀, y) - D₁ (x₀, y₀) x₀) =
        Φ (x, y) - Φ (x₀, y) - D₁ (x₀, y₀) (x - x₀) := by
      rw [map_sub]; abel
    rw [heq] at hmvt
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hc2.le)
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub] using le_max_left ‖x - x₀‖ ‖y - y₀‖
  have hterm₂ : ‖Φ (x₀, y) - Φ (x₀, y₀) - D₂ (x₀, y₀) (y - y₀)‖ ≤
      (c / 2) * ‖(x, y) - (x₀, y₀)‖ := by
    refine (hball₄ (hy_lt.trans_le hδ₄)).trans (mul_le_mul_of_nonneg_left ?_ hc2.le)
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub] using le_max_right ‖x - x₀‖ ‖y - y₀‖
  have hsplit : Φ (x, y) - Φ (x₀, y₀) -
      ((D₁ (x₀, y₀)).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
        (D₂ (x₀, y₀)).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) ((x, y) - (x₀, y₀)) =
      (Φ (x, y) - Φ (x₀, y) - D₁ (x₀, y₀) (x - x₀)) +
        (Φ (x₀, y) - Φ (x₀, y₀) - D₂ (x₀, y₀) (y - y₀)) := by
    simp only [add_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      Prod.fst_sub, Prod.snd_sub]
    abel
  calc ‖Φ (x, y) - Φ (x₀, y₀) -
          ((D₁ (x₀, y₀)).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
            (D₂ (x₀, y₀)).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) ((x, y) - (x₀, y₀))‖
    _ = ‖(Φ (x, y) - Φ (x₀, y) - D₁ (x₀, y₀) (x - x₀)) +
          (Φ (x₀, y) - Φ (x₀, y₀) - D₂ (x₀, y₀) (y - y₀))‖ := congrArg norm hsplit
    _ ≤ ‖Φ (x, y) - Φ (x₀, y) - D₁ (x₀, y₀) (x - x₀)‖ +
          ‖Φ (x₀, y) - Φ (x₀, y₀) - D₂ (x₀, y₀) (y - y₀)‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖(x, y) - (x₀, y₀)‖ + (c / 2) * ‖(x, y) - (x₀, y₀)‖ :=
          add_le_add hterm₁ hterm₂
    _ = c * ‖(x, y) - (x₀, y₀)‖ := by ring

/-- **`C^1` criterion from continuous partial Fréchet derivatives**: if `Φ : E₁ × E₂ → G` has
partial Fréchet derivatives `D₁` and `D₂` throughout an open set `S` and both `D₁` and `D₂` are
continuous on `S`, then `Φ` is `C^1` on `S`. -/
theorem contDiffOn_one_of_hasFDerivAt_partial
    {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E₁ × E₂ → G} {D₁ : E₁ × E₂ → E₁ →L[ℝ] G} {D₂ : E₁ × E₂ → E₂ →L[ℝ] G}
    {S : Set (E₁ × E₂)} (hS : IsOpen S)
    (hD₁ : ∀ p ∈ S, HasFDerivAt (fun x' ↦ Φ (x', p.2)) (D₁ p) p.1)
    (hD₂ : ∀ p ∈ S, HasFDerivAt (fun y' ↦ Φ (p.1, y')) (D₂ p) p.2)
    (hD₁_cont : ContinuousOn D₁ S)
    (hD₂_cont : ContinuousOn D₂ S) :
    ContDiffOn ℝ 1 Φ S := by
  let L : E₁ × E₂ → (E₁ × E₂) →L[ℝ] G := fun p ↦
    (D₁ p).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
      (D₂ p).comp (ContinuousLinearMap.snd ℝ E₁ E₂)
  have hΦ_deriv : ∀ p ∈ S, HasFDerivAt Φ (L p) p := by
    rintro ⟨x₀, y₀⟩ hp₀
    obtain ⟨U, V, hU, hV, hx₀, hy₀, hUV⟩ := isOpen_prod_iff.mp hS x₀ y₀ hp₀
    exact hasFDerivAt_prod_of_hasFDerivAt_partial hU hx₀ hy₀ (hV.mem_nhds hy₀)
      (fun x hx y hy ↦ hD₁ (x, y) (hUV (mk_mem_prod hx hy)))
      (hD₁_cont.continuousAt (hS.mem_nhds hp₀))
      (hD₂ (x₀, y₀) hp₀)
  have hL_cont : ContinuousOn L S :=
    ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ G).flip
      (ContinuousLinearMap.fst ℝ E₁ E₂)).continuous.comp_continuousOn hD₁_cont |>.add
    (((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ G).flip
      (ContinuousLinearMap.snd ℝ E₁ E₂)).continuous.comp_continuousOn hD₂_cont)
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun p hp ↦ (hΦ_deriv p hp).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr (hL_cont.congr fun p hp ↦ (hΦ_deriv p hp).fderiv)⟩

end PartialFDeriv

/-! ### 2. Local and Interval Smooth Parametric Flows -/

section ParametricFlowExistence

universe u

/-- Local Grönwall uniqueness on `[a, b]` for solutions remaining inside an open `C^1` domain `Ω`,
proved by connectedness of `[a, b]`. -/
private lemma local_sol_unique_on_Icc
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ 1 (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω)
    {p : P} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₁ x₂ : ℝ → E}
    (hx₁_cont : ContinuousOn x₁ (Icc a b)) (hx₂_cont : ContinuousOn x₂ (Icc a b))
    (hx₁_mem : ∀ t ∈ Icc a b, (p, t, x₁ t) ∈ Ω)
    (hinit : x₁ t₀ = x₂ t₀)
    (hx₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₁ (F p t (x₁ t)) t)
    (hx₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₂ (F p t (x₂ t)) t) :
    EqOn x₁ x₂ (Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have : ConnectedSpace (Icc a b) := Subtype.connectedSpace (isConnected_Icc hab)
  let Z : Set (Icc a b) := {t | x₁ t = x₂ t}
  have hZ_closed : IsClosed Z :=
    isClosed_eq (hx₁_cont.comp_continuous continuous_subtype_val fun t ↦ t.2)
      (hx₂_cont.comp_continuous continuous_subtype_val fun t ↦ t.2)
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨K, U, hU, hFlip⟩ :=
      (hF.contDiffAt (hΩ.mem_nhds (hx₁_mem s s.2))).exists_lipschitzOnWith
    have hc₁ : Continuous (fun t : Icc a b ↦ (p, (t : ℝ), x₁ t)) :=
      continuous_const.prodMk (continuous_subtype_val.prodMk
        (hx₁_cont.comp_continuous continuous_subtype_val fun t ↦ t.2))
    have hc₂ : Continuous (fun t : Icc a b ↦ (p, (t : ℝ), x₂ t)) :=
      continuous_const.prodMk (continuous_subtype_val.prodMk
        (hx₂_cont.comp_continuous continuous_subtype_val fun t ↦ t.2))
    have hU' : U ∈ 𝓝 (p, (s : ℝ), x₂ s) := by rwa [← hs]
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hc₁.continuousAt.eventually hU).and (hc₂.continuousAt.eventually hU'))
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun t ht ↦ ?_⟩
    have hsub : Icc (min (s : ℝ) t) (max (s : ℝ) t) ⊆ Icc a b := fun τ hτ ↦
      ⟨(le_min s.2.1 t.2.1).trans hτ.1, hτ.2.trans (max_le s.2.2 t.2.2)⟩
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun τ ↦ x₁ τ - x₂ τ) (f' := fun τ ↦ F p τ (x₁ τ) - F p τ (x₂ τ))
      (a := min (s : ℝ) t) (b := max (s : ℝ) t) (t₀ := s) (δ := 0) (K := K) (ε := 0)
      ⟨min_le_left _ _, le_max_left _ _⟩ (hx₁_cont.sub hx₂_cont |>.mono hsub)
      (fun τ hτ ↦ (hx₁_deriv τ ⟨lt_of_le_of_lt (le_min s.2.1 t.2.1) hτ.1,
        lt_of_lt_of_le hτ.2 (max_le s.2.2 t.2.2)⟩).sub
        (hx₂_deriv τ ⟨lt_of_le_of_lt (le_min s.2.1 t.2.1) hτ.1,
          lt_of_lt_of_le hτ.2 (max_le s.2.2 t.2.2)⟩))
      (by simp [sub_eq_zero.mpr hs]) (fun τ hτ ↦ by
        have hτ_mem : τ ∈ Icc a b := hsub (Ioo_subset_Icc_self hτ)
        have hτ_dist : dist (⟨τ, hτ_mem⟩ : Icc a b) s < r := by
          rw [Subtype.dist_eq, Real.dist_eq] at ht ⊢
          rcases le_total (s : ℝ) t with hst | hst
          · rw [min_eq_left hst, max_eq_right hst] at hτ
            rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
            rw [abs_of_nonneg (sub_nonneg.mpr hst)] at ht
            linarith [hτ.2]
          · rw [min_eq_right hst, max_eq_left hst] at hτ
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2.le)]
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at ht
            linarith [hτ.1]
        have hmem := hball hτ_dist
        have hlip := hFlip.dist_le_mul _ hmem.1 _ hmem.2
        simpa only [Prod.dist_eq, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self,
          norm_zero, Real.dist_eq, abs_zero, max_eq_right dist_nonneg, max_eq_right (norm_nonneg _),
          dist_eq_norm, add_zero] using hlip)
      t ⟨min_le_right _ _, le_max_right _ _⟩
    rw [gronwallBound_ε0_δ0] at hgr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hZ_univ : Z = univ := IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨⟨t₀, ht₀⟩, hinit⟩
  exact fun t ht ↦ Set.ext_iff.mp hZ_univ ⟨t, ht⟩ |>.mpr (mem_univ _)

private lemma hasDerivWithinAt_Ici_union_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t₀ : ℝ}
    (h1 : HasDerivWithinAt f f' (Ici t₀) t₀) (h2 : HasDerivWithinAt f f' (Iic t₀) t₀) :
    HasDerivAt f f' t₀ := by
  rw [← hasDerivWithinAt_univ, ← Ici_union_Iic]
  exact h1.union h2

/-- **Local smooth parametric flow**: if `F : P → ℝ → E → E` is `C^(n+1)` on an open neighborhood
`Ω` of `(p₀, t₀, x₀₀)`, then there exist `δ > 0`, an open neighborhood `W` of `(p₀, x₀₀)`, and a
family `Φ : P × E → ℝ → E` such that `w ↦ Φ w t` is `C^(n+1)` on `W` for every
`t ∈ [t₀ - δ, t₀ + δ]` and `t ↦ Φ (p, x₀) t` stays in `Ω`, starts at `x₀` at `t₀`, and solves the
Picard integral equation and interior ODE on `(t₀ - δ, t₀ + δ)`. -/
theorem exists_contDiffOn_parametricFlow_local
    {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ∞} {Ω : Set (P × ℝ × E)} (hΩ : IsOpen Ω)
    {p₀ : P} {t₀ : ℝ} {x₀₀ : E} (hbase : (p₀, t₀, x₀₀) ∈ Ω)
    {F : P → ℝ → E → E}
    (hF : ContDiffOn ℝ (n + 1) (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) Ω) :
    ∃ (δ : ℝ) (W : Set (P × E)) (Φ : P × E → ℝ → E),
      0 < δ ∧ IsOpen W ∧ (p₀, x₀₀) ∈ W ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ContDiffOn ℝ (n + 1) (fun w ↦ Φ w t) W) ∧
      ∀ w ∈ W,
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (w.1, t, Φ w t) ∈ Ω) ∧
        Φ w t₀ = w.2 ∧
        ContinuousOn (Φ w) (Icc (t₀ - δ) (t₀ + δ)) ∧
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Φ w t = w.2 + ∫ s in t₀..t, F w.1 s (Φ w s)) ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt (Φ w) (F w.1 t (Φ w t)) t := by
  let ψ : (ℝ × P × E) × (ℝ × E) → P × ℝ × E :=
    fun q ↦ (q.1.2.1, t₀ + q.2.1, q.1.2.2 + q.2.2)
  let s : Set ((ℝ × P × E) × (ℝ × E)) := ψ ⁻¹' Ω
  let f : (ℝ × P × E) × (ℝ × E) → ℝ × E :=
    fun q ↦ (q.1.1, q.1.1 • F q.1.2.1 (t₀ + q.2.1) (q.1.2.2 + q.2.2))
  have hψ_smooth : ContDiff ℝ (n + 1) ψ := by unfold ψ; fun_prop
  have hs : IsOpen s := hΩ.preimage hψ_smooth.continuous
  have hbase_s : ((0, p₀, x₀₀), (0, 0)) ∈ s := by simpa [s, ψ] using hbase
  have hf_smooth : ContDiffOn ℝ (n + 1) f s :=
    (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
      ((contDiff_fst.comp contDiff_fst).contDiffOn.smul
        (hF.comp hψ_smooth.contDiffOn fun _ h ↦ h))
  have hzero : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : E)), f ((0, p₀, x₀₀), y) = 0 :=
    Filter.Eventually.of_forall fun y ↦ by simp [f]
  obtain ⟨γ, U, hU, hbase_U, hγ_smooth, hγ_base, hγ_sol⟩ :=
    exists_contDiffOn_picard_solution (n := n) f (0, p₀, x₀₀) (0, 0) hs hbase_s hf_smooth hzero
  obtain ⟨U_lam, W, hU_lam, hW, h0_lam, hw₀, hUW⟩ :=
    isOpen_prod_iff.mp hU 0 (p₀, x₀₀) hbase_U
  obtain ⟨r_lam, hr_lam, hball_lam⟩ := Metric.isOpen_iff.mp hU_lam 0 h0_lam
  obtain ⟨δ, hδ, hδ_sub⟩ : ∃ δ : ℝ, 0 < δ ∧ Icc (-δ) δ ⊆ U_lam :=
    ⟨r_lam / 2, half_pos hr_lam, fun lam hlam ↦ hball_lam (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩)⟩
  let e1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let Φ : P × E → ℝ → E := fun w t ↦ w.2 + (γ (t - t₀, w.1, w.2) e1).2
  have hγ_fst (lam : ℝ) (hlam : lam ∈ Icc (-δ) δ) (w : P × E) (hw : w ∈ W) (r : Icc (0 : ℝ) 1) :
      (γ (lam, w.1, w.2) r).1 = (r : ℝ) * lam := by
    have hpic := (hγ_sol (lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hlam) hw))).2.1 r
    have hint : IntervalIntegrable
        (fun v ↦ f ((lam, w.1, w.2), γ (lam, w.1, w.2) (projIcc 0 1 zero_le_one v)))
        volume 0 r := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact hf_smooth.continuousOn.comp_continuous (continuous_const.prodMk
        ((γ (lam, w.1, w.2)).continuous.comp continuous_projIcc))
        fun v ↦ (hγ_sol (lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hlam) hw))).1 _
    have hfst := congrArg (ContinuousLinearMap.fst ℝ ℝ E) hpic
    rw [map_add, ← (ContinuousLinearMap.fst ℝ ℝ E).intervalIntegral_comp_comm hint] at hfst
    simpa [f, intervalIntegral.integral_const] using hfst
  have hγ_rescale (lam : ℝ) (hlam : lam ∈ Icc (-δ) δ) (w : P × E) (hw : w ∈ W)
      (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (γ (r * lam, w.1, w.2) e1).2 = (γ (lam, w.1, w.2) ⟨r, hr⟩).2 := by
    have hrlam : r * lam ∈ Icc (-δ) δ := by
      rw [mem_Icc] at hlam ⊢
      constructor <;> nlinarith [hr.1, hr.2, hlam.1, hlam.2]
    by_cases hr0 : r = 0
    · subst hr0
      have h0 := (hγ_sol (lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hlam) hw))).2.1 ⟨0, hr⟩
      have h0' := (hγ_sol (0 * lam, w.1, w.2)
        (hUW (mk_mem_prod (hδ_sub hrlam) hw))).2.1 e1
      simp only [intervalIntegral.integral_same, add_zero] at h0
      simp only [zero_mul] at h0'
      simp [f] at h0'
      simpa using congrArg Prod.snd (h0'.trans h0.symm)
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      let u : ℝ → ℝ × E := fun σ ↦ γ (lam, w.1, w.2) (projIcc 0 1 zero_le_one (r * σ))
      have hu_eq : EqOn u (γ (r * lam, w.1, w.2) ∘ projIcc 0 1 zero_le_one) (Icc 0 1) := by
        refine local_sol_unique_on_Icc
          (Ω := {q : (ℝ × P × E) × ℝ × (ℝ × E) | (q.1, q.2.2) ∈ s})
          (hs.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
          (F := fun q _ y ↦ f (q, y))
          ((hf_smooth.of_le (by simp)).comp
            (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
            fun _ h ↦ h)
          (p := (r * lam, w.1, w.2)) (t₀ := 0) ⟨le_rfl, zero_le_one⟩
          ((γ (lam, w.1, w.2)).continuous.comp
            (continuous_projIcc.comp (continuous_const.mul continuous_id))).continuousOn
          ((γ (r * lam, w.1, w.2)).continuous.comp continuous_projIcc).continuousOn
          (fun σ _ ↦ (hγ_sol (lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hlam) hw))).1 _)
          (by
            have h0a := (hγ_sol (lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hlam) hw))).2.1
              (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
            have h0b := (hγ_sol (r * lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hrlam) hw))).2.1
              (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
            simp only [intervalIntegral.integral_same, add_zero] at h0a h0b
            dsimp [u, Function.comp]
            rw [mul_zero, projIcc_of_mem zero_le_one (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)]
            exact h0a.trans h0b.symm)
          (fun σ hσ ↦ by
            have hrσ : r * σ ∈ Ioo (0 : ℝ) 1 :=
              ⟨mul_pos hrpos hσ.1, by nlinarith [hr.2, hσ.2]⟩
            have hd := (hγ_sol (lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hlam) hw))).2.2.1
              (r * σ) hrσ
            have hcomp : HasDerivAt u
                ((ContinuousLinearMap.toSpanSingleton ℝ
                  (f ((lam, w.1, w.2), γ (lam, w.1, w.2) (projIcc 0 1 zero_le_one (r * σ)))))
                  (r * 1)) σ :=
              hd.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_id σ).const_mul r)
            convert hcomp using 1
            refine Prod.ext ?_ ?_
            · simp [f, ContinuousLinearMap.toSpanSingleton_apply]
            · simp only [f, ContinuousLinearMap.toSpanSingleton_apply, Prod.smul_snd, mul_one]
              rw [smul_smul])
          (fun σ hσ ↦
            (hγ_sol (r * lam, w.1, w.2) (hUW (mk_mem_prod (hδ_sub hrlam) hw))).2.2.1 σ hσ)
      have h1 := congrArg Prod.snd (hu_eq (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1))
      dsimp [u, Function.comp] at h1
      rw [mul_one, projIcc_of_mem zero_le_one hr,
        projIcc_of_mem zero_le_one (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)] at h1
      exact h1.symm
  refine ⟨δ, W, Φ, hδ, hW, hw₀, ?_, ?_⟩
  · intro t ht
    have ht_lam : t - t₀ ∈ Icc (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmap : ContDiffOn ℝ (n + 1) (fun w : P × E ↦ (t - t₀, w.1, w.2)) W :=
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
    let ev1 : C(Icc (0 : ℝ) 1, ℝ × E) →L[ℝ] ℝ × E := ContinuousMap.evalCLM (R := ℝ) e1
    have hev : ContDiffOn ℝ (n + 1) (fun w : P × E ↦ (γ (t - t₀, w.1, w.2) e1).2) W :=
      ((ContinuousLinearMap.snd ℝ ℝ E).contDiff.comp ev1.contDiff).comp_contDiffOn
        (hγ_smooth.comp hmap fun w hw ↦ hUW (mk_mem_prod (hδ_sub ht_lam) hw))
    exact contDiff_snd.contDiffOn.add hev
  · intro w hw
    have hmem : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (w.1, t, Φ w t) ∈ Ω := by
      intro t ht
      have ht_lam : t - t₀ ∈ Icc (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hs_mem := (hγ_sol (t - t₀, w.1, w.2) (hUW (mk_mem_prod (hδ_sub ht_lam) hw))).1 e1
      have hfst := hγ_fst (t - t₀) ht_lam w hw e1
      change (w.1, t₀ + (γ (t - t₀, w.1, w.2) e1).1, w.2 + (γ (t - t₀, w.1, w.2) e1).2) ∈ Ω
        at hs_mem
      rw [hfst] at hs_mem
      dsimp only [e1, Φ] at hs_mem ⊢
      rwa [one_mul, add_sub_cancel] at hs_mem
    have hinit : Φ w t₀ = w.2 := by
      have h0' := (hγ_sol (δ, w.1, w.2) (hUW (mk_mem_prod (hδ_sub ⟨by linarith, le_rfl⟩) hw))).2.1
        ⟨0, le_rfl, zero_le_one⟩
      have h0 := hγ_rescale δ ⟨by linarith, le_rfl⟩ w hw 0 ⟨le_rfl, zero_le_one⟩
      simp only [zero_mul] at h0
      simp only [intervalIntegral.integral_same, add_zero] at h0'
      dsimp only [Φ]
      rw [sub_self, h0, congrArg Prod.snd h0']
      simp
    have hderiv : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt (Φ w) (F w.1 t (Φ w t)) t := by
      intro t ht
      have hδ0 : δ ≠ 0 := hδ.ne'
      have hcongr_pos : EqOn (fun τ ↦ w.2 + (γ (δ, w.1, w.2)
          (projIcc 0 1 zero_le_one ((τ - t₀) / δ))).2) (Φ w) (Icc t₀ (t₀ + δ)) := by
        intro τ hτ
        have hτr : (τ - t₀) / δ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hτ.1) hδ.le, (div_le_one hδ).mpr (by linarith [hτ.2])⟩
        have hτeq : ((τ - t₀) / δ) * δ = τ - t₀ := div_mul_cancel₀ _ hδ0
        simp only [Φ, projIcc_of_mem zero_le_one hτr]
        rw [← hγ_rescale δ ⟨by linarith, le_rfl⟩ w hw ((τ - t₀) / δ) hτr, hτeq]
      have hcongr_neg : EqOn (fun τ ↦ w.2 + (γ (-δ, w.1, w.2)
          (projIcc 0 1 zero_le_one ((t₀ - τ) / δ))).2) (Φ w) (Icc (t₀ - δ) t₀) := by
        intro τ hτ
        have hτr : (t₀ - τ) / δ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hτ.2) hδ.le, (div_le_one hδ).mpr (by linarith [hτ.1])⟩
        have hτeq : ((t₀ - τ) / δ) * (-δ) = τ - t₀ := by
          have := div_mul_cancel₀ (t₀ - τ) hδ0; linarith
        simp only [Φ, projIcc_of_mem zero_le_one hτr]
        rw [← hγ_rescale (-δ) ⟨le_rfl, by linarith⟩ w hw ((t₀ - τ) / δ) hτr, hτeq]
      rcases lt_trichotomy t t₀ with hlt | h_eq | hgt
      · have hr : (t₀ - t) / δ ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos (sub_pos.mpr hlt) hδ, (div_lt_one hδ).mpr (by linarith [ht.1])⟩
        have hhd := (hγ_sol (-δ, w.1, w.2)
          (hUW (mk_mem_prod (hδ_sub ⟨le_rfl, by linarith⟩) hw))).2.2.1 ((t₀ - t) / δ) hr
        have hhd2 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt
          ((t₀ - t) / δ) hhd
        have hlin : HasDerivAt (fun τ ↦ (t₀ - τ) / δ) (-1 / δ) t := by
          have h1 : HasDerivAt (fun τ ↦ t₀ - τ) (0 - 1) t :=
            (hasDerivAt_const t t₀).sub (hasDerivAt_id t)
          convert h1.div_const δ using 1; ring
        have hcomp := hhd2.hasFDerivAt.comp_hasDerivAt t hlin
        have hfst_t :
            (γ (-δ, w.1, w.2) (projIcc 0 1 zero_le_one ((t₀ - t) / δ))).1 = t - t₀ := by
          rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr),
            hγ_fst (-δ) ⟨le_rfl, by linarith⟩ w hw ⟨(t₀ - t) / δ, Ioo_subset_Icc_self hr⟩]
          have := div_mul_cancel₀ (t₀ - t) hδ0; linarith
        have hval_t :
            w.2 + (γ (-δ, w.1, w.2) (projIcc 0 1 zero_le_one ((t₀ - t) / δ))).2 = Φ w t :=
          hcongr_neg ⟨ht.1.le, hlt.le⟩
        have hfinal := (hcomp.const_add w.2).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds ht.1 hlt) fun τ hτ ↦ (hcongr_neg hτ).symm)
        convert hfinal using 1
        simp only [f, ContinuousLinearMap.toSpanSingleton_apply, hfst_t, hval_t, add_sub_cancel]
        change F w.1 t (Φ w t) = (-1 / δ) • (-δ • F w.1 t (Φ w t))
        rw [smul_smul, show -1 / δ * -δ = 1 by field_simp, one_smul]
      · rw [h_eq]
        have hpos0 : HasDerivWithinAt (Φ w) (F w.1 t₀ (Φ w t₀)) (Ici t₀) t₀ := by
          have hhd := (hγ_sol (δ, w.1, w.2)
            (hUW (mk_mem_prod (hδ_sub ⟨by linarith, le_rfl⟩) hw))).2.2.2 0
            ⟨le_rfl, zero_lt_one⟩
          have hhd2 := ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt
            0 hhd)
          have hlin : HasDerivWithinAt (fun τ ↦ (τ - t₀) / δ) (1 / δ) (Ici t₀) t₀ := by
            simpa using (((hasDerivWithinAt_id t₀ (Ici t₀)).sub_const t₀).div_const δ)
          have hcomp : HasDerivWithinAt
              ((fun r ↦ (γ (δ, w.1, w.2) (projIcc 0 1 zero_le_one r)).2) ∘
                fun τ ↦ (τ - t₀) / δ)
              ((1 / δ) • (f ((δ, w.1, w.2), γ (δ, w.1, w.2) (projIcc 0 1 zero_le_one 0))).2)
              (Ici t₀) t₀ := by
            have hhd2' : HasDerivWithinAt
                (⇑(ContinuousLinearMap.snd ℝ ℝ E) ∘ fun r ↦
                  (γ (δ, w.1, w.2)) (projIcc 0 1 zero_le_one r))
                ((ContinuousLinearMap.snd ℝ ℝ E)
                  (f ((δ, w.1, w.2), (γ (δ, w.1, w.2)) (projIcc 0 1 zero_le_one 0))))
                (Ici ((t₀ - t₀) / δ)) ((t₀ - t₀) / δ) := by
              simpa only [sub_self, zero_div] using hhd2
            have hcomp0 := hhd2'.scomp t₀ hlin (fun τ hτ ↦ by
              simp only [sub_self, zero_div, mem_Ici]
              exact div_nonneg (sub_nonneg.mpr hτ) hδ.le)
            simpa only [sub_self, zero_div, ContinuousLinearMap.coe_snd', Function.comp_def] using
              hcomp0
          have hnhds : Icc t₀ (t₀ + δ) ∈ 𝓝[Ici t₀] t₀ :=
            Icc_mem_nhdsGE (by linarith)
          have hfinal := (hcomp.const_add w.2).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun τ hτ ↦ (hcongr_pos hτ).symm)
            (hcongr_pos ⟨le_rfl, by linarith⟩).symm
          convert hfinal using 1
          have hfst0 : (γ (δ, w.1, w.2) (projIcc 0 1 zero_le_one 0)).1 = 0 := by
            rw [projIcc_of_mem zero_le_one (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1),
              hγ_fst δ ⟨by linarith, le_rfl⟩ w hw ⟨0, le_rfl, zero_le_one⟩, zero_mul]
          have hval0 : w.2 + (γ (δ, w.1, w.2) (projIcc 0 1 zero_le_one 0)).2 = Φ w t₀ := by
            simpa only [sub_self, zero_div] using hcongr_pos ⟨le_rfl, by linarith⟩
          simp only [f, hfst0, hval0, add_zero]
          rw [smul_smul, one_div_mul_cancel hδ0, one_smul]
        have hneg0 : HasDerivWithinAt (Φ w) (F w.1 t₀ (Φ w t₀)) (Iic t₀) t₀ := by
          have hhd := (hγ_sol (-δ, w.1, w.2)
            (hUW (mk_mem_prod (hδ_sub ⟨le_rfl, by linarith⟩) hw))).2.2.2 0
            ⟨le_rfl, zero_lt_one⟩
          have hhd2 := ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt
            0 hhd)
          have hlin : HasDerivWithinAt (fun τ ↦ (t₀ - τ) / δ) (-1 / δ) (Iic t₀) t₀ := by
            have h1 : HasDerivWithinAt (fun τ ↦ t₀ - τ) (0 - 1) (Iic t₀) t₀ :=
              (hasDerivWithinAt_const t₀ (Iic t₀) t₀).sub (hasDerivWithinAt_id t₀ (Iic t₀))
            convert h1.div_const δ using 1; ring
          have hcomp : HasDerivWithinAt
              ((fun r ↦ (γ (-δ, w.1, w.2) (projIcc 0 1 zero_le_one r)).2) ∘
                fun τ ↦ (t₀ - τ) / δ)
              ((-1 / δ) • (f ((-δ, w.1, w.2), γ (-δ, w.1, w.2) (projIcc 0 1 zero_le_one 0))).2)
              (Iic t₀) t₀ := by
            have hhd2' : HasDerivWithinAt
                (⇑(ContinuousLinearMap.snd ℝ ℝ E) ∘ fun r ↦
                  (γ (-δ, w.1, w.2)) (projIcc 0 1 zero_le_one r))
                ((ContinuousLinearMap.snd ℝ ℝ E)
                  (f ((-δ, w.1, w.2), (γ (-δ, w.1, w.2)) (projIcc 0 1 zero_le_one 0))))
                (Ici ((t₀ - t₀) / δ)) ((t₀ - t₀) / δ) := by
              simpa only [sub_self, zero_div] using hhd2
            have hcomp0 := hhd2'.scomp t₀ hlin (fun τ hτ ↦ by
              simp only [sub_self, zero_div, mem_Ici]
              exact div_nonneg (sub_nonneg.mpr hτ) hδ.le)
            simpa only [sub_self, zero_div, ContinuousLinearMap.coe_snd', Function.comp_def] using
              hcomp0
          have hnhds : Icc (t₀ - δ) t₀ ∈ 𝓝[Iic t₀] t₀ :=
            Icc_mem_nhdsLE (by linarith)
          have hfinal := (hcomp.const_add w.2).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun τ hτ ↦ (hcongr_neg hτ).symm)
            (hcongr_neg ⟨by linarith, le_rfl⟩).symm
          convert hfinal using 1
          have hfst0 : (γ (-δ, w.1, w.2) (projIcc 0 1 zero_le_one 0)).1 = 0 := by
            rw [projIcc_of_mem zero_le_one (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1),
              hγ_fst (-δ) ⟨le_rfl, by linarith⟩ w hw ⟨0, le_rfl, zero_le_one⟩, zero_mul]
          have hval0 : w.2 + (γ (-δ, w.1, w.2) (projIcc 0 1 zero_le_one 0)).2 = Φ w t₀ := by
            simpa only [sub_self, zero_div] using hcongr_neg ⟨by linarith, le_rfl⟩
          simp only [f, hfst0, hval0, add_zero]
          rw [smul_smul, show -1 / δ * -δ = 1 by field_simp, one_smul]
        exact hasDerivWithinAt_Ici_union_Iic hpos0 hneg0
      · have hr : (t - t₀) / δ ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos (sub_pos.mpr hgt) hδ, (div_lt_one hδ).mpr (by linarith [ht.2])⟩
        have hhd := (hγ_sol (δ, w.1, w.2)
          (hUW (mk_mem_prod (hδ_sub ⟨by linarith, le_rfl⟩) hw))).2.2.1 ((t - t₀) / δ) hr
        have hhd2 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt
          ((t - t₀) / δ) hhd
        have hlin : HasDerivAt (fun τ ↦ (τ - t₀) / δ) (1 / δ) t := by
          simpa using (((hasDerivAt_id t).sub_const t₀).div_const δ)
        have hcomp := hhd2.hasFDerivAt.comp_hasDerivAt t hlin
        have hfst_t :
            (γ (δ, w.1, w.2) (projIcc 0 1 zero_le_one ((t - t₀) / δ))).1 = t - t₀ := by
          rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr),
            hγ_fst δ ⟨by linarith, le_rfl⟩ w hw ⟨(t - t₀) / δ, Ioo_subset_Icc_self hr⟩,
            div_mul_cancel₀ _ hδ0]
        have hval_t :
            w.2 + (γ (δ, w.1, w.2) (projIcc 0 1 zero_le_one ((t - t₀) / δ))).2 = Φ w t :=
          hcongr_pos ⟨hgt.le, ht.2.le⟩
        have hfinal := (hcomp.const_add w.2).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds hgt ht.2) fun τ hτ ↦ (hcongr_pos hτ).symm)
        convert hfinal using 1
        simp only [f, ContinuousLinearMap.toSpanSingleton_apply, hfst_t, hval_t, add_sub_cancel]
        change F w.1 t (Φ w t) = (1 / δ) • (δ • F w.1 t (Φ w t))
        rw [smul_smul, one_div_mul_cancel hδ0, one_smul]
    have hcont : ContinuousOn (Φ w) (Icc (t₀ - δ) (t₀ + δ)) := by
      have hmap : ContinuousOn (fun t : ℝ ↦ (t - t₀, w.1, w.2)) (Icc (t₀ - δ) (t₀ + δ)) :=
        by fun_prop
      let ev1 : C(Icc (0 : ℝ) 1, ℝ × E) →L[ℝ] ℝ × E := ContinuousMap.evalCLM (R := ℝ) e1
      have hev : ContinuousOn (fun t : ℝ ↦ (γ (t - t₀, w.1, w.2) e1).2) (Icc (t₀ - δ) (t₀ + δ)) :=
        ((ContinuousLinearMap.snd ℝ ℝ E).continuous.comp ev1.continuous).comp_continuousOn
          (hγ_smooth.continuousOn.comp hmap fun t ht ↦
            hUW (mk_mem_prod (hδ_sub ⟨by linarith [ht.1], by linarith [ht.2]⟩) hw))
      exact continuousOn_const.add hev
    have hint : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Φ w t = w.2 + ∫ s in t₀..t, F w.1 s (Φ w s) := by
      intro t ht
      have hf_cont : ContinuousOn (fun s ↦ F w.1 s (Φ w s)) (Icc (t₀ - δ) (t₀ + δ)) :=
        hF.continuousOn.comp (continuousOn_const.prodMk (continuousOn_id.prodMk hcont))
          fun s hs ↦ hmem s hs
      have hsub : uIcc t₀ t ⊆ Icc (t₀ - δ) (t₀ + δ) :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (a := min t₀ t) (b := max t₀ t) (min_le_max (a := t₀) (b := t))
        (hcont.mono hsub) (fun s hs ↦ hderiv s ⟨lt_of_le_of_lt (le_min (by linarith) ht.1) hs.1,
          lt_of_lt_of_le hs.2 (max_le (by linarith) ht.2)⟩)
        ((hf_cont.mono (uIcc_of_le (min_le_max (a := t₀) (b := t)) ▸ hsub)).intervalIntegrable)
      rcases le_total t₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hftc
        rw [hftc, hinit, add_sub_cancel]
      · rw [min_eq_right hle, max_eq_left hle] at hftc
        rw [intervalIntegral.integral_symm, hftc, hinit]
        abel
    exact ⟨hmem, hinit, hcont, hint, hderiv⟩

end ParametricFlowExistence

end ODE
