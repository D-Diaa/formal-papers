module

public import PaperLib.Probability.SingularSPDE.PamStability

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global-in-Time 2D PAM Paracontrolled Well-Posedness and Stability

Time-interval restriction, shifting, and gluing of 2D PAM paracontrolled mild solutions, together
with global existence, uniqueness, and quantitative Lipschitz stability on arbitrary time horizons
$[0, T]$ via finite-step iteration of the local contraction theorem.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Time Restriction, Shifting, and Gluing of Mild Solutions -/

section TimeGluing

private lemma isContOnTorusBesov_mono {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {β : ℝ}
    {s₁ s₂ : Set ℝ} {f : ℝ → TorusDistribution 2} (hs : s₁ ⊆ s₂)
    (h : IsContOnTorusBesov χ ϱ β s₂ f) : IsContOnTorusBesov χ ϱ β s₁ f :=
  ⟨fun t ht ↦ h.1 t (hs ht), fun t ht ↦ (h.2 t (hs ht)).mono_left (nhdsWithin_mono t hs)⟩

private lemma isContOnTorusBesov_comp_add_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {β T₁ T₂ : ℝ} (hT₁ : 0 < T₁) {f : ℝ → TorusDistribution 2}
    (h : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 (T₁ + T₂)) f) :
    IsContOnTorusBesov χ ϱ β (Set.Ioc 0 T₂) (fun s ↦ f (T₁ + s)) := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ T₁ + s) (Set.Ioc 0 T₂) (Set.Ioc 0 (T₁ + T₂)) :=
    fun s hs ↦ ⟨by linarith [hT₁, hs.1], by linarith [hs.2]⟩
  refine ⟨fun s hs ↦ h.1 (T₁ + s) (hmaps hs), fun s hs ↦ ?_⟩
  have hten : Tendsto (fun r : ℝ ↦ T₁ + r) (𝓝[Set.Ioc 0 T₂] s)
      (𝓝[Set.Ioc 0 (T₁ + T₂)] (T₁ + s)) :=
    ((continuous_const.add continuous_id).continuousWithinAt).tendsto_nhdsWithin hmaps
  exact (h.2 (T₁ + s) (hmaps hs)).comp hten

/-- Restricting a 2D PAM mild solution from $[0, T]$ to a shorter interval $[0, T_1]$ with
$0 < T_1 \le T$. -/
theorem restrict_pamMildSolution {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α T T₁ : ℝ}
    (hT₁T : T₁ ≤ T) {u₀ ξ Ξ : TorusDistribution 2}
    {u uSharp : ℝ → TorusDistribution 2}
    (hsol : IsPamMildSolution χ ϱ α T u₀ ξ Ξ u uSharp) :
    IsPamMildSolution χ ϱ α T₁ u₀ ξ Ξ u uSharp := by
  have hsubC : Set.Icc 0 T₁ ⊆ Set.Icc 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans hT₁T⟩
  have hsubO : Set.Ioc 0 T₁ ⊆ Set.Ioc 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans hT₁T⟩
  obtain ⟨M, hM, hMb⟩ := hsol.1
  exact ⟨⟨M, hM, fun t ht ↦ hMb t (hsubC ht)⟩,
    isContOnTorusBesov_mono hsubO hsol.2.1,
    fun α' hα' ↦ isContOnTorusBesov_mono hsubC (hsol.2.2.1 α' hα'),
    fun hu₀ hX ↦ isContOnTorusBesov_mono hsubC (hsol.2.2.2.1 hu₀ hX),
    isContOnTorusBesov_mono hsubO hsol.2.2.2.2.1,
    hsol.2.2.2.2.2.1.mono (Set.image_mono hsubO),
    fun t ht ↦ hsol.2.2.2.2.2.2.1 t (hsubO ht),
    fun t ht ↦ hsol.2.2.2.2.2.2.2 t (hsubC ht)⟩

/-- Shifting a 2D PAM mild solution on $[0, T_1 + T_2]$ forward by $T_1 > 0$ yields a mild
solution on $[0, T_2]$ starting from $u(T_1)$. -/
theorem shift_pamMildSolution {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₁ T₂ : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {u₀ ξ Ξ : TorusDistribution 2}
    (hu₀ : MemTorusBesovHolder χ ϱ α u₀) (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    {u uSharp : ℝ → TorusDistribution 2}
    (hsol : IsPamMildSolution χ ϱ α (T₁ + T₂) u₀ ξ Ξ u uSharp) :
    IsPamMildSolution χ ϱ α T₂ (u T₁) ξ Ξ
      (fun s ↦ u (T₁ + s)) (fun s ↦ uSharp (T₁ + s)) := by
  have hT12 : 0 < T₁ + T₂ := add_pos hT₁ hT₂
  obtain ⟨hreg, B, hB, hbd⟩ :=
    isPamBoundedPair_of_isPamMildSolution hLP hα_lo hα_hi hT12 hu₀ hE hsol
  let v : ℝ → TorusDistribution 2 := fun s ↦ u (T₁ + s)
  let vS : ℝ → TorusDistribution 2 := fun s ↦ uSharp (T₁ + s)
  have huT1 : MemTorusBesovHolder χ ϱ α (u T₁) := (hbd.1 T₁ ⟨hT₁.le, by linarith⟩).1
  have hv_reg : IsPamRegPair χ ϱ α T₂ v vS :=
    ⟨isContOnTorusBesov_comp_add_left hT₁ hreg.1,
      isContOnTorusBesov_comp_add_left hT₁ hreg.2⟩
  have hv_bd : IsPamBoundedPair χ ϱ α T₂ B v vS := by
    refine ⟨fun t ht ↦ hbd.1 (T₁ + t) ⟨by linarith [hT₁, ht.1], by linarith [ht.2]⟩,
      fun s hs t ht y ↦ ?_, fun t ht ↦ ?_⟩
    · have hh := hbd.2.1 (T₁ + s) ⟨by linarith [hT₁, hs.1], by linarith [hs.2]⟩
        (T₁ + t) ⟨by linarith [hT₁, ht.1], by linarith [ht.2]⟩ y
      rwa [add_sub_add_left_eq_sub] at hh
    · have hst := hbd.2.2 (T₁ + t) ⟨by linarith [hT₁, ht.1], by linarith [ht.2]⟩
      refine ⟨hst.1, ?_⟩
      have hrp : t ^ (α / 2) ≤ (T₁ + t) ^ (α / 2) :=
        Real.rpow_le_rpow ht.1.le (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_right hrp (torusBesovNorm_nonneg _ _ _ _)).trans hst.2
  have hv_para : ∀ t ∈ Set.Ioc 0 T₂,
      v t = torusParaproduct χ ϱ (v t) (torusBesselInv ξ) + vS t :=
    fun t ht ↦ hsol.2.2.2.2.2.2.1 (T₁ + t) ⟨by linarith [hT₁, ht.1], by linarith [ht.2]⟩
  have hv_pcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₂ hB hB hE hv_reg
    hv_bd.1 hv_bd.2.2
  have hv_mild : ∀ t ∈ Set.Icc 0 T₂,
      v t = torusHeatSemigroup t (u T₁) + pamPicardLin χ ϱ ξ Ξ v vS t := by
    intro t ht
    have hT1_m := hsol.2.2.2.2.2.2.2 T₁ ⟨hT₁.le, by linarith⟩
    have hT1t_m := hsol.2.2.2.2.2.2.2 (T₁ + t) ⟨by linarith [hT₁, ht.1], by linarith [ht.2]⟩
    have hv_has := (hv_pcs.2.2.2.1 t ht).2.2.2.1
    have hcat := torusDuhamelIntegral_add_time hT₁.le ht.1 hT1t_m.1 hT1_m.1 hv_has
    have hsemi : torusHeatSemigroup (T₁ + t) u₀ =
        torusHeatSemigroup t (torusHeatSemigroup T₁ u₀) := by
      rw [add_comm T₁ t, torusHeatSemigroup_add ht.1 hT₁.le u₀]
    rw [show v t = u (T₁ + t) from rfl, hT1t_m.2, hT1_m.2, torusHeatSemigroup_add_dist,
      hsemi, hcat, pamPicardLin_apply, add_assoc]
  exact isPamMildSolution_of_fixedPoint hLP hα_lo hα_hi hT₂ hB huT1 hE hv_reg hv_bd
    hv_para hv_mild

/-- Gluing two piecewise Duhamel integrands at $T_1 > 0$: if $w_1$ has a Duhamel integral on
$(0, T_1]$ and $w_2$ has one on $(0, \tau]$, then the piecewise glued curve has a Duhamel integral
on $(0, T_1 + \tau]$ satisfying $I(w)(T_1 + \tau) = e^{\tau\Delta} I(w_1)(T_1) + I(w_2)(\tau)$. -/
theorem hasTorusDuhamelIntegral_glue {T₁ τ : ℝ} (hT₁ : 0 < T₁) (hτ : 0 ≤ τ)
    {w₁ w₂ : ℝ → TorusDistribution 2}
    (hw₁ : HasTorusDuhamelIntegral w₁ T₁) (hw₂ : HasTorusDuhamelIntegral w₂ τ) :
    let w : ℝ → TorusDistribution 2 := fun s ↦ if s ≤ T₁ then w₁ s else w₂ (s - T₁)
    HasTorusDuhamelIntegral w (T₁ + τ) ∧
    torusDuhamelIntegral w (T₁ + τ) =
      torusHeatSemigroup τ (torusDuhamelIntegral w₁ T₁) + torusDuhamelIntegral w₂ τ := by
  intro w
  let rhs : TorusDistribution 2 :=
    torusHeatSemigroup τ (torusDuhamelIntegral w₁ T₁) + torusDuhamelIntegral w₂ τ
  have hmode : ∀ k : Fin 2 → ℤ,
      IntegrableOn (fun s : ℝ ↦
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (T₁ + τ - s)) : ℂ) *
          (w s).val k)
        (Set.Ioc 0 (T₁ + τ)) volume ∧
      (∫ s in Set.Ioc 0 (T₁ + τ),
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (T₁ + τ - s)) : ℂ) *
          (w s).val k) = rhs.val k := by
    intro k
    let c : ℝ := 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2
    have hce : ∀ r : ℝ, -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * r = -c * r := fun r ↦ by
      dsimp only [c]; ring
    let f : ℝ → ℂ := fun s ↦ (Real.exp (-c * (T₁ + τ - s)) : ℂ) * (w s).val k
    let g₁ : ℝ → ℂ := fun s ↦ (Real.exp (-c * (T₁ - s)) : ℂ) * (w₁ s).val k
    let g₂ : ℝ → ℂ := fun r ↦ (Real.exp (-c * (τ - r)) : ℂ) * (w₂ r).val k
    have hg₁ : IntegrableOn g₁ (Set.Ioc 0 T₁) volume := by
      simpa only [g₁, hce] using hw₁.1 k
    have hg₂ : IntegrableOn g₂ (Set.Ioc 0 τ) volume := by
      simpa only [g₂, hce] using hw₂.1 k
    have hf1_eq : Set.EqOn f (fun s ↦ (Real.exp (-c * τ) : ℂ) * g₁ s) (Set.Ioc 0 T₁) := by
      intro s hs
      dsimp only [f, g₁, w]
      simp only [hs.2, ↓reduceIte]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
    have hf1 : IntegrableOn f (Set.Ioc 0 T₁) volume :=
      IntegrableOn.congr_fun (hg₁.const_mul (Real.exp (-c * τ) : ℂ)) hf1_eq.symm
        measurableSet_Ioc
    have hg₂_shift :
        IntegrableOn (fun s ↦ g₂ (s - T₁)) (Set.Ioc T₁ (T₁ + τ)) volume := by
      have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr hg₂).comp_sub_right T₁
      rw [zero_add, add_comm τ T₁] at hi
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right hτ)).mp hi
    have hf2_eq : Set.EqOn f (fun s ↦ g₂ (s - T₁)) (Set.Ioc T₁ (T₁ + τ)) := by
      intro s hs
      dsimp only [f, g₂, w]
      simp only [not_le.mpr hs.1, ↓reduceIte]
      congr 3; ring
    have hf2 : IntegrableOn f (Set.Ioc T₁ (T₁ + τ)) volume :=
      IntegrableOn.congr_fun hg₂_shift hf2_eq.symm measurableSet_Ioc
    have hunion : Set.Ioc 0 (T₁ + τ) = Set.Ioc 0 T₁ ∪ Set.Ioc T₁ (T₁ + τ) :=
      (Set.Ioc_union_Ioc_eq_Ioc hT₁.le (le_add_of_nonneg_right hτ)).symm
    have hf_int : IntegrableOn f (Set.Ioc 0 (T₁ + τ)) volume := by
      rw [hunion]; exact hf1.union hf2
    have hf_eq : ∫ s in Set.Ioc 0 (T₁ + τ), f s = rhs.val k := by
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf1 hf2]
      have hI1 : ∫ s in Set.Ioc 0 T₁, f s =
          (Real.exp (-c * τ) : ℂ) * ∫ s in Set.Ioc 0 T₁, g₁ s := by
        rw [setIntegral_congr_fun measurableSet_Ioc hf1_eq, integral_const_mul]
      have hI2 : ∫ s in Set.Ioc T₁ (T₁ + τ), f s = ∫ r in Set.Ioc 0 τ, g₂ r := by
        rw [setIntegral_congr_fun measurableSet_Ioc hf2_eq,
          ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hτ),
          intervalIntegral.integral_comp_sub_right (f := g₂) T₁, sub_self,
          add_sub_cancel_left, intervalIntegral.integral_of_le hτ]
      rw [hI1, hI2]
      dsimp only [rhs]
      rw [Submodule.coe_add, Pi.add_apply, torusHeatSemigroup_val, max_eq_left hτ,
        torusDuhamelIntegral_val hw₁ k, torusDuhamelIntegral_val hw₂ k]
      simp only [g₁, g₂, hce]
    exact ⟨by simpa only [f, hce] using hf_int, by simpa only [f, hce] using hf_eq⟩
  have hhas : HasTorusDuhamelIntegral w (T₁ + τ) := by
    refine ⟨fun k ↦ (hmode k).1, ?_⟩
    have hfun : (fun k : Fin 2 → ℤ ↦ ∫ s in Set.Ioc 0 (T₁ + τ),
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (T₁ + τ - s)) : ℂ) *
          (w s).val k) = rhs.val := funext fun k ↦ (hmode k).2
    rw [hfun]
    exact rhs.2
  refine ⟨hhas, ?_⟩
  ext k
  rw [torusDuhamelIntegral_val hhas k]
  exact (hmode k).2

/-- Right-continuity of a mild solution at $t = 0$ in $\mathcal{C}^\alpha$ when the initial datum
$u_0$ is paracontrolled by $X = (1 - \Delta)^{-1}\xi$ with remainder in $\mathcal{C}^{2\alpha}$.
This holds without any little-Besov assumption on $X$, because the singular initial heat jump
$(e^{\tau\Delta} - I)(u_0 \prec X)$ cancels against $I(u_0 \prec \xi)(\tau)$. -/
private lemma tendsto_pamMild_zero_of_paracontrolled {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₂ B₂ : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₂ : 0 < T₂) (hB₂ : 0 ≤ B₂)
    {u₀ u₀S ξ Ξ : TorusDistribution 2}
    (hu₀ : MemTorusBesovHolder χ ϱ α u₀) (hu₀S : MemTorusBesovHolder χ ϱ (2 * α) u₀S)
    (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    (hpara₀ : u₀ = torusParaproduct χ ϱ u₀ (torusBesselInv ξ) + u₀S)
    {u₂ u₂S : ℝ → TorusDistribution 2}
    (hsol₂ : IsPamMildSolution χ ϱ α T₂ u₀ ξ Ξ u₂ u₂S)
    (hr₂ : IsPamRegPair χ ϱ α T₂ u₂ u₂S)
    (hbd₂ : IsPamBoundedPair χ ϱ α T₂ B₂ u₂ u₂S) :
    Tendsto (fun τ : ℝ ↦ torusBesovNorm χ ϱ α (u₂ τ - u₀))
      (𝓝[Set.Ioc 0 T₂] 0) (𝓝 0) := by
  let X := torusBesselInv ξ
  have hα0 : 0 < α := by linarith
  have hu₀0 := torusBesovNorm_nonneg χ ϱ α u₀
  have hξ0 := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
  have hX0 := torusBesovNorm_nonneg χ ϱ α X
  have hΞ0 := torusBesovNorm_nonneg χ ϱ (2 * α - 2) Ξ
  have hpcs₂ := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₂ hB₂ hB₂ hE hr₂
    hbd₂.1 hbd₂.2.2
  obtain ⟨Csub, hCsub, hSub⟩ := exists_heat_sub_id_besov_const
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 α
  obtain ⟨Clc, hClc, hLC⟩ := exists_laplacian_paraproduct_comm_const hLP hα_hi
  obtain ⟨Cr, hCr, hRep⟩ := exists_paraproduct_rep_bound_const hLP (α - 2)
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (α := 2 * α) (β := α - 2)
    (by linarith)
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cw0, hCw0, hW0⟩ := exists_duhamel_schauder_weighted_const
    (γ := 0) (δ := 0) (T := T₂) zero_lt_one le_rfl (by norm_num) hT₂
  obtain ⟨Cw1, hCw1, hW1⟩ := exists_duhamel_schauder_weighted_const
    (γ := 0) (δ := 2 - α) (T := T₂) zero_lt_one (by linarith) (by linarith) hT₂
  obtain ⟨Cw2, hCw2, hW2⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 2 - 2 * α) (T := T₂) (by linarith) (by linarith) (by linarith) hT₂
  let K_noise : ℝ := torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ (2 * α - 2) Ξ
  have hKn : 0 ≤ K_noise := by positivity
  let M_a : ℝ := Csub * torusBesovNorm χ ϱ (2 * α) u₀S +
    Cw1 * (Clc * torusBesovNorm χ ϱ α u₀ * torusBesovNorm χ ϱ α X) +
    Cg2 * (T₂ + 1) * (Cr * B₂ * torusBesovNorm χ ϱ (α - 2) ξ) +
    Cw1 * (Crem * B₂ * K_noise) +
    Cw2 * (Cres * B₂ * torusBesovNorm χ ϱ (α - 2) ξ)
  let M_b : ℝ := Cw0 * (Cp * torusBesovNorm χ ϱ α u₀ * torusBesovNorm χ ϱ α X)
  have hbd_tau : ∀ τ ∈ Set.Ioc 0 T₂,
      torusBesovNorm χ ϱ α (u₂ τ - u₀) ≤ M_a * τ ^ (α / 2) + M_b * τ := by
    intro τ hτ
    have hτC : τ ∈ Set.Icc 0 T₂ := ⟨hτ.1.le, hτ.2⟩
    have hτ_nn : 0 ≤ τ ^ (α / 2) := Real.rpow_nonneg hτ.1.le (α / 2)
    have hconst := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα_hi hτ.1.le hu₀ hE.2.1
    have hsp := hpcs₂.2.2.2.1 τ hτC
    have hu20 : u₂ 0 = u₀ := hsol₂.initial_eq hT₂.le
    have hsub_eq : Set.EqOn
        (fun s ↦ torusParaproduct χ ϱ (u₂ s) ξ - torusParaproduct χ ϱ u₀ ξ)
        (fun s ↦ torusParaproduct χ ϱ (u₂ s - u₀) ξ) (Set.Ioc 0 τ) := fun s hs ↦
      (torusParaproduct_sub_left hLP (hbd₂.1 s ⟨hs.1.le, hs.2.trans hτ.2⟩).1 hu₀ hE.1).symm
    have hdiff_has : HasTorusDuhamelIntegral
        (fun s ↦ torusParaproduct χ ϱ (u₂ s - u₀) ξ) τ :=
      hasTorusDuhamelIntegral_congr hsub_eq (hasTorusDuhamelIntegral_sub hsp.1 hconst.1)
    have hdiff_eq : torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u₂ s - u₀) ξ) τ =
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u₂ s) ξ) τ -
          torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ u₀ ξ) τ :=
      (torusDuhamelIntegral_congr hsub_eq
        (hasTorusDuhamelIntegral_sub hsp.1 hconst.1)).symm.trans
        (torusDuhamelIntegral_sub hsp.1 hconst.1)
    have hsplit : u₂ τ - u₀ =
        (torusHeatSemigroup τ u₀S - u₀S) +
        torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ u₀ X) τ +
        torusDuhamelIntegral (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ u₀ X) -
          torusParaproduct χ ϱ u₀ (torusLaplacian X)) τ +
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u₂ s - u₀) ξ) τ +
        torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u₂ s)) τ +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (u₂S s) ξ) τ := by
      have hm := (hsol₂.2.2.2.2.2.2.2 τ hτC).2
      rw [← pamPicardLin_apply, hsp.2.2.2.2] at hm
      have hhe : torusHeatSemigroup τ u₀ =
          torusHeatSemigroup τ (torusParaproduct χ ϱ u₀ X) + torusHeatSemigroup τ u₀S := by
        conv_lhs => rw [hpara₀]
        exact torusHeatSemigroup_add_dist τ _ _
      have hdu : torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u₂ s) ξ) τ =
          torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u₂ s - u₀) ξ) τ +
            torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ u₀ ξ) τ := by
        rw [hdiff_eq]; abel
      have hu0_neg : -u₀ = -torusParaproduct χ ϱ u₀ X - u₀S := by
        conv_lhs => rw [hpara₀]
        abel
      rw [sub_eq_add_neg, hm, hhe, hdu, hconst.2.2.2, hu0_neg]
      dsimp only [X]
      abel
    have hT1 := hSub hLP (2 * α) (by linarith : 0 ≤ α / 2) (by linarith : α / 2 ≤ 1)
      hτ.1.le hu₀S
    rw [show 2 * α - 2 * (α / 2) = α by ring] at hT1
    have hT2 := hW0 hLP α hτ.1 hτ.2
      (by positivity : 0 ≤ Cp * torusBesovNorm χ ϱ α u₀ * torusBesovNorm χ ϱ α X)
      hconst.2.1 fun s _ ↦ by
        have hp := hPara hu₀ hE.2.1
        exact ⟨hp.1, by simpa only [neg_zero, Real.rpow_zero, mul_one] using hp.2⟩
    rw [add_zero, show (1 : ℝ) - 0 - 0 / 2 = 1 by ring, Real.rpow_one] at hT2
    have hT3 := hW1 hLP (2 * α - 2) hτ.1 hτ.2
      (by positivity : 0 ≤ Clc * torusBesovNorm χ ϱ α u₀ * torusBesovNorm χ ϱ α X)
      hconst.2.2.1 fun s _ ↦ by
        have hc := hLC hu₀ hE.2.1
        exact ⟨hc.1, by simpa only [neg_zero, Real.rpow_zero, mul_one] using hc.2⟩
    rw [show 2 * α - 2 + (2 - α) = α by ring,
      show 1 - 0 - (2 - α) / 2 = α / 2 by ring] at hT3
    have hT4 := hG2 hLP (α - 2) hτ.1.le
      (by positivity : 0 ≤ Cr * (B₂ * τ ^ (α / 2)) * torusBesovNorm χ ϱ (α - 2) ξ)
      hdiff_has fun s hs ↦ by
        have hsC : s ∈ Set.Icc 0 T₂ := ⟨hs.1.le, hs.2.trans hτ.2⟩
        have hrep := hRep hα0 ((hbd₂.1 s hsC).1.sub hu₀) hE.1
            (M := B₂ * τ ^ (α / 2)) fun y ↦ by
          have hh := hbd₂.2.1 0 ⟨le_rfl, hT₂.le⟩ s hsC y
          rw [hu20, sub_zero, abs_of_nonneg hs.1.le] at hh
          exact hh.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hs.1.le hs.2 (by linarith)) hB₂)
        exact hrep
    rw [show α - 2 + 2 = α by ring] at hT4
    have hT4_bd : torusBesovNorm χ ϱ α
          (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u₂ s - u₀) ξ) τ) ≤
        Cg2 * (T₂ + 1) * (Cr * B₂ * torusBesovNorm χ ϱ (α - 2) ξ) * τ ^ (α / 2) := by
      have h1 := hT4.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hτ.2] : τ + 1 ≤ T₂ + 1) hCg2.le)
        (by positivity))
      exact h1.trans_eq (by ring)
    have hT5 := hW1 hLP (2 * α - 2) hτ.1 hτ.2 (by positivity : 0 ≤ Crem * B₂ * K_noise)
      hsp.2.1 fun s hs ↦ by
        have hsC : s ∈ Set.Icc 0 T₂ := ⟨hs.1.le, hs.2.trans hτ.2⟩
        have hr := hRem hE.2.1 hE.1 hE.2.2 (hbd₂.1 s hsC).1
        refine ⟨hr.1, ?_⟩
        rw [neg_zero, Real.rpow_zero, mul_one]
        exact hr.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbd₂.1 s hsC).2 hCrem.le) hKn)
    rw [show 2 * α - 2 + (2 - α) = α by ring,
      show 1 - 0 - (2 - α) / 2 = α / 2 by ring] at hT5
    have hT6 := hW2 hLP (3 * α - 2) hτ.1 hτ.2
      (by positivity : 0 ≤ Cres * B₂ * torusBesovNorm χ ϱ (α - 2) ξ)
      hsp.2.2.1 fun s hs ↦ by
        have hsO : s ∈ Set.Ioc 0 T₂ := ⟨hs.1, hs.2.trans hτ.2⟩
        have hr := hRes (hbd₂.2.2 s hsO).1 hE.1
        rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hr
        have huS_le := norm_uSharp_le_of_weighted hs.1 (hbd₂.2.2 s hsO).2
        refine ⟨hr.2.1, hr.2.2.trans ?_⟩
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huS_le hCres.le) hξ0).trans_eq
          (by ring)
    rw [show 3 * α - 2 + (2 - 2 * α) = α by ring,
      show 1 - α / 2 - (2 - 2 * α) / 2 = α / 2 by ring] at hT6
    rw [hsplit]
    have hm12 := hT1.1.add hT2.1
    have hm13 := hm12.add hT3.1
    have hm14 := hm13.add hT4.1
    have hm15 := hm14.add hT5.1
    have htr5 := torusBesovNorm_add_le α hm15 hT6.1
    have htr4 := torusBesovNorm_add_le α hm14 hT5.1
    have htr3 := torusBesovNorm_add_le α hm13 hT4.1
    have htr2 := torusBesovNorm_add_le α hm12 hT3.1
    have htr1 := torusBesovNorm_add_le α hT1.1 hT2.1
    have hsum := htr5.trans (add_le_add (htr4.trans (add_le_add (htr3.trans (add_le_add
      (htr2.trans (add_le_add htr1 le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have hfin : Csub * τ ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) u₀S +
        Cw0 * τ * (Cp * torusBesovNorm χ ϱ α u₀ * torusBesovNorm χ ϱ α X) +
        Cw1 * τ ^ (α / 2) * (Clc * torusBesovNorm χ ϱ α u₀ * torusBesovNorm χ ϱ α X) +
        Cg2 * (T₂ + 1) * (Cr * B₂ * torusBesovNorm χ ϱ (α - 2) ξ) * τ ^ (α / 2) +
        Cw1 * τ ^ (α / 2) * (Crem * B₂ * K_noise) +
        Cw2 * τ ^ (α / 2) * (Cres * B₂ * torusBesovNorm χ ϱ (α - 2) ξ) =
        M_a * τ ^ (α / 2) + M_b * τ := by dsimp only [M_a, M_b]; ring
    linarith [hsum, hT1.2, hT2.2, hT3.2, hT4_bd, hT5.2, hT6.2, hfin]
  have hrhs : Tendsto (fun τ : ℝ ↦ M_a * τ ^ (α / 2) + M_b * τ)
      (𝓝[Set.Ioc 0 T₂] 0) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ ↦ M_a * τ ^ (α / 2)) (𝓝[Set.Ioc 0 T₂] 0) (𝓝 0) := by
      have hrp : Tendsto (fun τ : ℝ ↦ τ ^ (α / 2)) (𝓝 0) (𝓝 0) := by
        have h := (Real.continuous_rpow_const (q := α / 2)
          (by linarith)).continuousAt (x := (0 : ℝ)) |>.tendsto
        rwa [Real.zero_rpow (by linarith : (α / 2 : ℝ) ≠ 0)] at h
      simpa only [mul_zero] using (hrp.mono_left nhdsWithin_le_nhds).const_mul M_a
    have h2 : Tendsto (fun τ : ℝ ↦ M_b * τ) (𝓝[Set.Ioc 0 T₂] 0) (𝓝 0) := by
      have hid : Tendsto (fun τ : ℝ ↦ τ) (𝓝[Set.Ioc 0 T₂] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hid.const_mul M_b
    simpa only [add_zero] using h1.add h2
  exact squeeze_zero_norm' (by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [Real.norm_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
    exact hbd_tau τ hτ) hrhs

/-- **Gluing two 2D PAM mild solutions** across an interface $T_1 > 0$: if $(u_1, u_1^\sharp)$ is
a mild solution on $[0, T_1]$ starting from $u_0$, and $(u_2, u_2^\sharp)$ is a mild solution on
$[0, T_2]$ starting from $u_1(T_1)$, then their piecewise concatenation is a mild solution on
$[0, T_1 + T_2]$. -/
theorem glue_pamMildSolution {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₁ T₂ : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {u₀ ξ Ξ : TorusDistribution 2}
    (hu₀ : MemTorusBesovHolder χ ϱ α u₀) (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2}
    (hsol₁ : IsPamMildSolution χ ϱ α T₁ u₀ ξ Ξ u₁ u₁S)
    (hsol₂ : IsPamMildSolution χ ϱ α T₂ (u₁ T₁) ξ Ξ u₂ u₂S) :
    IsPamMildSolution χ ϱ α (T₁ + T₂) u₀ ξ Ξ
      (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁))
      (fun t ↦ if t ≤ T₁ then u₁S t else u₂S (t - T₁)) := by
  let X := torusBesselInv ξ
  let u : ℝ → TorusDistribution 2 := fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  let uS : ℝ → TorusDistribution 2 := fun t ↦ if t ≤ T₁ then u₁S t else u₂S (t - T₁)
  have hα0 : 0 < α := by linarith
  have hT12 : 0 < T₁ + T₂ := add_pos hT₁ hT₂
  have hξ0 := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
  have hX0 := torusBesovNorm_nonneg χ ϱ α X
  obtain ⟨hr₁, B₁, hB₁, hbd₁⟩ :=
    isPamBoundedPair_of_isPamMildSolution hLP hα_lo hα_hi hT₁ hu₀ hE hsol₁
  have hu1T1 : MemTorusBesovHolder χ ϱ α (u₁ T₁) := (hbd₁.1 T₁ ⟨hT₁.le, le_rfl⟩).1
  obtain ⟨hr₂, B₂, hB₂, hbd₂⟩ :=
    isPamBoundedPair_of_isPamMildSolution hLP hα_lo hα_hi hT₂ hu1T1 hE hsol₂
  have hu20 : u₂ 0 = u₁ T₁ := hsol₂.initial_eq hT₂.le
  -- 1. Uniform `C^α` bound on `[0, T₁ + T₂]`
  have hu_bd : ∀ t ∈ Set.Icc 0 (T₁ + T₂),
      MemTorusBesovHolder χ ϱ α (u t) ∧ torusBesovNorm χ ϱ α (u t) ≤ B₁ + B₂ := by
    intro t ht
    dsimp only [u]
    split_ifs with ht1
    · have h := hbd₁.1 t ⟨ht.1, ht1⟩; exact ⟨h.1, h.2.trans (le_add_of_nonneg_right hB₂)⟩
    · have h := hbd₂.1 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      exact ⟨h.1, h.2.trans (le_add_of_nonneg_left hB₁)⟩
  -- 2. Time-Hölder `C^{α/2}_t L^∞` bound on `[0, T₁ + T₂]`
  have hu_hol_ord : ∀ s ∈ Set.Icc 0 (T₁ + T₂), ∀ t ∈ Set.Icc 0 (T₁ + T₂), s ≤ t →
      ∀ y : UnitAddTorus (Fin 2),
        ‖torusContinuousRep χ ϱ (u t - u s) y‖ ≤ (B₁ + B₂) * (t - s) ^ (α / 2) := by
    intro s hs t ht hst y
    by_cases ht1 : t ≤ T₁
    · have hs1 : s ≤ T₁ := hst.trans ht1
      dsimp only [u]; simp only [ht1, hs1, ↓reduceIte]
      have h := hbd₁.2.1 s ⟨hs.1, hs1⟩ t ⟨ht.1, ht1⟩ y
      rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₂)
        (Real.rpow_nonneg (sub_nonneg.mpr hst) (α / 2)))
    · have ht1' : T₁ < t := lt_of_not_ge ht1
      by_cases hs1 : s ≤ T₁
      · dsimp only [u]; simp only [ht1, hs1, ↓reduceIte]
        have hsp : u₂ (t - T₁) - u₁ s = (u₂ (t - T₁) - u₂ 0) + (u₁ T₁ - u₁ s) := by
          rw [hu20]; abel
        have hm1 := (hbd₂.1 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩).1.sub
          (hbd₂.1 0 ⟨le_rfl, hT₂.le⟩).1
        have hm2 := hu1T1.sub (hbd₁.1 s ⟨hs.1, hs1⟩).1
        rw [hsp, torusContinuousRep_add hα0 hm1 hm2]
        have h1 := hbd₂.2.1 0 ⟨le_rfl, hT₂.le⟩ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ y
        rw [sub_zero, abs_of_nonneg (by linarith : 0 ≤ t - T₁)] at h1
        have h2 := hbd₁.2.1 s ⟨hs.1, hs1⟩ T₁ ⟨hT₁.le, le_rfl⟩ y
        rw [abs_of_nonneg (by linarith : 0 ≤ T₁ - s)] at h2
        have hr1 : (t - T₁) ^ (α / 2) ≤ (t - s) ^ (α / 2) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hr2 : (T₁ - s) ^ (α / 2) ≤ (t - s) ^ (α / 2) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hb1 := h1.trans (mul_le_mul_of_nonneg_left hr1 hB₂)
        have hb2 := h2.trans (mul_le_mul_of_nonneg_left hr2 hB₁)
        exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
      · have hs1' : T₁ < s := lt_of_not_ge hs1
        dsimp only [u]; simp only [ht1, hs1, ↓reduceIte]
        have h := hbd₂.2.1 (s - T₁) ⟨by linarith, by linarith [hs.2]⟩
          (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ y
        rw [show (t - T₁) - (s - T₁) = t - s by ring,
          abs_of_nonneg (sub_nonneg.mpr hst)] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₁)
          (Real.rpow_nonneg (sub_nonneg.mpr hst) (α / 2)))
  have hu_hol : ∀ s ∈ Set.Icc 0 (T₁ + T₂), ∀ t ∈ Set.Icc 0 (T₁ + T₂),
      ∀ y : UnitAddTorus (Fin 2),
        ‖torusContinuousRep χ ϱ (u t - u s) y‖ ≤ (B₁ + B₂) * |t - s| ^ (α / 2) := by
    intro s hs t ht y
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hu_hol_ord s hs t ht hst y
    · rw [torusContinuousRep_sub hα0 (hu_bd t ht).1 (hu_bd s hs).1 y, norm_sub_rev,
        ← torusContinuousRep_sub hα0 (hu_bd s hs).1 (hu_bd t ht).1 y,
        abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      exact hu_hol_ord t ht s hs hts y
  -- 3. Paracontrolled relation on `(0, T₁ + T₂]`
  have hpara : ∀ t ∈ Set.Ioc 0 (T₁ + T₂), u t = torusParaproduct χ ϱ (u t) X + uS t := by
    intro t ht
    dsimp only [u, uS]
    split_ifs with ht1
    · exact hsol₁.2.2.2.2.2.2.1 t ⟨ht.1, ht1⟩
    · exact hsol₂.2.2.2.2.2.2.1 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  -- 4. Mild equation on `[0, T₁ + T₂]`
  let w : ℝ → TorusDistribution 2 :=
    fun s ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u s) (u s) (uS s)
  let w₁ : ℝ → TorusDistribution 2 :=
    fun s ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u₁ s) (u₁ s) (u₁S s)
  let w₂ : ℝ → TorusDistribution 2 :=
    fun s ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u₂ s) (u₂ s) (u₂S s)
  have hw_if : w = fun s ↦ if s ≤ T₁ then w₁ s else w₂ (s - T₁) := by
    ext s; dsimp only [w, w₁, w₂, u, uS]; split_ifs <;> rfl
  have hmild_w : ∀ t ∈ Set.Icc 0 (T₁ + T₂),
      HasTorusDuhamelIntegral w t ∧
      u t = torusHeatSemigroup t u₀ + torusDuhamelIntegral w t := by
    intro t ht
    by_cases ht1 : t ≤ T₁
    · have h1 := hsol₁.2.2.2.2.2.2.2 t ⟨ht.1, ht1⟩
      have heq : Set.EqOn w₁ w (Set.Ioc 0 t) := fun s hs ↦ by
        rw [hw_if]; simp only [hs.2.trans ht1, ↓reduceIte]
      refine ⟨hasTorusDuhamelIntegral_congr heq h1.1, ?_⟩
      dsimp only [u]; simp only [ht1, ↓reduceIte]
      rw [← torusDuhamelIntegral_congr heq h1.1]; exact h1.2
    · have ht1' : T₁ < t := lt_of_not_ge ht1
      let τ : ℝ := t - T₁
      have hτ : 0 < τ := sub_pos.mpr ht1'
      have hτ2 : τ ≤ T₂ := by dsimp only [τ]; linarith [ht.2]
      have hT1τ : T₁ + τ = t := add_sub_cancel T₁ t
      have h1 := hsol₁.2.2.2.2.2.2.2 T₁ ⟨hT₁.le, le_rfl⟩
      have h2 := hsol₂.2.2.2.2.2.2.2 τ ⟨hτ.le, hτ2⟩
      have hg := hasTorusDuhamelIntegral_glue hT₁ hτ.le h1.1 h2.1
      rw [← hw_if, hT1τ] at hg
      refine ⟨hg.1, ?_⟩
      dsimp only [u]; simp only [ht1, ↓reduceIte]
      rw [h2.2, h1.2, torusHeatSemigroup_add_dist, ← torusHeatSemigroup_add hτ.le hT₁.le,
        add_comm τ T₁, hT1τ, add_assoc, ← hg.2]
  -- 5. `C^α` continuity of `u` on `(0, T₁ + T₂]`
  have hu_cont : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 (T₁ + T₂)) u := by
    refine ⟨fun t ht ↦ (hu_bd t ⟨ht.1.le, ht.2⟩).1, fun t ht ↦ ?_⟩
    rcases lt_trichotomy t T₁ with hlt | ht_eq | hgt
    · have hU : Set.Ioo 0 T₁ ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩
      have hnh1 : 𝓝[Set.Ioc 0 (T₁ + T₂)] t = 𝓝 t :=
        nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset hU fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
      have hnh2 : 𝓝[Set.Ioc 0 T₁] t = 𝓝 t :=
        nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset hU fun s hs ↦ ⟨hs.1, hs.2.le⟩)
      have hten := hsol₁.2.1.2 t ⟨ht.1, hlt.le⟩
      rw [hnh2] at hten
      rw [hnh1]
      refine hten.congr' ?_
      filter_upwards [hU] with s hs
      dsimp only [u]; simp only [hs.2.le, hlt.le, ↓reduceIte]
    · subst ht_eq
      have hsplit_s : Set.Ioc 0 (t + T₂) = Set.Ioc 0 t ∪ Set.Ioc t (t + T₂) :=
        (Set.Ioc_union_Ioc_eq_Ioc hT₁.le (by linarith)).symm
      rw [hsplit_s, nhdsWithin_union, tendsto_sup]
      constructor
      · refine (hsol₁.2.1.2 t ⟨hT₁, le_rfl⟩).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        dsimp only [u]; simp only [hs.2, le_rfl, ↓reduceIte]
      · have hmaps : Set.MapsTo (fun s : ℝ ↦ s - t) (Set.Ioc t (t + T₂)) (Set.Ioc 0 T₂) :=
          fun s hs ↦ ⟨sub_pos.mpr hs.1, by linarith [hs.2]⟩
        have hshift : Tendsto (fun s : ℝ ↦ s - t) (𝓝[Set.Ioc t (t + T₂)] t)
            (𝓝[Set.Ioc 0 T₂] 0) := by
          have hc := ((continuous_sub_right t).continuousWithinAt
            (s := Set.Ioc t (t + T₂)) (x := t)).tendsto_nhdsWithin hmaps
          rwa [sub_self] at hc
        have hright := (tendsto_pamMild_zero_of_paracontrolled hLP hα_lo hα_hi hT₂ hB₂ hu1T1
          (hbd₁.2.2 t ⟨hT₁, le_rfl⟩).1 hE (hsol₁.2.2.2.2.2.2.1 t ⟨hT₁, le_rfl⟩)
          hsol₂ hr₂ hbd₂).comp hshift
        refine hright.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        dsimp only [Function.comp_apply, u]
        simp only [not_le.mpr hs.1, le_rfl, ↓reduceIte]
    · have hmaps : Set.MapsTo (fun s : ℝ ↦ s - T₁) (Set.Ioc T₁ (T₁ + T₂)) (Set.Ioc 0 T₂) :=
        fun s hs ↦ ⟨sub_pos.mpr hs.1, by linarith [hs.2]⟩
      have hshift : Tendsto (fun s : ℝ ↦ s - T₁) (𝓝[Set.Ioc T₁ (T₁ + T₂)] t)
          (𝓝[Set.Ioc 0 T₂] (t - T₁)) :=
        ((continuous_sub_right T₁).continuousWithinAt).tendsto_nhdsWithin hmaps
      have hright := (hsol₂.2.1.2 (t - T₁) ⟨sub_pos.mpr hgt, by linarith [ht.2]⟩).comp hshift
      have hnh : 𝓝[Set.Ioc 0 (T₁ + T₂)] t = 𝓝[Set.Ioc T₁ (T₁ + T₂)] t := by
        refine le_antisymm ?_ (nhdsWithin_mono t fun s hs ↦ ⟨hT₁.trans hs.1, hs.2⟩)
        refine le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr ?_)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs1 hs2
        exact ⟨hs2, hs1.2⟩
      rw [hnh]
      refine hright.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp only [Function.comp_apply, u]
      simp only [not_le.mpr hs.1, not_le.mpr hgt, ↓reduceIte]
  -- 6. Weighted `t^(α/2) * ‖uS t‖_{C^{2α}}` bound on `(0, T₁ + T₂]`
  have hpcs₁ := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₁ hB₁ hB₁ hE hr₁ hbd₁.1 hbd₁.2.2
  have hpcs₂ := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₂ hB₂ hB₂ hE hr₂ hbd₂.1 hbd₂.2.2
  obtain ⟨Ch, hCh, hHeat⟩ := exists_heat_boundedPair_const hLP hα_lo hα_hi hT12
  obtain ⟨Ccomm, hCcomm, hComm⟩ := exists_duhamel_paraproduct_comm_const hLP hα0 hα_hi hT12
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cself, hCself, hSelf⟩ := exists_heat_self_bound_const
  obtain ⟨Cres, hCres, hRes⟩ :=
    exists_resonant_const hLP (α := 2 * α) (β := α - 2) (by linarith)
  obtain ⟨Cw3, hCw3, hW3⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 2 - α) (T := T₁ + T₂) (by linarith) (by linarith) (by linarith) hT12
  have hΞ0 := torusBesovNorm_nonneg χ ϱ (2 * α - 2) Ξ
  let K_noise : ℝ := torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ (2 * α - 2) Ξ
  have hKn : 0 ≤ K_noise := by positivity
  let M_u : ℝ := B₁ + B₂
  have hMu : 0 ≤ M_u := add_nonneg hB₁ hB₂
  let B_s : ℝ := max B₁ (Ch * torusBesovNorm χ ϱ α u₀ +
    Ccomm * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X +
      (T₁ + T₂) ^ (α / 2) * ((M_u + M_u) * torusBesovNorm χ ϱ α X +
        M_u * torusBesovNorm χ ϱ (α - 2) ξ)) +
    (T₁ + T₂) ^ (α / 2) * (Cg2 * (T₁ + T₂ + 1) * (Crem * M_u * K_noise)) +
    (T₁ + T₂) ^ (α / 2) * (Cself * (Cw3 * (Cres * B₁ * torusBesovNorm χ ϱ (α - 2) ξ))) +
    (T₁ + T₂) ^ (α / 2) * (Cw3 * (Cres * B₂ * torusBesovNorm χ ϱ (α - 2) ξ)))
  have hBs : 0 ≤ B_s := le_trans hB₁ (le_max_left _ _)
  have huS_bd : ∀ t ∈ Set.Ioc 0 (T₁ + T₂),
      MemTorusBesovHolder χ ϱ (2 * α) (uS t) ∧
      t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (uS t) ≤ B_s := by
    intro t ht
    by_cases ht1 : t ≤ T₁
    · dsimp only [uS]; simp only [ht1, ↓reduceIte]
      have h := hbd₁.2.2 t ⟨ht.1, ht1⟩
      exact ⟨h.1, h.2.trans (le_max_left _ _)⟩
    · have ht1' : T₁ < t := lt_of_not_ge ht1
      let τ : ℝ := t - T₁
      have hτ : 0 < τ := sub_pos.mpr ht1'
      have hτ2 : τ ≤ T₂ := by dsimp only [τ]; linarith [ht.2]
      have hT1τ : T₁ + τ = t := add_sub_cancel T₁ t
      have hsp₁ := hpcs₁.2.2.2.1 T₁ ⟨hT₁.le, le_rfl⟩
      have hsp₂ := hpcs₂.2.2.2.1 τ ⟨hτ.le, hτ2⟩
      have hgP := hasTorusDuhamelIntegral_glue hT₁ hτ.le hsp₁.1 hsp₂.1
      have hgR := hasTorusDuhamelIntegral_glue hT₁ hτ.le hsp₁.2.1 hsp₂.2.1
      have hgS := hasTorusDuhamelIntegral_glue hT₁ hτ.le hsp₁.2.2.1 hsp₂.2.2.1
      rw [hT1τ] at hgP hgR hgS
      have hifP : (fun s ↦ if s ≤ T₁ then torusParaproduct χ ϱ (u₁ s) ξ
            else torusParaproduct χ ϱ (u₂ (s - T₁)) ξ) =
          (fun s ↦ torusParaproduct χ ϱ (u s) ξ) := by
        ext s; dsimp only [u]; split_ifs <;> rfl
      have hifR : (fun s ↦ if s ≤ T₁ then pamRem₁ χ ϱ X ξ Ξ (u₁ s)
            else pamRem₁ χ ϱ X ξ Ξ (u₂ (s - T₁))) =
          (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) := by
        ext s; dsimp only [u]; split_ifs <;> rfl
      have hifS : (fun s ↦ if s ≤ T₁ then torusResonant χ ϱ (u₁S s) ξ
            else torusResonant χ ϱ (u₂S (s - T₁)) ξ) =
          (fun s ↦ torusResonant χ ϱ (uS s) ξ) := by
        ext s; dsimp only [uS]; split_ifs <;> rfl
      rw [hifP] at hgP; rw [hifR] at hgR; rw [hifS] at hgS
      have hI_sum : torusDuhamelIntegral w t =
          torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t +
          torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
          torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) ξ) t := by
        have hgW := hasTorusDuhamelIntegral_glue hT₁ hτ.le hsp₁.2.2.2.1 hsp₂.2.2.2.1
        rw [← hw_if, hT1τ] at hgW
        have h1eq := hsp₁.2.2.2.2; rw [pamPicardLin_apply] at h1eq
        have h2eq := hsp₂.2.2.2.2; rw [pamPicardLin_apply] at h2eq
        rw [hgW.2, h1eq, h2eq, torusHeatSemigroup_add_dist,
          torusHeatSemigroup_add_dist, hgP.2, hgR.2, hgS.2]
        abel
      have huS_eq : uS t = torusHeatSemigroup t u₀ +
          (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
            torusParaproduct χ ϱ (u t) X) +
          torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
          torusHeatSemigroup τ (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (u₁S s) ξ) T₁) +
          torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (u₂S s) ξ) τ := by
        have hm := (hmild_w t ⟨ht.1.le, ht.2⟩).2
        have hp := hpara t ht
        rw [hI_sum, hgS.2] at hm
        have hsub : uS t = u t - torusParaproduct χ ϱ (u t) X := (sub_eq_of_eq_add' hp).symm
        rw [hsub, hm]; abel
      have ht_leT : t ^ (α / 2) ≤ (T₁ + T₂) ^ (α / 2) :=
        Real.rpow_le_rpow ht.1.le ht.2 (by linarith)
      have hP1 := (hHeat hT12 le_rfl hu₀).1.2.2 t ht
      have hP2 := hComm ht.1 ht.2 hMu hMu hE.1 hE.2.1
        (fun s hs ↦ hu_bd s ⟨hs.1, hs.2.trans ht.2⟩)
        (fun s hs y ↦ by
          have hh := hu_hol t ⟨ht.1.le, ht.2⟩ s ⟨hs.1, hs.2.trans ht.2⟩ y
          have habs : |s - t| = t - s := by
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
          rwa [habs] at hh) hgP.1
      have hP2_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
            (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
              torusParaproduct χ ϱ (u t) X) ≤
          Ccomm * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X +
            (T₁ + T₂) ^ (α / 2) * ((M_u + M_u) * torusBesovNorm χ ϱ α X +
              M_u * torusBesovNorm χ ϱ (α - 2) ξ)) :=
        hP2.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ht_leT (by positivity))) hCcomm.le)
      have hP3 := hG2 hLP (2 * α - 2) ht.1.le (by positivity : 0 ≤ Crem * M_u * K_noise)
        hgR.1 fun s hs ↦ by
          have hsC : s ∈ Set.Icc 0 (T₁ + T₂) := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hr := hRem hE.2.1 hE.1 hE.2.2 (hu_bd s hsC).1
          exact ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu_bd s hsC).2 hCrem.le) hKn)⟩
      rw [show 2 * α - 2 + 2 = 2 * α by ring] at hP3
      have hP3_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
            (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t) ≤
          (T₁ + T₂) ^ (α / 2) * (Cg2 * (T₁ + T₂ + 1) * (Crem * M_u * K_noise)) := by
        have h1 := hP3.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t + 1 ≤ T₁ + T₂ + 1) hCg2.le)
          (by positivity))
        exact mul_le_mul ht_leT h1 (torusBesovNorm_nonneg _ _ _ _) (Real.rpow_nonneg hT12.le _)
      have hP4_w := hW3 hLP (3 * α - 2) hT₁ (by linarith : T₁ ≤ T₁ + T₂)
        (by positivity : 0 ≤ Cres * B₁ * torusBesovNorm χ ϱ (α - 2) ξ) hsp₁.2.2.1 fun s hs ↦ by
          have hr := hRes (hbd₁.2.2 s hs).1 hE.1
          rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hr
          have hu1_le := norm_uSharp_le_of_weighted hs.1 (hbd₁.2.2 s hs).2
          exact ⟨hr.2.1, hr.2.2.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu1_le hCres.le) hξ0).trans_eq (by ring))⟩
      rw [show (3 * α - 2) + (2 - α) = 2 * α by ring,
        show 1 - α / 2 - (2 - α) / 2 = 0 by ring, Real.rpow_zero, mul_one] at hP4_w
      have hP4 := hSelf hLP (2 * α) hτ.le hP4_w.1
      have hP4_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
            (torusHeatSemigroup τ (torusDuhamelIntegral
              (fun s ↦ torusResonant χ ϱ (u₁S s) ξ) T₁)) ≤
          (T₁ + T₂) ^ (α / 2) *
            (Cself * (Cw3 * (Cres * B₁ * torusBesovNorm χ ϱ (α - 2) ξ))) :=
        mul_le_mul ht_leT (hP4.2.trans (mul_le_mul_of_nonneg_left hP4_w.2 hCself.le))
          (torusBesovNorm_nonneg _ _ _ _) (Real.rpow_nonneg hT12.le _)
      have hP5 := hW3 hLP (3 * α - 2) hτ (by linarith [hT₁, hτ2] : τ ≤ T₁ + T₂)
        (by positivity : 0 ≤ Cres * B₂ * torusBesovNorm χ ϱ (α - 2) ξ) hsp₂.2.2.1 fun s hs ↦ by
          have hsO : s ∈ Set.Ioc 0 T₂ := ⟨hs.1, hs.2.trans hτ2⟩
          have hr := hRes (hbd₂.2.2 s hsO).1 hE.1
          rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hr
          have hu2_le := norm_uSharp_le_of_weighted hs.1 (hbd₂.2.2 s hsO).2
          exact ⟨hr.2.1, hr.2.2.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu2_le hCres.le) hξ0).trans_eq (by ring))⟩
      rw [show (3 * α - 2) + (2 - α) = 2 * α by ring,
        show 1 - α / 2 - (2 - α) / 2 = 0 by ring, Real.rpow_zero, mul_one] at hP5
      have hP5_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
            (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (u₂S s) ξ) τ) ≤
          (T₁ + T₂) ^ (α / 2) * (Cw3 * (Cres * B₂ * torusBesovNorm χ ϱ (α - 2) ξ)) :=
        mul_le_mul ht_leT hP5.2 (torusBesovNorm_nonneg _ _ _ _) (Real.rpow_nonneg hT12.le _)
      rw [huS_eq]
      have hm12 := hP1.1.add hP2.1
      have hm13 := hm12.add hP3.1
      have hm14 := hm13.add hP4.1
      refine ⟨hm14.add hP5.1, ?_⟩
      have htr4 := torusBesovNorm_add_le (2 * α) hm14 hP5.1
      have htr3 := torusBesovNorm_add_le (2 * α) hm13 hP4.1
      have htr2 := torusBesovNorm_add_le (2 * α) hm12 hP3.1
      have htr1 := torusBesovNorm_add_le (2 * α) hP1.1 hP2.1
      have htri := mul_le_mul_of_nonneg_left
        (htr4.trans (add_le_add (htr3.trans (add_le_add (htr2.trans (add_le_add htr1 le_rfl))
          le_rfl)) le_rfl)) (Real.rpow_nonneg ht.1.le (α / 2))
      have hle_max := le_max_right B₁ (Ch * torusBesovNorm χ ϱ α u₀ +
        Ccomm * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X +
          (T₁ + T₂) ^ (α / 2) * ((M_u + M_u) * torusBesovNorm χ ϱ α X +
            M_u * torusBesovNorm χ ϱ (α - 2) ξ)) +
        (T₁ + T₂) ^ (α / 2) * (Cg2 * (T₁ + T₂ + 1) * (Crem * M_u * K_noise)) +
        (T₁ + T₂) ^ (α / 2) * (Cself * (Cw3 * (Cres * B₁ * torusBesovNorm χ ϱ (α - 2) ξ))) +
        (T₁ + T₂) ^ (α / 2) * (Cw3 * (Cres * B₂ * torusBesovNorm χ ϱ (α - 2) ξ)))
      linarith [htri, hP1.2, hP2_bd, hP3_bd, hP4_bd, hP5_bd, hle_max]
  -- 7. Conclude `IsPamRegPair`, `IsPamBoundedPair`, and `IsPamMildSolution`
  have huS_cont_α : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 (T₁ + T₂)) uS := by
    obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 α
    have hpara_cont : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 (T₁ + T₂))
        (fun t ↦ torusParaproduct χ ϱ (u t) X) := by
      refine ⟨fun t ht ↦ (hPara (hu_cont.1 t ht) hE.2.1).1, fun t ht ↦ ?_⟩
      have h0 : Tendsto
          (fun s ↦ Cp * torusBesovNorm χ ϱ α (u s - u t) * torusBesovNorm χ ϱ α X)
          (𝓝[Set.Ioc 0 (T₁ + T₂)] t) (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using ((hu_cont.2 t ht).const_mul Cp).mul_const
          (torusBesovNorm χ ϱ α X)
      exact squeeze_zero_norm' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [Real.norm_of_nonneg (torusBesovNorm_nonneg _ _ _ _),
          ← torusParaproduct_sub_left hLP (hu_cont.1 s hs) (hu_cont.1 t ht) hE.2.1]
        exact (hPara ((hu_cont.1 s hs).sub (hu_cont.1 t ht)) hE.2.1).2) h0
    exact (hu_cont.sub hpara_cont).congr fun t ht ↦
      sub_eq_of_eq_add' (hpara t ht)
  have hreg : IsPamRegPair χ ϱ α (T₁ + T₂) u uS :=
    ⟨hu_cont, isContOnTorusBesov_mid_of_alpha_and_weighted hα_lo hα_hi hBs huS_cont_α huS_bd⟩
  let B : ℝ := max M_u B_s
  have hB : 0 ≤ B := le_trans hMu (le_max_left _ _)
  have hbd : IsPamBoundedPair χ ϱ α (T₁ + T₂) B u uS :=
    ⟨fun t ht ↦ ⟨(hu_bd t ht).1, (hu_bd t ht).2.trans (le_max_left _ _)⟩,
      fun s hs t ht y ↦ (hu_hol s hs t ht y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)),
      fun t ht ↦ ⟨(huS_bd t ht).1, (huS_bd t ht).2.trans (le_max_right _ _)⟩⟩
  exact isPamMildSolution_of_fixedPoint hLP hα_lo hα_hi hT12 hB hu₀ hE hreg hbd hpara
    fun t ht ↦ by rw [pamPicardLin_apply]; exact (hmild_w t ht).2

end TimeGluing

/-! ### Section 2: Global Existence, Uniqueness, and Lipschitz Stability on `[0, T]` -/

section GlobalWellPosedness

private lemma exists_step_count {T C η : ℝ} (hT : 0 < T) (hC : 0 < C) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ T / (N : ℝ) ≤ min T 1 ∧ C * (T / (N : ℝ)) ^ η ≤ 1 / 2 := by
  let M : ℝ := max (max 1 T) ((2 * C) ^ (1 / η) * T)
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hN1_r : (1 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by exact_mod_cast hN1_r.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNT : T < (N : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hNC : (2 * C) ^ (1 / η) * T < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨N, hN1, le_min (div_le_self hT.le hN1_r.le) ((div_le_one hNpos).mpr hNT.le), ?_⟩
  have hdiv : T / (N : ℝ) ≤ ((2 * C) ^ (1 / η))⁻¹ := by
    rw [div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hrp : (T / (N : ℝ)) ^ η ≤ (((2 * C) ^ (1 / η))⁻¹) ^ η :=
    Real.rpow_le_rpow (div_nonneg hT.le hNpos.le) hdiv hη.le
  have hsimp : (((2 * C) ^ (1 / η))⁻¹) ^ η = (2 * C)⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hη.ne', Real.rpow_one]
  rw [hsimp] at hrp
  calc C * (T / (N : ℝ)) ^ η ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hrp hC.le
    _ = 1 / 2 := by field_simp [hC.ne']

private theorem pam_iterated_existence {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α h C_grow : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hh : 0 < h)
    {ξ Ξ : TorusDistribution 2} (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    (hloc : ∀ {v₀ : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α v₀ →
      ∃ u uS : ℝ → TorusDistribution 2,
        IsPamMildSolution χ ϱ α h v₀ ξ Ξ u uS ∧
        IsPamBoundedPair χ ϱ α h (C_grow * torusBesovNorm χ ϱ α v₀) u uS) :
    ∀ n : ℕ, ∀ {u₀ : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α u₀ →
      ∃ u uS : ℝ → TorusDistribution 2,
        IsPamMildSolution χ ϱ α (((n + 1 : ℕ) : ℝ) * h) u₀ ξ Ξ u uS := by
  intro n
  induction n with
  | zero =>
    intro u₀ hu₀
    obtain ⟨u, uS, hsol, _⟩ := hloc hu₀
    exact ⟨u, uS, by simpa only [zero_add, Nat.cast_one, one_mul] using hsol⟩
  | succ n ih =>
    intro u₀ hu₀
    obtain ⟨u₁, u₁S, hsol₁⟩ := ih hu₀
    let T₁ : ℝ := ((n + 1 : ℕ) : ℝ) * h
    have hT₁ : 0 < T₁ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hh
    have hu₁T₁ : MemTorusBesovHolder χ ϱ α (u₁ T₁) :=
      (hsol₁.1.choose_spec.2 T₁ ⟨hT₁.le, le_rfl⟩).1
    obtain ⟨u₂, u₂S, hsol₂, _⟩ := hloc hu₁T₁
    have hglue := glue_pamMildSolution hLP hα_lo hα_hi hT₁ hh hu₀ hE hsol₁ hsol₂
    have hTeq : T₁ + h = ((n + 1 + 1 : ℕ) : ℝ) * h := by
      dsimp only [T₁]; push_cast; ring
    rw [hTeq] at hglue
    exact ⟨_, _, hglue⟩

private theorem pam_iterated_uniqueness {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α h : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hh : 0 < h)
    {ξ Ξ : TorusDistribution 2} (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    (huniq : ∀ {v₀ : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α v₀ →
      ∀ v₁ v₁S v₂ v₂S : ℝ → TorusDistribution 2,
        IsPamMildSolution χ ϱ α h v₀ ξ Ξ v₁ v₁S →
        IsPamMildSolution χ ϱ α h v₀ ξ Ξ v₂ v₂S →
          Set.EqOn v₁ v₂ (Set.Icc 0 h) ∧ Set.EqOn v₁S v₂S (Set.Ioc 0 h)) :
    ∀ n : ℕ, ∀ {u₀ : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α u₀ →
      ∀ v₁ v₁S v₂ v₂S : ℝ → TorusDistribution 2,
        IsPamMildSolution χ ϱ α (((n + 1 : ℕ) : ℝ) * h) u₀ ξ Ξ v₁ v₁S →
        IsPamMildSolution χ ϱ α (((n + 1 : ℕ) : ℝ) * h) u₀ ξ Ξ v₂ v₂S →
          Set.EqOn v₁ v₂ (Set.Icc 0 (((n + 1 : ℕ) : ℝ) * h)) ∧
          Set.EqOn v₁S v₂S (Set.Ioc 0 (((n + 1 : ℕ) : ℝ) * h)) := by
  intro n
  induction n with
  | zero =>
    intro u₀ hu₀ v₁ v₁S v₂ v₂S h1 h2
    simp only [zero_add, Nat.cast_one, one_mul] at h1 h2 ⊢
    exact huniq hu₀ v₁ v₁S v₂ v₂S h1 h2
  | succ n ih =>
    intro u₀ hu₀ v₁ v₁S v₂ v₂S h1 h2
    let T₁ : ℝ := ((n + 1 : ℕ) : ℝ) * h
    have hT₁ : 0 < T₁ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hh
    have hTeq : ((n + 1 + 1 : ℕ) : ℝ) * h = T₁ + h := by dsimp only [T₁]; push_cast; ring
    rw [hTeq] at h1 h2 ⊢
    have h1_r := restrict_pamMildSolution (by linarith : T₁ ≤ T₁ + h) h1
    have h2_r := restrict_pamMildSolution (by linarith : T₁ ≤ T₁ + h) h2
    obtain ⟨heq_u, heq_uS⟩ := ih hu₀ v₁ v₁S v₂ v₂S h1_r h2_r
    have hv12T₁ : v₁ T₁ = v₂ T₁ := heq_u ⟨hT₁.le, le_rfl⟩
    have hv1T₁_mem : MemTorusBesovHolder χ ϱ α (v₁ T₁) :=
      (h1_r.1.choose_spec.2 T₁ ⟨hT₁.le, le_rfl⟩).1
    have h1_s := shift_pamMildSolution hLP hα_lo hα_hi hT₁ hh hu₀ hE h1
    have h2_s := shift_pamMildSolution hLP hα_lo hα_hi hT₁ hh hu₀ hE h2
    rw [← hv12T₁] at h2_s
    obtain ⟨hsh_u, hsh_uS⟩ := huniq hv1T₁_mem _ _ _ _ h1_s h2_s
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases ht1 : t ≤ T₁
      · exact heq_u ⟨ht.1, ht1⟩
      · have ht1' : T₁ < t := lt_of_not_ge ht1
        have hτ : t - T₁ ∈ Set.Icc 0 h := ⟨by linarith, by linarith [ht.2]⟩
        have h := hsh_u hτ
        simpa only [add_sub_cancel] using h
    · by_cases ht1 : t ≤ T₁
      · exact heq_uS ⟨ht.1, ht1⟩
      · have ht1' : T₁ < t := lt_of_not_ge ht1
        have hτ : t - T₁ ∈ Set.Ioc 0 h := ⟨sub_pos.mpr ht1', by linarith [ht.2]⟩
        have h := hsh_uS hτ
        simpa only [add_sub_cancel] using h

private theorem pam_iterated_lipschitz {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α h R C_grow L_loc : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hh : 0 < h) (hR : 0 < R)
    (hCg : 0 < C_grow) (hLl : 0 < L_loc) {N : ℕ}
    {u₀₁ ξ₁ Ξ₁ u₀₂ ξ₂ Ξ₂ : TorusDistribution 2}
    (hu₀₁ : MemTorusBesovHolder χ ϱ α u₀₁) (hE₁ : IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁)
    (hu₀₂ : MemTorusBesovHolder χ ϱ α u₀₂) (hE₂ : IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂)
    (bu₂ : torusBesovNorm χ ϱ α u₀₂ ≤ R)
    {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2}
    (hsol₁ : IsPamMildSolution χ ϱ α ((N : ℝ) * h) u₀₁ ξ₁ Ξ₁ u₁ u₁S)
    (hsol₂ : IsPamMildSolution χ ϱ α ((N : ℝ) * h) u₀₂ ξ₂ Ξ₂ u₂ u₂S)
    (hloc₂ : ∀ {v₀ : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α v₀ →
      (∃ v vS : ℝ → TorusDistribution 2,
        IsPamMildSolution χ ϱ α h v₀ ξ₂ Ξ₂ v vS ∧
        IsPamBoundedPair χ ϱ α h (C_grow * torusBesovNorm χ ϱ α v₀) v vS) ∧
      (∀ v vS w wS : ℝ → TorusDistribution 2,
        IsPamMildSolution χ ϱ α h v₀ ξ₂ Ξ₂ v vS →
        IsPamMildSolution χ ϱ α h v₀ ξ₂ Ξ₂ w wS →
          Set.EqOn v w (Set.Icc 0 h) ∧ Set.EqOn vS wS (Set.Ioc 0 h)))
    (hlip : ∀ {v₀₁ v₀₂ : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α v₀₁ → MemTorusBesovHolder χ ϱ α v₀₂ →
      ∀ {v₁ v₁S v₂ v₂S : ℝ → TorusDistribution 2},
        IsPamMildSolution χ ϱ α h v₀₁ ξ₁ Ξ₁ v₁ v₁S →
        IsPamMildSolution χ ϱ α h v₀₂ ξ₂ Ξ₂ v₂ v₂S →
        IsPamBoundedPair χ ϱ α h (C_grow * (max C_grow 1) ^ N * R) v₂ v₂S →
        ∀ τ ∈ Set.Icc 0 h,
          MemTorusBesovHolder χ ϱ α (v₁ τ - v₂ τ) ∧
          torusBesovNorm χ ϱ α (v₁ τ - v₂ τ) ≤
            L_loc * pamEnhancedDist χ ϱ α v₀₁ ξ₁ Ξ₁ v₀₂ ξ₂ Ξ₂) :
    let K : ℝ := 2 * max L_loc 1
    ∀ k : ℕ, k ≤ N →
      (MemTorusBesovHolder χ ϱ α (u₂ ((k : ℝ) * h)) ∧
        torusBesovNorm χ ϱ α (u₂ ((k : ℝ) * h)) ≤ (max C_grow 1) ^ k * R) ∧
      ∀ t ∈ Set.Icc 0 ((k : ℝ) * h),
        MemTorusBesovHolder χ ϱ α (u₁ t - u₂ t) ∧
        torusBesovNorm χ ϱ α (u₁ t - u₂ t) ≤
          K ^ k * pamEnhancedDist χ ϱ α u₀₁ ξ₁ Ξ₁ u₀₂ ξ₂ Ξ₂ := by
  intro K
  let G : ℝ := max C_grow 1
  have hG1 : 1 ≤ G := le_max_right _ _
  have hK2 : 2 ≤ K := by dsimp only [K]; linarith [le_max_right L_loc 1]
  have hK1 : 1 ≤ K := by linarith
  have hKL : L_loc ≤ K / 2 := by dsimp only [K]; linarith [le_max_left L_loc 1]
  let Δ : ℝ := pamEnhancedDist χ ϱ α u₀₁ ξ₁ Ξ₁ u₀₂ ξ₂ Ξ₂
  have hΔ0 : 0 ≤ Δ := by
    dsimp only [Δ]; rw [pamEnhancedDist_apply]
    exact add_nonneg (add_nonneg (torusBesovNorm_nonneg _ _ _ _) (torusBesovNorm_nonneg _ _ _ _))
      (torusBesovNorm_nonneg _ _ _ _)
  intro k
  induction k with
  | zero =>
    intro _
    have h0N : (0 : ℝ) ≤ (N : ℝ) * h := mul_nonneg (Nat.cast_nonneg N) hh.le
    have hu10 : u₁ 0 = u₀₁ := hsol₁.initial_eq h0N
    have hu20 : u₂ 0 = u₀₂ := hsol₂.initial_eq h0N
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, hu20]
      exact ⟨hu₀₂, bu₂⟩
    · simp only [Nat.cast_zero, zero_mul, Set.Icc_self, Set.mem_singleton_iff] at ht
      subst ht
      simp only [pow_zero, one_mul, hu10, hu20]
      refine ⟨hu₀₁.sub hu₀₂, ?_⟩
      rw [pamEnhancedDist_apply]
      have h1 := torusBesovNorm_nonneg χ ϱ (α - 2) (ξ₁ - ξ₂)
      have h2 := torusBesovNorm_nonneg χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
      linarith
  | succ k ih =>
    intro hkN
    obtain ⟨⟨hu2k_mem, hu2k_bd⟩, hdiff_k⟩ := ih (Nat.le_of_succ_le hkN)
    let T₁ : ℝ := (k : ℝ) * h
    have hkN_r : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hh.le
    have hT1h : ((k + 1 : ℕ) : ℝ) * h = T₁ + h := by dsimp only [T₁]; push_cast; ring
    have h1_r : IsPamMildSolution χ ϱ α (T₁ + h) u₀₁ ξ₁ Ξ₁ u₁ u₁S :=
      hT1h ▸ restrict_pamMildSolution hkN_r hsol₁
    have h2_r : IsPamMildSolution χ ϱ α (T₁ + h) u₀₂ ξ₂ Ξ₂ u₂ u₂S :=
      hT1h ▸ restrict_pamMildSolution hkN_r hsol₂
    have hu1k_mem : MemTorusBesovHolder χ ϱ α (u₁ T₁) :=
      (h1_r.1.choose_spec.2 T₁ ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, by linarith⟩).1
    have hshift :
        IsPamMildSolution χ ϱ α h (u₁ T₁) ξ₁ Ξ₁
          (fun τ ↦ u₁ (T₁ + τ)) (fun τ ↦ u₁S (T₁ + τ)) ∧
        IsPamMildSolution χ ϱ α h (u₂ T₁) ξ₂ Ξ₂
          (fun τ ↦ u₂ (T₁ + τ)) (fun τ ↦ u₂S (T₁ + τ)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hT0 : T₁ = 0 := by simp [T₁]
        rw [hT0]
        simp only [zero_add]
        have hu10 : u₁ 0 = u₀₁ := h1_r.initial_eq (by linarith [hT0])
        have hu20 : u₂ 0 = u₀₂ := h2_r.initial_eq (by linarith [hT0])
        rw [hu10, hu20]
        rw [hT0, zero_add] at h1_r h2_r
        exact ⟨h1_r, h2_r⟩
      · have hT₁ : 0 < T₁ := mul_pos (Nat.cast_pos.mpr hkpos) hh
        exact ⟨shift_pamMildSolution hLP hα_lo hα_hi hT₁ hh hu₀₁ hE₁ h1_r,
          shift_pamMildSolution hLP hα_lo hα_hi hT₁ hh hu₀₂ hE₂ h2_r⟩
    obtain ⟨⟨v₂, v₂S, hv2_sol, hv2_bd⟩, hv2_uniq⟩ := hloc₂ hu2k_mem
    obtain ⟨heq2_u, heq2_uS⟩ := hv2_uniq _ _ _ _ hshift.2 hv2_sol
    have hbd2_shift : IsPamBoundedPair χ ϱ α h (C_grow * torusBesovNorm χ ϱ α (u₂ T₁))
        (fun τ ↦ u₂ (T₁ + τ)) (fun τ ↦ u₂S (T₁ + τ)) :=
      isPamBoundedPair_congr hv2_bd heq2_u.symm heq2_uS.symm
    have hGkN : G ^ k ≤ G ^ N := pow_le_pow_right₀ hG1 (Nat.le_of_succ_le hkN)
    have hCbd : C_grow * torusBesovNorm χ ϱ α (u₂ T₁) ≤ C_grow * G ^ N * R := by
      calc C_grow * torusBesovNorm χ ϱ α (u₂ T₁)
          ≤ C_grow * (G ^ k * R) := mul_le_mul_of_nonneg_left hu2k_bd hCg.le
        _ ≤ C_grow * (G ^ N * R) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGkN hR.le) hCg.le
        _ = C_grow * G ^ N * R := by ring
    have hbd2_N : IsPamBoundedPair χ ϱ α h (C_grow * G ^ N * R)
        (fun τ ↦ u₂ (T₁ + τ)) (fun τ ↦ u₂S (T₁ + τ)) := hbd2_shift.mono_B hCbd
    have hstep := hlip hu1k_mem hu2k_mem hshift.1 hshift.2 hbd2_N
    have hu2_next : MemTorusBesovHolder χ ϱ α (u₂ (T₁ + h)) ∧
        torusBesovNorm χ ϱ α (u₂ (T₁ + h)) ≤ G ^ (k + 1) * R := by
      have hh_bd := hbd2_shift.1 h ⟨hh.le, le_rfl⟩
      refine ⟨hh_bd.1, hh_bd.2.trans ?_⟩
      calc C_grow * torusBesovNorm χ ϱ α (u₂ T₁)
          ≤ G * (G ^ k * R) := mul_le_mul (le_max_left _ _) hu2k_bd
            (torusBesovNorm_nonneg _ _ _ _) (by linarith)
        _ = G ^ (k + 1) * R := by rw [pow_succ']; ring
    rw [hT1h]
    refine ⟨hu2_next, fun t ht ↦ ?_⟩
    by_cases ht1 : t ≤ T₁
    · have h := hdiff_k t ⟨ht.1, ht1⟩
      refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right ?_ hΔ0)⟩
      exact pow_le_pow_right₀ hK1 (Nat.le_succ k)
    · have ht1' : T₁ < t := lt_of_not_ge ht1
      let τ : ℝ := t - T₁
      have hτ : τ ∈ Set.Icc 0 h := ⟨by linarith, by linarith [ht.2]⟩
      have hT1τ : T₁ + τ = t := add_sub_cancel T₁ t
      have hst := hstep τ hτ
      rw [hT1τ] at hst
      refine ⟨hst.1, hst.2.trans ?_⟩
      have hdk : torusBesovNorm χ ϱ α (u₁ T₁ - u₂ T₁) ≤ K ^ k * Δ :=
        (hdiff_k T₁ ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, le_rfl⟩).2
      have hnoise : torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
          torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂) ≤ Δ := by
        dsimp only [Δ]; rw [pamEnhancedDist_apply]
        linarith [torusBesovNorm_nonneg χ ϱ α (u₀₁ - u₀₂)]
      have hdist : pamEnhancedDist χ ϱ α (u₁ T₁) ξ₁ Ξ₁ (u₂ T₁) ξ₂ Ξ₂ ≤ (K ^ k + 1) * Δ := by
        rw [pamEnhancedDist_apply]; linarith
      have h1Kk : (1 : ℝ) ≤ K ^ k := one_le_pow₀ hK1
      calc L_loc * pamEnhancedDist χ ϱ α (u₁ T₁) ξ₁ Ξ₁ (u₂ T₁) ξ₂ Ξ₂
          ≤ L_loc * ((K ^ k + 1) * Δ) := mul_le_mul_of_nonneg_left hdist hLl.le
        _ ≤ (K / 2) * ((K ^ k + K ^ k) * Δ) :=
            mul_le_mul hKL (mul_le_mul_of_nonneg_right (by linarith) hΔ0)
              (mul_nonneg (by positivity) hΔ0) (by linarith)
        _ = K ^ (k + 1) * Δ := by rw [pow_succ']; ring

/-- **Global well-posedness and quantitative Lipschitz stability** (Parts 1 and 2 of
`pam_paracontrolled_wellPosedness`): for any time horizon $T > 0$ and $\alpha \in (2/3, 1)$,
there exists a global paracontrolled mild solution map $(S, S^\sharp)$ on $[0, T]$ that is unique
among all `IsPamMildSolution` pairs and locally Lipschitz in $(u_0, \xi, \Xi)$ on every Besov
ball of radius $R > 0$. -/
theorem pam_global_wellPosedness_parts12 {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) :
    ∃ S SSharp : TorusDistribution 2 → TorusDistribution 2 → TorusDistribution 2 →
        ℝ → TorusDistribution 2,
      (∀ u₀ ξ Ξ : TorusDistribution 2,
        MemTorusBesovHolder χ ϱ α u₀ → IsPamEnhancedNoise χ ϱ α ξ Ξ →
          IsPamMildSolution χ ϱ α T u₀ ξ Ξ (S u₀ ξ Ξ) (SSharp u₀ ξ Ξ) ∧
          ∀ v vSharp : ℝ → TorusDistribution 2,
            IsPamMildSolution χ ϱ α T u₀ ξ Ξ v vSharp →
              Set.EqOn v (S u₀ ξ Ξ) (Set.Icc 0 T) ∧
              Set.EqOn vSharp (SSharp u₀ ξ Ξ) (Set.Ioc 0 T)) ∧
      (∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 < L ∧ ∀ u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ : TorusDistribution 2,
        MemTorusBesovHolder χ ϱ α u₁ → IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ →
        MemTorusBesovHolder χ ϱ α u₂ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
        torusBesovNorm χ ϱ α u₁ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R → torusBesovNorm χ ϱ α u₂ ≤ R →
        torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
        ∀ t ∈ Set.Icc 0 T,
          MemTorusBesovHolder χ ϱ α (S u₁ ξ₁ Ξ₁ t - S u₂ ξ₂ Ξ₂ t) ∧
          torusBesovNorm χ ϱ α (S u₁ ξ₁ Ξ₁ t - S u₂ ξ₂ Ξ₂ t) ≤
            L * pamEnhancedDist χ ϱ α u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂) := by
  have hη : 0 < min (α / 4) (1 - α) := lt_min (by linarith) (by linarith)
  -- Step 1: Global existence and uniqueness for any fixed `(u₀, ξ, Ξ)`
  have hex_uniq : ∀ u₀ ξ Ξ : TorusDistribution 2,
      MemTorusBesovHolder χ ϱ α u₀ → IsPamEnhancedNoise χ ϱ α ξ Ξ →
        (∃ u uS : ℝ → TorusDistribution 2, IsPamMildSolution χ ϱ α T u₀ ξ Ξ u uS) ∧
        (∀ v₁ v₁S v₂ v₂S : ℝ → TorusDistribution 2,
          IsPamMildSolution χ ϱ α T u₀ ξ Ξ v₁ v₁S →
          IsPamMildSolution χ ϱ α T u₀ ξ Ξ v₂ v₂S →
            Set.EqOn v₁ v₂ (Set.Icc 0 T) ∧ Set.EqOn v₁S v₂S (Set.Ioc 0 T)) := by
    intro u₀ ξ Ξ hu₀ hE
    let R : ℝ := max (max (torusBesovNorm χ ϱ (α - 2) ξ)
      (torusBesovNorm χ ϱ α (torusBesselInv ξ))) (torusBesovNorm χ ϱ (2 * α - 2) Ξ)
    have hR : 0 ≤ R := (torusBesovNorm_nonneg _ _ _ _).trans (le_max_right _ _)
    have bξ : torusBesovNorm χ ϱ (α - 2) ξ ≤ R :=
      (le_max_left _ _).trans (le_max_left _ _)
    have bX : torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R :=
      (le_max_right _ _).trans (le_max_left _ _)
    have bΞ : torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R := le_max_right _ _
    obtain ⟨C_init, C_con, C_grow, _, hCcon, _, _, hWP⟩ :=
      exists_local_pam_wellPosed hLP hα_lo hα_hi hT hR
    obtain ⟨N, hN1, hhm, hcontr⟩ := exists_step_count hT hCcon hη
    let h : ℝ := T / (N : ℝ)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hh : 0 < h := div_pos hT hNpos
    have hNm1 : (((N - 1 + 1 : ℕ) : ℝ) * h) = T := by
      have : N - 1 + 1 = N := Nat.sub_add_cancel hN1
      rw [this]; dsimp only [h]; exact mul_div_cancel₀ T hNpos.ne'
    constructor
    · obtain ⟨u, uS, hsol⟩ := pam_iterated_existence hLP hα_lo hα_hi hh hE
        (fun {v₀} hv₀ ↦ (hWP hh hhm hcontr hv₀ hE bξ bX bΞ).1) (N - 1) hu₀
      rw [hNm1] at hsol
      exact ⟨u, uS, hsol⟩
    · intro v₁ v₁S v₂ v₂S h1 h2
      rw [← hNm1] at h1 h2 ⊢
      exact pam_iterated_uniqueness hLP hα_lo hα_hi hh hE
        (fun {v₀} hv₀ ↦ (hWP hh hhm hcontr hv₀ hE bξ bX bΞ).2) (N - 1) hu₀ v₁ v₁S v₂ v₂S h1 h2
  -- Step 2: Define canonical solution maps `(S, SSharp)` via `Classical.choose`
  let P : TorusDistribution 2 → TorusDistribution 2 → TorusDistribution 2 → Prop :=
    fun u₀ ξ Ξ ↦ MemTorusBesovHolder χ ϱ α u₀ ∧ IsPamEnhancedNoise χ ϱ α ξ Ξ
  let S : TorusDistribution 2 → TorusDistribution 2 → TorusDistribution 2 →
      ℝ → TorusDistribution 2 := fun u₀ ξ Ξ ↦
    @dite _ (P u₀ ξ Ξ) (Classical.propDecidable _)
      (fun h ↦ (hex_uniq u₀ ξ Ξ h.1 h.2).1.choose) (fun _ ↦ fun _ ↦ 0)
  let SSharp : TorusDistribution 2 → TorusDistribution 2 → TorusDistribution 2 →
      ℝ → TorusDistribution 2 := fun u₀ ξ Ξ ↦
    @dite _ (P u₀ ξ Ξ) (Classical.propDecidable _)
      (fun h ↦ (hex_uniq u₀ ξ Ξ h.1 h.2).1.choose_spec.choose) (fun _ ↦ fun _ ↦ 0)
  have hpart1 : ∀ u₀ ξ Ξ : TorusDistribution 2,
      MemTorusBesovHolder χ ϱ α u₀ → IsPamEnhancedNoise χ ϱ α ξ Ξ →
        IsPamMildSolution χ ϱ α T u₀ ξ Ξ (S u₀ ξ Ξ) (SSharp u₀ ξ Ξ) ∧
        ∀ v vSharp : ℝ → TorusDistribution 2,
          IsPamMildSolution χ ϱ α T u₀ ξ Ξ v vSharp →
            Set.EqOn v (S u₀ ξ Ξ) (Set.Icc 0 T) ∧
            Set.EqOn vSharp (SSharp u₀ ξ Ξ) (Set.Ioc 0 T) := by
    intro u₀ ξ Ξ hu₀ hE
    have hp : P u₀ ξ Ξ := ⟨hu₀, hE⟩
    have hsol : IsPamMildSolution χ ϱ α T u₀ ξ Ξ (S u₀ ξ Ξ) (SSharp u₀ ξ Ξ) := by
      dsimp only [S, SSharp]; simp only [hp, ↓reduceDIte]
      exact (hex_uniq u₀ ξ Ξ hu₀ hE).1.choose_spec.choose_spec
    exact ⟨hsol, fun v vS hv ↦ (hex_uniq u₀ ξ Ξ hu₀ hE).2 v vS _ _ hv hsol⟩
  refine ⟨S, SSharp, hpart1, ?_⟩
  -- Step 3: Global Lipschitz stability on every Besov ball of radius `R > 0`
  intro R hR
  obtain ⟨Cb, hCb, hBes⟩ := exists_memTorusBesovHolder_besselInv_const
  let R_ext : ℝ := max R (Cb * R)
  have hR_ext : 0 ≤ R_ext := le_trans hR.le (le_max_left _ _)
  obtain ⟨C_init, C_con, C_grow, _, hCcon, hCgrow, hCon, hWP⟩ :=
    exists_local_pam_wellPosed hLP hα_lo hα_hi hT hR_ext
  obtain ⟨N, hN1, hhm, hcontr⟩ := exists_step_count hT hCcon hη
  let h : ℝ := T / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < h := div_pos hT hNpos
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hNpos.ne'
  let M_sol : ℝ := C_grow * (max C_grow 1) ^ N * R
  have hMs : 0 ≤ M_sol := by positivity
  obtain ⟨L_loc, hLl, hLip⟩ :=
    exists_local_pam_lipschitz_const hLP hα_lo hα_hi hT hR_ext hMs hCon
  let K : ℝ := 2 * max L_loc 1
  have hKpos : 0 < K := by dsimp only [K]; linarith [le_max_right L_loc 1]
  refine ⟨K ^ N, pow_pos hKpos N, fun u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ hu₁ hE₁ hu₂ hE₂
      bu₁ bξ₁ bΞ₁ bu₂ bξ₂ bΞ₂ t ht ↦ ?_⟩
  have bX₁ : torusBesovNorm χ ϱ α (torusBesselInv ξ₁) ≤ R_ext := by
    have hb := hBes hLP (α - 2) hE₁.1; rw [show α - 2 + 2 = α by ring] at hb
    exact (hb.2.trans (mul_le_mul_of_nonneg_left bξ₁ hCb.le)).trans (le_max_right _ _)
  have bX₂ : torusBesovNorm χ ϱ α (torusBesselInv ξ₂) ≤ R_ext := by
    have hb := hBes hLP (α - 2) hE₂.1; rw [show α - 2 + 2 = α by ring] at hb
    exact (hb.2.trans (mul_le_mul_of_nonneg_left bξ₂ hCb.le)).trans (le_max_right _ _)
  have bξ₁e : torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R_ext := bξ₁.trans (le_max_left _ _)
  have bΞ₁e : torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R_ext := bΞ₁.trans (le_max_left _ _)
  have bξ₂e : torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R_ext := bξ₂.trans (le_max_left _ _)
  have bΞ₂e : torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R_ext := bΞ₂.trans (le_max_left _ _)
  have hsol₁ :
      IsPamMildSolution χ ϱ α ((N : ℝ) * h) u₁ ξ₁ Ξ₁ (S u₁ ξ₁ Ξ₁) (SSharp u₁ ξ₁ Ξ₁) := by
    rw [hNh]; exact (hpart1 u₁ ξ₁ Ξ₁ hu₁ hE₁).1
  have hsol₂ :
      IsPamMildSolution χ ϱ α ((N : ℝ) * h) u₂ ξ₂ Ξ₂ (S u₂ ξ₂ Ξ₂) (SSharp u₂ ξ₂ Ξ₂) := by
    rw [hNh]; exact (hpart1 u₂ ξ₂ Ξ₂ hu₂ hE₂).1
  have hit := pam_iterated_lipschitz hLP hα_lo hα_hi hh hR hCgrow hLl hu₁ hE₁ hu₂ hE₂ bu₂
    hsol₁ hsol₂
    (fun {v₀} hv₀ ↦ hWP hh hhm hcontr hv₀ hE₂ bξ₂e bX₂ bΞ₂e)
    (fun {v₀₁ v₀₂} hv₀₁ hv₀₂ {v₁ v₁S v₂ v₂S} h1 h2 hb2 ↦
      hLip hh hhm hcontr hv₀₁ hE₁ hv₀₂ hE₂ bξ₁e bX₁ bΞ₁e bξ₂e bX₂ bΞ₂e h1 h2 hb2)
    N le_rfl
  rw [hNh] at hit
  exact hit.2 t ht

end GlobalWellPosedness

end ProbabilityTheory
