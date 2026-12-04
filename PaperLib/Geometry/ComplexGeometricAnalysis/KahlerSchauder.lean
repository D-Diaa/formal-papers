/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerHolder
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.WholeSpace
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Global Schauder Estimates on Compact Complex Manifolds

This file establishes the global `C^{2,α}` Schauder a priori estimate for uniformly elliptic
second-order operators in chart coordinates on a compact complex manifold equipped with a
`FiniteHolomorphicAtlas`.

## Main results

* `TauCeti.SmoothTwoForm.IsKahler.exists_pullLoc_holder_bounds`: chart pullback `C^{0,α}` bounds.
* `TauCeti.SmoothTwoForm.IsKahler.exists_manifoldHolder_chart_bounds`: chart-local Hölder bounds
  for elements of `ManifoldHolder 𝒜 α`.
* `TauCeti.SmoothTwoForm.IsKahler.exists_norm_le_of_chart_elliptic`: global `C^{2,α}` Schauder
  estimate `‖u‖ ≤ C * (K + N)` on a compact complex manifold for any family of chart-local
  uniformly elliptic `α`-Hölder coefficient matrices.
-/

public section

noncomputable section

open Set Filter Topology Metric Manifold ContinuousLinearMap Module
open TauCeti TauCeti.PDE
open scoped ContDiff NNReal Pointwise BoundedContinuousFunction

namespace TauCeti.SmoothTwoForm.IsKahler

/-! ### Part 1: Elementary Hölder algebra and `C^{0,α}` chart pullback bounds -/

section HolderHelpers

variable {m : ℕ}

theorem holderWith_mul_of_eq_zero_outside {s : Set (RealModel m)}
    {χ f : RealModel m → ℝ} {Mχ Lχ Mf Lf α : ℝ≥0}
    (hχ_bdd : ∀ ξ, |χ ξ| ≤ Mχ) (hχ_hol : HolderWith Lχ α χ)
    (hχ_zero : ∀ ξ ∉ s, χ ξ = 0)
    (hf_bdd : ∀ ξ ∈ s, |f ξ| ≤ Mf) (hf_hol : HolderOnWith Lf α f s) :
    HolderWith (Mχ * Lf + Mf * Lχ) α (fun ξ ↦ χ ξ * f ξ) := by
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq]
  have hnonneg : (0 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have h1 : |χ x * (f x - f y)| ≤ (Mχ : ℝ) * (Lf * dist x y ^ (α : ℝ)) := by
        rw [abs_mul]
        exact mul_le_mul (hχ_bdd x) (by simpa [Real.dist_eq] using hf_hol.dist_le hx hy)
          (abs_nonneg _) Mχ.coe_nonneg
      have h2 : |(χ x - χ y) * f y| ≤ ((Lχ : ℝ) * dist x y ^ (α : ℝ)) * Mf := by
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.dist_eq] using hχ_hol.dist_le x y) (hf_bdd y hy)
          (abs_nonneg _) (by positivity)
      have heq : χ x * f x - χ y * f y = χ x * (f x - f y) + (χ x - χ y) * f y := by ring
      rw [heq]
      calc |χ x * (f x - f y) + (χ x - χ y) * f y|
          ≤ |χ x * (f x - f y)| + |(χ x - χ y) * f y| := abs_add_le _ _
        _ ≤ (Mχ : ℝ) * (Lf * dist x y ^ (α : ℝ)) + ((Lχ : ℝ) * dist x y ^ (α : ℝ)) * Mf :=
            add_le_add h1 h2
        _ = ((Mχ * Lf + Mf * Lχ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
    · rw [hχ_zero y hy, zero_mul, sub_zero, abs_mul]
      have hχd : |χ x| ≤ (Lχ : ℝ) * dist x y ^ (α : ℝ) := by
        have := hχ_hol.dist_le x y
        rwa [Real.dist_eq, hχ_zero y hy, sub_zero] at this
      calc |χ x| * |f x|
          ≤ ((Lχ : ℝ) * dist x y ^ (α : ℝ)) * Mf :=
            mul_le_mul hχd (hf_bdd x hx) (abs_nonneg _) (by positivity)
        _ ≤ ((Mχ * Lf + Mf * Lχ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast
            have : (0 : ℝ) ≤ (Mχ : ℝ) * Lf * dist x y ^ (α : ℝ) := by positivity
            linarith
  · by_cases hy : y ∈ s
    · rw [hχ_zero x hx, zero_mul, zero_sub, abs_neg, abs_mul]
      have hχd : |χ y| ≤ (Lχ : ℝ) * dist x y ^ (α : ℝ) := by
        have := hχ_hol.dist_le x y
        rwa [Real.dist_eq, hχ_zero x hx, zero_sub, abs_neg] at this
      calc |χ y| * |f y|
          ≤ ((Lχ : ℝ) * dist x y ^ (α : ℝ)) * Mf :=
            mul_le_mul hχd (hf_bdd y hy) (abs_nonneg _) (by positivity)
        _ ≤ ((Mχ * Lf + Mf * Lχ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast
            have : (0 : ℝ) ≤ (Mχ : ℝ) * Lf * dist x y ^ (α : ℝ) := by positivity
            linarith
    · rw [hχ_zero x hx, hχ_zero y hy, zero_mul, zero_mul, sub_self, abs_zero]
      positivity

theorem holderWith_mul_of_bdd {f g : RealModel m → ℝ} {Mf Lf Mg Lg α : ℝ≥0}
    (hf_bdd : ∀ ξ, |f ξ| ≤ Mf) (hf_hol : HolderWith Lf α f)
    (hg_bdd : ∀ ξ, |g ξ| ≤ Mg) (hg_hol : HolderWith Lg α g) :
    HolderWith (Mf * Lg + Mg * Lf) α (fun ξ ↦ f ξ * g ξ) :=
  holderWith_mul_of_eq_zero_outside (s := univ) hf_bdd hf_hol (fun _ h ↦ (h trivial).elim)
    (fun ξ _ ↦ hg_bdd ξ) (hg_hol.holderOnWith univ)

theorem holderOnWith_mul_of_bdd {s : Set (RealModel m)} {f g : RealModel m → ℝ}
    {Mf Lf Mg Lg α : ℝ≥0}
    (hf_bdd : ∀ ξ ∈ s, |f ξ| ≤ Mf) (hf_hol : HolderOnWith Lf α f s)
    (hg_bdd : ∀ ξ ∈ s, |g ξ| ≤ Mg) (hg_hol : HolderOnWith Lg α g s) :
    HolderOnWith (Mf * Lg + Mg * Lf) α (fun ξ ↦ f ξ * g ξ) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq]
  have h1 : |f x * (g x - g y)| ≤ (Mf : ℝ) * (Lg * dist x y ^ (α : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul (hf_bdd x hx) (by simpa [Real.dist_eq] using hg_hol.dist_le hx hy)
      (abs_nonneg _) Mf.coe_nonneg
  have h2 : |(f x - f y) * g y| ≤ ((Lf : ℝ) * dist x y ^ (α : ℝ)) * Mg := by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.dist_eq] using hf_hol.dist_le hx hy) (hg_bdd y hy)
      (abs_nonneg _) (by positivity)
  have heq : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [heq]
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ ≤ (Mf : ℝ) * (Lg * dist x y ^ (α : ℝ)) + ((Lf : ℝ) * dist x y ^ (α : ℝ)) * Mg :=
        add_le_add h1 h2
    _ = ((Mf * Lg + Mg * Lf : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

theorem holderWith_finset_sum {ι : Type*} {t : Finset ι}
    {f : ι → RealModel m → ℝ} {L : ι → ℝ≥0} {α : ℝ≥0}
    (hf : ∀ i ∈ t, HolderWith (L i) α (f i)) :
    HolderWith (∑ i ∈ t, L i) α (fun ξ ↦ ∑ i ∈ t, f i ξ) := by
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ t, (f i x - f i y)|
      ≤ ∑ i ∈ t, |f i x - f i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ t, (L i : ℝ) * dist x y ^ (α : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ by simpa [Real.dist_eq] using (hf i hi).dist_le x y
    _ = ((∑ i ∈ t, L i : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [← Finset.sum_mul]; push_cast; rfl

theorem holderOnWith_finset_sum {ι : Type*} {t : Finset ι} {s : Set (RealModel m)}
    {f : ι → RealModel m → ℝ} {L : ι → ℝ≥0} {α : ℝ≥0}
    (hf : ∀ i ∈ t, HolderOnWith (L i) α (f i) s) :
    HolderOnWith (∑ i ∈ t, L i) α (fun ξ ↦ ∑ i ∈ t, f i ξ) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ t, (f i x - f i y)|
      ≤ ∑ i ∈ t, |f i x - f i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ t, (L i : ℝ) * dist x y ^ (α : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ by simpa [Real.dist_eq] using (hf i hi).dist_le hx hy
    _ = ((∑ i ∈ t, L i : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [← Finset.sum_mul]; push_cast; rfl

theorem exists_holderWith_and_abs_le_of_compact_smooth {f : RealModel m → ℝ}
    {α : ℝ≥0} (hα : α ≤ 1) (hf : ContDiff ℝ ∞ f) (hcpt : HasCompactSupport f) :
    ∃ M : ℝ≥0, (∀ ξ, |f ξ| ≤ M) ∧ HolderWith M α f := by
  obtain ⟨H, hH, hM⟩ :=
    (hf.of_le (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport hcpt hα
  exact ⟨H, fun ξ ↦ by simpa [Real.norm_eq_abs] using hM ξ, hH⟩

end HolderHelpers

section PullLocHolder

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Quantitative `C^{0,α}` bound for pulling a function `g : RealModel m → ℝ` supported in the
`5/8`-radius ball of chart `j` into chart `k` on its `3/4`-radius ball. -/
theorem exists_pullLoc_holder_bounds (𝒜 : FiniteHolomorphicAtlas b M) (j k : Fin 𝒜.N)
    {α : ℝ≥0} :
    ∃ C : ℝ≥0, ∀ (g : RealModel m → ℝ) (Mg Lg : ℝ≥0),
      tsupport g ⊆ closedBall (𝒜.center j) (5 * 𝒜.rad j / 8) →
      (∀ η, |g η| ≤ Mg) → HolderWith Lg α g →
      (∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4), |𝒜.pullLoc j k g ξ| ≤ Mg) ∧
      HolderOnWith (C * (Lg + Mg)) α (𝒜.pullLoc j k g) (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
  let S : Set (RealModel m) := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
  let Scl : Set (RealModel m) := closedBall (𝒜.center k) (3 * 𝒜.rad k / 4)
  let W : Set (RealModel m) :=
    ball (𝒜.center k) (𝒜.rad k) ∩
      (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source
  have hScl_sub : Scl ⊆ ball (𝒜.center k) (𝒜.rad k) :=
    closedBall_subset_ball (by linarith [𝒜.rad_pos k])
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (𝒜.chartInv k) (ball (𝒜.center k) (𝒜.rad k)) :=
      (𝒜.contMDiffOn_chartInv k).continuousOn.mono ball_subset_closedBall
    exact hcont.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source (𝒜.pt j))
  let Bj : Set M := 𝒜.chartInv j '' closedBall (𝒜.center j) (5 * 𝒜.rad j / 8)
  have hBj_cpt : IsCompact Bj :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((𝒜.contMDiffOn_chartInv j).continuousOn.mono
        (closedBall_subset_closedBall (by linarith [𝒜.rad_pos j])))
  have hBj_src : Bj ⊆ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source := by
    rintro _ ⟨η, hη, rfl⟩
    exact 𝒜.chartInv_mem_source j (closedBall_subset_closedBall (by linarith [𝒜.rad_pos j]) hη)
  let K : Set (RealModel m) := Scl ∩ (𝒜.chartInv k) ⁻¹' Bj
  have hK_closed : IsClosed K := by
    have hcont_cl : ContinuousOn (𝒜.chartInv k) Scl :=
      (𝒜.contMDiffOn_chartInv k).continuousOn.mono
        (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]))
    exact hcont_cl.preimage_isClosed_of_isClosed isClosed_closedBall hBj_cpt.isClosed
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall _ _).of_isClosed_subset hK_closed inter_subset_left
  have hK_sub_W : K ⊆ W := fun ξ hξ ↦ ⟨hScl_sub hξ.1, hBj_src hξ.2⟩
  obtain ⟨δ0, hδ0, hthick0⟩ := hK_cpt.exists_thickening_subset_open hW_open hK_sub_W
  let δ : ℝ≥0 := ⟨min (δ0 / 4) 1, by positivity⟩
  have hδ_pos : (0 : ℝ) < δ := lt_min (by positivity) one_pos
  have hcl_thick : closure (thickening (2 * (δ : ℝ)) K) ⊆ W := by
    refine (closure_thickening_subset_cthickening _ _).trans ?_
    refine (cthickening_subset_thickening' hδ0 (by
      have : (δ : ℝ) ≤ δ0 / 4 := min_le_left _ _
      linarith) K).trans hthick0
  have hL_cpt : IsCompact (closure (thickening (2 * (δ : ℝ)) K)) :=
    (hK_cpt.isBounded.thickening).isCompact_closure
  let T : RealModel m → RealModel m := fun ξ ↦ 𝒜.chartMap j (𝒜.chartInv k ξ)
  have hT_cd : ContDiffOn ℝ ∞ T W := by
    have h1 : ContMDiffOn 𝓘(ℝ, RealModel m) 𝓘(ℝ, E) ∞ (𝒜.chartInv k) W :=
      (𝒜.contMDiffOn_chartInv k).mono (fun ξ hξ ↦ ball_subset_closedBall hξ.1)
    exact contMDiffOn_iff_contDiffOn.1 ((𝒜.contMDiffOn_chartMap j).comp h1 fun ξ hξ ↦ hξ.2)
  let Lset := closure (thickening (2 * (δ : ℝ)) K)
  have hcont_DT : ContinuousOn (fun ξ ↦ ‖fderiv ℝ T ξ‖) Lset := by
    have hcd1 : ContDiffOn ℝ 1 T W := hT_cd.of_le (by simp)
    have hcw : ContinuousOn (fderivWithin ℝ T W) W :=
      hcd1.continuousOn_fderivWithin hW_open.uniqueDiffOn le_rfl
    refine (hcw.mono hcl_thick).norm.congr fun ξ hξ ↦ ?_
    dsimp only
    rw [fderivWithin_of_isOpen hW_open (hcl_thick hξ)]
  obtain ⟨BT, hBT⟩ := hL_cpt.exists_bound_of_continuousOn hcont_DT
  let MT : ℝ≥0 := max BT.toNNReal 1
  have hMT : ∀ ξ ∈ Lset, ‖fderiv ℝ T ξ‖ ≤ MT := fun ξ hξ ↦ by
    have := hBT ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans ((Real.le_coe_toNNReal BT).trans (by exact_mod_cast le_max_left _ _))
  let C : ℝ≥0 := MT ^ (α : ℝ) + 2 * δ ^ (-(α : ℝ))
  refine ⟨C, fun g Mg Lg hg_ts hg_bdd hg_hol ↦ ⟨fun ξ _ ↦ ?_, ?_⟩⟩
  · by_cases hW : ξ ∈ W
    · rw [𝒜.pullLoc_of_mem j k g hW]; exact hg_bdd _
    · rw [𝒜.pullLoc_of_notMem j k g hW, abs_zero]; exact Mg.coe_nonneg
  · have hzero (ξ : RealModel m) (hξS : ξ ∈ S) (hξK : ξ ∉ K) : 𝒜.pullLoc j k g ξ = 0 := by
      by_cases hW : ξ ∈ W
      · rw [𝒜.pullLoc_of_mem j k g hW]
        refine image_eq_zero_of_notMem_tsupport fun hts ↦ hξK ⟨ball_subset_closedBall hξS, ?_⟩
        exact ⟨T ξ, hg_ts hts, 𝒜.chartInv_chartMap j hW.2⟩
      · exact 𝒜.pullLoc_of_notMem j k g hW
    have hnear (a b : RealModel m) (haK : a ∈ K) (hdist : dist a b < (δ : ℝ)) :
        dist (𝒜.pullLoc j k g a) (𝒜.pullLoc j k g b) ≤
          ((MT ^ (α : ℝ) * Lg : ℝ≥0) : ℝ) * dist a b ^ (α : ℝ) := by
      have hball_sub : ball a (δ : ℝ) ⊆ thickening (2 * (δ : ℝ)) K :=
        (ball_subset_thickening haK (δ : ℝ)).trans (thickening_mono (by linarith [δ.coe_nonneg]) K)
      have haW : a ∈ W := hK_sub_W haK
      have hbW : b ∈ W :=
        hcl_thick (subset_closure (hball_sub (by rwa [mem_ball, dist_comm])))
      rw [𝒜.pullLoc_of_mem j k g haW, 𝒜.pullLoc_of_mem j k g hbW]
      have hT_dist : dist (T a) (T b) ≤ MT * dist a b := by
        rw [dist_comm (T a), dist_comm a b, dist_eq_norm, dist_eq_norm]
        exact (convex_ball a (δ : ℝ)).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦
            ((hT_cd.of_le (by simp) : ContDiffOn ℝ 1 T W).differentiableOn
              (by norm_num)).differentiableAt
              (hW_open.mem_nhds (hcl_thick (subset_closure (hball_sub hz)))))
          (fun z hz ↦ hMT z (subset_closure (hball_sub hz)))
          (mem_ball_self hδ_pos) (by rwa [mem_ball, dist_comm])
      calc dist (g (T a)) (g (T b))
          ≤ (Lg : ℝ) * dist (T a) (T b) ^ (α : ℝ) := hg_hol.dist_le (T a) (T b)
        _ ≤ (Lg : ℝ) * (MT * dist a b) ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg hT_dist α.coe_nonneg) Lg.coe_nonneg
        _ = ((MT ^ (α : ℝ) * Lg : ℝ≥0) : ℝ) * dist a b ^ (α : ℝ) := by
            rw [Real.mul_rpow MT.coe_nonneg dist_nonneg]; push_cast; ring
    have hloc : ∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, dist ξ₁ ξ₂ < (δ : ℝ) →
        dist (𝒜.pullLoc j k g ξ₁) (𝒜.pullLoc j k g ξ₂) ≤
          ((MT ^ (α : ℝ) * Lg : ℝ≥0) : ℝ) * dist ξ₁ ξ₂ ^ (α : ℝ) := by
      intro ξ₁ h₁ ξ₂ h₂ hdist
      by_cases h1 : ξ₁ ∈ K
      · exact hnear ξ₁ ξ₂ h1 hdist
      · by_cases h2 : ξ₂ ∈ K
        · rw [dist_comm, dist_comm ξ₁ ξ₂]; exact hnear ξ₂ ξ₁ h2 (by rwa [dist_comm])
        · rw [hzero ξ₁ h₁ h1, hzero ξ₂ h₂ h2, dist_self]; positivity
    have hosc : ∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S,
        dist (𝒜.pullLoc j k g ξ₁) (𝒜.pullLoc j k g ξ₂) ≤ ((2 * Mg : ℝ≥0) : ℝ) := by
      intro ξ₁ _ ξ₂ _
      have hb (ξ : RealModel m) : |𝒜.pullLoc j k g ξ| ≤ Mg := by
        by_cases hW : ξ ∈ W
        · rw [𝒜.pullLoc_of_mem j k g hW]; exact hg_bdd _
        · rw [𝒜.pullLoc_of_notMem j k g hW, abs_zero]; exact Mg.coe_nonneg
      rw [Real.dist_eq]
      calc |𝒜.pullLoc j k g ξ₁ - 𝒜.pullLoc j k g ξ₂|
          ≤ |𝒜.pullLoc j k g ξ₁| + |𝒜.pullLoc j k g ξ₂| := abs_sub _ _
        _ ≤ (Mg : ℝ) + Mg := add_le_add (hb ξ₁) (hb ξ₂)
        _ = ((2 * Mg : ℝ≥0) : ℝ) := by push_cast; ring
    have hraw := HolderOnWith.of_dist_lt_of_dist_le (by exact_mod_cast hδ_pos) hloc hosc
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ (hraw.dist_le hx hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    have hcle : MT ^ (α : ℝ) * Lg + 2 * Mg * δ ^ (-(α : ℝ)) ≤ C * (Lg + Mg) := by
      simp only [C]
      have h1 : MT ^ (α : ℝ) * Lg ≤ MT ^ (α : ℝ) * (Lg + Mg) :=
        mul_le_mul_of_nonneg_left le_self_add zero_le
      have h2 : 2 * Mg * δ ^ (-(α : ℝ)) ≤ 2 * δ ^ (-(α : ℝ)) * (Lg + Mg) := by
        calc 2 * Mg * δ ^ (-(α : ℝ)) = 2 * δ ^ (-(α : ℝ)) * Mg := by ring
          _ ≤ 2 * δ ^ (-(α : ℝ)) * (Lg + Mg) :=
              mul_le_mul_of_nonneg_left le_add_self zero_le
      calc MT ^ (α : ℝ) * Lg + 2 * Mg * δ ^ (-(α : ℝ))
          ≤ MT ^ (α : ℝ) * (Lg + Mg) + 2 * δ ^ (-(α : ℝ)) * (Lg + Mg) := add_le_add h1 h2
        _ = (MT ^ (α : ℝ) + 2 * δ ^ (-(α : ℝ))) * (Lg + Mg) := by ring
    exact_mod_cast hcle

/-- Chart pullback Hölder bound for any element `f : ManifoldHolder 𝒜 α`. -/
theorem exists_manifoldHolder_chart_bounds (𝒜 : FiniteHolomorphicAtlas b M) (k : Fin 𝒜.N)
    (α : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f : ManifoldHolder 𝒜 α,
      HolderOnWith (C * ‖f‖₊) α (fun ξ ↦ f (𝒜.chartInv k ξ))
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
  have hex (j : Fin 𝒜.N) := exists_pullLoc_holder_bounds 𝒜 j k (α := α)
  choose Cj hCj using hex
  let Cmax : ℝ≥0 := ∑ j : Fin 𝒜.N, Cj j
  refine ⟨2 * Cmax, fun f ↦ ?_⟩
  let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
  have hS_sub : S ⊆ ball (𝒜.center k) (𝒜.rad k) := ball_subset_ball (by linarith [𝒜.rad_pos k])
  have hf_eq : EqOn (fun ξ ↦ f (𝒜.chartInv k ξ))
      (fun ξ ↦ ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (f.comp j) ξ) S :=
    fun ξ hξ ↦ 𝒜.reconstruct_chartInv_eq_sum_pullLoc (fun j ↦ f.comp j) k (hS_sub hξ)
  have hsum := holderOnWith_finset_sum (t := Finset.univ) (s := S)
    (f := fun j ↦ 𝒜.pullLoc j k (f.comp j))
    (L := fun j ↦ Cj j * (‖f.comp j‖₊ + ‖f.comp j‖₊)) fun j _ ↦
      (hCj j (f.comp j) ‖f.comp j‖₊ ‖f.comp j‖₊
        ((f.tsupport_comp_subset j).trans
          (closedBall_subset_closedBall (by linarith [𝒜.rad_pos j])))
        (fun η ↦ by simpa [Real.norm_eq_abs] using (f.comp j).norm_apply_le η)
        (f.comp j).holderWith_nnnorm).2
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [hf_eq hx, hf_eq hy]
  refine (hsum.dist_le hx hy).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  have hle : ∑ j : Fin 𝒜.N, Cj j * (‖f.comp j‖₊ + ‖f.comp j‖₊) ≤ 2 * Cmax * ‖f‖₊ := by
    have hnorm : ‖f‖₊ = ∑ j : Fin 𝒜.N, ‖f.comp j‖₊ := by
      rw [← NNReal.coe_inj]; push_cast; exact f.norm_eq
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hCj_le : Cj j ≤ Cmax := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    calc Cj j * (‖f.comp j‖₊ + ‖f.comp j‖₊) = 2 * Cj j * ‖f.comp j‖₊ := by ring
      _ ≤ 2 * Cmax * ‖f.comp j‖₊ := by gcongr
  exact_mod_cast hle

end PullLocHolder

/-! ### Part 2: Global `C^{2,α}` Schauder estimate on compact complex manifolds -/

section GlobalSchauder

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Single-chart Schauder estimate: bounds `‖u.comp k‖` by `C₁ (K + N)` plus lower-order
`C¹`/`C²` norms `C₂ ∑ j, (‖D(u.comp j)‖ + ‖D²(u.comp j)‖)` using whole-space Schauder on an
elliptic extension of `a` and the cutoff product rule. -/
private lemma exists_chart_schauder_step (𝒜 : FiniteHolomorphicAtlas b M) (k : Fin 𝒜.N)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (L : ℝ≥0) :
    ∃ C₁ C₂ : ℝ≥0, ∀ {a : RealModel m →
      Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) ℝ},
      UniformlyEllipticOn (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) a lam Lam →
      (∀ p q, HolderOnWith L α (fun ξ ↦ a ξ p q) (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) →
      ∀ (u : ManifoldC2Holder 𝒜 α) {N K : ℝ≥0},
      (∀ x : M, |u x| ≤ N) →
      HolderOnWith K α
        (fun ξ ↦ ∑ p, ∑ q, a ξ p q *
          fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) →
      ‖u.comp k‖ ≤ C₁ * (K + N) +
        C₂ * ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖) := by
  let S : Set (RealModel m) := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
  let c := 𝒜.center k
  let r := 𝒜.rad k
  have hr : 0 < r := 𝒜.rad_pos k
  let χ : ContDiffBump c := ⟨5 * r / 8, 11 * r / 16, by positivity, by linarith⟩
  have hχ_ts : tsupport χ ⊆ S := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change 11 * r / 16 < 3 * r / 4; linarith)
  have hχ_cpt : HasCompactSupport χ := χ.hasCompactSupport
  obtain ⟨Mχ, hMχ_bdd, hMχ_hol⟩ :=
    exists_holderWith_and_abs_le_of_compact_smooth hα1.le χ.contDiff hχ_cpt
  let L_ext : ℝ≥0 := L + 2 * Lam.toNNReal * Mχ
  obtain ⟨Cws, hCws⟩ :=
    exists_norm_le_of_sum_smul_fderiv_fderiv (n := 2 * m + 1) hα0 hα1 lam Lam L_ext
  obtain ⟨Ctr, hCtr⟩ := exists_chart_transition_bounds 𝒜 k hα1.le
  let ρ := 𝒜.partWeight k
  have hρ_ts : tsupport ρ ⊆ S :=
    (𝒜.tsupport_partWeight_subset k).trans (closedBall_subset_ball (by linarith))
  have hρ_cpt : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
  obtain ⟨Mρ, hMρ_bdd, hMρ_hol⟩ :=
    exists_holderWith_and_abs_le_of_compact_smooth hα1.le (𝒜.contDiff_partWeight k) hρ_cpt
  have hD1ρ (p : Fin (2 * m + 1 + 1)) :
      ∃ M : ℝ≥0,
        (∀ ξ, |fderiv ℝ ρ ξ (EuclideanSpace.single p 1)| ≤ M) ∧
        HolderWith M α (fun ξ ↦ fderiv ℝ ρ ξ (EuclideanSpace.single p 1)) := by
    let e := EuclideanSpace.single p (1 : ℝ)
    have hcd : ContDiff ℝ ∞ (fun ξ ↦ fderiv ℝ ρ ξ e) :=
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff).comp
        ((𝒜.contDiff_partWeight k).fderiv_right (by simp))
    have hcpt : HasCompactSupport (fun ξ ↦ fderiv ℝ ρ ξ e) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (fun ξ hξ ↦ 𝒜.tsupport_partWeight_subset k
          (tsupport_fderiv_subset ℝ (subset_tsupport _ fun h0 ↦ hξ (by simp [ρ, h0]))))
    exact exists_holderWith_and_abs_le_of_compact_smooth hα1.le hcd hcpt
  have hD2ρ (p q : Fin (2 * m + 1 + 1)) :
      ∃ M : ℝ≥0,
        (∀ ξ, |fderiv ℝ (fderiv ℝ ρ) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ M) ∧
        HolderWith M α (fun ξ ↦ fderiv ℝ (fderiv ℝ ρ) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := by
    let ep := EuclideanSpace.single p (1 : ℝ)
    let eq := EuclideanSpace.single q (1 : ℝ)
    have hcd1 : ContDiff ℝ ∞ (fderiv ℝ ρ) := (𝒜.contDiff_partWeight k).fderiv_right (by simp)
    have hcd2 : ContDiff ℝ ∞ (fun ξ ↦ fderiv ℝ (fderiv ℝ ρ) ξ ep eq) :=
      ((ContinuousLinearMap.apply ℝ ℝ eq).contDiff).comp
        (((ContinuousLinearMap.apply ℝ _ ep).contDiff).comp (hcd1.fderiv_right (by simp)))
    have hcpt : HasCompactSupport (fun ξ ↦ fderiv ℝ (fderiv ℝ ρ) ξ ep eq) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (fun ξ hξ ↦ 𝒜.tsupport_partWeight_subset k
          (tsupport_fderiv_subset ℝ
            (tsupport_fderiv_subset ℝ (subset_tsupport _ fun h0 ↦ hξ (by simp [ρ, h0])))))
    exact exists_holderWith_and_abs_le_of_compact_smooth hα1.le hcd2 hcpt
  choose M1 hM1 using hD1ρ
  choose M2 hM2 using hD2ρ
  let D : ℝ≥0 := (2 * m + 1 + 1 : ℕ)
  let M1max : ℝ≥0 := ∑ p, M1 p
  let M2max : ℝ≥0 := ∑ p, ∑ q, M2 p q
  have hM1_le (p : Fin (2 * m + 1 + 1)) : M1 p ≤ M1max :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ p)
  have hM2_le (p q : Fin (2 * m + 1 + 1)) : M2 p q ≤ M2max :=
    (Finset.single_le_sum (f := M2 p) (fun _ _ ↦ zero_le) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ r, M2 i r) (fun _ _ ↦ zero_le) (Finset.mem_univ p))
  let LamNN : ℝ≥0 := Lam.toNNReal
  let K_K : ℝ≥0 := Mρ
  let K_N : ℝ≥0 := D ^ 2 * (LamNN * M2max + M2max * L_ext) + Mρ
  let K_S : ℝ≥0 :=
    D ^ 2 * LamNN * Ctr * Mρ +
      D ^ 2 * (LamNN * (M2max * Ctr) + 2 * (LamNN * (M1max * Ctr + M1max * Ctr) +
        (M1max * Ctr) * L_ext))
  refine ⟨Cws * (K_K + K_N), Cws * K_S, fun {a} ha ha_hol u N K hN hK ↦ ?_⟩
  let ã : RealModel m → Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) ℝ :=
    fun ξ ↦ χ ξ • a ξ + (1 - χ ξ) • (lam • (1 : Matrix _ _ ℝ))
  have hã_ell : UniformlyEllipticOn univ ã lam Lam :=
    ha.smul_add_one_sub_smul
      (uniformlyEllipticOn_const_smul_one univ ha.pos le_rfl ha.le)
      (fun ξ ↦ ⟨χ.nonneg, χ.le_one⟩)
      (fun ξ hξ ↦ χ.zero_of_le_dist (by
        have hge : 3 * r / 4 ≤ dist ξ c := not_lt.1 (by simpa [S, mem_ball] using hξ)
        change 11 * r / 16 ≤ dist ξ c; linarith))
  have hã_bdd (ξ : RealModel m) (p q : Fin (2 * m + 1 + 1)) : |ã ξ p q| ≤ LamNN :=
    (hã_ell.abs_apply_le (mem_univ ξ) p q).trans (Real.le_coe_toNNReal Lam)
  have hã_hol (p q : Fin (2 * m + 1 + 1)) : HolderWith L_ext α (fun ξ ↦ ã ξ p q) := by
    let c0 : ℝ := if p = q then lam else 0
    have hEq : (fun ξ ↦ ã ξ p q) = fun ξ ↦ χ ξ * (a ξ p q - c0) + c0 := by
      ext ξ
      simp only [ã, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, c0]
      split_ifs <;> ring
    rw [hEq]
    have hdiff_bdd (ξ : RealModel m) (hξ : ξ ∈ S) : |a ξ p q - c0| ≤ (2 * LamNN : ℝ≥0) := by
      have ha1 := ha.abs_apply_le hξ p q
      have hc0 : |c0| ≤ Lam := by
        dsimp only [c0]; split_ifs
        · rw [abs_of_pos ha.pos]; exact ha.le
        · rw [abs_zero]; exact ha.pos.le.trans ha.le
      calc |a ξ p q - c0| ≤ |a ξ p q| + |c0| := abs_sub _ _
        _ ≤ Lam + Lam := add_le_add ha1 hc0
        _ ≤ 2 * (LamNN : ℝ) := by linarith [Real.le_coe_toNNReal Lam]
        _ = ((2 * LamNN : ℝ≥0) : ℝ) := by push_cast; ring
    have hdiff_hol : HolderOnWith L α (fun ξ ↦ a ξ p q - c0) S := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      simpa [Real.dist_eq] using (ha_hol p q).dist_le hx hy
    have hmul := holderWith_mul_of_eq_zero_outside (s := S) (Mχ := 1) (Lχ := Mχ)
      (Mf := 2 * LamNN) (Lf := L)
      (fun ξ ↦ by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) hMχ_hol
      (fun ξ hξ ↦ χ.zero_of_le_dist (by
        have hge : 3 * r / 4 ≤ dist ξ c := not_lt.1 (by simpa [S, mem_ball] using hξ)
        change 11 * r / 16 ≤ dist ξ c; linarith))
      hdiff_bdd hdiff_hol
    have hadd : HolderWith (1 * L + 2 * LamNN * Mχ) α (fun ξ ↦ χ ξ * (a ξ p q - c0) + c0) := by
      refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
      simpa [Real.dist_eq] using hmul.dist_le x y
    simpa only [one_mul, L_ext] using hadd
  let uk : RealModel m → ℝ := fun ξ ↦ u (𝒜.chartInv k ξ)
  obtain ⟨huk_cd, -, huk_C1, huk_C2, huk_H0, huk_H1, -⟩ := hCtr u
  let S12_nn : ℝ≥0 :=
    ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖₊ + ‖(u.comp j).iteratedFDeriv 2‖₊)
  have hS12_coe : (S12_nn : ℝ) =
      ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖) := by
    simp only [S12_nn, NNReal.coe_sum, NNReal.coe_add, coe_nnNorm]
  have hS1_le : ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖₊ ≤ S12_nn :=
    Finset.sum_le_sum fun j _ ↦ le_self_add
  have hcomp_eq : (u.comp k : RealModel m → ℝ) = ρ * uk := by
    ext ξ; rw [u.comp_apply k ξ, 𝒜.loc_eq_partWeight_mul]; rfl
  have hu_bdd (ξ : RealModel m) : |(u.comp k) ξ| ≤ (Mρ * N : ℝ≥0) := by
    rw [hcomp_eq, Pi.mul_apply, abs_mul]
    push_cast
    exact mul_le_mul (hMρ_bdd ξ) (hN (𝒜.chartInv k ξ)) (abs_nonneg _) Mρ.coe_nonneg
  let F : RealModel m → ℝ := fun ξ ↦
    ∑ p, ∑ q, a ξ p q * fderiv ℝ (fderiv ℝ uk) ξ
      (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
  have hF_bdd (ξ : RealModel m) (hξ : ξ ∈ S) : |F ξ| ≤ (D ^ 2 * LamNN * Ctr * S12_nn : ℝ≥0) := by
    have hD2 : ‖fderiv ℝ (fderiv ℝ uk) ξ‖ ≤ (Ctr : ℝ) * S12_nn := by
      have h := huk_C2 ξ hξ
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, ← hS12_coe] at h
    calc |F ξ|
        ≤ ∑ p, ∑ q, |a ξ p q * fderiv ℝ (fderiv ℝ uk) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ p : Fin (2 * m + 1 + 1), ∑ q : Fin (2 * m + 1 + 1),
            (LamNN : ℝ) * ((Ctr : ℝ) * S12_nn) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ((ha.abs_apply_le hξ p q).trans (Real.le_coe_toNNReal Lam)) ?_
            (abs_nonneg _) LamNN.coe_nonneg
          have hep : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by simp
          have heq : ‖EuclideanSpace.single q (1 : ℝ)‖ = 1 := by simp
          calc |fderiv ℝ (fderiv ℝ uk) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)|
              ≤ ‖fderiv ℝ (fderiv ℝ uk) ξ‖ * ‖EuclideanSpace.single p (1 : ℝ)‖ *
                  ‖EuclideanSpace.single q (1 : ℝ)‖ := by
                simpa only [Real.norm_eq_abs] using le_opNorm₂ (fderiv ℝ (fderiv ℝ uk) ξ)
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
            _ = ‖fderiv ℝ (fderiv ℝ uk) ξ‖ := by rw [hep, heq, mul_one, mul_one]
            _ ≤ (Ctr : ℝ) * S12_nn := hD2
      _ = ((D ^ 2 * LamNN * Ctr * S12_nn : ℝ≥0) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D]
          push_cast; ring
  have hterm0 : HolderWith (Mρ * K + D ^ 2 * LamNN * Ctr * S12_nn * Mρ) α (fun ξ ↦ ρ ξ * F ξ) :=
    holderWith_mul_of_eq_zero_outside hMρ_bdd hMρ_hol
      (fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport fun hts ↦ hξ (hρ_ts hts)) hF_bdd hK
  have hterm_comm (p q : Fin (2 * m + 1 + 1)) :
      HolderWith
        (LamNN * (M2max * (Ctr * S12_nn) + N * M2max) + (M2max * N) * L_ext +
          2 * (LamNN * (M1max * (Ctr * S12_nn) + (Ctr * S12_nn) * M1max) +
            (M1max * (Ctr * S12_nn)) * L_ext)) α
        (fun ξ ↦ ã ξ p q * (uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
          fderiv ℝ ρ ξ (EuclideanSpace.single p 1) * fderiv ℝ uk ξ (EuclideanSpace.single q 1) +
          fderiv ℝ uk ξ (EuclideanSpace.single p 1) *
            fderiv ℝ ρ ξ (EuclideanSpace.single q 1))) := by
    let ep := EuclideanSpace.single p (1 : ℝ)
    let eq := EuclideanSpace.single q (1 : ℝ)
    have hD2ρ_z : ∀ ξ ∉ S, fderiv ℝ (fderiv ℝ ρ) ξ ep eq = 0 := fun ξ hξ ↦ by
      have hnt : ξ ∉ tsupport (fderiv ℝ ρ) :=
        fun h ↦ hξ (hρ_ts (tsupport_fderiv_subset ℝ h))
      rw [fderiv_of_notMem_tsupport ℝ hnt]; simp
    have hD1ρ_z (v : RealModel m) : ∀ ξ ∉ S, fderiv ℝ ρ ξ v = 0 := fun ξ hξ ↦ by
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hξ (hρ_ts h))]; simp
    have hD1uk_bdd (v : RealModel m) (hv : ‖v‖ = 1) (ξ : RealModel m) (hξ : ξ ∈ S) :
        |fderiv ℝ uk ξ v| ≤ (Ctr * S12_nn : ℝ≥0) := by
      have h1 := huk_C1 ξ hξ
      have hsum_le : ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖ ≤ (S12_nn : ℝ) := by
        simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.2 hS1_le
      calc |fderiv ℝ uk ξ v| ≤ ‖fderiv ℝ uk ξ‖ * ‖v‖ := by
            simpa only [Real.norm_eq_abs] using le_opNorm (fderiv ℝ uk ξ) v
        _ = ‖fderiv ℝ uk ξ‖ := by rw [hv, mul_one]
        _ ≤ (Ctr : ℝ) * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖ := h1
        _ ≤ ((Ctr * S12_nn : ℝ≥0) : ℝ) := by
            push_cast; exact mul_le_mul_of_nonneg_left hsum_le Ctr.coe_nonneg
    have hD1uk_hol (v : RealModel m) (hv : ‖v‖ = 1) :
        HolderOnWith (Ctr * S12_nn) α (fun ξ ↦ fderiv ℝ uk ξ v) S := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h := huk_H1.dist_le hx hy
      rw [Real.dist_eq, ← sub_apply]
      calc |(fderiv ℝ uk x - fderiv ℝ uk y) v|
          ≤ ‖fderiv ℝ uk x - fderiv ℝ uk y‖ * ‖v‖ := by
            simpa only [Real.norm_eq_abs] using le_opNorm (fderiv ℝ uk x - fderiv ℝ uk y) v
        _ = dist (fderiv ℝ uk x) (fderiv ℝ uk y) := by rw [hv, mul_one, dist_eq_norm]
        _ ≤ ((Ctr * S12_nn : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            simpa only [S12_nn] using h
    have hg1_hol : HolderWith (M2max * (Ctr * S12_nn) + N * M2max) α
        (fun ξ ↦ fderiv ℝ (fderiv ℝ ρ) ξ ep eq * uk ξ) :=
      holderWith_mul_of_eq_zero_outside
        (fun ξ ↦ ((hM2 p q).1 ξ).trans (by exact_mod_cast hM2_le p q))
        ((hM2 p q).2.mono (hM2_le p q)) hD2ρ_z
        (fun ξ _ ↦ hN (𝒜.chartInv k ξ))
        (huk_H0.mono_const (mul_le_mul_of_nonneg_left hS1_le zero_le))
    have hg1_bdd (ξ : RealModel m) :
        |fderiv ℝ (fderiv ℝ ρ) ξ ep eq * uk ξ| ≤ (M2max * N : ℝ≥0) := by
      rw [abs_mul]; push_cast
      exact mul_le_mul (((hM2 p q).1 ξ).trans (by exact_mod_cast hM2_le p q))
        (hN (𝒜.chartInv k ξ)) (abs_nonneg _) M2max.coe_nonneg
    have hg2_hol : HolderWith (M1max * (Ctr * S12_nn) + (Ctr * S12_nn) * M1max) α
        (fun ξ ↦ fderiv ℝ ρ ξ ep * fderiv ℝ uk ξ eq) :=
      holderWith_mul_of_eq_zero_outside
        (fun ξ ↦ ((hM1 p).1 ξ).trans (by exact_mod_cast hM1_le p))
        ((hM1 p).2.mono (hM1_le p)) (hD1ρ_z ep)
        (hD1uk_bdd eq (by simp [eq])) (hD1uk_hol eq (by simp [eq]))
    have hg2_bdd (ξ : RealModel m) :
        |fderiv ℝ ρ ξ ep * fderiv ℝ uk ξ eq| ≤ (M1max * (Ctr * S12_nn) : ℝ≥0) := by
      by_cases hξ : ξ ∈ S
      · rw [abs_mul]; push_cast
        exact mul_le_mul (((hM1 p).1 ξ).trans (by exact_mod_cast hM1_le p))
          (hD1uk_bdd eq (by simp [eq]) ξ hξ) (abs_nonneg _) M1max.coe_nonneg
      · rw [hD1ρ_z ep ξ hξ, zero_mul, abs_zero]; exact NNReal.coe_nonneg _
    have hg3_hol : HolderWith (M1max * (Ctr * S12_nn) + (Ctr * S12_nn) * M1max) α
        (fun ξ ↦ fderiv ℝ ρ ξ eq * fderiv ℝ uk ξ ep) :=
      holderWith_mul_of_eq_zero_outside
        (fun ξ ↦ ((hM1 q).1 ξ).trans (by exact_mod_cast hM1_le q))
        ((hM1 q).2.mono (hM1_le q)) (hD1ρ_z eq)
        (hD1uk_bdd ep (by simp [ep])) (hD1uk_hol ep (by simp [ep]))
    have hg3_bdd (ξ : RealModel m) :
        |fderiv ℝ ρ ξ eq * fderiv ℝ uk ξ ep| ≤ (M1max * (Ctr * S12_nn) : ℝ≥0) := by
      by_cases hξ : ξ ∈ S
      · rw [abs_mul]; push_cast
        exact mul_le_mul (((hM1 q).1 ξ).trans (by exact_mod_cast hM1_le q))
          (hD1uk_bdd ep (by simp [ep]) ξ hξ) (abs_nonneg _) M1max.coe_nonneg
      · rw [hD1ρ_z eq ξ hξ, zero_mul, abs_zero]; exact NNReal.coe_nonneg _
    have hm1 := holderWith_mul_of_bdd (fun ξ ↦ hã_bdd ξ p q) (hã_hol p q) hg1_bdd hg1_hol
    have hm2 := holderWith_mul_of_bdd (fun ξ ↦ hã_bdd ξ p q) (hã_hol p q) hg2_bdd hg2_hol
    have hm3 := holderWith_mul_of_bdd (fun ξ ↦ hã_bdd ξ p q) (hã_hol p q) hg3_bdd hg3_hol
    have hfun :
        (fun ξ ↦ ã ξ p q * (uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ ep eq +
            fderiv ℝ ρ ξ ep * fderiv ℝ uk ξ eq + fderiv ℝ uk ξ ep * fderiv ℝ ρ ξ eq)) =
        fun ξ ↦ (ã ξ p q * (fderiv ℝ (fderiv ℝ ρ) ξ ep eq * uk ξ) +
            ã ξ p q * (fderiv ℝ ρ ξ ep * fderiv ℝ uk ξ eq)) +
          ã ξ p q * (fderiv ℝ ρ ξ eq * fderiv ℝ uk ξ ep) := funext fun ξ ↦ by ring
    change HolderWith _ α (fun ξ ↦ ã ξ p q * (uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ ep eq +
        fderiv ℝ ρ ξ ep * fderiv ℝ uk ξ eq + fderiv ℝ uk ξ ep * fderiv ℝ ρ ξ eq))
    rw [hfun]
    exact ((hm1.add hm2).add hm3).mono (le_of_eq (by ring))
  have hL_eq (ξ : RealModel m) :
      (∑ p, ∑ q, ã ξ p q • fderiv ℝ (fderiv ℝ (u.comp k)) ξ
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
      ρ ξ * F ξ + ∑ p, ∑ q, ã ξ p q * (uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
        fderiv ℝ ρ ξ (EuclideanSpace.single p 1) * fderiv ℝ uk ξ (EuclideanSpace.single q 1) +
        fderiv ℝ uk ξ (EuclideanSpace.single p 1) * fderiv ℝ ρ ξ (EuclideanSpace.single q 1)) := by
    have hmul_eq (p q : Fin (2 * m + 1 + 1)) :
        fderiv ℝ (fderiv ℝ (u.comp k)) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        ρ ξ * fderiv ℝ (fderiv ℝ uk) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
          uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
          fderiv ℝ ρ ξ (EuclideanSpace.single p 1) * fderiv ℝ uk ξ (EuclideanSpace.single q 1) +
          fderiv ℝ uk ξ (EuclideanSpace.single p 1) * fderiv ℝ ρ ξ (EuclideanSpace.single q 1) := by
      rw [hcomp_eq]
      exact fderiv_fderiv_mul_apply_of_tsupport_subset isOpen_ball
        ((𝒜.contDiff_partWeight k).of_le (by simp)).contDiffOn hρ_ts huk_cd ξ _ _
    have hρã (p q : Fin (2 * m + 1 + 1)) : ã ξ p q * (ρ ξ *
        fderiv ℝ (fderiv ℝ uk) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
        ρ ξ * (a ξ p q *
          fderiv ℝ (fderiv ℝ uk) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := by
      by_cases hmem : ξ ∈ closedBall c (r / 2)
      · have hχ1 : χ ξ = 1 :=
          χ.one_of_mem_closedBall
            (closedBall_subset_closedBall (by change r / 2 ≤ 5 * r / 8; linarith) hmem)
        simp only [ã, hχ1, one_smul, sub_self, zero_smul, add_zero]
        ring
      · have hρ0 : ρ ξ = 0 :=
          image_eq_zero_of_notMem_tsupport fun hts ↦ hmem (𝒜.tsupport_partWeight_subset k hts)
        simp [hρ0]
    simp_rw [smul_eq_mul, hmul_eq]
    have hsplit :
        ∑ p, ∑ q, ã ξ p q *
            (ρ ξ * fderiv ℝ (fderiv ℝ uk) ξ
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
            uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
            fderiv ℝ ρ ξ (EuclideanSpace.single p 1) * fderiv ℝ uk ξ (EuclideanSpace.single q 1) +
            fderiv ℝ uk ξ (EuclideanSpace.single p 1) * fderiv ℝ ρ ξ (EuclideanSpace.single q 1)) =
        (∑ p, ∑ q, ã ξ p q *
            (ρ ξ * fderiv ℝ (fderiv ℝ uk) ξ
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) +
        (∑ p, ∑ q, ã ξ p q *
            (uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
            fderiv ℝ ρ ξ (EuclideanSpace.single p 1) * fderiv ℝ uk ξ (EuclideanSpace.single q 1) +
            fderiv ℝ uk ξ (EuclideanSpace.single p 1) *
              fderiv ℝ ρ ξ (EuclideanSpace.single q 1))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsplit]
    congr 1
    simp_rw [hρã, F, Finset.mul_sum]
  have hcomm_sum := holderWith_finset_sum (t := Finset.univ) fun p _ ↦
    holderWith_finset_sum (t := Finset.univ) fun q _ ↦ hterm_comm p q
  have hK_tot : HolderWith (K_K * K + (K_N - Mρ) * N + K_S * S12_nn) α
      (fun ξ ↦ ∑ p, ∑ q, ã ξ p q • fderiv ℝ (fderiv ℝ (u.comp k)) ξ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := by
    have heq_fn : (fun ξ ↦ ∑ p, ∑ q, ã ξ p q • fderiv ℝ (fderiv ℝ (u.comp k)) ξ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
        (fun ξ ↦ ρ ξ * F ξ + ∑ p, ∑ q, ã ξ p q * (uk ξ * fderiv ℝ (fderiv ℝ ρ) ξ
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
        fderiv ℝ ρ ξ (EuclideanSpace.single p 1) * fderiv ℝ uk ξ (EuclideanSpace.single q 1) +
        fderiv ℝ uk ξ (EuclideanSpace.single p 1) * fderiv ℝ ρ ξ (EuclideanSpace.single q 1))) :=
      funext hL_eq
    rw [heq_fn]
    refine (hterm0.add hcomm_sum).mono ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      K_K, K_N, K_S, D]
    have hsub : D ^ 2 * (LamNN * M2max + M2max * L_ext) + Mρ - Mρ =
        D ^ 2 * (LamNN * M2max + M2max * L_ext) := add_tsub_cancel_right _ _
    rw [hsub]
    exact le_of_eq (by simp only [D]; ring)
  have hws := hCws hã_ell hã_hol (u.comp k) hu_bdd hK_tot
  have hKN_le : K_K * K + (K_N - Mρ) * N + K_S * S12_nn + Mρ * N ≤
      (K_K + K_N) * (K + N) + K_S * S12_nn := by
    have h1 : (K_N - Mρ) * N + Mρ * N = K_N * N := by
      rw [← add_mul, tsub_add_cancel_of_le (le_add_self : Mρ ≤ K_N)]
    calc K_K * K + (K_N - Mρ) * N + K_S * S12_nn + Mρ * N
        = K_K * K + ((K_N - Mρ) * N + Mρ * N) + K_S * S12_nn := by ring
      _ = K_K * K + K_N * N + K_S * S12_nn := by rw [h1]
      _ ≤ (K_K + K_N) * (K + N) + K_S * S12_nn := by
          gcongr
          calc K_K * K + K_N * N ≤ (K_K + K_N) * K + (K_K + K_N) * N :=
                add_le_add (mul_le_mul_of_nonneg_right le_self_add zero_le)
                  (mul_le_mul_of_nonneg_right le_add_self zero_le)
            _ = (K_K + K_N) * (K + N) := by ring
  have hmul : (Cws : ℝ) * (((K_K * K + (K_N - Mρ) * N + K_S * S12_nn : ℝ≥0) : ℝ) +
      ((Mρ * N : ℝ≥0) : ℝ)) ≤
      (Cws : ℝ) * (((K_K + K_N) * (K + N) + K_S * S12_nn : ℝ≥0) : ℝ) := by
    have h1 : (((K_K * K + (K_N - Mρ) * N + K_S * S12_nn + Mρ * N : ℝ≥0) : ℝ)) ≤
        (((K_K + K_N) * (K + N) + K_S * S12_nn : ℝ≥0) : ℝ) := by exact_mod_cast hKN_le
    rw [NNReal.coe_add] at h1
    exact mul_le_mul_of_nonneg_left h1 Cws.coe_nonneg
  calc ‖u.comp k‖
      ≤ (Cws : ℝ) * (((K_K * K + (K_N - Mρ) * N + K_S * S12_nn : ℝ≥0) : ℝ) +
          ((Mρ * N : ℝ≥0) : ℝ)) := hws
    _ ≤ (Cws : ℝ) * (((K_K + K_N) * (K + N) + K_S * S12_nn : ℝ≥0) : ℝ) := hmul
    _ = ((Cws * (K_K + K_N) : ℝ≥0) : ℝ) * (K + N) +
          ((Cws * K_S : ℝ≥0) : ℝ) *
            ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖) := by
        rw [← hS12_coe]; push_cast; ring

/-- **Global `C^{2,α}` Schauder estimate on a compact complex manifold**: for any family of
chart-local uniformly elliptic `α`-Hölder coefficient matrices `a_k` (`0 < α < 1`), there is a
constant `C` depending only on `𝒜, α, lam, Lam, L` such that every `u : ManifoldC2Holder 𝒜 α`
satisfies `‖u‖ ≤ C * (K + N)` where `N` bounds `|u|` on `M` and `K` is the chart-local `α`-Hölder
seminorm of `∑ p q, a_k p q ∂_p ∂_q u_k`. -/
theorem exists_norm_le_of_chart_elliptic (𝒜 : FiniteHolomorphicAtlas b M)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (L : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {a : Fin 𝒜.N → RealModel m →
      Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) ℝ},
      (∀ k, UniformlyEllipticOn (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) (a k) lam Lam) →
      (∀ k p q, HolderOnWith L α (fun ξ ↦ a k ξ p q) (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) →
      ∀ (u : ManifoldC2Holder 𝒜 α) {N K : ℝ≥0},
      (∀ x : M, |u x| ≤ N) →
      (∀ k, HolderOnWith K α
        (fun ξ ↦ ∑ p, ∑ q, a k ξ p q *
          fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) →
      ‖u‖ ≤ C * (K + N) := by
  have hstep (k : Fin 𝒜.N) := exists_chart_schauder_step 𝒜 k hα0 hα1 lam Lam L
  choose C1 C2 hC using hstep
  have hρ_bdd (k : Fin 𝒜.N) : ∃ M : ℝ≥0, ∀ ξ, |𝒜.partWeight k ξ| ≤ M := by
    have hcpt : HasCompactSupport (𝒜.partWeight k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
    obtain ⟨M, hM, -⟩ :=
      exists_holderWith_and_abs_le_of_compact_smooth hα1.le (𝒜.contDiff_partWeight k) hcpt
    exact ⟨M, hM⟩
  choose Mρ hMρ using hρ_bdd
  let C1tot : ℝ≥0 := ∑ k : Fin 𝒜.N, C1 k
  let C2tot : ℝ≥0 := ∑ k : Fin 𝒜.N, C2 k
  let Mρtot : ℝ≥0 := ∑ k : Fin 𝒜.N, Mρ k
  obtain ⟨ε, hε, hε1, hεC⟩ :=
    Real.exists_pos_le_one_mul_rpow_le (4 * (C2tot : ℝ)) (NNReal.coe_pos.2 hα0)
      (by norm_num : (0 : ℝ) < 1 / 2)
  let cε : ℝ := 34 / ε + 32 / ε ^ 2
  have hcε : 0 ≤ cε := by positivity
  let Cfin : ℝ≥0 := (2 * (C1tot + 2 * (C2tot : ℝ) * cε * Mρtot)).toNNReal
  refine ⟨Cfin, fun {a} ha ha_hol u N K hN hK ↦ ?_⟩
  let S12 : ℝ := ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖)
  have hsum_k : ‖u‖ ≤ (C1tot : ℝ) * (K + N) + (C2tot : ℝ) * S12 := by
    rw [u.norm_eq]
    calc ∑ k : Fin 𝒜.N, ‖u.comp k‖
        ≤ ∑ k : Fin 𝒜.N, ((C1 k : ℝ) * (K + N) + (C2 k : ℝ) * S12) :=
          Finset.sum_le_sum fun k _ ↦ hC k (ha k) (ha_hol k) u hN (hK k)
      _ = (C1tot : ℝ) * (K + N) + (C2tot : ℝ) * S12 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          simp only [C1tot, C2tot]; push_cast; rfl
  have hinterp (j : Fin 𝒜.N) :
      ‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖ ≤
        2 * cε * (Mρ j : ℝ) * N + 4 * ‖u.comp j‖ * ε ^ (α : ℝ) := by
    let g := u.comp j
    have hg_bdd (ξ : RealModel m) : ‖(g : RealModel m → ℝ) ξ‖ ≤ (Mρ j : ℝ) * N := by
      dsimp only [g]
      rw [Real.norm_eq_abs, u.comp_apply j ξ, 𝒜.loc_eq_partWeight_mul, abs_mul]
      exact mul_le_mul (hMρ j ξ) (hN (𝒜.chartInv j ξ)) (abs_nonneg _) (Mρ j).coe_nonneg
    have hH : HolderWith (nnHolderNorm α (iteratedFDeriv ℝ 2 (g : RealModel m → ℝ))) α
        (iteratedFDeriv ℝ 2 (g : RealModel m → ℝ)) := g.memHolder_iteratedFDeriv.holderWith
    obtain ⟨h1, h2⟩ := hH.norm_fderiv_le_and_norm_iteratedFDeriv_two_le g.contDiff hg_bdd hε hε1
    have hH_le : (nnHolderNorm α (iteratedFDeriv ℝ 2 (g : RealModel m → ℝ)) : ℝ) ≤ ‖g‖ :=
      g.nnHolderNorm_iteratedFDeriv_le
    have hb1 : ‖g.iteratedFDeriv 1‖ ≤ cε * ((Mρ j : ℝ) * N) + 2 * ‖g‖ * ε ^ (α : ℝ) :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun ξ ↦ by
        rw [← CkHolderSpace.iteratedFDeriv_eq, Fin.val_one, norm_iteratedFDeriv_one]
        exact (h1 ξ).trans (by gcongr)
    have hb2 : ‖g.iteratedFDeriv 2‖ ≤ cε * ((Mρ j : ℝ) * N) + 2 * ‖g‖ * ε ^ (α : ℝ) :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun ξ ↦ by
        rw [← CkHolderSpace.iteratedFDeriv_eq, Fin.val_two]
        exact (h2 ξ).trans (by gcongr)
    linarith
  have hS12_le : S12 ≤ 2 * cε * (Mρtot : ℝ) * N + 4 * ‖u‖ * ε ^ (α : ℝ) := by
    calc S12 ≤ ∑ j : Fin 𝒜.N, (2 * cε * (Mρ j : ℝ) * N + 4 * ‖u.comp j‖ * ε ^ (α : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hinterp j
      _ = 2 * cε * (Mρtot : ℝ) * N + 4 * ‖u‖ * ε ^ (α : ℝ) := by
          rw [Finset.sum_add_distrib, u.norm_eq]
          simp only [Mρtot]; push_cast
          simp_rw [Finset.mul_sum, Finset.sum_mul]
  have habs : (C2tot : ℝ) * (4 * ‖u‖ * ε ^ (α : ℝ)) ≤ (1 / 2 : ℝ) * ‖u‖ := by
    have h1 := mul_le_mul_of_nonneg_right hεC (norm_nonneg u)
    linarith
  have hstep1 : ‖u‖ ≤ (C1tot : ℝ) * (K + N) +
      2 * (C2tot : ℝ) * cε * (Mρtot : ℝ) * N + (1 / 2 : ℝ) * ‖u‖ := by
    have hmul := mul_le_mul_of_nonneg_left hS12_le C2tot.coe_nonneg
    linarith
  have hN_le : (N : ℝ) ≤ K + N := le_add_of_nonneg_left K.coe_nonneg
  have hhalf : ‖u‖ ≤ 2 * ((C1tot : ℝ) + 2 * (C2tot : ℝ) * cε * (Mρtot : ℝ)) * (K + N) := by
    have hmul : 2 * (C2tot : ℝ) * cε * (Mρtot : ℝ) * N ≤
        2 * (C2tot : ℝ) * cε * (Mρtot : ℝ) * (K + N) :=
      mul_le_mul_of_nonneg_left hN_le (by positivity)
    linarith
  exact hhalf.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (by positivity))

end GlobalSchauder


end TauCeti.SmoothTwoForm.IsKahler
