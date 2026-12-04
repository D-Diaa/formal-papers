/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import PaperLib.Optimization.VariationalAnalysis.FabianSeparableReduction
import PaperLib.Optimization.VariationalAnalysis.FrechetNormalExtension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Fabian's Fuzzy Sum Rule and Fréchet Subgradient Density in Banach Asplund Spaces

Infinite-dimensional Fréchet subdifferential calculus in Banach Asplund spaces:

1. **Fabian's fuzzy sum rule for Fréchet subdifferentials**:
   `exists_mem_frechetSubdiff_add_of_isAsplundSpace_nhds`,
   `exists_mem_frechetSubdiff_add_of_isAsplundSpace`,
   `exists_mem_frechetSubdiff_add_of_isAsplundSpace_left`, and
   `exists_mem_frechetSubdiff_add_coe_of_isAsplundSpace` decompose any Fréchet subgradient of
   `f₁ + f₂` (with one summand locally Lipschitz around the reference point) into nearby Fréchet
   subgradients of `f₁` and `f₂` via Kadec–Asplund smooth renorming, Borwein–Preiss penalization,
   and exact separable Fréchet normal extension (`FrechetNormalExtension`).
2. **Fréchet subgradient variational principle and graph density**:
   `exists_mem_frechetSubdiff_of_isAsplundSpace`,
   `exists_mem_frechetSubdiff_close_of_isAsplundSpace_nhds`,
   `exists_mem_frechetSubdiff_close_of_isAsplundSpace`, and the non-vacuity witness
   `exists_nontrivial_frechet_fuzzy_sum`.

## Main declarations

- `VariationalAnalysis.exists_mem_frechetSubdiff_add_of_isAsplundSpace_nhds`
- `VariationalAnalysis.exists_mem_frechetSubdiff_add_of_isAsplundSpace`
- `VariationalAnalysis.exists_mem_frechetSubdiff_add_of_isAsplundSpace_left`
- `VariationalAnalysis.exists_mem_frechetSubdiff_add_coe_of_isAsplundSpace`
- `VariationalAnalysis.exists_mem_frechetSubdiff_of_isAsplundSpace`
- `VariationalAnalysis.exists_mem_frechetSubdiff_close_of_isAsplundSpace_nhds`
- `VariationalAnalysis.exists_mem_frechetSubdiff_close_of_isAsplundSpace`
- `VariationalAnalysis.exists_nontrivial_frechet_fuzzy_sum`
-/

public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace VariationalAnalysis

/-! ### Fabian's Fuzzy Sum Rule in Banach Asplund Spaces -/

section FuzzySumRule

private noncomputable def pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : StrongDual ℝ (E × ℝ) :=
  ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ

private lemma pairDual_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) (p : E × ℝ) : pairDual ξ c p = ξ p.1 + c * p.2 := rfl

private lemma pairDual_eq_self {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ζ : StrongDual ℝ (E × ℝ)) :
    pairDual (ζ.comp (ContinuousLinearMap.inl ℝ E ℝ)) (ζ (0, 1)) = ζ := by
  refine ContinuousLinearMap.ext fun ⟨x, t⟩ ↦ ?_
  conv_rhs => rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) by ext <;> simp]
  simp only [pairDual_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    map_add, map_smul, smul_eq_mul, mul_comm]

private lemma norm_pairDual_zero_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) : ‖pairDual ξ 0‖ ≤ ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun p ↦ by
    simpa [pairDual_apply] using (ξ.le_opNorm p.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg ξ))

private lemma opNorm_le_of_le_mul_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : StrongDual ℝ E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

private lemma frechetNormalCone_iso_transfer {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {S : Set F} {x : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ frechetNormalCone (e ⁻¹' S) x) :
    ξ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∈ frechetNormalCone S (e x) := by
  rw [mem_frechetNormalCone_iff_exists_pos] at hξ ⊢
  refine ⟨hξ.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hξ.2 ε hε
  refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩
  have h1 := hball (e.symm y) (by simpa using hy) (by
    rw [show e.symm y - x = e.symm (y - e x) by simp, LinearIsometryEquiv.norm_map]; exact hd)
  rw [show e.symm y - x = e.symm (y - e x) by simp, LinearIsometryEquiv.norm_map] at h1
  simpa using h1

private lemma pairDual_neg_one_eq_epigraphLinear {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (ξ : StrongDual ℝ E) :
    pairDual ξ (-1) = epigraphLinear ξ :=
  ContinuousLinearMap.ext fun p ↦ by simp [pairDual_apply, epigraphLinear_apply]; ring

private def reflSndIso (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × ℝ) ≃ₗᵢ[ℝ] (E × ℝ) where
  toLinearEquiv :=
    { toFun := fun p ↦ (p.1, -p.2)
      invFun := fun p ↦ (p.1, -p.2)
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun c p ↦ by ext <;> simp
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  norm_map' := fun p ↦ by simp [Prod.norm_def]

private lemma pairDual_one_mem_frechetNormalCone_reflected_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E} {r : ℝ}
    {ξ : StrongDual ℝ E} (hr : f x = (r : EReal)) :
    pairDual ξ 1 ∈ frechetNormalCone {p : E × ℝ | f p.1 ≤ (-p.2 : EReal)} (x, -r) ↔
      ξ ∈ frechetSubdiff f x := by
  rw [mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr]
  let e := reflSndIso E
  constructor
  · intro h
    have hpre : {p : E × ℝ | f p.1 ≤ (-p.2 : EReal)} =
        e ⁻¹' {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by ext p; simp [e, reflSndIso]
    rw [hpre] at h; have ht := frechetNormalCone_iso_transfer e h
    have hex : e (x, -r) = (x, r) := by ext <;> simp [e, reflSndIso]
    have hclm : (pairDual ξ 1).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap =
        epigraphLinear ξ := ContinuousLinearMap.ext fun p ↦ by
      change pairDual ξ 1 (p.1, -p.2) = ξ p.1 - p.2; simp [pairDual_apply]; ring
    rwa [hex, hclm] at ht
  · intro h
    have hpre : {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} =
        e ⁻¹' {p : E × ℝ | f p.1 ≤ (-p.2 : EReal)} := by ext p; simp [e, reflSndIso]
    rw [hpre] at h; have ht := frechetNormalCone_iso_transfer e h
    have hex : e (x, r) = (x, -r) := rfl
    have hclm : (epigraphLinear ξ).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap =
        pairDual ξ 1 := ContinuousLinearMap.ext fun p ↦ by
      change epigraphLinear ξ (p.1, -p.2) = ξ p.1 + 1 * p.2; simp [epigraphLinear_apply]
    rwa [hex, hclm] at ht

private noncomputable def prodTwoNorm {Y : Type*} (N : Y → ℝ) (z : Y × Y) : ℝ :=
  Real.sqrt ((N z.1) ^ 2 + (N z.2) ^ 2)

private lemma continuous_of_norm_equiv_fs {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hN_ub : ∀ y : Y, N y ≤ c₂ * ‖y‖)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂) : Continuous N :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c₂, hc₂.le⟩) fun x y ↦ by
    change dist (N x) (N y) ≤ c₂ * dist x y; rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h1 : N x ≤ N y + N (x - y) := by simpa [add_sub_cancel] using hN_add y (x - y)
    have h2 : N y ≤ N x + N (y - x) := by simpa [add_sub_cancel] using hN_add x (y - x)
    have hneg : N (y - x) = N (x - y) := by
      rw [show y - x = (-1 : ℝ) • (x - y) by simp, hN_smul]; simp
    rw [hneg] at h2
    exact ⟨by linarith [hN_ub (x - y)], by linarith [hN_ub (x - y)]⟩).continuous

private lemma prodTwoNorm_props {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) :
    (∀ z : Y × Y, c₁ * ‖z‖ ≤ prodTwoNorm N z ∧ prodTwoNorm N z ≤ (2 * c₂) * ‖z‖) ∧
    prodTwoNorm N 0 = 0 ∧ (∀ z, prodTwoNorm N (-z) = prodTwoNorm N z) ∧
    (∀ z w, prodTwoNorm N (z + w) ≤ prodTwoNorm N z + prodTwoNorm N w) ∧
    (∀ z, DifferentiableAt ℝ (fun w ↦ (prodTwoNorm N w) ^ 2) z) := by
  have hN_nn : ∀ y, 0 ≤ N y := fun y ↦ (mul_nonneg hc₁.le (norm_nonneg y)).trans (hN_equiv y).1
  have hN_neg : ∀ y, N (-y) = N y := fun y ↦ by simpa [neg_one_smul] using hN_smul (-1) y
  let NPsq : Y × Y → ℝ := fun z ↦ (N z.1) ^ 2 + (N z.2) ^ 2
  have hNPsq_nn : ∀ z, 0 ≤ NPsq z := fun z ↦ by dsimp [NPsq]; positivity
  refine ⟨fun z ↦ ⟨?_, ?_⟩, by simp [prodTwoNorm, hN_zero],
    fun z ↦ by change Real.sqrt ((N (-z.1)) ^ 2 + (N (-z.2)) ^ 2) = _; rw [hN_neg, hN_neg]; rfl,
    fun z w ↦ ?_, fun z ↦ ?_⟩
  · have hmax : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    have h1 : c₁ ^ 2 * ‖z.1‖ ^ 2 ≤ (N z.1) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (hN_equiv z.1).1 2
    have h2 : c₁ ^ 2 * ‖z.2‖ ^ 2 ≤ (N z.2) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (hN_equiv z.2).1 2
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hmax (sq_nonneg c₁)]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : N z.1 ≤ c₂ * ‖z‖ :=
      (hN_equiv z.1).2.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hc₂.le)
    have h2 : N z.2 ≤ c₂ * ‖z‖ :=
      (hN_equiv z.2).2.trans (mul_le_mul_of_nonneg_left (norm_snd_le z) hc₂.le)
    nlinarith [pow_le_pow_left₀ (hN_nn z.1) h1 2, pow_le_pow_left₀ (hN_nn z.2) h2 2]
  · refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    set a₁ := N z.1; set a₂ := N z.2; set b₁ := N w.1; set b₂ := N w.2
    have hcs : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ NPsq z * NPsq w := by
      dsimp [NPsq, a₁, a₂, b₁, b₂]; nlinarith [sq_nonneg (N z.1 * N w.2 - N z.2 * N w.1)]
    have hprod : a₁ * b₁ + a₂ * b₂ ≤ prodTwoNorm N z * prodTwoNorm N w := by
      change _ ≤ Real.sqrt (NPsq z) * Real.sqrt (NPsq w)
      rw [← Real.sqrt_mul (hNPsq_nn z)]; exact Real.le_sqrt_of_sq_le hcs
    have h1 : (N (z.1 + w.1)) ^ 2 ≤ (a₁ + b₁) ^ 2 :=
      pow_le_pow_left₀ (hN_nn _) (hN_add z.1 w.1) 2
    have h2 : (N (z.2 + w.2)) ^ 2 ≤ (a₂ + b₂) ^ 2 :=
      pow_le_pow_left₀ (hN_nn _) (hN_add z.2 w.2) 2
    have hsq1 : prodTwoNorm N z ^ 2 = NPsq z := Real.sq_sqrt (hNPsq_nn z)
    have hsq2 : prodTwoNorm N w ^ 2 = NPsq w := Real.sq_sqrt (hNPsq_nn w)
    have hsq_sum : (prodTwoNorm N z + prodTwoNorm N w) ^ 2 =
        NPsq z + NPsq w + 2 * (prodTwoNorm N z * prodTwoNorm N w) := by
      rw [add_sq, hsq1, hsq2]; ring
    change (N (z.1 + w.1)) ^ 2 + (N (z.2 + w.2)) ^ 2 ≤ _
    dsimp [NPsq] at hsq_sum; linarith
  · rw [show (fun w ↦ (prodTwoNorm N w) ^ 2) = NPsq from
      funext fun w ↦ Real.sq_sqrt (hNPsq_nn w)]
    exact ((hN_diff z.1).comp z differentiableAt_fst).add
      ((hN_diff z.2).comp z differentiableAt_snd)

private lemma lsc_closedSet_add_contOn {α : Type*} [TopologicalSpace α] {S : Set α}
    (hs : IsClosed S) {F : α → EReal} {h : α → ℝ}
    (hF_bot : ∀ u ∈ S, F u ≠ ⊥) (hF : ∀ u ∈ S, LowerSemicontinuousAt F u)
    (hh : ContinuousOn h S) [DecidablePred (· ∈ S)] :
    LowerSemicontinuous (fun u ↦ if u ∈ S then F u + (h u : EReal) else ⊤) := fun u a ha ↦ by
  dsimp only at ha ⊢
  by_cases hu : u ∈ S
  · simp only [hu, ↓reduceIte] at ha
    by_cases hFu : F u = ⊤
    · rw [hFu, EReal.top_add_coe] at ha
      obtain ⟨b, hab⟩ : ∃ b : ℝ, a < (b : EReal) := by
        cases a using EReal.rec with
        | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
        | top => exact False.elim (not_top_lt ha)
        | coe a₀ => exact ⟨a₀ + 1, EReal.coe_lt_coe_iff.2 (lt_add_one a₀)⟩
      have hh_ev : ∀ᶠ y in 𝓝 u, y ∈ S → h u - 1 < h y :=
        eventually_nhdsWithin_iff.1
          ((hh u hu).eventually (Ioi_mem_nhds (sub_lt_self (h u) zero_lt_one)))
      filter_upwards [hh_ev, hF u hu ((b - (h u - 1) : ℝ) : EReal)
        (show ((b - (h u - 1) : ℝ) : EReal) < F u from hFu ▸ EReal.coe_lt_top _)] with
        y hyh hyF
      by_cases hy : y ∈ S
      · simp only [hy, ↓reduceIte]
        have hsum : (b : EReal) ≤ F y + (h y : EReal) := by
          rw [show (b : EReal) = ((b - (h u - 1) : ℝ) : EReal) + ((h u - 1 : ℝ) : EReal) by
            rw [← EReal.coe_add]; congr 1; ring]
          exact add_le_add hyF.le (EReal.coe_le_coe_iff.2 (hyh hy).le)
        exact hab.trans_le hsum
      · simp only [hy, ↓reduceIte]; exact hab.trans (EReal.coe_lt_top b)
    · let ru : ℝ := (F u).toReal
      have hFu_eq : F u = (ru : EReal) := (EReal.coe_toReal hFu (hF_bot u hu)).symm
      rw [hFu_eq, ← EReal.coe_add] at ha
      obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < ru + h u := by
        cases a using EReal.rec with
        | bot => exact ⟨ru + h u - 1, EReal.bot_lt_coe _, by linarith⟩
        | top => exact False.elim (not_top_lt ha)
        | coe a₀ =>
          change (a₀ : EReal) < ((ru + h u : ℝ) : EReal) at ha
          rw [EReal.coe_lt_coe_iff] at ha
          exact ⟨(a₀ + (ru + h u)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
      let τ : ℝ := (ru + h u - b) / 2
      have hτ : 0 < τ := by dsimp [τ]; linarith
      have hh_ev : ∀ᶠ y in 𝓝 u, y ∈ S → h u - τ < h y :=
        eventually_nhdsWithin_iff.1 ((hh u hu).eventually (Ioi_mem_nhds (sub_lt_self (h u) hτ)))
      filter_upwards [hh_ev, hF u hu ((ru - τ : ℝ) : EReal)
        (show ((ru - τ : ℝ) : EReal) < F u by
          rw [hFu_eq, EReal.coe_lt_coe_iff]; linarith)] with y hyh hyF
      by_cases hy : y ∈ S
      · simp only [hy, ↓reduceIte]
        have hsum : (b : EReal) ≤ F y + (h y : EReal) := by
          rw [show (b : EReal) = ((ru - τ : ℝ) : EReal) + ((h u - τ : ℝ) : EReal) by
            rw [← EReal.coe_add]; congr 1; dsimp [τ]; ring]
          exact add_le_add hyF.le (EReal.coe_le_coe_iff.2 (hyh hy).le)
        exact hab.trans_le hsum
      · simp only [hy, ↓reduceIte]; exact hab.trans (EReal.coe_lt_top b)
  · filter_upwards [hs.isOpen_compl.mem_nhds hu] with y hy
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hu] at ha
    rwa [ite_eq_right_iff.2 fun h ↦ absurd h hy]

private lemma ereal_ne_top_of_add_ne_top {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (h : a + b ≠ ⊤) : a ≠ ⊤ ∧ b ≠ ⊤ := by
  cases a using EReal.rec <;> cases b using EReal.rec <;> simp_all

private lemma exists_mem_frechetSubdiff_add_zero_of_isAsplundSpace_nhds
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {g₁ f₂ : X → EReal} {x : X} {ε : ℝ}
    (hg₁_bot : ∀ y, g₁ y ≠ ⊥) (hf₂_bot : ∀ y, f₂ y ≠ ⊥)
    (hg₁_lsc : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt g₁ y)
    (hf₂_lip : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, (∀ y ∈ s, f₂ y ≠ ⊤) ∧
      LipschitzOnWith K (fun y ↦ (f₂ y).toReal) s)
    (h0 : (0 : StrongDual ℝ X) ∈ frechetSubdiff (g₁ + f₂) x) (hε : 0 < ε) :
    ∃ (x₁ x₂ : X) (z₁Star z₂Star : StrongDual ℝ X),
      g₁ x₁ ≠ ⊤ ∧ f₂ x₂ ≠ ⊤ ∧
      z₁Star ∈ frechetSubdiff g₁ x₁ ∧ z₂Star ∈ frechetSubdiff f₂ x₂ ∧
      ‖x₁ - x‖ < ε ∧ ‖x₂ - x‖ < ε ∧
      |(g₁ x₁).toReal - (g₁ x).toReal| < ε ∧ |(f₂ x₂).toReal - (f₂ x).toReal| < ε ∧
      ‖z₁Star + z₂Star‖ < ε := by
  classical
  obtain ⟨hg₁_top, hf₂_top⟩ :=
    ereal_ne_top_of_add_ne_top (hg₁_bot x) (hf₂_bot x) (mem_frechetSubdiff_iff.1 h0).2.1
  let r₁_val : ℝ := (g₁ x).toReal; let r₂_val : ℝ := (f₂ x).toReal
  have hg₁_x : g₁ x = (r₁_val : EReal) := (EReal.coe_toReal hg₁_top (hg₁_bot x)).symm
  have hf₂_x : f₂ x = (r₂_val : EReal) := (EReal.coe_toReal hf₂_top (hf₂_bot x)).symm
  have hsum_tr : ((g₁ + f₂) x).toReal = r₁_val + r₂_val := by
    change (g₁ x + f₂ x).toReal = _; rw [hg₁_x, hf₂_x, ← EReal.coe_add, EReal.toReal_coe]
  obtain ⟨K, s, hs, hs_top, hLip⟩ := hf₂_lip
  let L : ℝ := (K : ℝ) + 1; have hL_pos : 0 < L := by dsimp [L]; positivity
  obtain ⟨r_s, hr_s, hball_s⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨r_lsc, hr_lsc, hball_lsc⟩ := Metric.eventually_nhds_iff.1 hg₁_lsc
  have hlsc_x : LowerSemicontinuousAt g₁ x := hball_lsc (dist_self x ▸ hr_lsc)
  obtain ⟨r_lb, hr_lb, hball_lb⟩ := Metric.eventually_nhds_iff.1 <|
    hlsc_x ((r₁_val - min (ε / 4) 1 : ℝ) : EReal)
      (show ((r₁_val - min (ε / 4) 1 : ℝ) : EReal) < g₁ x by
        rw [hg₁_x, EReal.coe_lt_coe_iff]; linarith [lt_min (show 0 < ε / 4 by positivity)
          zero_lt_one])
  let r₀ : ℝ := min (min (r_s / 2) (min (r_lsc / 2) (r_lb / 2))) (min (ε / 4) ((ε / 8) / L))
  have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (div_pos (by positivity) hL_pos))
  have hB₀_s : Metric.closedBall x r₀ ⊆ s := fun y hy ↦ hball_s <|
    lt_of_le_of_lt hy <| ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_s)
  have hB₀_lsc : ∀ y ∈ Metric.closedBall x r₀, LowerSemicontinuousAt g₁ y := fun y hy ↦
    hball_lsc <| lt_of_le_of_lt hy <|
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt
        (half_lt_self hr_lsc)
  have hB₀_lb : ∀ y ∈ Metric.closedBall x r₀,
      ((r₁_val - min (ε / 4) 1 : ℝ) : EReal) < g₁ y := fun y hy ↦
    hball_lb <| lt_of_le_of_lt hy <|
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
        (half_lt_self hr_lb)
  have hr₀_eps : r₀ < ε / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hLr₀_eps : L * r₀ < ε / 4 := by
    have h1 : r₀ ≤ (ε / 8) / L := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : L * r₀ ≤ ε / 8 := (mul_le_mul_of_nonneg_left h1 hL_pos.le).trans_eq
      (mul_div_cancel₀ _ hL_pos.ne')
    linarith
  have hf₂_lip_B₀ : ∀ u ∈ Metric.closedBall x r₀, ∀ v ∈ Metric.closedBall x r₀,
      |(f₂ u).toReal - (f₂ v).toReal| ≤ L * ‖u - v‖ := fun u hu v hv ↦ by
    have hd := hLip.dist_le_mul u (hB₀_s hu) v (hB₀_s hv)
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  let S₁ : Set (X × ℝ) := {p | g₁ p.1 ≤ (p.2 : EReal)}
  let S₂ : Set (X × ℝ) := {p | f₂ p.1 ≤ (-p.2 : EReal)}
  let W₀ : Submodule ℝ (X × ℝ) :=
    Submodule.span ℝ ({(x, (0 : ℝ)), ((0 : X), (1 : ℝ))} : Set (X × ℝ))
  have : FiniteDimensional ℝ W₀ :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
  obtain ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv, hext⟩ :=
    exists_separable_frechetNormalCone_two_set_extension_invariant (isAsplundSpace_prod_real hX)
      (S₁ := S₁) (S₂ := S₂)
      ⟨(x, r₁_val), show g₁ x ≤ (r₁_val : EReal) by rw [hg₁_x]⟩
      ⟨(x, -r₂_val), show f₂ x ≤ (-(-r₂_val) : EReal) by rw [neg_neg, hf₂_x]⟩
      W₀ ((ContinuousLinearMap.inl ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ X ℝ))
  have he2_W : ((0 : X), (1 : ℝ)) ∈ W :=
    hW₀_le (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hx_Y : x ∈ W.comap (LinearMap.inl ℝ X ℝ) :=
    hW₀_le (Submodule.subset_span (Set.mem_insert _ _))
  let Y : Submodule ℝ X := W.comap (LinearMap.inl ℝ X ℝ)
  have hmem_W_iff : ∀ (u : X) (t : ℝ), (u, t) ∈ W ↔ u ∈ Y := fun u t ↦
    ⟨fun h ↦ hP_inv (u, t) h, fun hu ↦ by
      rw [show (u, t) = (u, (0 : ℝ)) + t • ((0 : X), (1 : ℝ)) by ext <;> simp]
      exact W.add_mem hu (W.smul_mem t he2_W)⟩
  have : CompleteSpace Y :=
    (hW_closed.preimage (ContinuousLinearMap.inl ℝ X ℝ).continuous).completeSpace_coe
  have hY_sep : TopologicalSpace.SeparableSpace Y :=
    (show Function.Surjective
        (fun w : W ↦ (⟨w.1.1, (hmem_W_iff w.1.1 w.1.2).1 w.2⟩ : Y)) from
      fun y ↦ ⟨⟨(y.1, 0), (hmem_W_iff y.1 0).2 y.2⟩, rfl⟩).denseRange.separableSpace
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := hX Y hY_sep
  let eWY : (Y × ℝ) ≃ₗᵢ[ℝ] W :=
    { toLinearEquiv :=
        { toFun := fun p ↦ ⟨(p.1.1, p.2), (hmem_W_iff p.1.1 p.2).2 p.1.2⟩
          invFun := fun w ↦ (⟨w.1.1, (hmem_W_iff w.1.1 w.1.2).1 w.2⟩, w.1.2)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      norm_map' := fun _ ↦ rfl }
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hN_equiv, hN_zero, hN_smul, hN_add, _, hN_diff⟩ :=
    exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual (Y := Y)
  have hN_nn : ∀ y : Y, 0 ≤ N y := fun y ↦ (mul_nonneg hc₁.le (norm_nonneg y)).trans (hN_equiv y).1
  have hN_cont := continuous_of_norm_equiv_fs hc₂ (fun y ↦ (hN_equiv y).2) hN_smul hN_add
  obtain ⟨hNP_equiv, hNP_zero, hNP_neg, hNP_add, hNP_diff⟩ :=
    prodTwoNorm_props hc₁ hc₂ hN_equiv hN_zero hN_smul hN_add hN_diff
  let C_BP : ℝ := 256 * c₂ / (3 * c₁) + 1; have hC_BP_pos : 0 < C_BP := by dsimp [C_BP]; positivity
  let η₀ : ℝ := (ε / 16) / C_BP; have hη₀_pos : 0 < η₀ := div_pos (by positivity) hC_BP_pos
  obtain ⟨δ_sub, hδ_sub, hball_sub⟩ := (mem_frechetSubdiff_iff_exists_pos.1 h0).2.2 η₀ hη₀_pos
  let r : ℝ := min (r₀ / 2) (δ_sub / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_r₀ : r ≤ r₀ := (min_le_left _ _).trans (half_lt_self hr₀).le
  have hr_sub : r < δ_sub := (min_le_right _ _).trans_lt (half_lt_self hδ_sub)
  let xY : Y := ⟨x, hx_Y⟩; let BY : Set Y := Metric.closedBall xY r
  have hBY_B₀ : ∀ u ∈ BY, u.1 ∈ Metric.closedBall x r₀ := fun u hu ↦
    Metric.closedBall_subset_closedBall hr_r₀ hu
  let M : ℝ := L ^ 2 / (2 * c₁ ^ 2 * η₀ * r) + 1; have hM_pos : 0 < M := by dsimp [M]; positivity
  have hquad : ∀ t : ℝ, -(η₀ * r) ≤ (M / 2) * t ^ 2 - (L / c₁) * t := fun t ↦ by
    have hden : 0 < 2 * c₁ ^ 2 * η₀ * r := by positivity
    have hM_lb : L ^ 2 ≤ M * (2 * c₁ ^ 2 * η₀ * r) :=
      (div_le_iff₀ hden).1 (by dsimp [M]; linarith)
    have hmul : 0 ≤ M * (2 * c₁ ^ 2 * η₀ * r) + (c₁ * M * t - L) ^ 2 - L ^ 2 := by
      linarith [sq_nonneg (c₁ * M * t - L)]
    have hexp : M * (2 * c₁ ^ 2 * η₀ * r) + (c₁ * M * t - L) ^ 2 - L ^ 2 =
        (2 * c₁ ^ 2 * M) * ((M / 2) * t ^ 2 - (L / c₁) * t + η₀ * r) := by
      field_simp [hc₁.ne', hM_pos.ne']; ring
    rw [hexp] at hmul
    linarith [nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 2 * c₁ ^ 2 * M)]
  let hPen : Y × Y → ℝ := fun z ↦ (f₂ z.2.1).toReal + (M / 2) * (N (z.1 - z.2)) ^ 2
  let Φ : Y × Y → EReal := fun z ↦ if z ∈ BY ×ˢ BY then g₁ z.1.1 + (hPen z : EReal) else ⊤
  have hhPen_cont : ContinuousOn hPen (BY ×ˢ BY) :=
    (hLip.continuousOn.comp (continuous_subtype_val.comp continuous_snd).continuousOn
      fun z hz ↦ hB₀_s (hBY_B₀ z.2 (Set.mem_prod.1 hz).2)).add
      (continuous_const.mul ((hN_cont.comp (continuous_fst.sub continuous_snd)).pow 2)).continuousOn
  have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedSet_add_contOn
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    (fun z _ ↦ hg₁_bot z.1.1)
    (fun z hz a ha ↦ by
      have hz1 : z.1 ∈ BY := (Set.mem_prod.1 hz).1
      exact ((continuous_subtype_val.comp continuous_fst).continuousAt).preimage_mem_nhds
        (hB₀_lsc z.1.1 (hBY_B₀ z.1 hz1) a ha))
    hhPen_cont
  have hΦ_lb : ∀ z : Y × Y, ((r₁_val - 1 + (r₂_val - L * r₀) : ℝ) : EReal) ≤ Φ z := fun z ↦ by
    by_cases hz : z ∈ BY ×ˢ BY
    · simp only [Φ, hz, ↓reduceIte]
      have hg_lb : ((r₁_val - 1 : ℝ) : EReal) ≤ g₁ z.1.1 :=
        (EReal.coe_le_coe_iff.2 (by linarith [min_le_right (ε / 4) 1])).trans
          (hB₀_lb z.1.1 (hBY_B₀ z.1 hz.1)).le
      have hf_lb : r₂_val - L * r₀ ≤ hPen z := by
        have hlip := (abs_le.1 (hf₂_lip_B₀ z.2.1 (hBY_B₀ z.2 hz.2) x
          (Metric.mem_closedBall_self hr₀.le))).1
        have hnr : ‖z.2.1 - x‖ ≤ r₀ := by simpa [dist_eq_norm] using hBY_B₀ z.2 hz.2
        dsimp [hPen]; nlinarith [mul_le_mul_of_nonneg_left hnr hL_pos.le, sq_nonneg (N (z.1 - z.2))]
      rw [EReal.coe_add]; exact add_le_add hg_lb (EReal.coe_le_coe_iff.2 hf_lb)
    · simp only [Φ, hz, ↓reduceIte]; exact le_top
  let z₀ : Y × Y := (xY, xY)
  have hΦ_z₀ : Φ z₀ = ((r₁_val + r₂_val : ℝ) : EReal) := by
    have hz₀ : z₀ ∈ BY ×ˢ BY := ⟨Metric.mem_closedBall_self hr_pos.le,
      Metric.mem_closedBall_self hr_pos.le⟩
    simp only [Φ, hz₀, ↓reduceIte, z₀, hPen, sub_self, hN_zero]
    have hx_eq : xY.1 = x := rfl
    rw [hx_eq, hg₁_x, ← EReal.coe_add]; congr 1; dsimp [r₂_val]; ring
  have hΦ_approx : ∀ z : Y × Y, Φ z₀ ≤ Φ z + ((2 * η₀ * r : ℝ) : EReal) := fun z ↦ by
    by_cases hz : z ∈ BY ×ˢ BY
    · simp only [Φ, hz, ↓reduceIte]
      rcases eq_or_ne (g₁ z.1.1) ⊤ with hgt | hgt
      · rw [hgt, EReal.top_add_coe, EReal.top_add_coe]; exact le_top
      · have hnr1 : ‖z.1.1 - x‖ ≤ r := by
          have hz1 : z.1 ∈ BY := (Set.mem_prod.1 hz).1
          simpa [BY, Metric.mem_closedBall, dist_eq_norm, xY] using hz1
        have h_sub := hball_sub z.1.1 (lt_of_le_of_lt hnr1 hr_sub)
        simp only [zero_apply, add_zero, hsum_tr] at h_sub
        have hf₂_z1_top : f₂ z.1.1 ≠ ⊤ := hs_top z.1.1 (hB₀_s (hBY_B₀ z.1 hz.1))
        have hg_eq : g₁ z.1.1 = (((g₁ z.1.1).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hgt (hg₁_bot _)).symm
        have hf1_eq : f₂ z.1.1 = (((f₂ z.1.1).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hf₂_z1_top (hf₂_bot _)).symm
        change _ ≤ g₁ z.1.1 + f₂ z.1.1 at h_sub
        rw [hg_eq, hf1_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_sub
        have hlip12 : (f₂ z.1.1).toReal - (f₂ z.2.1).toReal ≤ (L / c₁) * N (z.1 - z.2) := by
          have h1 := (le_abs_self _).trans
            (hf₂_lip_B₀ z.1.1 (hBY_B₀ z.1 hz.1) z.2.1 (hBY_B₀ z.2 hz.2))
          have h2 : ‖z.1.1 - z.2.1‖ ≤ N (z.1 - z.2) / c₁ :=
            (le_div_iff₀' hc₁).2 (hN_equiv (z.1 - z.2)).1
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 hL_pos.le).trans_eq (by ring))
        have hq := hquad (N (z.1 - z.2))
        have hcoe : ((r₁_val + r₂_val : ℝ) : EReal) ≤
            g₁ z.1.1 + (hPen z : EReal) + ((2 * η₀ * r : ℝ) : EReal) := by
          rw [hg_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          dsimp [hPen]; linarith [mul_le_mul_of_nonneg_left hnr1 hη₀_pos.le]
        rw [← hΦ_z₀] at hcoe
        change Φ z₀ ≤ g₁ z.1.1 + (hPen z : EReal) + ((2 * η₀ * r : ℝ) : EReal)
        exact hcoe
    · simp only [Φ, hz, ↓reduceIte, EReal.top_add_coe]; exact le_top
  obtain ⟨yBar, ψ, gBP, hNP_yBar, hψ_nn, hΦ_yBar, hmin_yBar, hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_min hc₁ (by positivity : 0 < 2 * c₂) hNP_equiv hNP_zero hNP_neg
      hNP_add hNP_diff hΦ_lsc ⟨_, hΦ_lb⟩ (by positivity : 0 < 2 * η₀ * r)
      (by positivity : 0 < c₁ * (r / 2)) (by rw [hΦ_z₀]; exact EReal.coe_ne_top _) hΦ_approx
  have hyBar_mem : yBar ∈ BY ×ˢ BY := by
    by_contra hnot
    have h1 := hΦ_yBar; simp only [Φ, hnot, ↓reduceIte, EReal.top_add_coe, hΦ_z₀] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  let y₁ : Y := yBar.1; let y₂ : Y := yBar.2
  have hyBar_norm : ‖yBar - z₀‖ ≤ r / 2 :=
    (mul_le_mul_iff_right₀ hc₁).1 ((hNP_equiv (yBar - z₀)).1.trans hNP_yBar)
  have hy₁_ball : y₁ ∈ Metric.ball xY r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((norm_fst_le (yBar - z₀)).trans hyBar_norm).trans_lt (half_lt_self hr_pos)
  have hy₂_ball : y₂ ∈ Metric.ball xY r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((norm_snd_le (yBar - z₀)).trans hyBar_norm).trans_lt (half_lt_self hr_pos)
  have hgBP_lt : ‖gBP‖ < ε / 8 := by
    have hsimp : (32 * (2 * c₂) * (2 * η₀ * r)) / (3 * (c₁ * (r / 2))) =
        (256 * c₂ / (3 * c₁)) * η₀ := by field_simp [hc₁.ne', hr_pos.ne']; ring
    have hlt1 : (256 * c₂ / (3 * c₁)) * η₀ < C_BP * η₀ :=
      mul_lt_mul_of_pos_right (by dsimp [C_BP]; linarith) hη₀_pos
    have heq2 : C_BP * η₀ = ε / 16 := mul_div_cancel₀ _ hC_BP_pos.ne'
    linarith [hgBP_norm.trans_eq hsimp]
  have hg₁_y₁_top : g₁ y₁.1 ≠ ⊤ := by
    intro ht
    have h1 := hΦ_yBar
    simp only [Φ, hyBar_mem, ↓reduceIte, y₁, ht, EReal.top_add_coe, hΦ_z₀] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  have hf₂_y₂_top : f₂ y₂.1 ≠ ⊤ := hs_top y₂.1 (hB₀_s (hBY_B₀ y₂ hyBar_mem.2))
  have hf₂_y₂_diff : |(f₂ y₂.1).toReal - r₂_val| < ε / 4 :=
    (hf₂_lip_B₀ y₂.1 (hBY_B₀ y₂ hyBar_mem.2) x (Metric.mem_closedBall_self hr₀.le)).trans_lt <|
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hBY_B₀ y₂ hyBar_mem.2)
        hL_pos.le).trans_lt hLr₀_eps
  have hg₁_y₁_diff : |(g₁ y₁.1).toReal - r₁_val| < ε := by
    have h1 := hΦ_yBar
    have hg_eq : g₁ y₁.1 = (((g₁ y₁.1).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hg₁_y₁_top (hg₁_bot _)).symm
    simp only [Φ, hyBar_mem, ↓reduceIte, hΦ_z₀] at h1
    change g₁ y₁.1 + (hPen (y₁, y₂) : EReal) + (ψ yBar : EReal) ≤ _ at h1
    rw [hg_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have hup : (g₁ y₁.1).toReal - r₁_val < ε / 4 := by
      dsimp [hPen] at h1
      linarith [(abs_lt.1 hf₂_y₂_diff).1, mul_nonneg hM_pos.le (sq_nonneg (N (y₁ - y₂))), hψ_nn]
    have hlo_e := hB₀_lb y₁.1 (hBY_B₀ y₁ hyBar_mem.1)
    rw [hg_eq, EReal.coe_lt_coe_iff] at hlo_e; rw [abs_lt]
    exact ⟨by linarith [min_le_left (ε / 4) 1], by linarith⟩
  let LN : StrongDual ℝ Y := fderiv ℝ (fun z : Y ↦ (N z) ^ 2) (y₁ - y₂)
  let p' : StrongDual ℝ Y := (M / 2) • LN
  let gBP₁ : StrongDual ℝ Y := gBP.comp (ContinuousLinearMap.inl ℝ Y Y)
  let gBP₂ : StrongDual ℝ Y := gBP.comp (ContinuousLinearMap.inr ℝ Y Y)
  have hgBP₁_le : ‖gBP₁‖ ≤ ‖gBP‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg gBP)
    fun u ↦ by simpa [gBP₁, Prod.norm_def] using gBP.le_opNorm (u, (0 : Y))
  have hgBP₂_le : ‖gBP₂‖ ≤ ‖gBP‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg gBP)
    fun v ↦ by simpa [gBP₂, Prod.norm_def] using gBP.le_opNorm ((0 : Y), v)
  let φ₁ : Y → ℝ := fun u ↦ (f₂ y₂.1).toReal + (M / 2) * (N (u - y₂)) ^ 2 + ψ (u, y₂)
  have hφ₁_deriv : HasFDerivAt φ₁ (p' + gBP₁) y₁ := by
    have hq : HasFDerivAt (fun u : Y ↦ (M / 2) * (N (u - y₂)) ^ 2) p' y₁ := by
      simpa [p', LN, ContinuousLinearMap.comp_id] using
        ((hN_diff (y₁ - y₂)).hasFDerivAt.comp y₁ ((hasFDerivAt_id y₁).sub_const y₂)).const_mul
          (M / 2)
    have hinl : HasFDerivAt (fun u : Y ↦ (u, y₂)) (ContinuousLinearMap.inl ℝ Y Y) y₁ := by
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
        ((ContinuousLinearMap.inl ℝ Y Y).hasFDerivAt (x := y₁)).add_const ((0 : Y), y₂)
    have hsum := ((hasFDerivAt_const (f₂ y₂.1).toReal y₁).add hq).add (hψ_deriv.comp y₁ hinl)
    have hdrv : (0 : StrongDual ℝ Y) + p' + gBP.comp (ContinuousLinearMap.inl ℝ Y Y) =
        p' + gBP₁ := by rw [zero_add]
    rw [hdrv] at hsum; exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hmin₁ : IsLocalMin (fun u : Y ↦ g₁ u.1 + (φ₁ u : EReal)) y₁ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy₁_ball] with u hu
    have hm := hmin_yBar (u, y₂)
    have hmem_u : (u, y₂) ∈ BY ×ˢ BY := ⟨Metric.ball_subset_closedBall hu, hyBar_mem.2⟩
    simp only [Φ, hyBar_mem, hmem_u, ↓reduceIte] at hm
    have hrw : ∀ w : Y, g₁ w.1 + (hPen (w, y₂) : EReal) + (ψ (w, y₂) : EReal) =
        g₁ w.1 + (φ₁ w : EReal) := fun w ↦ by
      rw [add_assoc, ← EReal.coe_add]
    change g₁ y₁.1 + (φ₁ y₁ : EReal) ≤ g₁ u.1 + (φ₁ u : EReal)
    have hyb : yBar = (y₁, y₂) := Prod.ext rfl rfl
    rw [hyb] at hm; rw [← hrw y₁, ← hrw u]; exact hm
  let u₁Star : StrongDual ℝ Y := -(p' + gBP₁)
  have hu₁_sub : u₁Star ∈ frechetSubdiff (fun u : Y ↦ g₁ u.1) y₁ := by
    have h0_sub := zero_mem_frechetSubdiff_of_isLocalMin
      (by simp [hg₁_bot y₁.1]) (by simp [hg₁_y₁_top]) hmin₁
    simpa [u₁Star] using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hφ₁_deriv).1 h0_sub
  let φ₂ : Y → ℝ := fun v ↦ (g₁ y₁.1).toReal + (M / 2) * (N (y₁ - v)) ^ 2 + ψ (y₁, v)
  have hφ₂_deriv : HasFDerivAt φ₂ (-p' + gBP₂) y₂ := by
    have hsub : HasFDerivAt (fun v : Y ↦ y₁ - v) (-ContinuousLinearMap.id ℝ Y) y₂ := by
      simpa [sub_eq_add_neg] using
        ((-ContinuousLinearMap.id ℝ Y).hasFDerivAt (x := y₂)).const_add y₁
    have hq : HasFDerivAt (fun v : Y ↦ (M / 2) * (N (y₁ - v)) ^ 2) (-p') y₂ := by
      simpa [p', LN, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, smul_neg] using
        ((hN_diff (y₁ - y₂)).hasFDerivAt.comp y₂ hsub).const_mul (M / 2)
    have hinr : HasFDerivAt (fun v : Y ↦ (y₁, v)) (ContinuousLinearMap.inr ℝ Y Y) y₂ := by
      simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
        ((ContinuousLinearMap.inr ℝ Y Y).hasFDerivAt (x := y₂)).const_add (y₁, (0 : Y))
    have hsum := ((hasFDerivAt_const (g₁ y₁.1).toReal y₂).add hq).add (hψ_deriv.comp y₂ hinr)
    have hdrv : (0 : StrongDual ℝ Y) + (-p') + gBP.comp (ContinuousLinearMap.inr ℝ Y Y) =
        -p' + gBP₂ := by rw [zero_add]
    rw [hdrv] at hsum; exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hmin₂ : IsLocalMin (fun v : Y ↦ f₂ v.1 + (φ₂ v : EReal)) y₂ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy₂_ball] with v hv
    have hm := hmin_yBar (y₁, v)
    have hmem_v : (y₁, v) ∈ BY ×ˢ BY := ⟨hyBar_mem.1, Metric.ball_subset_closedBall hv⟩
    simp only [Φ, hyBar_mem, hmem_v, ↓reduceIte] at hm
    have hg_eq : g₁ y₁.1 = (((g₁ y₁.1).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hg₁_y₁_top (hg₁_bot _)).symm
    have hrw : ∀ w ∈ BY, g₁ y₁.1 + (hPen (y₁, w) : EReal) + (ψ (y₁, w) : EReal) =
        f₂ w.1 + (φ₂ w : EReal) := fun w hw ↦ by
      have hfw : f₂ w.1 = (((f₂ w.1).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (hs_top w.1 (hB₀_s (hBY_B₀ w hw))) (hf₂_bot _)).symm
      rw [hg_eq, hfw, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
      congr 1; dsimp [hPen, φ₂]; ring
    rwa [hrw y₂ hyBar_mem.2, hrw v (Metric.ball_subset_closedBall hv)] at hm
  let u₂Star : StrongDual ℝ Y := p' - gBP₂
  have hu₂_sub : u₂Star ∈ frechetSubdiff (fun v : Y ↦ f₂ v.1) y₂ := by
    have h0_sub := zero_mem_frechetSubdiff_of_isLocalMin
      (by simp [hf₂_bot y₂.1]) (by simp [hf₂_y₂_top]) hmin₂
    have heq : (0 : StrongDual ℝ Y) - (-p' + gBP₂) = u₂Star := by dsimp [u₂Star]; abel
    exact heq ▸ (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hφ₂_deriv).1 h0_sub
  let eCLM := eWY.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let w₁Star : StrongDual ℝ W := (pairDual u₁Star (-1)).comp eCLM
  let w₂Star : StrongDual ℝ W := (pairDual u₂Star 1).comp eCLM
  have hw₁_cone : w₁Star ∈ frechetNormalCone (Subtype.val ⁻¹' S₁)
      (eWY (y₁, (g₁ y₁.1).toReal)) := by
    have h1 := (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
      (f := fun u : Y ↦ g₁ u.1) (EReal.coe_toReal hg₁_y₁_top (hg₁_bot _)).symm).1 hu₁_sub
    rw [← pairDual_neg_one_eq_epigraphLinear] at h1
    have hpre : eWY ⁻¹' (Subtype.val ⁻¹' S₁) =
        {p : Y × ℝ | g₁ p.1.1 ≤ (p.2 : EReal)} := rfl
    rw [← hpre] at h1
    exact frechetNormalCone_iso_transfer eWY h1
  have hw₂_cone : w₂Star ∈ frechetNormalCone (Subtype.val ⁻¹' S₂)
      (eWY (y₂, -(f₂ y₂.1).toReal)) := by
    have h1 := (pairDual_one_mem_frechetNormalCone_reflected_iff
      (f := fun v : Y ↦ f₂ v.1) (EReal.coe_toReal hf₂_y₂_top (hf₂_bot _)).symm).2 hu₂_sub
    have hpre : eWY ⁻¹' (Subtype.val ⁻¹' S₂) =
        {p : Y × ℝ | f₂ p.1.1 ≤ (-p.2 : EReal)} := rfl
    rw [← hpre] at h1
    exact frechetNormalCone_iso_transfer eWY h1
  have hw_sum_lt : ‖w₁Star + w₂Star‖ < ε / 4 := by
    have hsum_eq : w₁Star + w₂Star = (pairDual (u₁Star + u₂Star) 0).comp eCLM :=
      ContinuousLinearMap.ext fun w ↦ by simp [w₁Star, w₂Star, pairDual_apply]; ring
    have hiso : ‖w₁Star + w₂Star‖ ≤ ‖pairDual (u₁Star + u₂Star) 0‖ := by
      rw [hsum_eq]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      simpa [eCLM] using (pairDual (u₁Star + u₂Star) 0).le_opNorm (eWY.symm w)
    have hcancel : u₁Star + u₂Star = -(gBP₁ + gBP₂) := by dsimp [u₁Star, u₂Star]; abel
    have hu_norm : ‖u₁Star + u₂Star‖ ≤ 2 * ‖gBP‖ := by
      rw [hcancel, norm_neg]; exact (norm_add_le gBP₁ gBP₂).trans (by linarith)
    linarith [hiso.trans ((norm_pairDual_zero_le _).trans hu_norm)]
  obtain ⟨Z₁Star, Z₂Star, hZ₁_ext, hZ₂_ext, _, _, hZ_sum_norm, hZ₁_cone, hZ₂_cone⟩ :=
    hext (eWY (y₁, (g₁ y₁.1).toReal)) (eWY (y₂, -(f₂ y₂.1).toReal)) w₁Star w₂Star (ε / 4)
      (by positivity) hw₁_cone hw₂_cone
  let z₁Star : StrongDual ℝ X := Z₁Star.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let z₂Star : StrongDual ℝ X := Z₂Star.comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hZ₁_snd : Z₁Star (0, 1) = -1 := by
    have h := hZ₁_ext ⟨(0, 1), he2_W⟩
    have he0 : eWY.symm ⟨(0, 1), he2_W⟩ = (0, 1) := by ext <;> rfl
    change Z₁Star (0, 1) = pairDual u₁Star (-1) (eWY.symm ⟨(0, 1), he2_W⟩) at h
    rw [he0, pairDual_apply] at h; simpa using h
  have hZ₂_snd : Z₂Star (0, 1) = 1 := by
    have h := hZ₂_ext ⟨(0, 1), he2_W⟩
    have he0 : eWY.symm ⟨(0, 1), he2_W⟩ = (0, 1) := by ext <;> rfl
    change Z₂Star (0, 1) = pairDual u₂Star 1 (eWY.symm ⟨(0, 1), he2_W⟩) at h
    rw [he0, pairDual_apply] at h; simpa using h
  have hZ₁_eq : Z₁Star = epigraphLinear z₁Star := by
    rw [← pairDual_neg_one_eq_epigraphLinear, ← hZ₁_snd]; exact (pairDual_eq_self Z₁Star).symm
  have hZ₂_eq : Z₂Star = pairDual z₂Star 1 := by
    rw [← hZ₂_snd]; exact (pairDual_eq_self Z₂Star).symm
  have hz₁_sub : z₁Star ∈ frechetSubdiff g₁ y₁.1 :=
    (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
      (EReal.coe_toReal hg₁_y₁_top (hg₁_bot _)).symm).2 (hZ₁_eq ▸ hZ₁_cone)
  have hz₂_sub : z₂Star ∈ frechetSubdiff f₂ y₂.1 :=
    (pairDual_one_mem_frechetNormalCone_reflected_iff
      (EReal.coe_toReal hf₂_y₂_top (hf₂_bot _)).symm).1 (hZ₂_eq ▸ hZ₂_cone)
  have hz_sum_lt : ‖z₁Star + z₂Star‖ < ε := by
    have hle : ‖z₁Star + z₂Star‖ ≤ ‖Z₁Star + Z₂Star‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
        simpa [z₁Star, z₂Star, Prod.norm_def] using (Z₁Star + Z₂Star).le_opNorm (u, (0 : ℝ))
    linarith
  have hy₁_x_lt : ‖y₁.1 - x‖ < ε := by
    have h1 : ‖y₁ - xY‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy₁_ball
    change ‖y₁.1 - x‖ < r at h1; linarith
  have hy₂_x_lt : ‖y₂.1 - x‖ < ε := by
    have h1 : ‖y₂ - xY‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy₂_ball
    change ‖y₂.1 - x‖ < r at h1; linarith
  exact ⟨y₁.1, y₂.1, z₁Star, z₂Star, hg₁_y₁_top, hf₂_y₂_top, hz₁_sub, hz₂_sub,
    hy₁_x_lt, hy₂_x_lt, hg₁_y₁_diff, by linarith, hz_sum_lt⟩

/-- Local lower-semicontinuity form of Fabian's fuzzy sum rule for Fréchet subdifferentials in
Banach Asplund spaces: if `f₁` is lower semicontinuous near `x`, `f₂` is finite and Lipschitz near
`x`, and `xStar ∈ frechetSubdiff (f₁ + f₂) x`, then `xStar` decomposes within `ε` into nearby
Fréchet subgradients `x₁Star ∈ frechetSubdiff f₁ x₁` and `x₂Star ∈ frechetSubdiff f₂ x₂`. -/
theorem exists_mem_frechetSubdiff_add_of_isAsplundSpace_nhds
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f₁ f₂ : X → EReal} {x : X} {xStar : StrongDual ℝ X} {ε : ℝ}
    (hf₁_bot : ∀ y, f₁ y ≠ ⊥) (hf₂_bot : ∀ y, f₂ y ≠ ⊥)
    (hf₁_lsc : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f₁ y)
    (hf₂_lip : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, (∀ y ∈ s, f₂ y ≠ ⊤) ∧
      LipschitzOnWith K (fun y ↦ (f₂ y).toReal) s)
    (hxStar : xStar ∈ frechetSubdiff (f₁ + f₂) x) (hε : 0 < ε) :
    ∃ (x₁ x₂ : X) (x₁Star x₂Star : StrongDual ℝ X),
      f₁ x₁ ≠ ⊤ ∧ f₂ x₂ ≠ ⊤ ∧
      x₁Star ∈ frechetSubdiff f₁ x₁ ∧ x₂Star ∈ frechetSubdiff f₂ x₂ ∧
      ‖x₁ - x‖ < ε ∧ ‖x₂ - x‖ < ε ∧
      |(f₁ x₁).toReal - (f₁ x).toReal| < ε ∧ |(f₂ x₂).toReal - (f₂ x).toReal| < ε ∧
      ‖xStar - (x₁Star + x₂Star)‖ < ε := by
  let lin : X → ℝ := fun y ↦ xStar (y - x)
  have hlin_deriv : ∀ y : X, HasFDerivAt lin xStar y := fun y ↦ by
    have h0 := (xStar.hasFDerivAt (x := y - x)).comp y ((hasFDerivAt_id y).sub_const x)
    rwa [ContinuousLinearMap.comp_id] at h0
  let g₁ : X → EReal := fun y ↦ f₁ y + ((-lin y : ℝ) : EReal)
  have hg₁_bot : ∀ y, g₁ y ≠ ⊥ := fun y ↦ by
    dsimp [g₁]; cases h : f₁ y using EReal.rec with
    | bot => exact False.elim (hf₁_bot y h)
    | top => simp
    | coe r => change ((r : EReal) + ((-lin y : ℝ) : EReal)) ≠ ⊥; rw [← EReal.coe_add]; simp
  have hf₁_eq : ∀ y, f₁ y = g₁ y + (lin y : EReal) := fun y ↦ by
    dsimp [g₁]; cases h : f₁ y using EReal.rec with
    | bot => exact False.elim (hf₁_bot y h)
    | top => simp
    | coe r =>
      change (r : EReal) = ((r : EReal) + ((-lin y : ℝ) : EReal)) + (lin y : EReal)
      rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hsum_eq : f₁ + f₂ = fun y ↦ (g₁ + f₂) y + (lin y : EReal) := funext fun y ↦ by
    change f₁ y + f₂ y = g₁ y + f₂ y + (lin y : EReal); conv_lhs => rw [hf₁_eq y]
    cases hf₂y : f₂ y using EReal.rec with
    | bot => exact False.elim (hf₂_bot y hf₂y)
    | top =>
      cases hg₁y : g₁ y using EReal.rec with
      | bot => exact False.elim (hg₁_bot y hg₁y)
      | top => simp
      | coe r => rw [← EReal.coe_add]; simp
    | coe s =>
      cases hg₁y : g₁ y using EReal.rec with
      | bot => exact False.elim (hg₁_bot y hg₁y)
      | top => simp
      | coe r => simp only [← EReal.coe_add]; congr 1; ring
  have h0 : (0 : StrongDual ℝ X) ∈ frechetSubdiff (g₁ + f₂) x := by
    rw [hsum_eq] at hxStar
    simpa using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hlin_deriv x)).1 hxStar
  have hg₁_lsc : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt g₁ y := by
    have hneg_cont : Continuous fun y ↦ ((-lin y : ℝ) : EReal) := continuous_coe_real_ereal.comp
      (xStar.continuous.comp (continuous_id.sub continuous_const)).neg
    exact hf₁_lsc.mono fun y hy ↦ hy.add' hneg_cont.continuousAt.lowerSemicontinuousAt
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  let ε' : ℝ := min (ε / 2) ((ε / 2) / (‖xStar‖ + 1))
  have hε' : 0 < ε' := lt_min (half_pos hε) (div_pos (half_pos hε) (by positivity))
  obtain ⟨x₁, x₂, z₁Star, x₂Star, hg₁_top, hf₂_top, hz₁_sub, hx₂_sub, hx₁_dist, hx₂_dist,
    hg₁_val, hf₂_val, hz_sum⟩ :=
    exists_mem_frechetSubdiff_add_zero_of_isAsplundSpace_nhds hX hg₁_bot hf₂_bot hg₁_lsc
      hf₂_lip h0 hε'
  have hf₁_x₁_top : f₁ x₁ ≠ ⊤ := fun ht ↦ hg₁_top (by simp [g₁, ht])
  have hx₁_sub : z₁Star + xStar ∈ frechetSubdiff f₁ x₁ := by
    rw [funext hf₁_eq]
    exact (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hlin_deriv x₁)).2 (by simpa using hz₁_sub)
  have hg₁_x_eq : g₁ x = f₁ x := by simp [g₁, lin]
  have hf₁_x₁_tr : (f₁ x₁).toReal = (g₁ x₁).toReal + lin x₁ := by
    have h1 : g₁ x₁ = (((g₁ x₁).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hg₁_top (hg₁_bot x₁)).symm
    conv_lhs => rw [hf₁_eq x₁, h1, ← EReal.coe_add]
    rw [EReal.toReal_coe]
  have hlin_lt : |lin x₁| < ε / 2 := by
    have h1 : |lin x₁| ≤ ‖xStar‖ * ‖x₁ - x‖ := by
      simpa [lin, Real.norm_eq_abs] using xStar.le_opNorm (x₁ - x)
    have h2 : ‖x₁ - x‖ < (ε / 2) / (‖xStar‖ + 1) := hx₁_dist.trans_le (min_le_right _ _)
    have h3 : (‖xStar‖ + 1) * ‖x₁ - x‖ < ε / 2 := (lt_div_iff₀' (by positivity)).1 h2
    nlinarith [norm_nonneg (x₁ - x)]
  have hf₁_val : |(f₁ x₁).toReal - (f₁ x).toReal| < ε := by
    rw [hf₁_x₁_tr, ← hg₁_x_eq, show (g₁ x₁).toReal + lin x₁ - (g₁ x).toReal =
      ((g₁ x₁).toReal - (g₁ x).toReal) + lin x₁ by ring]
    have hlt := add_lt_add (hg₁_val.trans_le (min_le_left _ _)) hlin_lt
    rw [add_halves] at hlt; exact (abs_add_le _ _).trans_lt hlt
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨x₁, x₂, z₁Star + xStar, x₂Star, hf₁_x₁_top, hf₂_top, hx₁_sub, hx₂_sub,
    hx₁_dist.trans hε'_lt, hx₂_dist.trans hε'_lt, hf₁_val, hf₂_val.trans hε'_lt, ?_⟩
  rw [show xStar - ((z₁Star + xStar) + x₂Star) = -(z₁Star + x₂Star) by abel, norm_neg]
  exact hz_sum.trans hε'_lt

/-- Fabian's fuzzy sum rule for Fréchet subdifferentials in Banach Asplund spaces: if `f₁` is lower
semicontinuous, `f₂` is finite and Lipschitz around `x`, both avoid `⊥`, and
`xStar ∈ frechetSubdiff (f₁ + f₂) x`, then for every `ε > 0` there exist nearby `x₁`, `x₂` and
`x₁Star ∈ frechetSubdiff f₁ x₁`, `x₂Star ∈ frechetSubdiff f₂ x₂` with
`‖xStar - (x₁Star + x₂Star)‖ < ε`. -/
theorem exists_mem_frechetSubdiff_add_of_isAsplundSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f₁ f₂ : X → EReal} {x : X} {xStar : StrongDual ℝ X} {ε : ℝ}
    (hf₁_bot : ∀ y, f₁ y ≠ ⊥) (hf₂_bot : ∀ y, f₂ y ≠ ⊥)
    (hf₁_lsc : LowerSemicontinuous f₁)
    (hf₂_lip : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, (∀ y ∈ s, f₂ y ≠ ⊤) ∧
      LipschitzOnWith K (fun y ↦ (f₂ y).toReal) s)
    (hxStar : xStar ∈ frechetSubdiff (f₁ + f₂) x) (hε : 0 < ε) :
    ∃ (x₁ x₂ : X) (x₁Star x₂Star : StrongDual ℝ X),
      f₁ x₁ ≠ ⊤ ∧ f₂ x₂ ≠ ⊤ ∧
      x₁Star ∈ frechetSubdiff f₁ x₁ ∧ x₂Star ∈ frechetSubdiff f₂ x₂ ∧
      ‖x₁ - x‖ < ε ∧ ‖x₂ - x‖ < ε ∧
      |(f₁ x₁).toReal - (f₁ x).toReal| < ε ∧ |(f₂ x₂).toReal - (f₂ x).toReal| < ε ∧
      ‖xStar - (x₁Star + x₂Star)‖ < ε :=
  exists_mem_frechetSubdiff_add_of_isAsplundSpace_nhds hX hf₁_bot hf₂_bot
    (Eventually.of_forall fun y ↦ hf₁_lsc y) hf₂_lip hxStar hε

/-- Symmetric left-Lipschitz form of Fabian's fuzzy sum rule for Fréchet subdifferentials in Banach
Asplund spaces, where `f₁` is locally Lipschitz around `x` and `f₂` is lower semicontinuous. -/
theorem exists_mem_frechetSubdiff_add_of_isAsplundSpace_left
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f₁ f₂ : X → EReal} {x : X} {xStar : StrongDual ℝ X} {ε : ℝ}
    (hf₁_bot : ∀ y, f₁ y ≠ ⊥) (hf₂_bot : ∀ y, f₂ y ≠ ⊥)
    (hf₁_lip : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, (∀ y ∈ s, f₁ y ≠ ⊤) ∧
      LipschitzOnWith K (fun y ↦ (f₁ y).toReal) s)
    (hf₂_lsc : LowerSemicontinuous f₂)
    (hxStar : xStar ∈ frechetSubdiff (f₁ + f₂) x) (hε : 0 < ε) :
    ∃ (x₁ x₂ : X) (x₁Star x₂Star : StrongDual ℝ X),
      f₁ x₁ ≠ ⊤ ∧ f₂ x₂ ≠ ⊤ ∧
      x₁Star ∈ frechetSubdiff f₁ x₁ ∧ x₂Star ∈ frechetSubdiff f₂ x₂ ∧
      ‖x₁ - x‖ < ε ∧ ‖x₂ - x‖ < ε ∧
      |(f₁ x₁).toReal - (f₁ x).toReal| < ε ∧ |(f₂ x₂).toReal - (f₂ x).toReal| < ε ∧
      ‖xStar - (x₁Star + x₂Star)‖ < ε := by
  rw [add_comm f₁ f₂] at hxStar
  obtain ⟨x₂, x₁, x₂Star, x₁Star, hf₂_t, hf₁_t, hx₂_s, hx₁_s, hx₂_d, hx₁_d, hf₂_v, hf₁_v, hsum⟩ :=
    exists_mem_frechetSubdiff_add_of_isAsplundSpace hX hf₂_bot hf₁_bot hf₂_lsc hf₁_lip hxStar hε
  exact ⟨x₁, x₂, x₁Star, x₂Star, hf₁_t, hf₂_t, hx₁_s, hx₂_s, hx₁_d, hx₂_d, hf₁_v, hf₂_v,
    by rwa [add_comm x₁Star x₂Star]⟩

/-- Coerced real-Lipschitz specialization of Fabian's fuzzy sum rule: if `f₁ : X → EReal` is lower
semicontinuous avoiding `⊥` and `g₂ : X → ℝ` is `K`-Lipschitz on a neighborhood `s ∈ 𝓝 x`, then any
`xStar ∈ frechetSubdiff (fun y ↦ f₁ y + g₂ y) x` decomposes within `ε` into nearby Fréchet
subgradients of `f₁` and `g₂`. -/
theorem exists_mem_frechetSubdiff_add_coe_of_isAsplundSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f₁ : X → EReal} {g₂ : X → ℝ} {K : ℝ≥0} {s : Set X}
    {x : X} {xStar : StrongDual ℝ X} {ε : ℝ}
    (hf₁_bot : ∀ y, f₁ y ≠ ⊥) (hf₁_lsc : LowerSemicontinuous f₁)
    (hs : s ∈ 𝓝 x) (hLip : LipschitzOnWith K g₂ s)
    (hxStar : xStar ∈ frechetSubdiff (fun y ↦ f₁ y + (g₂ y : EReal)) x) (hε : 0 < ε) :
    ∃ (x₁ x₂ : X) (x₁Star x₂Star : StrongDual ℝ X),
      f₁ x₁ ≠ ⊤ ∧
      x₁Star ∈ frechetSubdiff f₁ x₁ ∧
      x₂Star ∈ frechetSubdiff (fun y ↦ (g₂ y : EReal)) x₂ ∧
      ‖x₁ - x‖ < ε ∧ ‖x₂ - x‖ < ε ∧
      |(f₁ x₁).toReal - (f₁ x).toReal| < ε ∧ |g₂ x₂ - g₂ x| < ε ∧
      ‖xStar - (x₁Star + x₂Star)‖ < ε := by
  obtain ⟨x₁, x₂, x₁Star, x₂Star, hf₁_t, _, hx₁_s, hx₂_s, hx₁_d, hx₂_d, hf₁_v, hg₂_v, hsum⟩ :=
    exists_mem_frechetSubdiff_add_of_isAsplundSpace hX hf₁_bot
      (fun _ ↦ EReal.coe_ne_bot _) hf₁_lsc
      ⟨K, s, hs, fun _ _ ↦ EReal.coe_ne_top _, by simpa using hLip⟩ hxStar hε
  exact ⟨x₁, x₂, x₁Star, x₂Star, hf₁_t, hx₁_s, hx₂_s, hx₁_d, hx₂_d, hf₁_v,
    by simpa using hg₂_v, hsum⟩

end FuzzySumRule

/-! ### Fréchet Subgradient Variational Principle, Graph Density, and Non-Vacuity -/

section SubgradientVariationalPrinciple

private lemma norm_le_of_mem_frechetSubdiff_lipschitzOnWith
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → ℝ} {K : ℝ≥0}
    {s : Set X} {x : X} {ξ : StrongDual ℝ X} (hs : s ∈ 𝓝 x) (hLip : LipschitzOnWith K g s)
    (hξ : ξ ∈ frechetSubdiff (fun z ↦ (g z : EReal)) x) : ‖ξ‖ ≤ (K : ℝ) := by
  refine opNorm_le_of_le_mul_norm K.coe_nonneg fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
      ((mem_frechetSubdiff_coe_iff.1 hξ) (τ / ‖v‖) (div_pos hτ hv_pos))
    let t : ℝ := min r₁ r₂ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos (lt_min hr₁ hr₂) (by positivity)
    have htv_norm : ‖t • v‖ < min r₁ r₂ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc (min r₁ r₂ / (2 * ‖v‖)) * ‖v‖ = min r₁ r₂ / 2 := by field_simp
        _ < min r₁ r₂ := half_lt_self (lt_min hr₁ hr₂)
    have hxs : x ∈ s := hb₁ (Metric.mem_ball_self hr₁)
    have hys : x + t • v ∈ s := hb₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact htv_norm.trans_le (min_le_left _ _))
    have hsub := hb₂ (y := x + t • v) (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact htv_norm.trans_le (min_le_right _ _))
    have hlip := (le_abs_self _).trans <| by
      simpa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] using hLip.dist_le_mul _ hys _ hxs
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hsub
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
    have hcomb : t * ξ v ≤ t * (((K : ℝ) + τ / ‖v‖) * ‖v‖) := by linarith
    have hdiv := (mul_le_mul_iff_right₀ ht_pos).1 hcomb
    rw [add_mul, div_mul_cancel₀ _ hv_pos.ne'] at hdiv; linarith

private lemma frechetSubdiff_congr_nhds {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {f₁ f₂ : X → EReal} {x : X} (h : f₁ =ᶠ[𝓝 x] f₂) :
    frechetSubdiff f₁ x = frechetSubdiff f₂ x := by
  have hx : f₁ x = f₂ x := h.eq_of_nhds
  ext ξ; simp only [mem_frechetSubdiff_iff, hx]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
    ⟨fun hev ↦ (hev.and h).mono fun y ⟨hy, heq⟩ ↦ heq ▸ hy,
     fun hev ↦ (hev.and h).mono fun y ⟨hy, heq⟩ ↦ heq.symm ▸ hy⟩

/-- Fréchet subgradient variational principle in Banach Asplund spaces: if `f : X → EReal` is lower
semicontinuous, bounded below, avoids `⊥`, and `x₀` is an `ε`-minimizer (`f x₀ ≤ f y + ε` for all
`y`), then for all `lam > 0` and `η > 0` there exist `u` within `lam + η` of `x₀` and
`ξ ∈ frechetSubdiff f u` with `(f u).toReal ≤ (f x₀).toReal + η` and `‖ξ‖ < ε / lam + η`. -/
theorem exists_mem_frechetSubdiff_of_isAsplundSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → EReal} {x₀ : X} {ε lam η : ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ y, f y ≠ ⊥)
    (hf_bdd : ∃ c : ℝ, ∀ y, (c : EReal) ≤ f y) (hx₀_top : f x₀ ≠ ⊤)
    (hε : 0 < ε) (hlam : 0 < lam) (hη : 0 < η)
    (hmin : ∀ y, f x₀ ≤ f y + (ε : EReal)) :
    ∃ (u : X) (ξ : StrongDual ℝ X),
      f u ≠ ⊤ ∧ ‖u - x₀‖ < lam + η ∧ (f u).toReal ≤ (f x₀).toReal + η ∧
      ξ ∈ frechetSubdiff f u ∧ ‖ξ‖ < ε / lam + η := by
  classical
  obtain ⟨c, hc⟩ := hf_bdd; let r₀ : ℝ := (f x₀).toReal
  have hfx₀ : f x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀_top (hf_bot x₀)).symm
  let M_ceil : ℝ := r₀ + 1
  let φ : X → ℝ := fun z ↦ if f z ≤ (M_ceil : EReal) then (f z).toReal else M_ceil
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro t
    by_cases ht : M_ceil ≤ t
    · convert isClosed_univ; ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ,
        iff_true, φ]
      split_ifs with hfz
      · have hf_t : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hfz
        have hle : (f z).toReal ≤ M_ceil := by
          rwa [← EReal.coe_toReal hf_t (hf_bot z), EReal.coe_le_coe_iff] at hfz
        exact hle.trans ht
      · exact ht
    · push Not at ht; convert hf_lsc.isClosed_preimage (t : EReal) using 1; ext z
      simp only [Set.mem_preimage, Set.mem_Iic, φ]
      split_ifs with hfz
      · have hf_t : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hfz
        conv_rhs => rw [← EReal.coe_toReal hf_t (hf_bot z)]
        exact EReal.coe_le_coe_iff.symm
      · exact ⟨fun h ↦ False.elim ((not_le.2 ht) h), fun h ↦
          False.elim (hfz (h.trans (EReal.coe_le_coe_iff.2 ht.le)))⟩
  have hφ_bdd : BddBelow (Set.range φ) := ⟨min c M_ceil, by
    rintro _ ⟨z, rfl⟩; dsimp [φ]; split_ifs with hfz
    · have hf_t : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hfz
      have hcz := hc z; rw [← EReal.coe_toReal hf_t (hf_bot z), EReal.coe_le_coe_iff] at hcz
      exact (min_le_left _ _).trans hcz
    · exact min_le_right _ _⟩
  have hφ_x₀ : φ x₀ = r₀ := by
    dsimp [φ]; rw [ite_eq_left_iff]; intro hnot
    exact False.elim (hnot (by rw [hfx₀, EReal.coe_le_coe_iff]; dsimp [M_ceil]; linarith))
  have hφ_eps : ∀ z : X, r₀ ≤ φ z + ε := fun z ↦ by
    dsimp [φ]; split_ifs with hfz
    · have hf_t : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hfz
      have hm := hmin z
      rw [hfx₀, ← EReal.coe_toReal hf_t (hf_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
      exact hm
    · dsimp [M_ceil]; linarith
  have hφ_le_f : ∀ z : X, (φ z : EReal) ≤ f z := fun z ↦ by
    dsimp [φ]; split_ifs with hfz
    · exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hfz) (hf_bot z) ▸ le_rfl
    · exact (not_le.1 hfz).le
  have hγ : 0 < ε / lam := div_pos hε hlam
  obtain ⟨y, hy_le, hy_strict⟩ :=
    hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hγ x₀
  have hφy_le : φ y ≤ r₀ := by
    rw [hφ_x₀] at hy_le; linarith [mul_nonneg hγ.le (dist_nonneg (x := y) (y := x₀))]
  have hfy_le_M : f y ≤ (M_ceil : EReal) := by
    by_contra hnot
    have hval : φ y = M_ceil := by simp [φ, hnot]
    dsimp [M_ceil] at hval; linarith
  have hfy_top : f y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hfy_le_M
  have hφy_eq : φ y = (f y).toReal := by simp [φ, hfy_le_M]
  have hy_dist : ‖y - x₀‖ ≤ lam := by
    have h1 : (ε / lam) * ‖y - x₀‖ ≤ ε := by
      rw [hφ_x₀, dist_eq_norm] at hy_le; linarith [hφ_eps y]
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam] at h1
    exact (mul_le_mul_iff_right₀ hε).1 (by linarith)
  let g₂ : X → ℝ := fun z ↦ (ε / lam) * ‖z - y‖
  have hy_min_fg : IsLocalMin (fun z ↦ f z + (g₂ z : EReal)) y :=
    Eventually.of_forall fun z ↦ by
      have hφ_min : φ y ≤ φ z + g₂ z := by
        by_cases hzy : z = y
        · subst hzy; simp [g₂]
        · simpa [g₂, dist_eq_norm] using (hy_strict z hzy).le
      have hfy_coe : f y + (g₂ y : EReal) = (φ y : EReal) := by
        simp [g₂, hφy_eq, EReal.coe_toReal hfy_top (hf_bot y)]
      change f y + (g₂ y : EReal) ≤ f z + (g₂ z : EReal); rw [hfy_coe]
      exact (EReal.coe_le_coe_iff.2 hφ_min).trans
        (by rw [EReal.coe_add]; exact add_le_add (hφ_le_f z) le_rfl)
  have h0_sub : (0 : StrongDual ℝ X) ∈ frechetSubdiff (fun z ↦ f z + (g₂ z : EReal)) y :=
    zero_mem_frechetSubdiff_of_isLocalMin (by simp [hf_bot y]) (by simp [hfy_top]) hy_min_fg
  let K_nn : ℝ≥0 := ⟨ε / lam, hγ.le⟩
  have hg₂_lip : LipschitzOnWith K_nn g₂ Set.univ :=
    (LipschitzWith.of_dist_le_mul (K := K_nn) fun z₁ z₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      change |(ε / lam) * ‖z₁ - y‖ - (ε / lam) * ‖z₂ - y‖| ≤ (ε / lam) * ‖z₁ - z₂‖
      rw [← mul_sub, abs_mul, abs_of_pos hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - y) (z₂ - y)
    ).lipschitzOnWith
  obtain ⟨u, x₂, ξ, x₂Star, hu_top, hξ_sub, hx₂_sub, hu_dist, _, hfu_val, _, hsum_norm⟩ :=
    exists_mem_frechetSubdiff_add_coe_of_isAsplundSpace hX hf_bot hf_lsc Filter.univ_mem hg₂_lip
      h0_sub (half_pos hη)
  have hx₂_norm : ‖x₂Star‖ ≤ ε / lam :=
    norm_le_of_mem_frechetSubdiff_lipschitzOnWith Filter.univ_mem hg₂_lip hx₂_sub
  refine ⟨u, ξ, hu_top, ?_, ?_, hξ_sub, ?_⟩
  · have htri := norm_add_le (u - y) (y - x₀); rw [sub_add_sub_cancel] at htri; linarith
  · have h1 := (le_abs_self _).trans_lt hfu_val; rw [← hφy_eq] at h1; linarith
  · have htri := norm_sub_le (ξ + x₂Star) x₂Star; rw [add_sub_cancel_right] at htri
    rw [zero_sub, norm_neg] at hsum_norm; linarith

/-- Local lower-semicontinuity Fréchet subgradient graph density in Banach Asplund spaces: if
`f : X → EReal` avoids `⊥`, is finite at `x₀`, and is lower semicontinuous near `x₀`, then for
every `δ > 0` there exist `u` and `ξ ∈ frechetSubdiff f u` with `‖u - x₀‖ < δ` and
`|(f u).toReal - (f x₀).toReal| < δ`. -/
theorem exists_mem_frechetSubdiff_close_of_isAsplundSpace_nhds
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → EReal} {x₀ : X} {δ : ℝ}
    (hf_lsc : ∀ᶠ y in 𝓝 x₀, LowerSemicontinuousAt f y)
    (hf_bot : ∀ y, f y ≠ ⊥) (hx₀_top : f x₀ ≠ ⊤) (hδ : 0 < δ) :
    ∃ (u : X) (ξ : StrongDual ℝ X),
      f u ≠ ⊤ ∧ ‖u - x₀‖ < δ ∧ |(f u).toReal - (f x₀).toReal| < δ ∧ ξ ∈ frechetSubdiff f u := by
  classical
  let r₀_val : ℝ := (f x₀).toReal
  have hfx₀ : f x₀ = (r₀_val : EReal) := (EReal.coe_toReal hx₀_top (hf_bot x₀)).symm
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hf_lsc
  have hlsc_x₀ : LowerSemicontinuousAt f x₀ := hb₁ (dist_self x₀ ▸ hr₁)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1 <|
    hlsc_x₀ ((r₀_val - δ / 2 : ℝ) : EReal)
      (show ((r₀_val - δ / 2 : ℝ) : EReal) < f x₀ by
        rw [hfx₀, EReal.coe_lt_coe_iff]; linarith)
  let r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (δ / 2)
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hr_r₁ : r < r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
  have hr_r₂ : r < r₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)
  have hr_δ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let fLoc : X → EReal := fun y ↦ if y ∈ Metric.closedBall x₀ r then f y else ⊤
  have hfLoc_lsc : LowerSemicontinuous fLoc := by
    have h0 := lsc_closedSet_add_contOn Metric.isClosed_closedBall (fun y _ ↦ hf_bot y)
      (fun y hy ↦ hb₁ (lt_of_le_of_lt hy hr_r₁)) (h := fun _ ↦ (0 : ℝ)) continuousOn_const
    convert h0 using 1; ext y; simp [fLoc]
  have hfLoc_bot : ∀ y, fLoc y ≠ ⊥ := fun y ↦ by
    dsimp [fLoc]; split_ifs with hy
    · exact hf_bot y
    · simp
  have hfLoc_lb : ∀ y, ((r₀_val - δ / 2 : ℝ) : EReal) ≤ fLoc y := fun y ↦ by
    dsimp [fLoc]; split_ifs with hy
    · exact (hb₂ (lt_of_le_of_lt hy hr_r₂)).le
    · exact le_top
  have hfLoc_x₀ : fLoc x₀ = f x₀ := by
    dsimp [fLoc]; rw [ite_eq_left_iff]; intro hnot
    exact False.elim (hnot (Metric.mem_closedBall_self hr.le))
  have hfLoc_approx : ∀ y, fLoc x₀ ≤ fLoc y + ((δ / 2 : ℝ) : EReal) := fun y ↦ by
    rw [hfLoc_x₀, hfx₀, show (r₀_val : EReal) =
      ((r₀_val - δ / 2 : ℝ) : EReal) + ((δ / 2 : ℝ) : EReal) by
      rw [← EReal.coe_add]; congr 1; ring]
    exact add_le_add (hfLoc_lb y) le_rfl
  obtain ⟨u, ξ, huLoc_top, hu_dist, hfu_up, hξLoc_sub, _⟩ :=
    exists_mem_frechetSubdiff_of_isAsplundSpace hX hfLoc_lsc hfLoc_bot ⟨_, hfLoc_lb⟩
      (hfLoc_x₀ ▸ hx₀_top) (half_pos hδ) (by positivity : 0 < r / 3)
      (lt_min (by positivity : 0 < r / 3) (half_pos hδ)) hfLoc_approx
  have hu_ball : u ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖u - x₀‖ < r / 3 + min (r / 3) (δ / 2) := hu_dist
    linarith [min_le_left (r / 3) (δ / 2)]
  have hfLoc_eq_nhds : fLoc =ᶠ[𝓝 u] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu_ball] with y hy
    dsimp [fLoc]; rw [ite_eq_left_iff]; intro hnot
    exact False.elim (hnot (Metric.ball_subset_closedBall hy))
  have hfLoc_u : fLoc u = f u := hfLoc_eq_nhds.eq_of_nhds
  have hfu_top : f u ≠ ⊤ := hfLoc_u ▸ huLoc_top
  have hlo : r₀_val - δ / 2 < (f u).toReal := by
    have h1 : ((r₀_val - δ / 2 : ℝ) : EReal) < f u := hb₂ ((Metric.mem_ball.1 hu_ball).trans hr_r₂)
    rwa [← EReal.coe_toReal hfu_top (hf_bot u), EReal.coe_lt_coe_iff] at h1
  refine ⟨u, ξ, hfu_top, ?_, ?_, (frechetSubdiff_congr_nhds hfLoc_eq_nhds) ▸ hξLoc_sub⟩
  · rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hu_ball).trans hr_δ
  · rw [hfLoc_u, hfLoc_x₀] at hfu_up; rw [abs_lt]
    exact ⟨by dsimp [r₀_val] at hlo; linarith, by linarith [min_le_right (r / 3) (δ / 2)]⟩

/-- Fréchet subgradient graph density in Banach Asplund spaces: for any lower semicontinuous
`f : X → EReal` avoiding `⊥`, the domain of `frechetSubdiff f` is graphically dense in the domain
of `f`. -/
theorem exists_mem_frechetSubdiff_close_of_isAsplundSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → EReal} {x₀ : X} {δ : ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ y, f y ≠ ⊥)
    (hx₀_top : f x₀ ≠ ⊤) (hδ : 0 < δ) :
    ∃ (u : X) (ξ : StrongDual ℝ X),
      f u ≠ ⊤ ∧ ‖u - x₀‖ < δ ∧ |(f u).toReal - (f x₀).toReal| < δ ∧ ξ ∈ frechetSubdiff f u :=
  exists_mem_frechetSubdiff_close_of_isAsplundSpace_nhds hX
    (Eventually.of_forall fun y ↦ hf_lsc y) hf_bot hx₀_top hδ

/-- `[Nontrivial]` non-vacuity and fuzziness witness for Fabian's fuzzy sum rule: on `X = ℝ` with
`f₁ t = -|t|` and `f₂ t = |t|` at `x = 0`, `0 ∈ frechetSubdiff (f₁ + f₂) 0` even though
`frechetSubdiff f₁ 0 = ∅` (so exact `x₁ = x₂ = 0` decomposition is impossible), while Fabian's
fuzzy sum rule produces nearby Fréchet subgradients approximating `0`. -/
theorem exists_nontrivial_frechet_fuzzy_sum :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X) (f₁ f₂ : X → EReal) (x : X) (xStar : StrongDual ℝ X),
      IsAsplundSpace X ∧
      (∀ y, f₁ y ≠ ⊥) ∧ (∀ y, f₂ y ≠ ⊥) ∧
      LowerSemicontinuous f₁ ∧ LowerSemicontinuous f₂ ∧
      xStar ∈ frechetSubdiff (f₁ + f₂) x ∧
      frechetSubdiff f₁ x = ∅ ∧
      ∃ (x₁ x₂ : X) (x₁Star x₂Star : StrongDual ℝ X),
        x₁Star ∈ frechetSubdiff f₁ x₁ ∧ x₂Star ∈ frechetSubdiff f₂ x₂ ∧
        ‖x₁ - x‖ < 1 / 2 ∧ ‖x₂ - x‖ < 1 / 2 ∧
        ‖xStar - (x₁Star + x₂Star)‖ < 1 / 2 := by
  let f₁ : ℝ → EReal := fun t ↦ ((-|t| : ℝ) : EReal)
  let f₂ : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
  have hf₁_bot : ∀ t, f₁ t ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hf₂_bot : ∀ t, f₂ t ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hf₁_lsc : LowerSemicontinuous f₁ :=
    (continuous_coe_real_ereal.comp continuous_abs.neg).lowerSemicontinuous
  have hf₂_lsc : LowerSemicontinuous f₂ :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hsum_zero : f₁ + f₂ = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := funext fun t ↦ by
    change ((-|t| : ℝ) : EReal) + ((|t| : ℝ) : EReal) = ((0 : ℝ) : EReal)
    rw [← EReal.coe_add]; simp
  have h0_sub : (0 : StrongDual ℝ ℝ) ∈ frechetSubdiff (f₁ + f₂) 0 := by
    rw [hsum_zero]
    exact zero_mem_frechetSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (Eventually.of_forall fun _ ↦ le_rfl)
  have hf₁_empty : frechetSubdiff f₁ 0 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ξ hξ ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((mem_frechetSubdiff_coe_iff.1 hξ) (1 / 2) (by norm_num))
    let t := δ / 2; have ht : 0 < t := half_pos hδ
    have hpos := hball (y := t)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hδ)
    have hneg := hball (y := -t) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]; exact half_lt_self hδ)
    have hlin_p : ξ (t - 0) = t * ξ 1 := by rw [sub_zero]; simpa using ξ.map_smul t (1 : ℝ)
    have hlin_n : ξ (-t - 0) = -(t * ξ 1) := by
      rw [sub_zero, map_neg]; simpa using congrArg Neg.neg (ξ.map_smul t (1 : ℝ))
    rw [hlin_p, sub_zero, Real.norm_eq_abs, abs_zero, neg_zero, abs_of_pos ht] at hpos
    rw [hlin_n, sub_zero, Real.norm_eq_abs, abs_neg, abs_zero, neg_zero, abs_of_pos ht] at hneg
    nlinarith
  have hLip : LipschitzOnWith 1 (abs : ℝ → ℝ) Set.univ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b).lipschitzOnWith
  obtain ⟨x₁, x₂, x₁Star, x₂Star, _, _, hx₁_s, hx₂_s, hx₁_d, hx₂_d, _, _, hsum⟩ :=
    exists_mem_frechetSubdiff_add_of_isAsplundSpace isAsplundSpace_real hf₁_bot hf₂_bot hf₁_lsc
      ⟨1, Set.univ, Filter.univ_mem, fun _ _ ↦ EReal.coe_ne_top _, by simpa [f₂] using hLip⟩
      h0_sub (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, f₁, f₂, 0, 0,
    isAsplundSpace_real, hf₁_bot, hf₂_bot, hf₁_lsc, hf₂_lsc, h0_sub, hf₁_empty,
    x₁, x₂, x₁Star, x₂Star, hx₁_s, hx₂_s, hx₁_d, hx₂_d, hsum⟩

end SubgradientVariationalPrinciple

end VariationalAnalysis
