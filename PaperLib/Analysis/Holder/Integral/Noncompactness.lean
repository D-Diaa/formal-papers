/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.Integral.Embedding
public import PaperLib.Analysis.Noncompactness.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Dynamics.FixedPoints.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Noncompactness, Compactness Criterion, and Riesz Dichotomy in Integral Hölder Spaces

This module develops the Appell tail-modulus functional `IntegralHolder.tailModulusSup` on bounded
subsets of `IntegralHolder.IntegralHolderSpace α β`, proves its sharp two-sided power comparison
with `Metric.hausdorffNoncompactness`, derives the Appell–Kolmogorov–Riesz relative-compactness
characterization and Schauder fixed-point corollaries, and establishes infinite-dimensionality via
dyadic tent functions together with Riesz closed-ball noncompactness for `0 < α < 1` and `α ≤ β`.

## Main declarations

* `IntegralHolder.tailModulusSup`, `IntegralHolder.tailModulusSup_def`,
  `IntegralHolder.tailModulusSupReal`, `IntegralHolder.tailModulusSupReal_def`,
  `IntegralHolder.tailModulusSupReal_nonneg`, `IntegralHolder.tailModulusSup_mono`,
  `IntegralHolder.tailModulusSup_empty`, `IntegralHolder.tailModulusSup_singleton`,
  `IntegralHolder.tailModulusSup_eq_limsup_nhdsGT_zero`,
  `IntegralHolder.tailModulusSup_ne_top_of_isBounded`: Appell tail modulus `c_{α, β}(X)` API.
* `IntegralHolder.tailModulusSupReal_rpow_le_hausdorffNoncompactness`,
  `IntegralHolder.half_mul_hausdorffNoncompactness_le_tailModulusSupReal_rpow`,
  `IntegralHolder.hausdorffNoncompactness_rpow_bounds_tailModulusSupReal`,
  `IntegralHolder.tailModulusSup_eq_zero_iff_hausdorffNoncompactness_eq_zero`,
  `IntegralHolder.isCompact_closure_iff_tailModulusSup_eq_zero`: sharp Appell–Hausdorff measure of
  noncompactness comparison and relative-compactness characterization in `J_{α, β}[0, 1]`.
* `IntegralHolder.exists_isFixedPt_of_tailModulusSup_eq_zero`,
  `IntegralHolder.exists_isFixedPt_closedBall_of_tailModulusSup_eq_zero`: Schauder fixed-point
  theorems on `IntegralHolderSpace α β` via vanishing tail modulus.
* `IntegralHolder.not_finiteDimensional_integralHolderSpace`,
  `IntegralHolder.hausdorffNoncompactness_closedBall_integralHolderSpace`,
  `IntegralHolder.tailModulusSupReal_closedBall_bounds`: infinite-dimensionality and Riesz closed
  ball noncompactness for `0 < α < 1` and `α ≤ β`.
-/

public section

namespace IntegralHolder

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Cardinal BoundedContinuousFunction

/-! ### Tail Modulus Functional `c_{α, β}(X)` -/

section TailModulus

/-- Extended Appell tail-modulus functional
`c_{α, β}(X) = ⨅ (s > 0), ⨆ x ∈ X, integralHolderFunctional α β x.toContinuousMap s` in `ℝ≥0∞`. -/
@[expose]
noncomputable def tailModulusSup (α β : ℝ) (X : Set (IntegralHolderSpace α β)) : ℝ≥0∞ :=
  ⨅ (s : ℝ) (_ : 0 < s), ⨆ x ∈ X, integralHolderFunctional α β x.toContinuousMap s

/-- Definitional expansion of `IntegralHolder.tailModulusSup`. -/
theorem tailModulusSup_def (α β : ℝ) (X : Set (IntegralHolderSpace α β)) :
    tailModulusSup α β X =
      ⨅ (s : ℝ) (_ : 0 < s), ⨆ x ∈ X, integralHolderFunctional α β x.toContinuousMap s := rfl

/-- Real-valued Appell tail-modulus functional `(tailModulusSup α β X).toReal`. -/
@[expose]
noncomputable def tailModulusSupReal (α β : ℝ) (X : Set (IntegralHolderSpace α β)) : ℝ :=
  (tailModulusSup α β X).toReal

/-- Definitional expansion of `IntegralHolder.tailModulusSupReal`. -/
theorem tailModulusSupReal_def (α β : ℝ) (X : Set (IntegralHolderSpace α β)) :
    tailModulusSupReal α β X = (tailModulusSup α β X).toReal := rfl

/-- The real-valued tail modulus `tailModulusSupReal α β X` is always nonnegative. -/
theorem tailModulusSupReal_nonneg (α β : ℝ) (X : Set (IntegralHolderSpace α β)) :
    0 ≤ tailModulusSupReal α β X := ENNReal.toReal_nonneg

/-- Monotonicity of `tailModulusSup` with respect to set inclusion. -/
theorem tailModulusSup_mono {α β : ℝ} {X Y : Set (IntegralHolderSpace α β)} (hXY : X ⊆ Y) :
    tailModulusSup α β X ≤ tailModulusSup α β Y := by
  rw [tailModulusSup_def, tailModulusSup_def]; exact iInf₂_mono fun s _ ↦ biSup_mono hXY

@[simp, grind =]
theorem tailModulusSup_empty (α β : ℝ) :
    tailModulusSup α β (∅ : Set (IntegralHolderSpace α β)) = 0 := by
  rw [tailModulusSup_def, ← le_zero_iff]
  exact (iInf₂_le (1 : ℝ) zero_lt_one).trans_eq (by simp)

private lemma tendsto_one_div_succ_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩

@[simp, grind =]
theorem tailModulusSup_singleton {α β : ℝ} (x : IntegralHolderSpace α β) :
    tailModulusSup α β {x} = 0 := by
  rw [← le_zero_iff]
  refine ge_of_tendsto'
    ((tendsto_integralHolderFunctional_nhdsGT_zero x.mem).comp tendsto_one_div_succ_nhdsGT_zero)
    fun n ↦ ?_
  rw [tailModulusSup_def]
  exact (iInf₂_le (1 / ((n : ℝ) + 1)) (by positivity)).trans_eq (by simp)

/-- Equivalence between the infimum definition of `tailModulusSup` and the right-hand `limsup`
along `𝓝[>] 0`. -/
theorem tailModulusSup_eq_limsup_nhdsGT_zero (α β : ℝ) (X : Set (IntegralHolderSpace α β)) :
    tailModulusSup α β X =
      Filter.limsup (fun s : ℝ ↦ ⨆ x ∈ X, integralHolderFunctional α β x.toContinuousMap s)
        (𝓝[>] 0) := by
  let u : ℝ → ℝ≥0∞ := fun s ↦ ⨆ x ∈ X, integralHolderFunctional α β x.toContinuousMap s
  have hu_mono : Monotone u := fun s₁ s₂ hs ↦
    iSup₂_mono fun x _ ↦ integralHolderFunctional_mono α β x.toContinuousMap hs
  rw [tailModulusSup_def, Filter.limsup_eq]
  change (⨅ (s : ℝ) (_ : 0 < s), u s) = sInf {a : ℝ≥0∞ | ∀ᶠ s in 𝓝[>] 0, u s ≤ a}
  refine le_antisymm (le_sInf fun a ha ↦ ?_) (le_iInf₂ fun s hs ↦ sInf_le ?_)
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ha
    refine (iInf₂_le (δ / 2) (half_pos hδ)).trans (hsub ⟨?_, half_pos hδ⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  · filter_upwards [Ioo_mem_nhdsGT hs] with t ht using hu_mono ht.2.le

private lemma integralHolderFunctional_one_le_of_norm_le {α β : ℝ} [IsIntegralHolderExponent α β]
    (x : IntegralHolderSpace α β) {M : ℝ} (hx : ‖x‖ ≤ M) :
    integralHolderFunctional α β x.toContinuousMap 1 ≤ ENNReal.ofReal (M ^ (β / α)) := by
  have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
  have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
  have hβα_nn : 0 ≤ β / α :=
    (lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α))).le
  have hsemi : ((integralHolderFunctional α β x.toContinuousMap 1).toReal) ^ (α / β) ≤ M := by
    rw [← integralHolderSemiNorm_def]
    exact (le_add_of_nonneg_left (abs_nonneg (x 0))).trans (by rwa [← IntegralHolderSpace.norm_def])
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hsemi hβα_nn
  rw [← Real.rpow_mul ENNReal.toReal_nonneg,
    show (α / β) * (β / α) = 1 by field_simp [hα, hβ], Real.rpow_one] at hr
  rw [← ENNReal.ofReal_toReal ((memIntegralHolder_iff α β x.toContinuousMap).mp x.mem)]
  exact ENNReal.ofReal_le_ofReal hr

/-- Every bounded subset `X` of `IntegralHolderSpace α β` has finite tail modulus
`tailModulusSup α β X ≠ ⊤`. -/
theorem tailModulusSup_ne_top_of_isBounded {α β : ℝ} [IsIntegralHolderExponent α β]
    {X : Set (IntegralHolderSpace α β)} (hX : Bornology.IsBounded X) :
    tailModulusSup α β X ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hX.subset_closedBall (0 : IntegralHolderSpace α β)
  have hle : tailModulusSup α β X ≤ ENNReal.ofReal ((max R 0) ^ (β / α)) := by
    rw [tailModulusSup_def]
    refine (iInf₂_le (1 : ℝ) zero_lt_one).trans (iSup₂_le fun x hx ↦ ?_)
    exact integralHolderFunctional_one_le_of_norm_le x
      ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

end TailModulus

/-! ### Sharp Appell–Hausdorff MNC Comparison & Compactness Criterion -/

section MNCComparison

private lemma rpow_add_le_add_rpow_of_le_one {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (u + v) ^ p ≤ u ^ p + v ^ p := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with hzero | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0 hv0; simp [Real.zero_rpow hp0.ne']
  · let t : ℝ := u / (u + v); let w : ℝ := v / (u + v)
    have ht0 : 0 ≤ t := div_nonneg hu hpos.le
    have hw0 : 0 ≤ w := div_nonneg hv hpos.le
    have hsum : 1 ≤ t ^ p + w ^ p := by
      have htw : t + w = 1 := by dsimp [t, w]; rw [← add_div, div_self hpos.ne']
      linarith [Real.self_le_rpow_of_le_one ht0 (div_le_one_of_le₀ (by linarith) hpos.le) hp1,
        Real.self_le_rpow_of_le_one hw0 (div_le_one_of_le₀ (by linarith) hpos.le) hp1]
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hpos.le p)
    rwa [mul_one, mul_add, ← Real.mul_rpow hpos.le ht0, ← Real.mul_rpow hpos.le hw0,
      mul_div_cancel₀ u hpos.ne', mul_div_cancel₀ v hpos.ne'] at hmul

private lemma totallyBounded_image_toContinuousMap {α β : ℝ} [IsIntegralHolderExponent α β]
    {X : Set (IntegralHolderSpace α β)} (hX : Bornology.IsBounded X) :
    TotallyBounded (IntegralHolderSpace.toContinuousMap '' X) := by
  have hα0 : 0 < α := IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hα1 : α ≤ 1 := IsIntegralHolderExponent.alpha_le_one (α := α) (β := β)
  have hαβ : α ≤ β := IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β)
  have hβ0 : 0 < β := IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  obtain ⟨R, hR⟩ := hX.subset_closedBall (0 : IntegralHolderSpace α β)
  let M : ℝ := max R 0
  have hC_pos : 0 < embeddingConst α β := zero_lt_one.trans (one_lt_embeddingConst hα0 hα1 hβ0)
  let B : ℝ := embeddingConst α β * M
  let F : C(unitInterval, ℝ) → (unitInterval →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact
  let A : Set (unitInterval →ᵇ ℝ) := F '' (IntegralHolderSpace.toContinuousMap '' X)
  have hA_range : ∀ (f : unitInterval →ᵇ ℝ) (t : unitInterval),
      f ∈ A → f t ∈ Metric.closedBall (0 : ℝ) B := by
    rintro _ t ⟨_, ⟨x, hxX, rfl⟩, rfl⟩
    rw [BoundedContinuousFunction.mkOfCompact_apply, mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hxM : ‖x‖ ≤ M := (mem_closedBall_zero_iff.mp (hR hxX)).trans (le_max_left R 0)
    calc |x.toContinuousMap t| = ‖x.toContinuousMap t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x.toContinuousMap‖ := ContinuousMap.norm_coe_le_norm x.toContinuousMap t
      _ ≤ embeddingConst α β * ‖x‖ := IntegralHolderSpace.norm_toContinuousMap_le x
      _ ≤ B := mul_le_mul_of_nonneg_left hxM hC_pos.le
  have hA_equi : Equicontinuous ((↑) : A → unitInterval → ℝ) := by
    intro t₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    have hlim : Tendsto (fun δ : ℝ ↦ B * δ ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ α) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hα0.ne'] using
          (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).continuousWithinAt.tendsto
      simpa using hrpow.const_mul B
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp (hlim.eventually (gt_mem_nhds hε))
    let δ : ℝ := min (δ₀ / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
    have hBδ_lt : B * δ ^ α < ε := hδ₀ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos), hδ_pos⟩
    refine ⟨δ, hδ_pos, fun t ht ⟨_, ⟨_, ⟨x, hxX, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    change dist (x.toContinuousMap t₀) (x.toContinuousMap t) < ε; rw [dist_comm]
    have hxM : ‖x‖ ≤ M := (mem_closedBall_zero_iff.mp (hR hxX)).trans (le_max_left R 0)
    have hsemi_le : integralHolderSemiNorm α β x.toContinuousMap ≤ M :=
      (le_add_of_nonneg_left (abs_nonneg (x 0))).trans (by rwa [← IntegralHolderSpace.norm_def])
    calc dist (x.toContinuousMap t) (x.toContinuousMap t₀)
        ≤ x.toContinuousMap.modulusOfContinuity δ :=
          ContinuousMap.dist_le_modulusOfContinuity hδ_pos.le ht.le
      _ ≤ embeddingConst α β * integralHolderSemiNorm α β x.toContinuousMap * δ ^ α :=
          modulusOfContinuity_le_rpow_of_memIntegralHolder hα0 hαβ x.mem ⟨hδ_pos, min_le_right _ _⟩
      _ ≤ B * δ ^ α := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsemi_le hC_pos.le) (Real.rpow_nonneg hδ_pos.le α)
      _ < ε := hBδ_lt
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) B)
    (isCompact_closedBall 0 B) A hA_range hA_equi
  let G : (unitInterval →ᵇ ℝ) → C(unitInterval, ℝ) := BoundedContinuousFunction.toContinuousMap
  have hG_lip : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
    exact fun t ↦ BoundedContinuousFunction.dist_coe_le_dist t
  rw [show IntegralHolderSpace.toContinuousMap '' X = G '' A by
    dsimp only [A, F, G]; rw [Set.image_image]; exact (Set.image_id _).symm]
  exact (hcomp.totallyBounded.subset subset_closure).image hG_lip.uniformContinuous

/-- Lower bound on the Hausdorff measure of noncompactness of a bounded set `X` in
`IntegralHolderSpace α β` via the Appell tail modulus:
`(tailModulusSupReal α β X) ^ (α / β) ≤ Metric.hausdorffNoncompactness X`. -/
theorem tailModulusSupReal_rpow_le_hausdorffNoncompactness {α β : ℝ}
    [IsIntegralHolderExponent α β] {X : Set (IntegralHolderSpace α β)}
    (hX : Bornology.IsBounded X) :
    (tailModulusSupReal α β X) ^ (α / β) ≤ Metric.hausdorffNoncompactness X := by
  have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
  have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
  have hαβ_pos : 0 < α / β := IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)
  have hβα_pos : 0 < β / α :=
    lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α) (β := β))
  rw [Metric.hausdorffNoncompactness_def]
  refine le_csInf (Metric.nonempty_setOf_hasFiniteEpsNet hX) fun ε ⟨hε, hnet⟩ ↦
    le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨S, hS⟩ := Metric.hasFiniteEpsNet_def.mp hnet
  obtain ⟨hS_fin, hS_eps⟩ := Metric.isFiniteEpsNet_def.mp hS
  have hS_net := Metric.isEpsNet_def.mp hS_eps
  let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let u : IntegralHolderSpace α β → ℕ → ℝ≥0∞ := fun y n ↦
    (integralHolderFunctional α β y.toContinuousMap (s n)) ^ (α / β)
  have hu_tendsto : ∀ y : IntegralHolderSpace α β, Tendsto (u y) atTop (𝓝 0) := fun y ↦ by
    have hcont := (ENNReal.continuous_rpow_const (y := α / β)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hαβ_pos] at hcont
    exact hcont.comp ((tendsto_integralHolderFunctional_nhdsGT_zero y.mem).comp
      tendsto_one_div_succ_nhdsGT_zero)
  have hsum_tendsto : ∀ G : Finset (IntegralHolderSpace α β),
      Tendsto (fun n ↦ ∑ y ∈ G, u y n) atTop (𝓝 0) := fun G ↦ by
    classical
    induction G using Finset.induction_on with
    | empty => simp
    | insert a G ha ih => simpa only [Finset.sum_insert ha, zero_add] using (hu_tendsto a).add ih
  obtain ⟨N, hN⟩ :=
    ((hsum_tendsto hS_fin.toFinset).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  have hsN_pos : 0 < s N := by dsimp [s]; positivity
  have hsN_le : s N ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  have hsup_le : ⨆ x ∈ X, integralHolderFunctional α β x.toContinuousMap (s N) ≤
      ENNReal.ofReal ((ε + δ) ^ (β / α)) := iSup₂_le fun x hx ↦ by
    obtain ⟨y, hyS, hxy⟩ := hS_net x hx
    have huy_le : u y N ≤ ENNReal.ofReal δ :=
      (Finset.single_le_sum (fun _ _ ↦ bot_le) (hS_fin.mem_toFinset.mpr hyS)).trans hN.le
    have hsub_le : (integralHolderFunctional α β (x - y).toContinuousMap (s N)) ^ (α / β) ≤
        ENNReal.ofReal ε := by
      have h1 := (integralHolderFunctional_mono α β (x - y).toContinuousMap hsN_le).trans
        (integralHolderFunctional_one_le_of_norm_le (x - y) (by simpa [dist_eq_norm] using hxy.le))
      refine (ENNReal.rpow_le_rpow h1 hαβ_pos.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hαβ_pos.le,
        ← Real.rpow_mul hε.le, show (β / α) * (α / β) = 1 by field_simp [hα, hβ], Real.rpow_one]
    have hadd_le : (integralHolderFunctional α β x.toContinuousMap (s N)) ^ (α / β) ≤
        ENNReal.ofReal (ε + δ) := by
      rw [show x.toContinuousMap = (x - y).toContinuousMap + y.toContinuousMap by ext t; simp]
      exact (integralHolderFunctional_rpow_add_le α β (x - y).toContinuousMap
        y.toContinuousMap (s N)).trans
        ((add_le_add hsub_le huy_le).trans_eq (ENNReal.ofReal_add hε.le hδ.le).symm)
    have hrpow := ENNReal.rpow_le_rpow hadd_le hβα_pos.le
    rwa [← ENNReal.rpow_mul, show (α / β) * (β / α) = 1 by field_simp [hα, hβ],
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hε.le hδ.le) hβα_pos.le] at hrpow
  have hreal_le : tailModulusSupReal α β X ≤ (ε + δ) ^ (β / α) := by
    rw [tailModulusSupReal_def, tailModulusSup_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((iInf₂_le (s N) hsN_pos).trans hsup_le))
      |>.trans_eq (ENNReal.toReal_ofReal (Real.rpow_nonneg (add_nonneg hε.le hδ.le) _))
  have hfinal := Real.rpow_le_rpow (tailModulusSupReal_nonneg α β X) hreal_le hαβ_pos.le
  rwa [← Real.rpow_mul (add_nonneg hε.le hδ.le),
    show (β / α) * (α / β) = 1 by field_simp [hα, hβ], Real.rpow_one] at hfinal

private lemma lintegral_tail_Ioc_le_of_norm_le {α β s θ : ℝ} [IsIntegralHolderExponent α β]
    (hs0 : 0 < s) (hθ : 0 ≤ θ) {g : C(unitInterval, ℝ)} (hg : ‖g‖ ≤ θ) :
    ∫⁻ σ in Set.Ioc s 1, ENNReal.ofReal (σ ^ (-(β + 1)) * (g.modulusOfContinuity σ) ^ (β / α)) ≤
      ENNReal.ofReal (s ^ (-(β + 1)) * (2 * θ) ^ (β / α)) := by
  have hβ0 : 0 < β := IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  have hβα_nn : 0 ≤ β / α :=
    (lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α))).le
  have hpt : ∀ σ ∈ Set.Ioc s 1,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (g.modulusOfContinuity σ) ^ (β / α)) ≤
        ENNReal.ofReal (s ^ (-(β + 1)) * (2 * θ) ^ (β / α)) := fun σ hσ ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hσ_pos : 0 < σ := hs0.trans hσ.1
    have hker : σ ^ (-(β + 1)) ≤ s ^ (-(β + 1)) := by
      rw [Real.rpow_neg hσ_pos.le, Real.rpow_neg hs0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hs0 _) (Real.rpow_le_rpow hs0.le hσ.1.le (by linarith))
    have hmod : g.modulusOfContinuity σ ≤ 2 * θ :=
      (g.modulusOfContinuity_le_iff hσ_pos.le (by positivity)).mpr fun u v _ ↦ by
        have hu : |g u| ≤ θ := (Real.norm_eq_abs (g u) ▸ g.norm_coe_le_norm u).trans hg
        have hv : |g v| ≤ θ := (Real.norm_eq_abs (g v) ▸ g.norm_coe_le_norm v).trans hg
        rw [Real.dist_eq]; exact (abs_sub (g u) (g v)).trans (by linarith)
    exact mul_le_mul hker (Real.rpow_le_rpow (g.modulusOfContinuity_nonneg σ) hmod hβα_nn)
      (Real.rpow_nonneg (g.modulusOfContinuity_nonneg σ) _) (Real.rpow_nonneg hs0.le _)
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hpt)).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc]
  exact mul_le_of_le_one_right bot_le (ENNReal.ofReal_le_one.mpr (by linarith))

private lemma norm_sub_lt_of_tail_and_unif {α β s A δ θ : ℝ} [IsIntegralHolderExponent α β]
    (hs_pos : 0 < s) (hs_le : s ≤ 1) (hA_pos : 0 < A) (hθ_pos : 0 < θ)
    (hθ1 : θ ≤ δ / 3) (hθ2 : 2 * (s ^ (-(β + 1))) ^ (α / β) * θ ≤ δ / 3)
    {x y : IntegralHolderSpace α β}
    (hx : (integralHolderFunctional α β x.toContinuousMap s) ^ (α / β) ≤ ENNReal.ofReal A)
    (hy : (integralHolderFunctional α β y.toContinuousMap s) ^ (α / β) ≤ ENNReal.ofReal A)
    (hunif : ‖(x - y).toContinuousMap‖ < θ) : dist x y < 2 * A + 2 * (δ / 3) := by
  have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
  have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
  have hαβ_pos : 0 < α / β := IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)
  have hαβ_le : α / β ≤ 1 := IsIntegralHolderExponent.alpha_div_beta_le_one (α := α) (β := β)
  rw [dist_eq_norm, IntegralHolderSpace.norm_def]
  have h0_lt : |(x - y) 0| < δ / 3 :=
    (show |(x - y) 0| ≤ ‖(x - y).toContinuousMap‖ by
      simpa only [Real.norm_eq_abs, IntegralHolderSpace.toContinuousMap_apply] using
        (x - y).toContinuousMap.norm_coe_le_norm (0 : unitInterval)).trans_lt (hunif.trans_le hθ1)
  let f_xy : ℝ → ℝ≥0∞ := fun σ ↦
    ENNReal.ofReal (σ ^ (-(β + 1)) * ((x - y).toContinuousMap.modulusOfContinuity σ) ^ (β / α))
  have hsplit_int : integralHolderFunctional α β (x - y).toContinuousMap 1 =
      integralHolderFunctional α β (x - y).toContinuousMap s + ∫⁻ σ in Set.Ioc s 1, f_xy σ := by
    rw [integralHolderFunctional_def, integralHolderFunctionalOn_def,
      integralHolderFunctional_def, integralHolderFunctionalOn_def,
      ← Set.Ioc_union_Ioc_eq_Ioc hs_pos.le hs_le]
    exact lintegral_union measurableSet_Ioc
      (Set.disjoint_left.mpr fun σ (h1 : σ ∈ Set.Ioc 0 s) (h2 : σ ∈ Set.Ioc s 1) ↦
        not_le.mpr h2.1 h1.2)
  have hhead_le : (integralHolderFunctional α β (x - y).toContinuousMap s) ^ (α / β) ≤
      ENNReal.ofReal (2 * A) := by
    rw [show (x - y).toContinuousMap = x.toContinuousMap + (-y).toContinuousMap by
      ext t; simp [sub_eq_add_neg]]
    refine (integralHolderFunctional_rpow_add_le α β x.toContinuousMap
      (-y).toContinuousMap s).trans ?_
    rw [IntegralHolderSpace.toContinuousMap_neg, integralHolderFunctional_neg]
    exact (add_le_add hx hy).trans_eq
      (by rw [← ENNReal.ofReal_add hA_pos.le hA_pos.le]; congr 1; ring)
  have hhead_real : ((integralHolderFunctional α β (x - y).toContinuousMap s).toReal) ^ (α / β) ≤
      2 * A := by
    rw [ENNReal.toReal_rpow]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hhead_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have htail_le := lintegral_tail_Ioc_le_of_norm_le (α := α) (β := β) hs_pos hθ_pos.le hunif.le
  have htail_real : ((∫⁻ σ in Set.Ioc s 1, f_xy σ).toReal) ^ (α / β) ≤ δ / 3 := by
    have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htail_le).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hs_pos.le _)
          (Real.rpow_nonneg (by positivity) _)))) hαβ_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (mul_nonneg zero_le_two hθ_pos.le),
      show (β / α) * (α / β) = 1 by field_simp [hα, hβ], Real.rpow_one] at h2
    linarith [h2, hθ2]
  have hhead_ne_top : integralHolderFunctional α β (x - y).toContinuousMap s ≠ ⊤ :=
    ((integralHolderFunctional_mono α β (x - y).toContinuousMap hs_le).trans_lt
      ((memIntegralHolder_iff α β _).mp (x - y).mem).lt_top).ne
  have hsemi_le : integralHolderSemiNorm α β (x - y).toContinuousMap ≤ 2 * A + δ / 3 := by
    rw [integralHolderSemiNorm_def, hsplit_int,
      ENNReal.toReal_add hhead_ne_top (htail_le.trans_lt ENNReal.ofReal_lt_top).ne]
    exact (rpow_add_le_add_rpow_of_le_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hαβ_pos hαβ_le).trans (add_le_add hhead_real htail_real)
  linarith

/-- Upper bound on `(1 / 2) * Metric.hausdorffNoncompactness X` via the Appell tail modulus for any
bounded set `X` in `IntegralHolderSpace α β`:
`(1 / 2 : ℝ) * Metric.hausdorffNoncompactness X ≤ (tailModulusSupReal α β X) ^ (α / β)`. -/
theorem half_mul_hausdorffNoncompactness_le_tailModulusSupReal_rpow {α β : ℝ}
    [IsIntegralHolderExponent α β] {X : Set (IntegralHolderSpace α β)}
    (hX : Bornology.IsBounded X) :
    (1 / 2 : ℝ) * Metric.hausdorffNoncompactness X ≤ (tailModulusSupReal α β X) ^ (α / β) := by
  have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
  have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
  have hαβ_pos : 0 < α / β := IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)
  have hβα_pos : 0 < β / α :=
    lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α) (β := β))
  let c : ℝ := tailModulusSupReal α β X
  have hc_nn : 0 ≤ c := tailModulusSupReal_nonneg α β X
  suffices hmain : Metric.hausdorffNoncompactness X ≤ 2 * c ^ (α / β) by linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let A : ℝ := c ^ (α / β) + δ / 6
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hc_nn _) (by positivity)
  have hlt_top : tailModulusSup α β X < ENNReal.ofReal (A ^ (β / α)) := by
    have hc_eq : tailModulusSup α β X = ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal (tailModulusSup_ne_top_of_isBounded hX)]; rfl
    rw [hc_eq, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hA_pos _),
      show c = (c ^ (α / β)) ^ (β / α) by
        rw [← Real.rpow_mul hc_nn, show (α / β) * (β / α) = 1 by field_simp [hα, hβ],
          Real.rpow_one]]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hc_nn _) (by dsimp [A]; linarith) hβα_pos
  obtain ⟨s₀, hs₀_lt⟩ := iInf_lt_iff.mp (tailModulusSup_def α β X ▸ hlt_top)
  obtain ⟨hs₀_pos, hs₀_sup⟩ := iInf_lt_iff.mp hs₀_lt
  let s : ℝ := min s₀ (1 / 2)
  have hs_pos : 0 < s := lt_min hs₀_pos (by norm_num)
  have hs_le_one : s ≤ 1 := (min_le_right s₀ (1 / 2)).trans (by norm_num)
  have hs_sup : ∀ z ∈ X,
      (integralHolderFunctional α β z.toContinuousMap s) ^ (α / β) ≤ ENNReal.ofReal A :=
    fun z hz ↦ by
      have hz_le := (integralHolderFunctional_mono α β z.toContinuousMap
        (min_le_left s₀ (1 / 2))).trans ((le_iSup₂_of_le z hz le_rfl).trans hs₀_sup.le)
      refine (ENNReal.rpow_le_rpow hz_le hαβ_pos.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA_pos.le _) hαβ_pos.le,
        ← Real.rpow_mul hA_pos.le, show (β / α) * (α / β) = 1 by field_simp [hα, hβ], Real.rpow_one]
  let K : ℝ := 2 * (s ^ (-(β + 1))) ^ (α / β)
  have hK_pos : 0 < K :=
    mul_pos zero_lt_two (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hs_pos _) _)
  let θ : ℝ := min (δ / 3) ((δ / 3) / K)
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos (by positivity) hK_pos)
  obtain ⟨T, hT_sub, hT_fin, hT_cov⟩ :=
    Metric.finite_approx_of_totallyBounded (totallyBounded_image_toContinuousMap hX) θ hθ_pos
  choose yFun hyX hy_eq using (fun g : T ↦ hT_sub g.2)
  have : Finite T := hT_fin
  let S : Set (IntegralHolderSpace α β) := Set.range yFun
  have hrad_pos : 0 < 2 * c ^ (α / β) + δ :=
    add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (Real.rpow_nonneg hc_nn _)) hδ
  have hnet_S : Metric.IsEpsNet (2 * c ^ (α / β) + δ) X S := by
    rw [Metric.isEpsNet_def]; intro x hx
    obtain ⟨g, hgT, hxg⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_image_of_mem _ hx))
    refine ⟨yFun ⟨g, hgT⟩, Set.mem_range_self (f := yFun) ⟨g, hgT⟩, ?_⟩
    have hunif : ‖(x - yFun ⟨g, hgT⟩).toContinuousMap‖ < θ := by
      rw [IntegralHolderSpace.toContinuousMap_sub, ← dist_eq_norm, hy_eq ⟨g, hgT⟩]
      exact Metric.mem_ball.mp hxg
    have hKθ : K * θ ≤ δ / 3 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq
      (mul_div_cancel₀ (δ / 3) hK_pos.ne')
    exact (norm_sub_lt_of_tail_and_unif hs_pos hs_le_one hA_pos hθ_pos (min_le_left _ _) hKθ
      (hs_sup x hx) (hs_sup _ (hyX ⟨g, hgT⟩)) hunif).trans_eq (by dsimp [A]; ring)
  exact Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet hrad_pos
    (Metric.hasFiniteEpsNet_def.mpr ⟨S, Metric.isFiniteEpsNet_def.mpr ⟨Set.finite_range yFun,
      hnet_S⟩⟩)

/-- Sharp two-sided power comparison between `Metric.hausdorffNoncompactness X` and
`tailModulusSupReal α β X` for bounded sets `X` in `IntegralHolderSpace α β`. -/
theorem hausdorffNoncompactness_rpow_bounds_tailModulusSupReal {α β : ℝ}
    [IsIntegralHolderExponent α β] {X : Set (IntegralHolderSpace α β)}
    (hX : Bornology.IsBounded X) :
    (2 : ℝ) ^ (-(β / α)) * (Metric.hausdorffNoncompactness X) ^ (β / α) ≤
        tailModulusSupReal α β X ∧
      tailModulusSupReal α β X ≤ (Metric.hausdorffNoncompactness X) ^ (β / α) := by
  have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
  have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
  have hβα_nn : 0 ≤ β / α :=
    (lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α))).le
  have hχ_nn : 0 ≤ Metric.hausdorffNoncompactness X := Metric.hausdorffNoncompactness_nonneg X
  have hc_nn : 0 ≤ tailModulusSupReal α β X := tailModulusSupReal_nonneg α β X
  have hcancel : ((tailModulusSupReal α β X) ^ (α / β)) ^ (β / α) = tailModulusSupReal α β X := by
    rw [← Real.rpow_mul hc_nn, show (α / β) * (β / α) = 1 by field_simp [hα, hβ], Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have hlo := Real.rpow_le_rpow (mul_nonneg (by norm_num) hχ_nn)
      (half_mul_hausdorffNoncompactness_le_tailModulusSupReal_rpow hX) hβα_nn
    rwa [hcancel, Real.mul_rpow (by norm_num) hχ_nn,
      show (1 / 2 : ℝ) ^ (β / α) = (2 : ℝ) ^ (-(β / α)) by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]] at hlo
  · have hhi := Real.rpow_le_rpow (Real.rpow_nonneg hc_nn _)
      (tailModulusSupReal_rpow_le_hausdorffNoncompactness hX) hβα_nn
    rwa [hcancel] at hhi

/-- For a bounded set `X` in `IntegralHolderSpace α β`, the Appell tail modulus vanishes if and
only if the Hausdorff measure of noncompactness vanishes. -/
theorem tailModulusSup_eq_zero_iff_hausdorffNoncompactness_eq_zero {α β : ℝ}
    [IsIntegralHolderExponent α β] {X : Set (IntegralHolderSpace α β)}
    (hX : Bornology.IsBounded X) :
    tailModulusSup α β X = 0 ↔ Metric.hausdorffNoncompactness X = 0 := by
  have hβα_pos : 0 < β / α :=
    lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α) (β := β))
  rw [show (tailModulusSup α β X = 0) ↔ tailModulusSupReal α β X = 0 by
    rw [tailModulusSupReal_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (tailModulusSup_ne_top_of_isBounded hX)]]
  obtain ⟨hlo, hhi⟩ := hausdorffNoncompactness_rpow_bounds_tailModulusSupReal hX
  refine ⟨fun hc ↦ ?_, fun hχ ↦ le_antisymm (by rwa [hχ, Real.zero_rpow hβα_pos.ne'] at hhi)
    (tailModulusSupReal_nonneg α β X)⟩
  by_contra hne
  linarith [mul_pos (Real.rpow_pos_of_pos zero_lt_two (-(β / α))) (Real.rpow_pos_of_pos
    (lt_of_le_of_ne (Metric.hausdorffNoncompactness_nonneg X) (Ne.symm hne)) (β / α))]

/-- **Appell–Kolmogorov–Riesz compactness criterion** in `IntegralHolderSpace α β`: a bounded
subset `X` is relatively compact (`IsCompact (closure X)`) if and only if
`tailModulusSup α β X = 0`. -/
theorem isCompact_closure_iff_tailModulusSup_eq_zero {α β : ℝ}
    [IsIntegralHolderExponent α β] {X : Set (IntegralHolderSpace α β)}
    (hX : Bornology.IsBounded X) :
    IsCompact (closure X) ↔ tailModulusSup α β X = 0 := by
  rw [tailModulusSup_eq_zero_iff_hausdorffNoncompactness_eq_zero hX,
    ← Metric.hausdorffNoncompactness_eq_zero_iff_isCompact_closure hX]

end MNCComparison

/-! ### Schauder Fixed-Point Theorem via `tailModulusSup = 0` -/

section SchauderFixedPoint

/-- **Schauder's fixed-point theorem via `tailModulusSup = 0`**: a continuous self-map `f` of a
nonempty closed convex subset `C` of `IntegralHolderSpace α β` whose image `f '' C` is bounded and
satisfies `tailModulusSup α β (f '' C) = 0` admits a fixed point in `C`. -/
theorem exists_isFixedPt_of_tailModulusSup_eq_zero {α β : ℝ} [IsIntegralHolderExponent α β]
    {C : Set (IntegralHolderSpace α β)} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {f : IntegralHolderSpace α β → IntegralHolderSpace α β}
    (hf : ContinuousOn f C) (hfC : Set.MapsTo f C C)
    (hf_bdd : Bornology.IsBounded (f '' C))
    (hf_tail : tailModulusSup α β (f '' C) = 0) :
    ∃ x ∈ C, Function.IsFixedPt f x :=
  TauCeti.schauderFixedPoint_closedConvex_continuousOn hC hconv hne hf hfC
    ((isCompact_closure_iff_tailModulusSup_eq_zero hf_bdd).mpr hf_tail)

/-- **Schauder's fixed-point theorem on a closed ball via `tailModulusSup = 0`**: a continuous
self-map `f` of `Metric.closedBall (0 : IntegralHolderSpace α β) r` (`0 ≤ r`) with
`tailModulusSup α β (f '' Metric.closedBall 0 r) = 0` admits a fixed point in the ball. -/
theorem exists_isFixedPt_closedBall_of_tailModulusSup_eq_zero {α β : ℝ}
    [IsIntegralHolderExponent α β] {r : ℝ} (hr : 0 ≤ r)
    {f : IntegralHolderSpace α β → IntegralHolderSpace α β}
    (hf : ContinuousOn f (Metric.closedBall 0 r))
    (hfB : Set.MapsTo f (Metric.closedBall 0 r) (Metric.closedBall 0 r))
    (hf_tail : tailModulusSup α β (f '' Metric.closedBall 0 r) = 0) :
    ∃ x ∈ Metric.closedBall (0 : IntegralHolderSpace α β) r, Function.IsFixedPt f x :=
  exists_isFixedPt_of_tailModulusSup_eq_zero Metric.isClosed_closedBall (convex_closedBall 0 r)
    (Metric.nonempty_closedBall.mpr hr) hf hfB
    (Metric.isBounded_closedBall.subset hfB.image_subset) hf_tail

end SchauderFixedPoint

/-! ### Infinite-Dimensionality & Riesz Ball Noncompactness -/

section InfiniteDimensional

private noncomputable def dyadicMidpoint (n : ℕ) : unitInterval :=
  ⟨3 * (2⁻¹ : ℝ) ^ (n + 2), by positivity, by
    linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (pow_le_one₀ (by norm_num) (by norm_num) : (2⁻¹ : ℝ) ^ n ≤ 1),
      show 3 * (2⁻¹ : ℝ) ^ (n + 2) = (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ n by rw [pow_add]; ring]⟩

private noncomputable def dyadicTentMap (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ max 0 (1 - |(t : ℝ) - 3 * (2⁻¹ : ℝ) ^ (n + 2)| * (2 : ℝ) ^ (n + 2)),
    continuous_const.max (continuous_const.sub
      ((continuous_subtype_val.sub continuous_const).abs.mul continuous_const))⟩

private lemma lipschitzWith_dyadicTentMap (n : ℕ) :
    LipschitzWith ((2 : ℝ≥0) ^ (n + 2)) (dyadicTentMap n) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  dsimp only [dyadicTentMap, ContinuousMap.coe_mk]
  refine ((LipschitzWith.id.const_max 0).dist_le_mul _ _ |>.trans_eq (one_mul _)).trans ?_
  let m : ℝ := 3 * (2⁻¹ : ℝ) ^ (n + 2)
  rw [Real.dist_eq, show (1 - |(s : ℝ) - m| * (2 : ℝ) ^ (n + 2)) -
      (1 - |(t : ℝ) - m| * (2 : ℝ) ^ (n + 2)) =
      (|(t : ℝ) - m| - |(s : ℝ) - m|) * (2 : ℝ) ^ (n + 2) by ring,
    abs_mul, abs_of_pos (a := (2 : ℝ) ^ (n + 2)) (pow_pos zero_lt_two (n + 2)), abs_sub_comm]
  have habs : |(|(s : ℝ) - m| - |(t : ℝ) - m|)| ≤ |(s : ℝ) - (t : ℝ)| := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub ((s : ℝ) - m) ((t : ℝ) - m)
  exact (mul_le_mul_of_nonneg_right habs (pow_nonneg zero_le_two _)).trans_eq
    (by rw [NNReal.coe_pow, NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq, mul_comm])

private lemma dyadicTentMap_apply_midpoint (n k : ℕ) :
    dyadicTentMap n (dyadicMidpoint k) = if n = k then 1 else 0 := by
  dsimp only [dyadicTentMap, dyadicMidpoint, ContinuousMap.coe_mk]
  by_cases hnk : n = k
  · subst hnk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hnk h).elim]; refine max_eq_left (sub_nonpos.mpr ?_)
    have hcancel : (2⁻¹ : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have h3 : 3 * (2⁻¹ : ℝ) ^ (k + 2) ≤ (3 / 2 : ℝ) * (2⁻¹ : ℝ) ^ (n + 2) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega) :
          (2⁻¹ : ℝ) ^ (k + 2) ≤ (2⁻¹ : ℝ) ^ (n + 3)) (by norm_num)).trans_eq
          (by rw [pow_succ]; ring)
      rw [abs_of_nonpos (by linarith [show 0 ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity]), neg_sub]
      refine (le_of_le_of_eq (by norm_num : (1 : ℝ) ≤ 3 / 2) ?_).trans
        (mul_le_mul_of_nonneg_right (by linarith : (3 / 2 : ℝ) * (2⁻¹ : ℝ) ^ (n + 2) ≤
          3 * (2⁻¹ : ℝ) ^ (n + 2) - 3 * (2⁻¹ : ℝ) ^ (k + 2)) (pow_nonneg zero_le_two _))
      rw [mul_assoc, hcancel, mul_one]
    · have h6 : 6 * (2⁻¹ : ℝ) ^ (n + 2) ≤ 3 * (2⁻¹ : ℝ) ^ (k + 2) :=
        (le_of_eq (by rw [pow_succ]; ring : 6 * (2⁻¹ : ℝ) ^ (n + 2) = 3 * (2⁻¹ : ℝ) ^ (n + 1)))
          |>.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by omega)) (by norm_num))
      rw [abs_of_nonneg (by linarith [show 0 ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity])]
      refine (le_of_le_of_eq (by norm_num : (1 : ℝ) ≤ 3) ?_).trans
        (mul_le_mul_of_nonneg_right (by linarith : 3 * (2⁻¹ : ℝ) ^ (n + 2) ≤
          3 * (2⁻¹ : ℝ) ^ (k + 2) - 3 * (2⁻¹ : ℝ) ^ (n + 2)) (pow_nonneg zero_le_two _))
      rw [mul_assoc, hcancel, mul_one]

/-- For `0 < α < 1` and `α ≤ β`, the Banach space `IntegralHolderSpace α β` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_integralHolderSpace {α β : ℝ} [IsIntegralHolderExponent α β]
    (hα1 : α < 1) : ¬ FiniteDimensional ℝ (IntegralHolderSpace α β) := by
  have hα0 : 0 < α := IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hαβ : α ≤ β := IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β)
  let v : ℕ → IntegralHolderSpace α β := fun n ↦
    ⟨dyadicTentMap n, memIntegralHolder_of_modulus_le_rpow hα0 hα1 hαβ
      (L := (((2 : ℝ≥0) ^ (n + 2) : ℝ≥0) : ℝ)) fun σ hσ ↦ by
        rw [Real.rpow_one]
        exact ContinuousMap.modulusOfContinuity_le_of_lipschitzWith
          (lipschitzWith_dyadicTentMap n) hσ.1.le⟩
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_iff'.mpr fun s c hsum k hk ↦ ?_
    have heval : (∑ i ∈ s, c i • v i) (dyadicMidpoint k) = 0 := by rw [hsum]; rfl
    have hsum_apply : ∀ u : Finset ℕ, (∑ i ∈ u, c i • v i) (dyadicMidpoint k) =
        ∑ i ∈ u, c i * v i (dyadicMidpoint k) := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih => simp [Finset.sum_insert ha, ih]
    have hv_eq : ∀ i ∈ s, c i * v i (dyadicMidpoint k) = if i = k then c i else 0 := fun i _ ↦ by
      change c i * dyadicTentMap i (dyadicMidpoint k) = if i = k then c i else 0
      rw [dyadicTentMap_apply_midpoint]; split_ifs <;> ring
    rwa [hsum_apply, Finset.sum_congr rfl hv_eq, Finset.sum_ite_eq' s k c,
      ite_eq_left_iff.mpr fun h ↦ (h hk).elim] at heval
  intro hfd
  have hlt : #ℕ < ℵ₀ := hli.lt_aleph0_of_finiteDimensional
  rw [Cardinal.mk_nat] at hlt; exact lt_irrefl ℵ₀ hlt

/-- **Riesz closed-ball noncompactness** in `IntegralHolderSpace α β` (`0 < α < 1`, `α ≤ β`): every
closed ball of radius `r > 0` around `0` has Hausdorff measure of noncompactness equal to `r`. -/
theorem hausdorffNoncompactness_closedBall_integralHolderSpace {α β : ℝ}
    [IsIntegralHolderExponent α β] (hα1 : α < 1) {r : ℝ} (hr : 0 < r) :
    Metric.hausdorffNoncompactness (Metric.closedBall (0 : IntegralHolderSpace α β) r) = r :=
  Metric.hausdorffNoncompactness_closedBall_eq_of_not_finiteDimensional
    (not_finiteDimensional_integralHolderSpace hα1) 0 hr.le

/-- Sharp two-sided bounds on the Appell tail modulus `tailModulusSupReal α β` of the closed ball
`Metric.closedBall 0 r` (`r > 0`) in `IntegralHolderSpace α β` (`0 < α < 1`, `α ≤ β`). -/
theorem tailModulusSupReal_closedBall_bounds {α β : ℝ} [IsIntegralHolderExponent α β]
    (hα1 : α < 1) {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (-(β / α)) * r ^ (β / α) ≤ tailModulusSupReal α β (Metric.closedBall 0 r) ∧
      tailModulusSupReal α β (Metric.closedBall 0 r) ≤ r ^ (β / α) := by
  have hb := hausdorffNoncompactness_rpow_bounds_tailModulusSupReal
    (X := Metric.closedBall (0 : IntegralHolderSpace α β) r) Metric.isBounded_closedBall
  rwa [hausdorffNoncompactness_closedBall_integralHolderSpace hα1 hr] at hb

end InfiniteDimensional

end IntegralHolder
