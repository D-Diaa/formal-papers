/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Moreau–Rockafellar Subdifferential Sum Rule via Relative Interiors

In finite-dimensional real normed spaces, Rockafellar's topological interior qualification in
`PaperLib.Analysis.Convex.FenchelRockafellar` can be relaxed to the **relative interior
qualification**: if the intrinsic (relative) interiors of the effective domains of two proper
convex extended-real functions intersect, then the subdifferential of their sum equals the
Minkowski sum of their subdifferentials everywhere, even when every effective domain has empty
topological interior.

The proof separates the point `(0, μ)` from the convex subset of `(W₁ ⊔ W₂) × ℝ` formed by pairs
`((w₁ - w₂), r)` with `f₁(x₀ + w₁) + f₂(x₀ + w₂) ≤ r`, where `x₀` lies in the common
intrinsic interior and `Wᵢ` is the direction of the affine span of `dom(fᵢ)`. On each `Wᵢ`, the
real representative of `fᵢ` is convex on a neighborhood of `0` in `Wᵢ` and therefore locally
bounded above around `0`; openness of the surjective difference map `W₁ × W₂ → W₁ ⊔ W₂` gives the
separation set nonempty interior in `(W₁ ⊔ W₂) × ℝ`, and linear complement projection extends the
separating functional from `W₁ ⊔ W₂` to the ambient space `E`.

## Main declarations

* `ConvexAnalysis.intrinsicInterior_biInter`, `ConvexAnalysis.intrinsicInterior_iInter`: finite
  intersection formula for intrinsic interiors of convex sets whose intrinsic interiors meet.
* `ConvexAnalysis.subdifferential_finset_sum_subset`: unconditional Minkowski sum inclusion for
  finite sums of extended-real functions on any dual pair.
* `ConvexAnalysis.subdifferential_add_eq_of_inter_intrinsicInterior`,
  `ConvexAnalysis.subdifferential_innerₗ_add_eq_of_inter_intrinsicInterior`: finite-dimensional
  Moreau–Rockafellar subdifferential sum rule under non-disjoint intrinsic interiors of effective
  domains, for `StrongDual ℝ E` and Hilbert-space `innerₗ H`.
* `ConvexAnalysis.subdifferential_finset_sum_eq_of_iInter_intrinsicInterior`,
  `ConvexAnalysis.subdifferential_innerₗ_finset_sum_eq_of_iInter_intrinsicInterior`: extension to
  finite sums indexed by `Finset ι`.
* `ConvexAnalysis.exists_perpendicular_lines_subdifferential_add_eq`: positive `2`-dimensional
  witness on `EuclideanSpace ℝ (Fin 2)` using two perpendicular coordinate axes whose topological
  interiors are empty yet whose intrinsic interiors meet at `0`.
* `ConvexAnalysis.disjoint_intrinsicInterior_negSqrtRay_nonposIndicator`,
  `ConvexAnalysis.negSqrtRay_nonposIndicator_ri_sharpness`: negative sharpness witness showing
  that disjoint intrinsic interiors of effective domains can fail the subdifferential sum rule.
-/

public section
noncomputable section

open AffineSubspace Filter Metric Set TauCeti Topology
open scoped Pointwise RealInnerProductSpace

namespace ConvexAnalysis

/-! ### Private epigraph, sum-domain, and separation helpers -/
section PrivateHelpers

private lemma ne_top_left_of_add_le_coe {a b : EReal} {r : ℝ} (hb : b ≠ ⊥)
    (h : a + b ≤ (r : EReal)) : a ≠ ⊤ := by
  intro ha
  rw [ha, EReal.top_add_of_ne_bot hb, top_le_iff] at h
  exact EReal.coe_ne_top r h

private lemma ne_top_right_of_add_le_coe {a b : EReal} {r : ℝ} (ha : a ≠ ⊥)
    (h : a + b ≤ (r : EReal)) : b ≠ ⊤ := by
  rw [add_comm] at h
  exact ne_top_left_of_add_le_coe ha h

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f₁ f₂ : E → EReal}
    (hf₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ p.2})
    (hf₂ : Convex ℝ {q : E × ℝ | f₂ q.1 ≤ q.2})
    (hf₁_bot : ∀ z, f₁ z ≠ ⊥) (hf₂_bot : ∀ w, f₂ w ≠ ⊥) :
    Convex ℝ {p : E × ℝ | (f₁ + f₂) p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Pi.add_apply] at hp hq ⊢
  have hp₁ := ne_top_left_of_add_le_coe (hf₂_bot p.1) hp
  have hp₂ := ne_top_right_of_add_le_coe (hf₁_bot p.1) hp
  have hq₁ := ne_top_left_of_add_le_coe (hf₂_bot q.1) hq
  have hq₂ := ne_top_right_of_add_le_coe (hf₁_bot q.1) hq
  have hpr : (f₁ p.1).toReal + (f₂ p.1).toReal ≤ p.2 := by
    rw [← EReal.coe_toReal hp₁ (hf₁_bot p.1), ← EReal.coe_toReal hp₂ (hf₂_bot p.1),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
    exact hp
  have hqr : (f₁ q.1).toReal + (f₂ q.1).toReal ≤ q.2 := by
    rw [← EReal.coe_toReal hq₁ (hf₁_bot q.1), ← EReal.coe_toReal hq₂ (hf₂_bot q.1),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    exact hq
  have h1 := le_coe_of_convex_epigraph hf₁ hp₁ hq₁ ha hb hab
  have h2 := le_coe_of_convex_epigraph hf₂ hp₂ hq₂ ha hb hab
  have hcomb : (a • p + b • q).1 = a • p.1 + b • q.1 := rfl
  have hcomb2 : (a • p + b • q).2 = a * p.2 + b * q.2 := rfl
  rw [hcomb, hcomb2]
  refine (add_le_add h1 h2).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith

private lemma finset_sum_ne_bot {E ι : Type*} (s : Finset ι) (f : ι → E → EReal)
    (hf_bot : ∀ i ∈ s, ∀ z, f i z ≠ ⊥) (z : E) : (∑ i ∈ s, f i) z ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Pi.add_apply, ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨hf_bot a (Finset.mem_insert_self a s) z,
      ih (fun i hi w ↦ hf_bot i (Finset.mem_insert_of_mem hi) w)⟩

private lemma finset_sum_ne_top_iff {E ι : Type*} (s : Finset ι) (f : ι → E → EReal)
    (hf_bot : ∀ i ∈ s, ∀ z, f i z ≠ ⊥) (z : E) :
    (∑ i ∈ s, f i) z ≠ ⊤ ↔ ∀ i ∈ s, f i z ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs_bot : ∀ i ∈ s, ∀ w, f i w ≠ ⊥ :=
      fun i hi w ↦ hf_bot i (Finset.mem_insert_of_mem hi) w
    have ha_bot : f a z ≠ ⊥ := hf_bot a (Finset.mem_insert_self a s) z
    have hsum_bot : (∑ i ∈ s, f i) z ≠ ⊥ := finset_sum_ne_bot s f hs_bot z
    rw [Finset.sum_insert ha, Pi.add_apply, Finset.forall_mem_insert, ← ih hs_bot]
    refine ⟨fun h ↦ ⟨fun ht ↦ h (ht ▸ EReal.top_add_of_ne_bot hsum_bot),
        fun ht ↦ h (ht ▸ EReal.add_top_of_ne_bot ha_bot)⟩,
      fun ⟨h1, h2⟩ ↦ EReal.add_ne_top h1 h2⟩

private lemma convex_epigraph_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → EReal)
    (hf : ∀ i ∈ s, Convex ℝ {p : E × ℝ | f i p.1 ≤ p.2})
    (hf_bot : ∀ i ∈ s, ∀ z, f i z ≠ ⊥) :
    Convex ℝ {p : E × ℝ | (∑ i ∈ s, f i) p.1 ≤ p.2} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Pi.zero_apply]
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hp hq ⊢
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  | @insert a s ha ih =>
    have hs_conv := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi))
    have hs_bot := finset_sum_ne_bot s f (fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    exact convex_epigraph_add (hf a (Finset.mem_insert_self a s)) hs_conv
      (hf_bot a (Finset.mem_insert_self a s)) hs_bot

private lemma subdifferential_zero_eq {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] (x : E) :
    subdifferential (topDualPairing ℝ E).flip (0 : E → EReal) x = {0} := by
  ext ℓ
  simp only [mem_subdifferential_iff, Pi.zero_apply, ne_eq, EReal.zero_ne_bot,
    not_false_eq_true, EReal.zero_ne_top, zero_add, LinearMap.flip_apply, topDualPairing_apply,
    mem_singleton_iff, true_and]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h z ↦ by simp [h]⟩
  have h1 : ℓ v ≤ 0 := by
    have hv := h (x + v)
    simpa [← EReal.coe_zero, EReal.coe_le_coe_iff] using hv
  have h2 : -ℓ v ≤ 0 := by
    have hv := h (x - v)
    rw [sub_sub_cancel_left, map_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hv
    exact hv
  rw [zero_apply]
  linarith

private lemma subdifferential_innerₗ_zero_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    subdifferential (innerₗ H) (0 : H → EReal) x = {0} := by
  ext y
  simp only [mem_subdifferential_iff, Pi.zero_apply, ne_eq, EReal.zero_ne_bot,
    not_false_eq_true, EReal.zero_ne_top, zero_add, innerₗ_apply_apply, mem_singleton_iff,
    true_and]
  refine ⟨fun h ↦ ?_, fun h z ↦ by simp [h]⟩
  have hy := h (x + y)
  simp only [add_sub_cancel_left, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    real_inner_self_nonpos] at hy
  exact hy

private lemma exists_norm_lt_bound_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_bot : ∀ z, f z ≠ ⊥)
    {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ {z : E | f z ≠ ⊤}) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ w : (affineSpan ℝ {z : E | f z ≠ ⊤}).direction,
      ‖w‖ < r → f (x₀ + (w : E)) ≠ ⊤ ∧ (f (x₀ + (w : E))).toReal ≤ M := by
  set D : Set E := {z : E | f z ≠ ⊤}
  set W : Submodule ℝ E := (affineSpan ℝ D).direction
  set S : Set W := {w : W | x₀ + (w : E) ∈ D}
  have hS_nhds : S ∈ 𝓝 (0 : W) := setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀
  have h0_int : (0 : W) ∈ interior S := mem_interior_iff_mem_nhds.2 hS_nhds
  let T : W →ᵃ[ℝ] E :=
    { toFun w := x₀ + (w : E)
      linear := W.subtype
      map_vadd' v w := by simp [vadd_eq_add]; abel }
  have hconv_S : ConvexOn ℝ S (fun w : W ↦ (f (x₀ + (w : E))).toReal) :=
    (convexOn_toReal hf hf_bot).comp_affineMap T
  have hcont_at : ContinuousAt (fun w : W ↦ (f (x₀ + (w : E))).toReal) 0 :=
    hconv_S.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds h0_int)
  have hev_bd : ∀ᶠ w : W in 𝓝 (0 : W), (f (x₀ + (w : E))).toReal < (f x₀).toReal + 1 := by
    have h0_val : (fun w : W ↦ (f (x₀ + (w : E))).toReal) 0 < (f x₀).toReal + 1 := by simp
    exact hcont_at.eventually (isOpen_Iio.mem_nhds h0_val)
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hS_nhds hev_bd)
  refine ⟨r, hr, (f x₀).toReal + 1, fun w hw ↦ ?_⟩
  have hmem := hr_ball (by simpa [dist_zero_right] using hw)
  exact ⟨hmem.1, hmem.2.le⟩

private lemma exists_strongDual_sep_of_inter_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f₁ f₂ : E → EReal}
    (hf₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ p.2})
    (hf₂ : Convex ℝ {q : E × ℝ | f₂ q.1 ≤ q.2})
    (hf₁_bot : ∀ z, f₁ z ≠ ⊥) (hf₂_bot : ∀ w, f₂ w ≠ ⊥)
    {x₀ : E}
    (hx₀₁ : x₀ ∈ intrinsicInterior ℝ {z : E | f₁ z ≠ ⊤})
    (hx₀₂ : x₀ ∈ intrinsicInterior ℝ {z : E | f₂ z ≠ ⊤})
    {μ : ℝ} (hμ : ∀ z : E, (μ : EReal) ≤ f₁ z + f₂ z) :
    ∃ η : StrongDual ℝ E, ∀ z₁ z₂ : E, f₁ z₁ ≠ ⊤ → f₂ z₂ ≠ ⊤ →
      μ ≤ (f₁ z₁).toReal + (f₂ z₂).toReal + η (z₁ - z₂) := by
  set D₁ : Set E := {z : E | f₁ z ≠ ⊤}
  set D₂ : Set E := {z : E | f₂ z ≠ ⊤}
  set W₁ : Submodule ℝ E := (affineSpan ℝ D₁).direction
  set W₂ : Submodule ℝ E := (affineSpan ℝ D₂).direction
  set W : Submodule ℝ E := W₁ ⊔ W₂
  have hx₀₁_mem : x₀ ∈ D₁ := intrinsicInterior_subset hx₀₁
  have hx₀₂_mem : x₀ ∈ D₂ := intrinsicInterior_subset hx₀₂
  obtain ⟨r₁, hr₁, M₁, hM₁⟩ := exists_norm_lt_bound_of_mem_intrinsicInterior hf₁ hf₁_bot hx₀₁
  obtain ⟨r₂, hr₂, M₂, hM₂⟩ := exists_norm_lt_bound_of_mem_intrinsicInterior hf₂ hf₂_bot hx₀₂
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let φ : W₁ × W₂ →ₗ[ℝ] W :=
    { toFun p := ⟨(p.1 : E) - (p.2 : E),
        W.sub_mem (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
      map_add' p q := Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' c p := Subtype.ext (by simp [smul_sub]) }
  have hφ_surj : Function.Surjective φ := fun w ↦ by
    obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := Submodule.mem_sup.1 w.2
    refine ⟨(⟨w₁, hw₁⟩, ⟨-w₂, neg_mem hw₂⟩), Subtype.ext ?_⟩
    simpa [φ, sub_neg_eq_add] using hw
  let B₀ : Set (W₁ × W₂) := ball (0 : W₁) r ×ˢ ball (0 : W₂) r
  let U₀ : Set W := φ '' B₀
  have hU₀_open : IsOpen U₀ :=
    (φ.isOpenMap_of_finiteDimensional hφ_surj) B₀ (isOpen_ball.prod isOpen_ball)
  have h0_U₀ : (0 : W) ∈ U₀ :=
    ⟨(0, 0), ⟨mem_ball_self hr, mem_ball_self hr⟩, map_zero φ⟩
  let C : Set (W × ℝ) :=
    {p | ∃ (w₁ : W₁) (w₂ : W₂),
      (w₁ : E) - (w₂ : E) = (p.1 : E) ∧ f₁ (x₀ + (w₁ : E)) + f₂ (x₀ + (w₂ : E)) ≤ (p.2 : EReal)}
  have hC_conv : Convex ℝ C := by
    rintro p ⟨w₁, w₂, hp1, hp2⟩ q ⟨v₁, v₂, hq1, hq2⟩ a b ha hb hab
    have hfw₁ := ne_top_left_of_add_le_coe (hf₂_bot _) hp2
    have hfw₂ := ne_top_right_of_add_le_coe (hf₁_bot _) hp2
    have hfv₁ := ne_top_left_of_add_le_coe (hf₂_bot _) hq2
    have hfv₂ := ne_top_right_of_add_le_coe (hf₁_bot _) hq2
    have hpr : (f₁ (x₀ + (w₁ : E))).toReal + (f₂ (x₀ + (w₂ : E))).toReal ≤ p.2 := by
      rw [← EReal.coe_toReal hfw₁ (hf₁_bot _), ← EReal.coe_toReal hfw₂ (hf₂_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hp2
      exact hp2
    have hqr : (f₁ (x₀ + (v₁ : E))).toReal + (f₂ (x₀ + (v₂ : E))).toReal ≤ q.2 := by
      rw [← EReal.coe_toReal hfv₁ (hf₁_bot _), ← EReal.coe_toReal hfv₂ (hf₂_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hq2
      exact hq2
    refine ⟨a • w₁ + b • v₁, a • w₂ + b • v₂, ?_, ?_⟩
    · simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.fst_add]
      rw [← hp1, ← hq1, smul_sub, smul_sub, sub_add_sub_comm]
    · have ha1 : x₀ + ((a • w₁ + b • v₁ : W₁) : E) =
          a • (x₀ + (w₁ : E)) + b • (x₀ + (v₁ : E)) := by
        calc x₀ + ((a • w₁ + b • v₁ : W₁) : E)
            = (a • x₀ + b • x₀) + (a • (w₁ : E) + b • (v₁ : E)) := by
                rw [← add_smul, hab, one_smul]; rfl
          _ = a • (x₀ + (w₁ : E)) + b • (x₀ + (v₁ : E)) := by
                simp only [smul_add]; abel
      have ha2 : x₀ + ((a • w₂ + b • v₂ : W₂) : E) =
          a • (x₀ + (w₂ : E)) + b • (x₀ + (v₂ : E)) := by
        calc x₀ + ((a • w₂ + b • v₂ : W₂) : E)
            = (a • x₀ + b • x₀) + (a • (w₂ : E) + b • (v₂ : E)) := by
                rw [← add_smul, hab, one_smul]; rfl
          _ = a • (x₀ + (w₂ : E)) + b • (x₀ + (v₂ : E)) := by
                simp only [smul_add]; abel
      rw [ha1, ha2]
      have h1 := le_coe_of_convex_epigraph hf₁ hfw₁ hfv₁ ha hb hab
      have h2 := le_coe_of_convex_epigraph hf₂ hfw₂ hfv₂ ha hb hab
      refine (add_le_add h1 h2).trans ?_
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith
  have hopen_sub : U₀ ×ˢ Ioi (M₁ + M₂) ⊆ C := by
    rintro ⟨u, t⟩ ⟨⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩, ht⟩
    rw [mem_ball_zero_iff] at hw₁ hw₂
    rw [mem_Ioi] at ht
    obtain ⟨h1_top, h1_le⟩ := hM₁ w₁ (hw₁.trans_le (min_le_left _ _))
    obtain ⟨h2_top, h2_le⟩ := hM₂ w₂ (hw₂.trans_le (min_le_right _ _))
    refine ⟨w₁, w₂, rfl, ?_⟩
    rw [← EReal.coe_toReal h1_top (hf₁_bot _), ← EReal.coe_toReal h2_top (hf₂_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  have hC_int_ne : (interior C).Nonempty :=
    ⟨((0 : W), M₁ + M₂ + 1), mem_interior.2
      ⟨U₀ ×ˢ Ioi (M₁ + M₂), hopen_sub, hU₀_open.prod isOpen_Ioi, h0_U₀, lt_add_one _⟩⟩
  have h0_not_int : ((0 : W), μ) ∉ interior C := by
    intro hmem
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ((0 : W), μ - t) ∈ interior C := by
      have hcont : Continuous (fun t : ℝ ↦ ((0 : W), μ - t)) := by fun_prop
      exact (hcont.tendsto' 0 ((0 : W), μ) (by simp)).eventually (isOpen_interior.mem_nhds hmem)
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace hε_pos : 0 < ε := mem_Ioi.1 hε_pos
    obtain ⟨w₁, w₂, hw_eq, hw_le⟩ := interior_subset hε_mem
    have hw12 : (w₁ : E) = (w₂ : E) := sub_eq_zero.1 (by simpa using hw_eq)
    set z : E := x₀ + (w₁ : E)
    have hle : (μ : EReal) ≤ f₁ (x₀ + (w₁ : E)) + f₂ (x₀ + (w₂ : E)) := by
      simpa [z, hw12] using hμ z
    have hlt := hle.trans hw_le
    rw [EReal.coe_le_coe_iff] at hlt
    linarith
  obtain ⟨Φ, hΦ_ne, hΦ_sep⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hC_conv h0_not_int hC_int_ne
  set ℓ_W : StrongDual ℝ W := Φ.comp (ContinuousLinearMap.inl ℝ W ℝ)
  set α : ℝ := Φ (0, 1)
  have hΦ_decomp (w : W) (r_val : ℝ) : Φ (w, r_val) = ℓ_W w + α * r_val := by
    conv_lhs => rw [show ((w, r_val) : W × ℝ) = (w, 0) + r_val • ((0 : W), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    ring
  have h00_mem (t : ℝ) (ht : (f₁ x₀).toReal + (f₂ x₀).toReal ≤ t) : ((0 : W), t) ∈ C := by
    refine ⟨0, 0, by simp, ?_⟩
    simp only [Submodule.coe_zero, add_zero]
    rw [← EReal.coe_toReal hx₀₁_mem (hf₁_bot x₀), ← EReal.coe_toReal hx₀₂_mem (hf₂_bot x₀),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact ht
  have hα_neg : α < 0 := by
    have hα_nonpos : α ≤ 0 := by
      by_contra hα_pos
      push Not at hα_pos
      set t₀ := max ((f₁ x₀).toReal + (f₂ x₀).toReal) (μ + 1)
      have hsep := hΦ_sep ((0 : W), t₀) (h00_mem t₀ (le_max_left _ _))
      rw [hΦ_decomp, hΦ_decomp, map_zero, zero_add, zero_add] at hsep
      nlinarith [le_max_right ((f₁ x₀).toReal + (f₂ x₀).toReal) (μ + 1)]
    refine lt_of_le_of_ne hα_nonpos fun hα0 ↦ ?_
    have hℓ_ne : ℓ_W ≠ 0 := fun h0 ↦ hΦ_ne <| ContinuousLinearMap.ext fun p ↦ by
      rw [← Prod.eta p, hΦ_decomp, h0, hα0]
      simp
    obtain ⟨v, hv_ne⟩ : ∃ v : W, ℓ_W v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hℓ_ne (ContinuousLinearMap.ext hall)
    set u : W := if 0 < ℓ_W v then v else -v
    have hu_pos : 0 < ℓ_W u := by
      by_cases hv : 0 < ℓ_W v
      · simp [u, hv]
      · have hlt : ℓ_W v < 0 := lt_of_le_of_ne (not_lt.1 hv) hv_ne
        simp [u, hv, hlt]
    have hev : ∀ᶠ t : ℝ in 𝓝 0, t • u ∈ U₀ := by
      have hcont : Continuous (fun t : ℝ ↦ t • u) := continuous_id.smul continuous_const
      exact (hcont.tendsto' 0 0 (zero_smul ℝ u)).eventually (hU₀_open.mem_nhds h0_U₀)
    obtain ⟨t, ht_U₀, ht_pos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace ht_pos : 0 < t := mem_Ioi.1 ht_pos
    have hsep := hΦ_sep (t • u, M₁ + M₂ + 1) (hopen_sub ⟨ht_U₀, lt_add_one _⟩)
    rw [hΦ_decomp, hΦ_decomp, hα0, map_zero, map_smul, smul_eq_mul] at hsep
    nlinarith
  set η_W : StrongDual ℝ W := α⁻¹ • ℓ_W
  obtain ⟨Q, hQ⟩ := W.exists_isCompl
  let η : StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (η_W.toLinearMap.comp (W.projectionOnto Q hQ))
  have hη_apply (w : W) : η (w : E) = η_W w := by
    change η_W (W.projectionOnto Q hQ (w : E)) = η_W w
    rw [Submodule.projectionOnto_apply_left hQ w]
  refine ⟨η, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  have hw₁_mem : z₁ - x₀ ∈ W₁ := by
    rw [← vsub_eq_sub]
    exact vsub_mem_direction (subset_affineSpan ℝ D₁ hz₁) (subset_affineSpan ℝ D₁ hx₀₁_mem)
  have hw₂_mem : z₂ - x₀ ∈ W₂ := by
    rw [← vsub_eq_sub]
    exact vsub_mem_direction (subset_affineSpan ℝ D₂ hz₂) (subset_affineSpan ℝ D₂ hx₀₂_mem)
  let w₁ : W₁ := ⟨z₁ - x₀, hw₁_mem⟩
  let w₂ : W₂ := ⟨z₂ - x₀, hw₂_mem⟩
  have hC_mem : (φ (w₁, w₂), (f₁ z₁).toReal + (f₂ z₂).toReal) ∈ C := by
    refine ⟨w₁, w₂, rfl, ?_⟩
    have hz₁_eq : x₀ + (w₁ : E) = z₁ := by simp [w₁]
    have hz₂_eq : x₀ + (w₂ : E) = z₂ := by simp [w₂]
    conv_lhs =>
      rw [hz₁_eq, hz₂_eq, ← EReal.coe_toReal hz₁ (hf₁_bot z₁),
        ← EReal.coe_toReal hz₂ (hf₂_bot z₂), ← EReal.coe_add]
  have hsep := hΦ_sep _ hC_mem
  rw [hΦ_decomp, hΦ_decomp, map_zero, zero_add] at hsep
  have hneg_inv : 0 < -α⁻¹ := neg_pos.2 (inv_lt_zero.2 hα_neg)
  have hmul := mul_le_mul_of_nonneg_left hsep hneg_inv.le
  have hcoe_w : (φ (w₁, w₂) : E) = z₁ - z₂ := by
    change (z₁ - x₀) - (z₂ - x₀) = z₁ - z₂
    abel
  have hη_eq : η (z₁ - z₂) = η_W (φ (w₁, w₂)) := by rw [← hcoe_w, hη_apply]
  have hsimp1 : -α⁻¹ * (ℓ_W (φ (w₁, w₂)) + α * ((f₁ z₁).toReal + (f₂ z₂).toReal)) =
      -η (z₁ - z₂) - ((f₁ z₁).toReal + (f₂ z₂).toReal) := by
    rw [hη_eq]
    simp only [η_W, smul_apply, smul_eq_mul]
    field_simp [hα_neg.ne]
    ring
  have hsimp2 : -α⁻¹ * (α * μ) = -μ := by
    field_simp [hα_neg.ne]
  linarith

end PrivateHelpers

/-! ### Intrinsic interior of finite intersections -/
section IntrinsicInter

/-- **Intrinsic interior of a finite intersection** (Rockafellar, Theorem 6.5): if `C i` (`i ∈ s`)
are convex sets in a real normed space whose intrinsic interiors share a common point, then the
intrinsic interior of `⋂ i ∈ s, C i` equals the intersection `⋂ i ∈ s, intrinsicInterior ℝ (C i)`.
-/
theorem intrinsicInterior_biInter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {s : Finset ι} {C : ι → Set E} (hC : ∀ i ∈ s, Convex ℝ (C i))
    (hne : (⋂ i ∈ s, intrinsicInterior ℝ (C i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i ∈ s, C i) = ⋂ i ∈ s, intrinsicInterior ℝ (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [intrinsicInterior_univ]
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := hne
    simp only [Finset.mem_insert, Set.mem_iInter] at hx
    have hxa : x ∈ intrinsicInterior ℝ (C a) := hx a (Or.inl rfl)
    have hxs : x ∈ ⋂ i ∈ s, intrinsicInterior ℝ (C i) :=
      Set.mem_iInter₂.2 fun i hi ↦ hx i (Or.inr hi)
    have hCs : ∀ i ∈ s, Convex ℝ (C i) := fun i hi ↦ hC i (Finset.mem_insert_of_mem hi)
    have ih_eq := ih hCs ⟨x, hxs⟩
    have hconv_s : Convex ℝ (⋂ i ∈ s, C i) := convex_iInter₂ fun i hi ↦ hCs i hi
    have hmeet : (intrinsicInterior ℝ (C a) ∩ intrinsicInterior ℝ (⋂ i ∈ s, C i)).Nonempty :=
      ⟨x, hxa, ih_eq ▸ hxs⟩
    simp only [Finset.set_biInter_insert]
    rw [intrinsicInterior_inter (hC a (Finset.mem_insert_self a s)) hconv_s hmeet, ih_eq]

/-- Finite-index version of `TauCeti.intrinsicInterior_biInter`. -/
theorem intrinsicInterior_iInter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Finite ι] {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i))
    (hne : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i, C i) = ⋂ i, intrinsicInterior ℝ (C i) := by
  have := Fintype.ofFinite ι
  simpa using intrinsicInterior_biInter (s := Finset.univ) (C := C)
    (fun i _ ↦ hC i) (by simpa using hne)

end IntrinsicInter

/-! ### Moreau–Rockafellar sum rule under relative-interior qualification -/
section RelativeInteriorSumRule

/-- **Unconditional finite-sum inclusion** on an arbitrary real dual pair `(E, F, B)`:
`∑ i ∈ s, ∂_B (f i)(x) ⊆ ∂_B (∑ i ∈ s, f i)(x)`. -/
theorem subdifferential_finset_sum_subset {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (s : Finset ι)
    (f : ι → E → EReal) (x : E) :
    ∑ i ∈ s, subdifferential B (f i) x ⊆ subdifferential B (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rintro y hy
    change y ∈ (0 : Set F) at hy
    rw [Set.mem_zero] at hy
    subst hy
    rw [mem_subdifferential_iff]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_subset_add Subset.rfl ih).trans (subdifferential_add_subset B (f a) _ x)

/-- **Moreau–Rockafellar subdifferential sum rule under the relative interior qualification**
(Rockafellar, Theorem 23.8): on a finite-dimensional real normed space `E`, if `f₁, f₂ : E → EReal`
have convex real epigraphs, never take `⊥`, and the intrinsic interiors of their effective domains
intersect, then `∂(f₁ + f₂)(x) = ∂f₁(x) + ∂f₂(x)` for every `x : E`. -/
theorem subdifferential_add_eq_of_inter_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f₁ f₂ : E → EReal}
    (hf₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ p.2})
    (hf₂ : Convex ℝ {q : E × ℝ | f₂ q.1 ≤ q.2})
    (hf₁_bot : ∀ z, f₁ z ≠ ⊥) (hf₂_bot : ∀ w, f₂ w ≠ ⊥)
    (hri : (intrinsicInterior ℝ {z : E | f₁ z ≠ ⊤} ∩
      intrinsicInterior ℝ {z : E | f₂ z ≠ ⊤}).Nonempty)
    (x : E) :
    subdifferential (topDualPairing ℝ E).flip (f₁ + f₂) x =
      subdifferential (topDualPairing ℝ E).flip f₁ x +
        subdifferential (topDualPairing ℝ E).flip f₂ x := by
  refine Subset.antisymm (fun ℓ hℓ ↦ ?_)
    (subdifferential_add_subset (topDualPairing ℝ E).flip f₁ f₂ x)
  have hsum_top : f₁ x + f₂ x ≠ ⊤ :=
    ne_top_of_mem_subdifferential (topDualPairing ℝ E).flip (f := f₁ + f₂) hℓ
  have hf₁x : f₁ x ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.top_add_of_ne_bot (hf₂_bot x))
  have hf₂x : f₂ x ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.add_top_of_ne_bot (hf₁_bot x))
  let f₁' : E → EReal := fun z ↦ f₁ z - (ℓ z : EReal)
  have hf₁'_conv : Convex ℝ {p : E × ℝ | f₁' p.1 ≤ p.2} :=
    (convex_epigraph_sub_dual_iff f₁ ℓ).2 hf₁
  have hf₁'_bot (z : E) : f₁' z ≠ ⊥ := by
    dsimp only [f₁']
    rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
    exact ⟨hf₁_bot z, EReal.coe_ne_bot _⟩
  have hdom₁' : {z : E | f₁' z ≠ ⊤} = {z : E | f₁ z ≠ ⊤} := by
    ext z
    simp only [mem_ofPred_eq, f₁', ne_eq, sub_eq_add_neg, ← EReal.coe_neg]
    exact ⟨fun h ht ↦ h (ht ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)),
      fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩
  have hf₁'x : f₁' x ≠ ⊤ := by
    change x ∈ {z : E | f₁' z ≠ ⊤}
    rw [hdom₁']
    exact hf₁x
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hri
  have hx₀₁' : x₀ ∈ intrinsicInterior ℝ {z : E | f₁' z ≠ ⊤} := hdom₁' ▸ hx₀₁
  set μ : ℝ := (f₁' x).toReal + (f₂ x).toReal
  have hμ (z : E) : (μ : EReal) ≤ f₁' z + f₂ z := by
    rcases eq_or_ne (f₁ z) ⊤ with hfz | hfz
    · have hfz' : f₁' z = ⊤ := by simp [f₁', hfz]
      rw [hfz', EReal.top_add_of_ne_bot (hf₂_bot z)]
      exact le_top
    rcases eq_or_ne (f₂ z) ⊤ with hgz | hgz
    · rw [hgz, EReal.add_top_of_ne_bot (hf₁'_bot z)]
      exact le_top
    have hsub := add_le_of_mem_subdifferential (topDualPairing ℝ E).flip (f := f₁ + f₂) hℓ z
    change (f₁ x + f₂ x) + (ℓ (z - x) : EReal) ≤ f₁ z + f₂ z at hsub
    rw [map_sub, ← EReal.coe_toReal hf₁x (hf₁_bot x), ← EReal.coe_toReal hf₂x (hf₂_bot x),
      ← EReal.coe_toReal hfz (hf₁_bot z), ← EReal.coe_toReal hgz (hf₂_bot z),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hfz' : f₁' z ≠ ⊤ := by
      change z ∈ {w : E | f₁' w ≠ ⊤}
      rw [hdom₁']
      exact hfz
    have hf₁'x_eq : f₁' x = (((f₁ x).toReal - ℓ x : ℝ) : EReal) := by
      dsimp only [f₁']
      conv_lhs => rw [← EReal.coe_toReal hf₁x (hf₁_bot x), ← EReal.coe_sub]
    have hf₁'z_eq : f₁' z = (((f₁ z).toReal - ℓ z : ℝ) : EReal) := by
      dsimp only [f₁']
      conv_lhs => rw [← EReal.coe_toReal hfz (hf₁_bot z), ← EReal.coe_sub]
    have hf₁'x_r : (f₁' x).toReal = (f₁ x).toReal - ℓ x := by rw [hf₁'x_eq, EReal.toReal_coe]
    have hf₁'z_r : (f₁' z).toReal = (f₁ z).toReal - ℓ z := by rw [hf₁'z_eq, EReal.toReal_coe]
    rw [← EReal.coe_toReal hfz' (hf₁'_bot z), ← EReal.coe_toReal hgz (hf₂_bot z),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [μ]
    linarith
  obtain ⟨η, hη⟩ :=
    exists_strongDual_sep_of_inter_intrinsicInterior hf₁'_conv hf₂ hf₁'_bot hf₂_bot hx₀₁' hx₀₂ hμ
  have hsub_f₁' : -η ∈ subdifferential (topDualPairing ℝ E).flip f₁' x := by
    refine (mem_subdifferential_iff_forall_toReal_add_le (topDualPairing ℝ E).flip hf₁'_bot
      hf₁'x).2 fun z₁ hz₁ ↦ ?_
    have h1 := hη z₁ x hz₁ hf₂x
    change (f₁' x).toReal + (-η) (z₁ - x) ≤ (f₁' z₁).toReal
    rw [neg_apply]
    dsimp only [μ] at h1
    linarith
  have hsub_f₂ : η ∈ subdifferential (topDualPairing ℝ E).flip f₂ x := by
    refine (mem_subdifferential_iff_forall_toReal_add_le (topDualPairing ℝ E).flip hf₂_bot
      hf₂x).2 fun z₂ hz₂ ↦ ?_
    have h2 := hη x z₂ hf₁'x hz₂
    have hneg : η (x - z₂) = -η (z₂ - x) := by rw [← neg_sub z₂ x, map_neg]
    change (f₂ x).toReal + η (z₂ - x) ≤ (f₂ z₂).toReal
    dsimp only [μ] at h2
    linarith
  exact ⟨-η + ℓ, mem_subdifferential_sub_dual_iff.1 hsub_f₁', η, hsub_f₂, by ext v; simp⟩

/-- **Hilbert-space Moreau–Rockafellar subdifferential sum rule via relative interiors** for
`innerₗ H`: if `f₁, f₂ : H → EReal` have convex real epigraphs, never take `⊥`, and the intrinsic
interiors of their effective domains intersect on the finite-dimensional real inner product space
`H`, then `∂(f₁ + f₂)(x) = ∂f₁(x) + ∂f₂(x)` for every `x : H`. -/
theorem subdifferential_innerₗ_add_eq_of_inter_intrinsicInterior {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f₁ f₂ : H → EReal}
    (hf₁ : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ p.2})
    (hf₂ : Convex ℝ {q : H × ℝ | f₂ q.1 ≤ q.2})
    (hf₁_bot : ∀ z, f₁ z ≠ ⊥) (hf₂_bot : ∀ w, f₂ w ≠ ⊥)
    (hri : (intrinsicInterior ℝ {z : H | f₁ z ≠ ⊤} ∩
      intrinsicInterior ℝ {z : H | f₂ z ≠ ⊤}).Nonempty)
    (x : H) :
    subdifferential (innerₗ H) (f₁ + f₂) x =
      subdifferential (innerₗ H) f₁ x + subdifferential (innerₗ H) f₂ x := by
  have htvs := subdifferential_add_eq_of_inter_intrinsicInterior hf₁ hf₂ hf₁_bot hf₂_bot hri x
  ext y
  rw [← mem_subdifferential_topDualPairing_toDual_iff, htvs, Set.mem_add, Set.mem_add]
  constructor
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heq⟩
    set y₁ := (InnerProductSpace.toDual ℝ H).symm ℓ₁
    set y₂ := (InnerProductSpace.toDual ℝ H).symm ℓ₂
    have hy₁ : y₁ ∈ subdifferential (innerₗ H) f₁ x := by
      rw [← mem_subdifferential_topDualPairing_toDual_iff]
      simpa [y₁] using hℓ₁
    have hy₂ : y₂ ∈ subdifferential (innerₗ H) f₂ x := by
      rw [← mem_subdifferential_topDualPairing_toDual_iff]
      simpa [y₂] using hℓ₂
    refine ⟨y₁, hy₁, y₂, hy₂, ?_⟩
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [map_add]
    simpa [y₁, y₂] using heq
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact ⟨InnerProductSpace.toDual ℝ H y₁, mem_subdifferential_topDualPairing_toDual_iff.2 hy₁,
      InnerProductSpace.toDual ℝ H y₂, mem_subdifferential_topDualPairing_toDual_iff.2 hy₂,
      (map_add (InnerProductSpace.toDual ℝ H) y₁ y₂).symm⟩

/-- **Finite-sum Moreau–Rockafellar subdifferential sum rule via relative interiors**: on a
finite-dimensional real normed space `E`, if `f i : E → EReal` (`i ∈ s`) have convex real
epigraphs, never take `⊥`, and the intrinsic interiors of their effective domains share a common
point, then `∂(∑ i ∈ s, f i)(x) = ∑ i ∈ s, ∂(f i)(x)` for every `x : E`. -/
theorem subdifferential_finset_sum_eq_of_iInter_intrinsicInterior {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι) (f : ι → E → EReal)
    (hf : ∀ i ∈ s, Convex ℝ {p : E × ℝ | f i p.1 ≤ p.2})
    (hf_bot : ∀ i ∈ s, ∀ z, f i z ≠ ⊥)
    (hri : (⋂ i ∈ s, intrinsicInterior ℝ {z : E | f i z ≠ ⊤}).Nonempty)
    (x : E) :
    subdifferential (topDualPairing ℝ E).flip (∑ i ∈ s, f i) x =
      ∑ i ∈ s, subdifferential (topDualPairing ℝ E).flip (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [subdifferential_zero_eq x]
    rfl
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, Convex ℝ {p : E × ℝ | f i p.1 ≤ p.2} :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_bot_s : ∀ i ∈ s, ∀ z, f i z ≠ ⊥ :=
      fun i hi z ↦ hf_bot i (Finset.mem_insert_of_mem hi) z
    obtain ⟨x₀, hx₀⟩ := hri
    simp only [Finset.mem_insert, Set.mem_iInter] at hx₀
    have hxa : x₀ ∈ intrinsicInterior ℝ {z : E | f a z ≠ ⊤} := hx₀ a (Or.inl rfl)
    have hxs : x₀ ∈ ⋂ i ∈ s, intrinsicInterior ℝ {z : E | f i z ≠ ⊤} :=
      Set.mem_iInter₂.2 fun i hi ↦ hx₀ i (Or.inr hi)
    have hdom_s : {z : E | (∑ i ∈ s, f i) z ≠ ⊤} = ⋂ i ∈ s, {z : E | f i z ≠ ⊤} := by
      ext z
      simp only [mem_ofPred_eq, Set.mem_iInter]
      exact finset_sum_ne_top_iff s f hf_bot_s z
    have hri_s : x₀ ∈ intrinsicInterior ℝ {z : E | (∑ i ∈ s, f i) z ≠ ⊤} := by
      rw [hdom_s, intrinsicInterior_biInter (fun i hi ↦ convex_setOf_ne_top (hf_s i hi)) ⟨x₀, hxs⟩]
      exact hxs
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      subdifferential_add_eq_of_inter_intrinsicInterior (hf a (Finset.mem_insert_self a s))
        (convex_epigraph_finset_sum s f hf_s hf_bot_s)
        (hf_bot a (Finset.mem_insert_self a s)) (finset_sum_ne_bot s f hf_bot_s)
        ⟨x₀, hxa, hri_s⟩ x,
      ih hf_s hf_bot_s ⟨x₀, hxs⟩]

/-- **Hilbert-space finite-sum Moreau–Rockafellar subdifferential sum rule via relative interiors**
for `innerₗ H`. -/
theorem subdifferential_innerₗ_finset_sum_eq_of_iInter_intrinsicInterior {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Finset ι) (f : ι → H → EReal)
    (hf : ∀ i ∈ s, Convex ℝ {p : H × ℝ | f i p.1 ≤ p.2})
    (hf_bot : ∀ i ∈ s, ∀ z, f i z ≠ ⊥)
    (hri : (⋂ i ∈ s, intrinsicInterior ℝ {z : H | f i z ≠ ⊤}).Nonempty)
    (x : H) :
    subdifferential (innerₗ H) (∑ i ∈ s, f i) x =
      ∑ i ∈ s, subdifferential (innerₗ H) (f i) x := by
  classical
  have htvs := subdifferential_finset_sum_eq_of_iInter_intrinsicInterior s f hf hf_bot hri x
  have h_sum_iff (t : Finset ι) (y : H) :
      InnerProductSpace.toDual ℝ H y ∈
          ∑ i ∈ t, subdifferential (topDualPairing ℝ H).flip (f i) x ↔
        y ∈ ∑ i ∈ t, subdifferential (innerₗ H) (f i) x := by
    induction t using Finset.induction_on generalizing y with
    | empty =>
      simp only [Finset.sum_empty]
      change InnerProductSpace.toDual ℝ H y ∈ ({0} : Set (StrongDual ℝ H)) ↔ y ∈ ({0} : Set H)
      rw [mem_singleton_iff, mem_singleton_iff]
      exact EmbeddingLike.map_eq_zero_iff
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, Set.mem_add]
      constructor
      · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heq⟩
        set y₁ := (InnerProductSpace.toDual ℝ H).symm ℓ₁
        set y₂ := (InnerProductSpace.toDual ℝ H).symm ℓ₂
        have hy₁ : y₁ ∈ subdifferential (innerₗ H) (f a) x := by
          rw [← mem_subdifferential_topDualPairing_toDual_iff]
          simpa [y₁] using hℓ₁
        have hy₂ : y₂ ∈ ∑ i ∈ t, subdifferential (innerₗ H) (f i) x :=
          (ih y₂).1 (by simpa [y₂] using hℓ₂)
        refine ⟨y₁, hy₁, y₂, hy₂, ?_⟩
        apply (InnerProductSpace.toDual ℝ H).injective
        rw [map_add]
        simpa [y₁, y₂] using heq
      · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        exact ⟨InnerProductSpace.toDual ℝ H y₁,
          mem_subdifferential_topDualPairing_toDual_iff.2 hy₁,
          InnerProductSpace.toDual ℝ H y₂, (ih y₂).2 hy₂,
          (map_add (InnerProductSpace.toDual ℝ H) y₁ y₂).symm⟩
  ext y
  rw [← mem_subdifferential_topDualPairing_toDual_iff, htvs, h_sum_iff s y]

end RelativeInteriorSumRule

/-! ### Non-interior witness and relative-interior sharpness -/
section Witnesses

/-- **Positive 2-dimensional non-interior witness** on `EuclideanSpace ℝ (Fin 2)`: the two
perpendicular coordinate axes `L₁ = {x | x 1 = 0}` and `L₂ = {x | x 0 = 0}` are convex sets with
empty topological interiors (so Rockafellar's neighborhood boundedness qualification fails for both
`(ι_{L₁}, ι_{L₂})` and `(ι_{L₂}, ι_{L₁})`), yet their intrinsic interiors both contain `0`, and
`∂(ι_{L₁} + ι_{L₂})(0) = ∂ι_{L₁}(0) + ∂ι_{L₂}(0)` holds both in `StrongDual` and in `innerₗ`,
with `∂(ι_{L₁})(0) = L₂`, `∂(ι_{L₂})(0) = L₁`, and `∂(ι_{L₁} + ι_{L₂})(0) = Set.univ`. -/
theorem exists_perpendicular_lines_subdifferential_add_eq :
    let L₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let L₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    Convex ℝ L₁ ∧ Convex ℝ L₂ ∧
      interior L₁ = ∅ ∧ interior L₂ = ∅ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ L₁ ∩ intrinsicInterior ℝ L₂ ∧
      (¬ ∃ x₀ : EuclideanSpace ℝ (Fin 2),
        erealIndicator L₁ x₀ ≠ ⊤ ∧ erealIndicator L₂ x₀ ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, erealIndicator L₂ w ≤ M) ∧
      (¬ ∃ x₀ : EuclideanSpace ℝ (Fin 2),
        erealIndicator L₂ x₀ ≠ ⊤ ∧ erealIndicator L₁ x₀ ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, erealIndicator L₁ w ≤ M) ∧
      subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
        (erealIndicator L₁ + erealIndicator L₂) 0 =
        subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
          (erealIndicator L₁) 0 +
        subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
          (erealIndicator L₂) 0 ∧
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (erealIndicator L₁ + erealIndicator L₂) 0 =
        subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (erealIndicator L₁) 0 +
        subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (erealIndicator L₂) 0 ∧
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (erealIndicator L₁) 0 = L₂ ∧
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (erealIndicator L₂) 0 = L₁ ∧
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (erealIndicator L₁ + erealIndicator L₂) 0 = Set.univ := by
  intro L₁ L₂
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := L₁
      zero_mem' := by simp [L₁]
      add_mem' {a b} ha hb := by change a 1 + b 1 = 0; rw [ha, hb, add_zero]
      smul_mem' c {a} ha := by change c * a 1 = 0; rw [ha, mul_zero] }
  let V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := L₂
      zero_mem' := by simp [L₂]
      add_mem' {a b} ha hb := by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
      smul_mem' c {a} ha := by change c * a 0 = 0; rw [ha, mul_zero] }
  have hL₁_conv : Convex ℝ L₁ := V₁.convex
  have hL₂_conv : Convex ℝ L₂ := V₂.convex
  have hL₁_int : interior L₁ = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hx_mem : x 1 = 0 := interior_subset hx
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx)
    set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    set y : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • e₁
    have hy_ball : y ∈ ball x r := by
      rw [mem_ball, dist_self_add_left, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    have hy_mem : y 1 = 0 := interior_subset (hr_ball hy_ball)
    have hy_val : y 1 = x 1 + (r / 2) * 1 := by simp [y, e₁]
    linarith
  have hL₂_int : interior L₂ = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hx_mem : x 0 = 0 := interior_subset hx
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx)
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    set y : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • e₀
    have hy_ball : y ∈ ball x r := by
      rw [mem_ball, dist_self_add_left, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    have hy_mem : y 0 = 0 := interior_subset (hr_ball hy_ball)
    have hy_val : y 0 = x 0 + (r / 2) * 1 := by simp [y, e₀]
    linarith
  have h0₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L₁ := by simp [L₁]
  have h0₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L₂ := by simp [L₂]
  have hle₁ : affineSpan ℝ L₁ ≤ V₁.toAffineSubspace :=
    affineSpan_le.2 (Subset.rfl : L₁ ⊆ (V₁.toAffineSubspace : Set _))
  have hle₂ : affineSpan ℝ L₂ ≤ V₂.toAffineSubspace :=
    affineSpan_le.2 (Subset.rfl : L₂ ⊆ (V₂.toAffineSubspace : Set _))
  have h0_ri₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ L₁ :=
    mem_intrinsicInterior_iff_eventually.2
      ⟨subset_affineSpan ℝ L₁ h0₁, Eventually.of_forall fun _ hy ↦ hle₁ hy⟩
  have h0_ri₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ L₂ :=
    mem_intrinsicInterior_iff_eventually.2
      ⟨subset_affineSpan ℝ L₂ h0₂, Eventually.of_forall fun _ hy ↦ hle₂ hy⟩
  have hno_qual₂ : ¬ ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      erealIndicator L₁ x₀ ≠ ⊤ ∧ erealIndicator L₂ x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, erealIndicator L₂ w ≤ M := by
    rintro ⟨x₀, -, -, M, hM⟩
    have hx₀_int : x₀ ∈ interior L₂ := mem_interior_iff_mem_nhds.2 <|
      hM.mono fun w hw ↦ by
        by_contra hwn
        rw [erealIndicator_of_notMem hwn] at hw
        exact EReal.coe_ne_top M (top_le_iff.1 hw)
    rw [hL₂_int] at hx₀_int
    exact hx₀_int
  have hno_qual₁ : ¬ ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      erealIndicator L₂ x₀ ≠ ⊤ ∧ erealIndicator L₁ x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, erealIndicator L₁ w ≤ M := by
    rintro ⟨x₀, -, -, M, hM⟩
    have hx₀_int : x₀ ∈ interior L₁ := mem_interior_iff_mem_nhds.2 <|
      hM.mono fun w hw ↦ by
        by_contra hwn
        rw [erealIndicator_of_notMem hwn] at hw
        exact EReal.coe_ne_top M (top_le_iff.1 hw)
    rw [hL₁_int] at hx₀_int
    exact hx₀_int
  have hdom₁ : {z : EuclideanSpace ℝ (Fin 2) | erealIndicator L₁ z ≠ ⊤} = L₁ := by
    ext z; simp
  have hdom₂ : {z : EuclideanSpace ℝ (Fin 2) | erealIndicator L₂ z ≠ ⊤} = L₂ := by
    ext z; simp
  have hri : (intrinsicInterior ℝ {z | erealIndicator L₁ z ≠ ⊤} ∩
      intrinsicInterior ℝ {z | erealIndicator L₂ z ≠ ⊤}).Nonempty := by
    rw [hdom₁, hdom₂]
    exact ⟨0, h0_ri₁, h0_ri₂⟩
  have hsum_top := subdifferential_add_eq_of_inter_intrinsicInterior
    (convex_epigraph_erealIndicator_iff.2 hL₁_conv)
    (convex_epigraph_erealIndicator_iff.2 hL₂_conv)
    (erealIndicator_ne_bot L₁) (erealIndicator_ne_bot L₂) hri 0
  have hsum_inner := subdifferential_innerₗ_add_eq_of_inter_intrinsicInterior
    (convex_epigraph_erealIndicator_iff.2 hL₁_conv)
    (convex_epigraph_erealIndicator_iff.2 hL₂_conv)
    (erealIndicator_ne_bot L₁) (erealIndicator_ne_bot L₂) hri 0
  have hsub₁ : subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (erealIndicator L₁) 0 = L₂ := by
    ext y
    simp only [mem_subdifferential_iff, erealIndicator_of_mem h0₁, ne_eq,
      EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add, sub_zero,
      innerₗ_apply_apply, true_and]
    refine ⟨fun h ↦ ?_, fun hy x ↦ ?_⟩
    · set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have he₀ : e₀ ∈ L₁ := by simp [L₁, e₀]
      have hneg_e₀ : -e₀ ∈ L₁ := V₁.neg_mem he₀
      have hp := h e₀
      have hn := h (-e₀)
      rw [erealIndicator_of_mem he₀, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp
      rw [erealIndicator_of_mem hneg_e₀, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        inner_neg_left] at hn
      have hval : ⟪e₀, y⟫ = y 0 := by
        simp [PiLp.inner_apply, e₀]
      change y 0 = 0
      linarith
    · by_cases hx : x ∈ L₁
      · rw [erealIndicator_of_mem hx, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        have hx1 : x 1 = 0 := hx
        have hy0 : y 0 = 0 := hy
        have hval : ⟪x, y⟫ = 0 := by
          simp [PiLp.inner_apply, Fin.sum_univ_two, hx1, hy0]
        exact hval.le
      · rw [erealIndicator_of_notMem hx]
        exact le_top
  have hsub₂ : subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (erealIndicator L₂) 0 = L₁ := by
    ext y
    simp only [mem_subdifferential_iff, erealIndicator_of_mem h0₂, ne_eq,
      EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add, sub_zero,
      innerₗ_apply_apply, true_and]
    refine ⟨fun h ↦ ?_, fun hy x ↦ ?_⟩
    · set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have he₁ : e₁ ∈ L₂ := by simp [L₂, e₁]
      have hneg_e₁ : -e₁ ∈ L₂ := V₂.neg_mem he₁
      have hp := h e₁
      have hn := h (-e₁)
      rw [erealIndicator_of_mem he₁, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp
      rw [erealIndicator_of_mem hneg_e₁, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        inner_neg_left] at hn
      have hval : ⟪e₁, y⟫ = y 1 := by
        simp [PiLp.inner_apply, e₁]
      change y 1 = 0
      linarith
    · by_cases hx : x ∈ L₂
      · rw [erealIndicator_of_mem hx, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        have hx0 : x 0 = 0 := hx
        have hy1 : y 1 = 0 := hy
        have hval : ⟪x, y⟫ = 0 := by
          simp [PiLp.inner_apply, Fin.sum_univ_two, hx0, hy1]
        exact hval.le
      · rw [erealIndicator_of_notMem hx]
        exact le_top
  have hsub_sum_univ : subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (erealIndicator L₁ + erealIndicator L₂) 0 = Set.univ := by
    ext y
    simp only [mem_univ, iff_true, mem_subdifferential_iff, Pi.add_apply,
      erealIndicator_of_mem h0₁, erealIndicator_of_mem h0₂, add_zero, ne_eq,
      EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add, sub_zero,
      innerₗ_apply_apply, true_and]
    intro x
    by_cases hx₁ : x ∈ L₁
    · by_cases hx₂ : x ∈ L₂
      · have hx0 : x = 0 := by
          ext i
          fin_cases i
          · exact hx₂
          · exact hx₁
        rw [hx0, erealIndicator_of_mem h0₁, erealIndicator_of_mem h0₂, add_zero]
        simp
      · rw [erealIndicator_of_mem hx₁, erealIndicator_of_notMem hx₂, zero_add]
        exact le_top
    · rw [erealIndicator_of_notMem hx₁, EReal.top_add_of_ne_bot (erealIndicator_ne_bot L₂ x)]
      exact le_top
  exact ⟨hL₁_conv, hL₂_conv, hL₁_int, hL₂_int, ⟨h0_ri₁, h0_ri₂⟩, hno_qual₂, hno_qual₁,
    hsum_top, hsum_inner, hsub₁, hsub₂, hsub_sum_univ⟩

/-- **Disjoint relative interiors in the 1D qualification counterexample**: on `ℝ`, the effective
domains of `TauCeti.negSqrtRay` and `TauCeti.nonposIndicator` are `[0, ∞)` and `(-∞, 0]`, whose
intrinsic interiors `(0, ∞)` and `(-∞, 0)` are disjoint. -/
theorem disjoint_intrinsicInterior_negSqrtRay_nonposIndicator :
    intrinsicInterior ℝ {x : ℝ | negSqrtRay x ≠ ⊤} ∩
      intrinsicInterior ℝ {x : ℝ | nonposIndicator x ≠ ⊤} = ∅ := by
  have hdom₁ : {x : ℝ | negSqrtRay x ≠ ⊤} = Ici (0 : ℝ) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici, negSqrtRay_def, ne_eq, ite_eq_right_iff,
      EReal.coe_ne_top, imp_false, not_not]
  have hdom₂ : {x : ℝ | nonposIndicator x ≠ ⊤} = Iic (0 : ℝ) := by
    ext x
    simp only [mem_ofPred_eq, mem_Iic, nonposIndicator_def, ne_eq, ite_eq_right_iff,
      EReal.zero_ne_top, imp_false, not_not]
  have hri₁ : intrinsicInterior ℝ (Ici (0 : ℝ)) = Ioi 0 := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (by rw [← interior_Ici]; exact interior_subset_intrinsicInterior)
    rw [mem_intrinsicInterior_iff_eventually] at hx
    have hx_nonneg : 0 ≤ x := mem_Ici.1
      (intrinsicInterior_subset (mem_intrinsicInterior_iff_eventually.2 hx))
    have hmem_span (y : ℝ) : y ∈ affineSpan ℝ (Ici (0 : ℝ)) := by
      have hy : AffineMap.lineMap (0 : ℝ) (1 : ℝ) y ∈ affineSpan ℝ (Ici (0 : ℝ)) :=
        AffineMap.lineMap_mem y (subset_affineSpan ℝ _ (by norm_num))
          (subset_affineSpan ℝ _ (by norm_num))
      simpa [AffineMap.lineMap_apply] using hy
    have hev : ∀ᶠ y in 𝓝 x, 0 ≤ y := hx.2.mono fun y hy ↦ mem_Ici.1 (hy (hmem_span y))
    refine lt_of_le_of_ne hx_nonneg ?_
    rintro rfl
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.1 hev
    have hneg := hδ_ball (y := -(δ / 2)) (by
      rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    linarith
  have hri₂ : intrinsicInterior ℝ (Iic (0 : ℝ)) = Iio 0 := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (by rw [← interior_Iic]; exact interior_subset_intrinsicInterior)
    rw [mem_intrinsicInterior_iff_eventually] at hx
    have hx_nonpos : x ≤ 0 := mem_Iic.1
      (intrinsicInterior_subset (mem_intrinsicInterior_iff_eventually.2 hx))
    have hmem_span (y : ℝ) : y ∈ affineSpan ℝ (Iic (0 : ℝ)) := by
      have hy : AffineMap.lineMap (0 : ℝ) (-1 : ℝ) (-y) ∈ affineSpan ℝ (Iic (0 : ℝ)) :=
        AffineMap.lineMap_mem (-y) (subset_affineSpan ℝ _ (by norm_num))
          (subset_affineSpan ℝ _ (by norm_num))
      simpa [AffineMap.lineMap_apply] using hy
    have hev : ∀ᶠ y in 𝓝 x, y ≤ 0 := hx.2.mono fun y hy ↦ mem_Iic.1 (hy (hmem_span y))
    refine lt_of_le_of_ne hx_nonpos ?_
    rintro rfl
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.1 hev
    have hpos := hδ_ball (y := δ / 2) (by
      rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
    linarith
  rw [hdom₁, hdom₂, hri₁, hri₂]
  exact eq_empty_of_forall_notMem fun x hx ↦ hx.1.not_gt hx.2

/-- **Sharpness witness pairing disjoint intrinsic interiors with strict inclusion**:
`TauCeti.negSqrtRay` and `TauCeti.nonposIndicator` are proper, lower semicontinuous, and convex,
their effective domains meet at `{0}` with disjoint intrinsic interiors, and
`∂(negSqrtRay)(0) + ∂(nonposIndicator)(0) = ∅ ⊂ ∂(negSqrtRay + nonposIndicator)(0) = Set.univ`. -/
theorem negSqrtRay_nonposIndicator_ri_sharpness :
    IsProper negSqrtRay ∧ IsProper nonposIndicator ∧
      LowerSemicontinuous negSqrtRay ∧ LowerSemicontinuous nonposIndicator ∧
      Convex ℝ {p : ℝ × ℝ | negSqrtRay p.1 ≤ p.2} ∧
      Convex ℝ {p : ℝ × ℝ | nonposIndicator p.1 ≤ p.2} ∧
      intrinsicInterior ℝ {x : ℝ | negSqrtRay x ≠ ⊤} ∩
        intrinsicInterior ℝ {x : ℝ | nonposIndicator x ≠ ⊤} = ∅ ∧
      subdifferential (topDualPairing ℝ ℝ).flip negSqrtRay 0 +
          subdifferential (topDualPairing ℝ ℝ).flip nonposIndicator 0 = ∅ ∧
      subdifferential (topDualPairing ℝ ℝ).flip negSqrtRay 0 +
          subdifferential (topDualPairing ℝ ℝ).flip nonposIndicator 0 ⊂
        subdifferential (topDualPairing ℝ ℝ).flip (negSqrtRay + nonposIndicator) 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := subdifferential_negSqrtRay_ssubset_add
  exact ⟨h1, h2, h3, h4, h5, h6,
    disjoint_intrinsicInterior_negSqrtRay_nonposIndicator, h7, h8⟩

end Witnesses

end ConvexAnalysis
end
end
