/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.Gradient

/-!
# Parabolic Second-Order Semijets and Their Closures

Second-order parabolic semijets $\mathcal{P}^{2,\pm}_{\Omega \times I} u(x, t)$ and their
closures $\overline{\mathcal{P}}^{2,\pm}_{\Omega \times I} u(x, t)$ on real inner product spaces.

## Main declarations

* `TauCeti.PDE.parabolicUpperSemijet`, `TauCeti.PDE.parabolicLowerSemijet`,
  `TauCeti.PDE.closedParabolicUpperSemijet`, `TauCeti.PDE.closedParabolicLowerSemijet` with
  `_def` and `@[simp, grind =]` membership lemmas.
* Negation duality, inclusion into closure, Loewner monotonicity, diagonal closedness,
  constant-shift and positive-scaling invariance, spatial quadratic addition, separable $C^{2,1}$
  addition, positive affine time rescaling, elliptic space-time projection, smooth touching
  forward bridges, and local time-Lipschitz bounds on the temporal slope `b`.
* Positive and negative non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Parabolic Second-Order Semijets and Closures -/

section ParabolicSemijets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order parabolic upper semijet $\mathcal{P}^{2,+}_{\Omega \times I} u(x, t)$. -/
def parabolicUpperSemijet (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    Set (ℝ × E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
    ∀ ε > 0, ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t),
      u z.1 z.2 ≤ u x t + q.1 * (z.2 - t) + ⟪q.2.1, z.1 - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪q.2.2 (z.1 - x), z.1 - x⟫_ℝ + ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2)}

/-- Second-order parabolic lower semijet $\mathcal{P}^{2,-}_{\Omega \times I} u(x, t)$. -/
def parabolicLowerSemijet (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    Set (ℝ × E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
    ∀ ε > 0, ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t),
      u x t + q.1 * (z.2 - t) + ⟪q.2.1, z.1 - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪q.2.2 (z.1 - x), z.1 - x⟫_ℝ - ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2) ≤ u z.1 z.2}

/-- Closure $\overline{\mathcal{P}}^{2,+}_{\Omega \times I} u(x, t)$ of the parabolic upper
semijet. -/
def closedParabolicUpperSemijet (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    Set (ℝ × E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
    ∃ (xs : ℕ → E) (ts : ℕ → ℝ) (bs : ℕ → ℝ) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
      (∀ k, (bs k, ps k, Xs k) ∈ parabolicUpperSemijet Ω I u (xs k) (ts k)) ∧
      Tendsto xs atTop (𝓝 x) ∧ Tendsto ts atTop (𝓝 t) ∧
      Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)) ∧
      Tendsto bs atTop (𝓝 q.1) ∧ Tendsto ps atTop (𝓝 q.2.1) ∧ Tendsto Xs atTop (𝓝 q.2.2)}

/-- Closure $\overline{\mathcal{P}}^{2,-}_{\Omega \times I} u(x, t)$ of the parabolic lower
semijet. -/
def closedParabolicLowerSemijet (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    Set (ℝ × E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
    ∃ (xs : ℕ → E) (ts : ℕ → ℝ) (bs : ℕ → ℝ) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
      (∀ k, (bs k, ps k, Xs k) ∈ parabolicLowerSemijet Ω I u (xs k) (ts k)) ∧
      Tendsto xs atTop (𝓝 x) ∧ Tendsto ts atTop (𝓝 t) ∧
      Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)) ∧
      Tendsto bs atTop (𝓝 q.1) ∧ Tendsto ps atTop (𝓝 q.2.1) ∧ Tendsto Xs atTop (𝓝 q.2.2)}

/-- Definitional unfolding of `parabolicUpperSemijet`. -/
theorem parabolicUpperSemijet_def (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    parabolicUpperSemijet Ω I u x t =
      {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
        ∀ ε > 0, ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t),
          u z.1 z.2 ≤ u x t + q.1 * (z.2 - t) + ⟪q.2.1, z.1 - x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪q.2.2 (z.1 - x), z.1 - x⟫_ℝ + ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2)} := by
  rw [parabolicUpperSemijet]

/-- Definitional unfolding of `parabolicLowerSemijet`. -/
theorem parabolicLowerSemijet_def (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    parabolicLowerSemijet Ω I u x t =
      {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
        ∀ ε > 0, ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t),
          u x t + q.1 * (z.2 - t) + ⟪q.2.1, z.1 - x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪q.2.2 (z.1 - x), z.1 - x⟫_ℝ - ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2) ≤
            u z.1 z.2} := by
  rw [parabolicLowerSemijet]

/-- Definitional unfolding of `closedParabolicUpperSemijet`. -/
theorem closedParabolicUpperSemijet_def (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    closedParabolicUpperSemijet Ω I u x t =
      {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
        ∃ (xs : ℕ → E) (ts : ℕ → ℝ) (bs : ℕ → ℝ) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
          (∀ k, (bs k, ps k, Xs k) ∈ parabolicUpperSemijet Ω I u (xs k) (ts k)) ∧
          Tendsto xs atTop (𝓝 x) ∧ Tendsto ts atTop (𝓝 t) ∧
          Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)) ∧
          Tendsto bs atTop (𝓝 q.1) ∧ Tendsto ps atTop (𝓝 q.2.1) ∧ Tendsto Xs atTop (𝓝 q.2.2)} := by
  rw [closedParabolicUpperSemijet]

/-- Definitional unfolding of `closedParabolicLowerSemijet`. -/
theorem closedParabolicLowerSemijet_def (Ω : Set E) (I : Set ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    closedParabolicLowerSemijet Ω I u x t =
      {q | x ∈ Ω ∧ t ∈ I ∧ q.2.2.IsSymmetric ∧
        ∃ (xs : ℕ → E) (ts : ℕ → ℝ) (bs : ℕ → ℝ) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
          (∀ k, (bs k, ps k, Xs k) ∈ parabolicLowerSemijet Ω I u (xs k) (ts k)) ∧
          Tendsto xs atTop (𝓝 x) ∧ Tendsto ts atTop (𝓝 t) ∧
          Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)) ∧
          Tendsto bs atTop (𝓝 q.1) ∧ Tendsto ps atTop (𝓝 q.2.1) ∧ Tendsto Xs atTop (𝓝 q.2.2)} := by
  rw [closedParabolicLowerSemijet]

@[simp, grind =]
theorem mem_parabolicUpperSemijet_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ parabolicUpperSemijet Ω I u x t ↔
      x ∈ Ω ∧ t ∈ I ∧ X.IsSymmetric ∧
        ∀ ε > 0, ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t),
          u z.1 z.2 ≤ u x t + b * (z.2 - t) + ⟪p, z.1 - x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪X (z.1 - x), z.1 - x⟫_ℝ + ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2) := by
  rw [parabolicUpperSemijet_def]; rfl

@[simp, grind =]
theorem mem_parabolicLowerSemijet_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ parabolicLowerSemijet Ω I u x t ↔
      x ∈ Ω ∧ t ∈ I ∧ X.IsSymmetric ∧
        ∀ ε > 0, ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t),
          u x t + b * (z.2 - t) + ⟪p, z.1 - x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪X (z.1 - x), z.1 - x⟫_ℝ - ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2) ≤
            u z.1 z.2 := by
  rw [parabolicLowerSemijet_def]; rfl

@[simp, grind =]
theorem mem_closedParabolicUpperSemijet_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t ↔
      x ∈ Ω ∧ t ∈ I ∧ X.IsSymmetric ∧
        ∃ (xs : ℕ → E) (ts : ℕ → ℝ) (bs : ℕ → ℝ) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
          (∀ k, (bs k, ps k, Xs k) ∈ parabolicUpperSemijet Ω I u (xs k) (ts k)) ∧
          Tendsto xs atTop (𝓝 x) ∧ Tendsto ts atTop (𝓝 t) ∧
          Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)) ∧
          Tendsto bs atTop (𝓝 b) ∧ Tendsto ps atTop (𝓝 p) ∧ Tendsto Xs atTop (𝓝 X) := by
  rw [closedParabolicUpperSemijet_def]; rfl

@[simp, grind =]
theorem mem_closedParabolicLowerSemijet_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t ↔
      x ∈ Ω ∧ t ∈ I ∧ X.IsSymmetric ∧
        ∃ (xs : ℕ → E) (ts : ℕ → ℝ) (bs : ℕ → ℝ) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
          (∀ k, (bs k, ps k, Xs k) ∈ parabolicLowerSemijet Ω I u (xs k) (ts k)) ∧
          Tendsto xs atTop (𝓝 x) ∧ Tendsto ts atTop (𝓝 t) ∧
          Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)) ∧
          Tendsto bs atTop (𝓝 b) ∧ Tendsto ps atTop (𝓝 p) ∧ Tendsto Xs atTop (𝓝 X) := by
  rw [closedParabolicLowerSemijet_def]; rfl

private lemma isSymmetric_neg_iff_par {X : E →L[ℝ] E} : (-X).IsSymmetric ↔ X.IsSymmetric :=
  ⟨fun h v w ↦ by simpa [ContinuousLinearMap.coe_coe] using h v w,
   fun h v w ↦ by simpa [ContinuousLinearMap.coe_coe] using h v w⟩

private lemma isSymmetric_smul_iff_par {c : ℝ} (hc : c ≠ 0) {X : E →L[ℝ] E} :
    (c • X).IsSymmetric ↔ X.IsSymmetric :=
  ⟨fun h v w ↦ mul_left_cancel₀ hc (by
      simpa [ContinuousLinearMap.coe_coe, real_inner_smul_left, real_inner_smul_right] using h v w),
   fun h v w ↦ by
      simpa [ContinuousLinearMap.coe_coe, real_inner_smul_left, real_inner_smul_right] using
        congrArg (c * ·) (h v w)⟩

private lemma isSymmetric_smul_id (c : ℝ) : (c • ContinuousLinearMap.id ℝ E).IsSymmetric :=
  fun v w ↦ by simp [real_inner_smul_left, real_inner_smul_right]

/-- Exact negation duality between parabolic lower and upper semijets. -/
theorem mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ parabolicLowerSemijet Ω I u x t ↔
      (-b, -p, -X) ∈ parabolicUpperSemijet Ω I (fun y s ↦ -u y s) x t := by
  simp only [mem_parabolicLowerSemijet_iff, mem_parabolicUpperSemijet_iff, isSymmetric_neg_iff_par,
    inner_neg_left, _root_.neg_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ eventually_congr (.of_forall fun _ ↦
      ⟨by intros; linarith, by intros; linarith⟩)

/-- Exact negation duality between parabolic upper and lower semijets. -/
theorem mem_parabolicUpperSemijet_iff_neg_mem_parabolicLowerSemijet {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ parabolicUpperSemijet Ω I u x t ↔
      (-b, -p, -X) ∈ parabolicLowerSemijet Ω I (fun y s ↦ -u y s) x t := by
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet, neg_neg, neg_neg, neg_neg]
  simp only [neg_neg]

/-- Exact negation duality between closed parabolic lower and upper semijets. -/
theorem mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet {Ω : Set E}
    {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t ↔
      (-b, -p, -X) ∈ closedParabolicUpperSemijet Ω I (fun y s ↦ -u y s) x t := by
  simp only [mem_closedParabolicLowerSemijet_iff, mem_closedParabolicUpperSemijet_iff,
    isSymmetric_neg_iff_par]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    exact ⟨xs, ts, fun k ↦ -bs k, fun k ↦ -ps k, fun k ↦ -Xs k,
      fun k ↦ mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet.mp (hmem k),
      hxs, hts, hus.neg, hbs.neg, hps.neg, hXs.neg⟩
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    exact ⟨xs, ts, fun k ↦ -bs k, fun k ↦ -ps k, fun k ↦ -Xs k, fun k ↦ by
        rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet, neg_neg, neg_neg, neg_neg]
        exact hmem k,
      hxs, hts, by simpa using hus.neg, by simpa using hbs.neg,
      by simpa using hps.neg, by simpa using hXs.neg⟩

/-- Exact negation duality between closed parabolic upper and lower semijets. -/
theorem mem_closedParabolicUpperSemijet_iff_neg_mem_closedParabolicLowerSemijet {Ω : Set E}
    {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t ↔
      (-b, -p, -X) ∈ closedParabolicLowerSemijet Ω I (fun y s ↦ -u y s) x t := by
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    neg_neg, neg_neg, neg_neg]; simp only [neg_neg]

/-- Inclusion of `parabolicUpperSemijet` into `closedParabolicUpperSemijet`. -/
theorem parabolicUpperSemijet_subset_closedParabolicUpperSemijet (Ω : Set E) (I : Set ℝ)
    (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    parabolicUpperSemijet Ω I u x t ⊆ closedParabolicUpperSemijet Ω I u x t := fun ⟨b, p, X⟩ h ↦ by
  rw [mem_parabolicUpperSemijet_iff] at h; rw [mem_closedParabolicUpperSemijet_iff]
  exact ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ x, fun _ ↦ t, fun _ ↦ b, fun _ ↦ p, fun _ ↦ X,
    fun _ ↦ mem_parabolicUpperSemijet_iff.mpr h, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Inclusion of `parabolicLowerSemijet` into `closedParabolicLowerSemijet`. -/
theorem parabolicLowerSemijet_subset_closedParabolicLowerSemijet (Ω : Set E) (I : Set ℝ)
    (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    parabolicLowerSemijet Ω I u x t ⊆ closedParabolicLowerSemijet Ω I u x t := fun ⟨_, _, _⟩ h ↦
  mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet.mpr <|
    parabolicUpperSemijet_subset_closedParabolicUpperSemijet Ω I (fun y s ↦ -u y s) x t
      (mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet.mp h)

/-- Parabolic upper semijets are upward closed in the Loewner order. -/
theorem parabolicUpperSemijet_mono_right {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X Y : E →L[ℝ] E} (h : (b, p, X) ∈ parabolicUpperSemijet Ω I u x t)
    (hY : Y.IsSymmetric) (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    (b, p, Y) ∈ parabolicUpperSemijet Ω I u x t := by
  rw [mem_parabolicUpperSemijet_iff] at h ⊢
  exact ⟨h.1, h.2.1, hY, fun ε hε ↦ (h.2.2.2 ε hε).mono fun z hz ↦ by linarith [hXY (z.1 - x)]⟩

/-- Parabolic lower semijets are downward closed in the Loewner order. -/
theorem parabolicLowerSemijet_mono_right {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X Y : E →L[ℝ] E} (h : (b, p, X) ∈ parabolicLowerSemijet Ω I u x t)
    (hY : Y.IsSymmetric) (hYX : ∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) :
    (b, p, Y) ∈ parabolicLowerSemijet Ω I u x t :=
  mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet.mpr <|
    parabolicUpperSemijet_mono_right
      (mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet.mp h)
      (isSymmetric_neg_iff_par.mpr hY) fun v ↦ by
        simpa [_root_.neg_apply, inner_neg_left] using hYX v

/-- Closed parabolic upper semijets are upward closed in the Loewner order. -/
theorem closedParabolicUpperSemijet_mono_right {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X Y : E →L[ℝ] E} (h : (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t)
    (hY : Y.IsSymmetric) (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    (b, p, Y) ∈ closedParabolicUpperSemijet Ω I u x t := by
  obtain ⟨hx, ht, hX, xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩ :=
    mem_closedParabolicUpperSemijet_iff.mp h
  refine mem_closedParabolicUpperSemijet_iff.mpr ⟨hx, ht, hY, xs, ts, bs, ps,
    fun k ↦ Xs k + (Y - X), fun k ↦ parabolicUpperSemijet_mono_right (hmem k)
      (by simpa [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub] using
        (mem_parabolicUpperSemijet_iff.mp (hmem k)).2.2.1.add (hY.sub hX))
      (fun v ↦ by simp [inner_add_left, inner_sub_left]; linarith [hXY v]),
    hxs, hts, hus, hbs, hps, by simpa using hXs.add (tendsto_const_nhds (x := Y - X))⟩

/-- Closed parabolic lower semijets are downward closed in the Loewner order. -/
theorem closedParabolicLowerSemijet_mono_right {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x p : E}
    {t b : ℝ} {X Y : E →L[ℝ] E} (h : (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t)
    (hY : Y.IsSymmetric) (hYX : ∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) :
    (b, p, Y) ∈ closedParabolicLowerSemijet Ω I u x t :=
  mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet.mpr <|
    closedParabolicUpperSemijet_mono_right
      (mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet.mp h)
      (isSymmetric_neg_iff_par.mpr hY) fun v ↦ by
        simpa [_root_.neg_apply, inner_neg_left] using hYX v

private lemma tendsto_of_dist_lt_inv {α : Type*} [PseudoMetricSpace α] {a : α} {f g : ℕ → α}
    (hg : Tendsto g atTop (𝓝 a)) (hfg : ∀ k, dist (f k) (g k) < 1 / ((k : ℝ) + 1)) :
    Tendsto f atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop] at hg ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hg (ε / 2) (half_pos hε); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk2 : (2 / ε : ℝ) < (k : ℝ) + 1 :=
    hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans (hk.trans (Nat.le_succ k)))
  have h2 : 1 / ((k : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hk2 (half_pos hε)
    have hcancel : ε / 2 * (2 / ε) = 1 := by field_simp [hε.ne']
    linarith
  exact (dist_triangle (f k) (g k) a).trans_lt
    (by linarith [hN₁ k ((le_max_left _ _).trans hk), hfg k])

/-- **Diagonal closedness of `closedParabolicUpperSemijet`**. -/
theorem mem_closedParabolicUpperSemijet_of_tendsto {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (hx : x ∈ Ω) (ht : t ∈ I)
    {xs : ℕ → E} {ts : ℕ → ℝ} {bs : ℕ → ℝ} {ps : ℕ → E} {Xs : ℕ → E →L[ℝ] E}
    (hmem : ∀ k, (bs k, ps k, Xs k) ∈ closedParabolicUpperSemijet Ω I u (xs k) (ts k))
    (hxs : Tendsto xs atTop (𝓝 x)) (hts : Tendsto ts atTop (𝓝 t))
    (hus : Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)))
    (hbs : Tendsto bs atTop (𝓝 b)) (hps : Tendsto ps atTop (𝓝 p)) (hXs : Tendsto Xs atTop (𝓝 X)) :
    (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t := by
  have hdiag : ∀ k : ℕ, ∃ (x' : E) (t' b' : ℝ) (p' : E) (X' : E →L[ℝ] E),
      (b', p', X') ∈ parabolicUpperSemijet Ω I u x' t' ∧
      dist x' (xs k) < 1 / ((k : ℝ) + 1) ∧ dist t' (ts k) < 1 / ((k : ℝ) + 1) ∧
      dist (u x' t') (u (xs k) (ts k)) < 1 / ((k : ℝ) + 1) ∧
      dist b' (bs k) < 1 / ((k : ℝ) + 1) ∧ dist p' (ps k) < 1 / ((k : ℝ) + 1) ∧
      dist X' (Xs k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨-, -, -, xj, tj, bj, pj, Xj, hj, hxj, htj, huj, hbj, hpj, hXj⟩ :=
      mem_closedParabolicUpperSemijet_iff.mp (hmem k)
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev : ∀ᶠ j in atTop,
        dist (xj j) (xs k) < 1 / ((k : ℝ) + 1) ∧ dist (tj j) (ts k) < 1 / ((k : ℝ) + 1) ∧
        dist (u (xj j) (tj j)) (u (xs k) (ts k)) < 1 / ((k : ℝ) + 1) ∧
        dist (bj j) (bs k) < 1 / ((k : ℝ) + 1) ∧ dist (pj j) (ps k) < 1 / ((k : ℝ) + 1) ∧
        dist (Xj j) (Xs k) < 1 / ((k : ℝ) + 1) := by
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hxj _ hε),
        eventually_atTop.mpr (Metric.tendsto_atTop.mp htj _ hε),
        eventually_atTop.mpr (Metric.tendsto_atTop.mp huj _ hε),
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hbj _ hε),
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hpj _ hε),
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hXj _ hε)] with j h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨j, h1, h2, h3, h4, h5, h6⟩ := hev.exists
    exact ⟨xj j, tj j, bj j, pj j, Xj j, hj j, h1, h2, h3, h4, h5, h6⟩
  choose xs' ts' bs' ps' Xs' hmem' hx' ht' hu' hb' hp' hX' using hdiag
  exact mem_closedParabolicUpperSemijet_iff.mpr ⟨hx, ht,
    isSymmetric_of_tendsto (fun k ↦ (mem_closedParabolicUpperSemijet_iff.mp (hmem k)).2.2.1) hXs,
    xs', ts', bs', ps', Xs', hmem', tendsto_of_dist_lt_inv hxs hx', tendsto_of_dist_lt_inv hts ht',
    tendsto_of_dist_lt_inv hus hu', tendsto_of_dist_lt_inv hbs hb',
    tendsto_of_dist_lt_inv hps hp', tendsto_of_dist_lt_inv hXs hX'⟩

/-- **Diagonal closedness of `closedParabolicLowerSemijet`**. -/
theorem mem_closedParabolicLowerSemijet_of_tendsto {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (hx : x ∈ Ω) (ht : t ∈ I)
    {xs : ℕ → E} {ts : ℕ → ℝ} {bs : ℕ → ℝ} {ps : ℕ → E} {Xs : ℕ → E →L[ℝ] E}
    (hmem : ∀ k, (bs k, ps k, Xs k) ∈ closedParabolicLowerSemijet Ω I u (xs k) (ts k))
    (hxs : Tendsto xs atTop (𝓝 x)) (hts : Tendsto ts atTop (𝓝 t))
    (hus : Tendsto (fun k ↦ u (xs k) (ts k)) atTop (𝓝 (u x t)))
    (hbs : Tendsto bs atTop (𝓝 b)) (hps : Tendsto ps atTop (𝓝 p)) (hXs : Tendsto Xs atTop (𝓝 X)) :
    (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t :=
  mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet.mpr <|
    mem_closedParabolicUpperSemijet_of_tendsto hx ht
      (fun k ↦ mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet.mp (hmem k))
      hxs hts hus.neg hbs.neg hps.neg hXs.neg

/-- Adding a constant `c : ℝ` to `u` leaves `parabolicUpperSemijet` unchanged. -/
theorem mem_parabolicUpperSemijet_add_const_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (c : ℝ) :
    (b, p, X) ∈ parabolicUpperSemijet Ω I (fun y s ↦ u y s + c) x t ↔
      (b, p, X) ∈ parabolicUpperSemijet Ω I u x t := by
  simp only [mem_parabolicUpperSemijet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ eventually_congr (.of_forall fun _ ↦
      ⟨by intros; linarith, by intros; linarith⟩)

/-- Adding a constant `c : ℝ` to `u` leaves `parabolicLowerSemijet` unchanged. -/
theorem mem_parabolicLowerSemijet_add_const_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (c : ℝ) :
    (b, p, X) ∈ parabolicLowerSemijet Ω I (fun y s ↦ u y s + c) x t ↔
      (b, p, X) ∈ parabolicLowerSemijet Ω I u x t := by
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    show (fun y s ↦ -(u y s + c)) = fun y s ↦ (-u y s) + (-c) by ext y s; ring,
    mem_parabolicUpperSemijet_add_const_iff]

/-- Adding a constant `c : ℝ` to `u` leaves `closedParabolicUpperSemijet` unchanged. -/
theorem mem_closedParabolicUpperSemijet_add_const_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (c : ℝ) :
    (b, p, X) ∈ closedParabolicUpperSemijet Ω I (fun y s ↦ u y s + c) x t ↔
      (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t := by
  simp only [mem_closedParabolicUpperSemijet_iff, mem_parabolicUpperSemijet_add_const_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists₅_congr fun _ _ _ _ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun h ↦ by simpa using h.sub (tendsto_const_nhds (x := c)),
         fun h ↦ h.add tendsto_const_nhds⟩

/-- Adding a constant `c : ℝ` to `u` leaves `closedParabolicLowerSemijet` unchanged. -/
theorem mem_closedParabolicLowerSemijet_add_const_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (c : ℝ) :
    (b, p, X) ∈ closedParabolicLowerSemijet Ω I (fun y s ↦ u y s + c) x t ↔
      (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t := by
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    show (fun y s ↦ -(u y s + c)) = fun y s ↦ (-u y s) + (-c) by ext y s; ring,
    mem_closedParabolicUpperSemijet_add_const_iff]

/-- Positive scaling invariance of `parabolicUpperSemijet`. -/
theorem mem_parabolicUpperSemijet_smul_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) :
    (c * b, c • p, c • X) ∈ parabolicUpperSemijet Ω I (fun y s ↦ c * u y s) x t ↔
      (b, p, X) ∈ parabolicUpperSemijet Ω I u x t := by
  simp only [mem_parabolicUpperSemijet_iff, isSymmetric_smul_iff_par hc.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h ε hε; refine (h (c * ε) (mul_pos hc hε)).mono fun z hz ↦ ?_
    simp only [real_inner_smul_left, FunLike.coe_smul, Pi.smul_apply] at hz
    exact le_of_mul_le_mul_left (by linarith) hc
  · intro h ε hε; refine (h (ε / c) (div_pos hε hc)).mono fun z hz ↦ ?_
    simp only [real_inner_smul_left, FunLike.coe_smul, Pi.smul_apply]
    have hmul := mul_le_mul_of_nonneg_left hz hc.le
    have hcan : c * (ε / c * (|z.2 - t| + ‖z.1 - x‖ ^ 2)) = ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2) := by
      rw [← mul_assoc, mul_div_cancel₀ ε hc.ne']
    linarith

/-- Positive scaling invariance of `parabolicLowerSemijet`. -/
theorem mem_parabolicLowerSemijet_smul_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) :
    (c * b, c • p, c • X) ∈ parabolicLowerSemijet Ω I (fun y s ↦ c * u y s) x t ↔
      (b, p, X) ∈ parabolicLowerSemijet Ω I u x t := by
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    show (fun y s ↦ -(c * u y s)) = fun y s ↦ c * (-u y s) by ext y s; ring,
    ← mul_neg, ← smul_neg, ← smul_neg, mem_parabolicUpperSemijet_smul_iff hc]

/-- Positive scaling invariance of `closedParabolicUpperSemijet`. -/
theorem mem_closedParabolicUpperSemijet_smul_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) :
    (c * b, c • p, c • X) ∈ closedParabolicUpperSemijet Ω I (fun y s ↦ c * u y s) x t ↔
      (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t := by
  simp only [mem_closedParabolicUpperSemijet_iff, isSymmetric_smul_iff_par hc.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    exact ⟨xs, ts, fun k ↦ c⁻¹ * bs k, fun k ↦ c⁻¹ • ps k, fun k ↦ c⁻¹ • Xs k, fun k ↦ by
      rw [← mem_parabolicUpperSemijet_smul_iff hc, mul_inv_cancel_left₀ hc.ne',
        smul_inv_smul₀ hc.ne', smul_inv_smul₀ hc.ne']; exact hmem k,
      hxs, hts, by simpa [inv_mul_cancel_left₀ hc.ne'] using hus.const_mul c⁻¹,
      by simpa [inv_mul_cancel_left₀ hc.ne'] using hbs.const_mul c⁻¹,
      by simpa [inv_smul_smul₀ hc.ne'] using hps.const_smul c⁻¹,
      by simpa [inv_smul_smul₀ hc.ne'] using hXs.const_smul c⁻¹⟩
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    exact ⟨xs, ts, fun k ↦ c * bs k, fun k ↦ c • ps k, fun k ↦ c • Xs k,
      fun k ↦ (mem_parabolicUpperSemijet_smul_iff hc).mpr (hmem k),
      hxs, hts, hus.const_mul c, hbs.const_mul c, hps.const_smul c, hXs.const_smul c⟩

/-- Positive scaling invariance of `closedParabolicLowerSemijet`. -/
theorem mem_closedParabolicLowerSemijet_smul_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {X : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) :
    (c * b, c • p, c • X) ∈ closedParabolicLowerSemijet Ω I (fun y s ↦ c * u y s) x t ↔
      (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t := by
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    show (fun y s ↦ -(c * u y s)) = fun y s ↦ c * (-u y s) by ext y s; ring,
    ← mul_neg, ← smul_neg, ← smul_neg, mem_closedParabolicUpperSemijet_smul_iff hc]

/-- Exact spatial quadratic addition on `parabolicUpperSemijet`. -/
theorem mem_parabolicUpperSemijet_add_quad_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (L : ℝ) (x₀ : E) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p + L • (x - x₀), X + L • ContinuousLinearMap.id ℝ E) ∈
        parabolicUpperSemijet Ω I (fun y s ↦ u y s + (L / 2) * ‖y - x₀‖ ^ 2) x t ↔
      (b, p, X) ∈ parabolicUpperSemijet Ω I u x t := by
  have hsymm_iff : (X + L • ContinuousLinearMap.id ℝ E).IsSymmetric ↔ X.IsSymmetric :=
    ⟨fun h ↦ by simpa [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub]
      using h.sub (isSymmetric_smul_id L),
     fun h ↦ by simpa [ContinuousLinearMap.toLinearMap_add] using h.add (isSymmetric_smul_id L)⟩
  simp only [mem_parabolicUpperSemijet_iff, hsymm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ eventually_congr (.of_forall fun z ↦ ?_)
  have hnorm : (L / 2) * ‖z.1 - x₀‖ ^ 2 - (L / 2) * ‖x - x₀‖ ^ 2 = ⟪L • (x - x₀), z.1 - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪(L • ContinuousLinearMap.id ℝ E) (z.1 - x), z.1 - x⟫_ℝ := by
    rw [show z.1 - x₀ = (x - x₀) + (z.1 - x) by abel, norm_add_sq_real, real_inner_smul_left,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  simp only [inner_add_left, FunLike.coe_add, Pi.add_apply]
  exact ⟨by intros; linarith, by intros; linarith⟩

/-- Exact spatial quadratic addition on `parabolicLowerSemijet`. -/
theorem mem_parabolicLowerSemijet_add_quad_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (L : ℝ) (x₀ : E) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p + L • (x - x₀), X + L • ContinuousLinearMap.id ℝ E) ∈
        parabolicLowerSemijet Ω I (fun y s ↦ u y s + (L / 2) * ‖y - x₀‖ ^ 2) x t ↔
      (b, p, X) ∈ parabolicLowerSemijet Ω I u x t := by
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    show (fun y s ↦ -(u y s + (L / 2) * ‖y - x₀‖ ^ 2)) =
      fun y s ↦ (-u y s) + ((-L) / 2) * ‖y - x₀‖ ^ 2 by ext y s; ring,
    show -(p + L • (x - x₀)) = -p + (-L) • (x - x₀) by rw [neg_add, neg_smul],
    show -(X + L • ContinuousLinearMap.id ℝ E) = -X + (-L) • ContinuousLinearMap.id ℝ E by
      rw [neg_add, neg_smul], mem_parabolicUpperSemijet_add_quad_iff]

/-- Exact spatial quadratic addition on `closedParabolicUpperSemijet`. -/
theorem mem_closedParabolicUpperSemijet_add_quad_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (L : ℝ) (x₀ : E) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p + L • (x - x₀), X + L • ContinuousLinearMap.id ℝ E) ∈
        closedParabolicUpperSemijet Ω I (fun y s ↦ u y s + (L / 2) * ‖y - x₀‖ ^ 2) x t ↔
      (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t := by
  have hsymm_iff : (X + L • ContinuousLinearMap.id ℝ E).IsSymmetric ↔ X.IsSymmetric :=
    ⟨fun h ↦ by simpa [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub]
      using h.sub (isSymmetric_smul_id L),
     fun h ↦ by simpa [ContinuousLinearMap.toLinearMap_add] using h.add (isSymmetric_smul_id L)⟩
  have hqcont : Continuous (fun y : E ↦ (L / 2) * ‖y - x₀‖ ^ 2) := by fun_prop
  simp only [mem_closedParabolicUpperSemijet_iff, hsymm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    refine ⟨xs, ts, bs, fun k ↦ ps k - L • (xs k - x₀),
      fun k ↦ Xs k - L • ContinuousLinearMap.id ℝ E,
      fun k ↦ by rw [← mem_parabolicUpperSemijet_add_quad_iff L x₀]; simpa using hmem k,
      hxs, hts, by simpa using hus.sub ((hqcont.tendsto x).comp hxs), hbs, ?_, ?_⟩
    · simpa using hps.sub
        ((tendsto_const_nhds (x := L)).smul (hxs.sub (tendsto_const_nhds (x := x₀))))
    · simpa using hXs.sub (tendsto_const_nhds (x := L • ContinuousLinearMap.id ℝ E))
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    exact ⟨xs, ts, bs, fun k ↦ ps k + L • (xs k - x₀),
      fun k ↦ Xs k + L • ContinuousLinearMap.id ℝ E,
      fun k ↦ (mem_parabolicUpperSemijet_add_quad_iff L x₀).mpr (hmem k), hxs, hts,
      hus.add ((hqcont.tendsto x).comp hxs), hbs,
      hps.add ((tendsto_const_nhds (x := L)).smul (hxs.sub (tendsto_const_nhds (x := x₀)))),
      hXs.add tendsto_const_nhds⟩

/-- Exact spatial quadratic addition on `closedParabolicLowerSemijet`. -/
theorem mem_closedParabolicLowerSemijet_add_quad_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (L : ℝ) (x₀ : E) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b, p + L • (x - x₀), X + L • ContinuousLinearMap.id ℝ E) ∈
        closedParabolicLowerSemijet Ω I (fun y s ↦ u y s + (L / 2) * ‖y - x₀‖ ^ 2) x t ↔
      (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t := by
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    show (fun y s ↦ -(u y s + (L / 2) * ‖y - x₀‖ ^ 2)) =
      fun y s ↦ (-u y s) + ((-L) / 2) * ‖y - x₀‖ ^ 2 by ext y s; ring,
    show -(p + L • (x - x₀)) = -p + (-L) • (x - x₀) by rw [neg_add, neg_smul],
    show -(X + L • ContinuousLinearMap.id ℝ E) = -X + (-L) • ContinuousLinearMap.id ℝ E by
      rw [neg_add, neg_smul], mem_closedParabolicUpperSemijet_add_quad_iff]

/-- Exact affine space-time shift on `parabolicUpperSemijet`. -/
theorem mem_parabolicUpperSemijet_add_affine_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (q a : E) (d t₀ : ℝ) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b + d, p + q, X) ∈ parabolicUpperSemijet Ω I
        (fun y s ↦ u y s + ⟪q, y - a⟫_ℝ + d * (s - t₀)) x t ↔
      (b, p, X) ∈ parabolicUpperSemijet Ω I u x t := by
  simp only [mem_parabolicUpperSemijet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ eventually_congr (.of_forall fun z ↦ ?_)
  have h1 : ⟪q, z.1 - a⟫_ℝ - ⟪q, x - a⟫_ℝ = ⟪q, z.1 - x⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [inner_add_left]; exact ⟨by intros; linarith, by intros; linarith⟩

/-- Exact affine space-time shift on `parabolicLowerSemijet`. -/
theorem mem_parabolicLowerSemijet_add_affine_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (q a : E) (d t₀ : ℝ) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b + d, p + q, X) ∈ parabolicLowerSemijet Ω I
        (fun y s ↦ u y s + ⟪q, y - a⟫_ℝ + d * (s - t₀)) x t ↔
      (b, p, X) ∈ parabolicLowerSemijet Ω I u x t := by
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet,
    show (fun y s ↦ -(u y s + ⟪q, y - a⟫_ℝ + d * (s - t₀))) =
      fun y s ↦ (-u y s) + ⟪-q, y - a⟫_ℝ + (-d) * (s - t₀) by
        ext y s; simp only [inner_neg_left]; ring,
    show -(b + d) = -b + (-d) by ring, show -(p + q) = -p + (-q) by abel,
    mem_parabolicUpperSemijet_add_affine_iff]

/-- Exact affine space-time shift on `closedParabolicUpperSemijet`. -/
theorem mem_closedParabolicUpperSemijet_add_affine_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (q a : E) (d t₀ : ℝ) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b + d, p + q, X) ∈ closedParabolicUpperSemijet Ω I
        (fun y s ↦ u y s + ⟪q, y - a⟫_ℝ + d * (s - t₀)) x t ↔
      (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t := by
  have hc1 : Continuous (fun y : E ↦ ⟪q, y - a⟫_ℝ) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hc2 : Continuous (fun s : ℝ ↦ d * (s - t₀)) := by fun_prop
  simp only [mem_closedParabolicUpperSemijet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    refine ⟨xs, ts, fun k ↦ bs k - d, fun k ↦ ps k - q, Xs, fun k ↦ by
        rw [← mem_parabolicUpperSemijet_add_affine_iff q a d t₀]
        simpa [sub_add_cancel] using hmem k,
      hxs, hts, by simpa [add_sub_cancel_right] using
        (hus.sub ((hc2.tendsto t).comp hts)).sub ((hc1.tendsto x).comp hxs),
      by simpa using hbs.sub (tendsto_const_nhds (x := d)),
      by simpa using hps.sub (tendsto_const_nhds (x := q)), hXs⟩
  · rintro ⟨xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩
    exact ⟨xs, ts, fun k ↦ bs k + d, fun k ↦ ps k + q, Xs,
      fun k ↦ (mem_parabolicUpperSemijet_add_affine_iff q a d t₀).mpr (hmem k), hxs, hts,
      (hus.add ((hc1.tendsto x).comp hxs)).add ((hc2.tendsto t).comp hts),
      hbs.add tendsto_const_nhds, hps.add tendsto_const_nhds, hXs⟩

/-- Exact affine space-time shift on `closedParabolicLowerSemijet`. -/
theorem mem_closedParabolicLowerSemijet_add_affine_iff {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    (q a : E) (d t₀ : ℝ) {x p : E} {t b : ℝ} {X : E →L[ℝ] E} :
    (b + d, p + q, X) ∈ closedParabolicLowerSemijet Ω I
        (fun y s ↦ u y s + ⟪q, y - a⟫_ℝ + d * (s - t₀)) x t ↔
      (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t := by
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet,
    show (fun y s ↦ -(u y s + ⟪q, y - a⟫_ℝ + d * (s - t₀))) =
      fun y s ↦ (-u y s) + ⟪-q, y - a⟫_ℝ + (-d) * (s - t₀) by
        ext y s; simp only [inner_neg_left]; ring,
    show -(b + d) = -b + (-d) by ring, show -(p + q) = -p + (-q) by abel,
    mem_closedParabolicUpperSemijet_add_affine_iff]

/-- **Projection from space-time elliptic upper semijet to parabolic upper semijet**. -/
theorem mem_parabolicUpperSemijet_of_mem_upperSemijet {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {Xtilde : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)}
    (hjet : (WithLp.toLp 2 (p, b), Xtilde) ∈
      upperSemijet ((WithLp.ofLp (p := 2)) ⁻¹' (Ω ×ˢ I))
        (fun z : WithLp 2 (E × ℝ) ↦ u (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (WithLp.toLp 2 (x, t))) :
    let inlE : E →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let prE : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
    (b, p, prE.comp (Xtilde.comp inlE)) ∈ parabolicUpperSemijet Ω I u x t := by
  intro inlE prE
  obtain ⟨hxt, hXsymm, hbound⟩ := mem_upperSemijet_iff.mp hjet
  set X : E →L[ℝ] E := prE.comp (Xtilde.comp inlE)
  have hX_inner : ∀ v w : E,
      ⟪X v, w⟫_ℝ = ⟪Xtilde (WithLp.toLp 2 (v, 0)), WithLp.toLp 2 (w, 0)⟫_ℝ := fun v w ↦ by
    change ⟪(WithLp.ofLp (Xtilde (WithLp.toLp 2 (v, 0)))).1, w⟫_ℝ = _
    rw [WithLp.prod_inner_apply]; simp
  refine mem_parabolicUpperSemijet_iff.mpr ⟨hxt.1, hxt.2, fun v w ↦ by
      change ⟪X v, w⟫_ℝ = ⟪v, X w⟫_ℝ
      rw [real_inner_comm (X w) v, hX_inner v w, hX_inner w v]
      exact (hXsymm (WithLp.toLp 2 (v, 0)) (WithLp.toLp 2 (w, 0))).trans (real_inner_comm _ _),
    fun ε hε ↦ ?_⟩
  set M : ℝ := ‖Xtilde‖; set δ : ℝ := min 1 (ε / (4 * (M + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have htend : Tendsto (fun z : E × ℝ ↦ WithLp.toLp 2 z) (𝓝[Ω ×ˢ I] (x, t))
      (𝓝[(WithLp.ofLp (p := 2)) ⁻¹' (Ω ×ˢ I)] (WithLp.toLp 2 (x, t))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousWithinAt
      ).tendsto_nhdsWithin fun _ hz ↦ hz
  have h1c : Tendsto (fun z : E × ℝ ↦ |z.2 - t|) (𝓝 (x, t)) (𝓝 0) := by
    simpa using (show Continuous (fun z : E × ℝ ↦ |z.2 - t|) by fun_prop).tendsto (x, t)
  have h2c : Tendsto (fun z : E × ℝ ↦ ‖z.1 - x‖) (𝓝 (x, t)) (𝓝 0) := by
    simpa using (show Continuous (fun z : E × ℝ ↦ ‖z.1 - x‖) by fun_prop).tendsto (x, t)
  filter_upwards [htend.eventually (hbound (ε / 2) (half_pos hε)),
    nhdsWithin_le_nhds ((h1c.eventually (Iio_mem_nhds hδ)).and (h2c.eventually (Iio_mem_nhds hδ)))]
    with z hz ⟨hs, hdx⟩
  set dx : E := z.1 - x; set dt : ℝ := z.2 - t
  have hnorm_sq : ‖WithLp.toLp 2 (dx, dt)‖ ^ 2 = ‖dx‖ ^ 2 + dt ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hquad_exp : ⟪Xtilde (WithLp.toLp 2 (dx, dt)), WithLp.toLp 2 (dx, dt)⟫_ℝ =
      ⟪X dx, dx⟫_ℝ + 2 * ⟪Xtilde (WithLp.toLp 2 (dx, 0)), WithLp.toLp 2 (0, dt)⟫_ℝ +
        ⟪Xtilde (WithLp.toLp 2 (0, dt)), WithLp.toLp 2 (0, dt)⟫_ℝ := by
    have hcross : ⟪Xtilde (WithLp.toLp 2 (0, dt)), WithLp.toLp 2 (dx, 0)⟫_ℝ =
        ⟪Xtilde (WithLp.toLp 2 (dx, 0)), WithLp.toLp 2 (0, dt)⟫_ℝ :=
      (hXsymm (WithLp.toLp 2 (0, dt)) (WithLp.toLp 2 (dx, 0))).trans (real_inner_comm _ _)
    rw [show WithLp.toLp 2 (dx, dt) = WithLp.toLp 2 (dx, 0) + WithLp.toLp 2 (0, dt) from
      WithLp.ofLp_injective 2 (by simp), map_add, inner_add_left, inner_add_right, inner_add_right,
      hX_inner dx dx, hcross]; ring
  have hnorm_dx0 : ‖WithLp.toLp 2 (dx, (0 : ℝ))‖ = ‖dx‖ := by
    have : ‖WithLp.toLp 2 (dx, (0 : ℝ))‖ ^ 2 = ‖dx‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (dx, (0 : ℝ))), norm_nonneg dx]
  have hnorm_0dt : ‖WithLp.toLp 2 ((0 : E), dt)‖ = |dt| := by
    have : ‖WithLp.toLp 2 ((0 : E), dt)‖ ^ 2 = |dt| ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), dt)), abs_nonneg dt]
  have hcross_b : |⟪Xtilde (WithLp.toLp 2 (dx, 0)), WithLp.toLp 2 (0, dt)⟫_ℝ| ≤ M * ‖dx‖ * |dt| :=
    (abs_real_inner_le_norm _ _).trans <| by
      simpa [hnorm_dx0, hnorm_0dt] using
        mul_le_mul_of_nonneg_right (Xtilde.le_opNorm (WithLp.toLp 2 (dx, (0 : ℝ))))
          (norm_nonneg (WithLp.toLp 2 ((0 : E), dt)))
  have htime_b : |⟪Xtilde (WithLp.toLp 2 (0, dt)), WithLp.toLp 2 (0, dt)⟫_ℝ| ≤ M * dt ^ 2 :=
    (abs_real_inner_le_norm _ _).trans <| by
      simpa [hnorm_0dt, mul_assoc, ← sq, sq_abs] using
        mul_le_mul_of_nonneg_right (Xtilde.le_opNorm (WithLp.toLp 2 ((0 : E), dt)))
          (norm_nonneg (WithLp.toLp 2 ((0 : E), dt)))
  have hM1 : 0 < M + 1 := by positivity
  have hM0 : 0 ≤ M := norm_nonneg Xtilde
  have hmul_ε : (M + 1) * (ε / (4 * (M + 1))) = ε / 4 := by field_simp [hM1.ne']
  have hdt_le_ε : M * |dt| ≤ ε / 4 := by
    have := hs.le.trans (min_le_right _ _); nlinarith [abs_nonneg dt]
  have hdx_le_ε : M * ‖dx‖ ≤ ε / 4 := by
    have := hdx.le.trans (min_le_right _ _); nlinarith [norm_nonneg dx]
  have hdt2_le : dt ^ 2 ≤ |dt| := by
    have := hs.le.trans (min_le_left _ _); rw [← sq_abs]; nlinarith [abs_nonneg dt]
  have hinner_pb : ⟪WithLp.toLp 2 (p, b), WithLp.toLp 2 (dx, dt)⟫_ℝ = ⟪p, dx⟫_ℝ + b * dt := by
    rw [WithLp.prod_inner_apply]; simp [mul_comm]
  rw [show WithLp.toLp 2 z - WithLp.toLp 2 (x, t) = WithLp.toLp 2 (dx, dt) from rfl,
    hinner_pb, hquad_exp, hnorm_sq] at hz
  have h1 : ⟪Xtilde (WithLp.toLp 2 (dx, 0)), WithLp.toLp 2 (0, dt)⟫_ℝ ≤ (ε / 4) * |dt| :=
    (abs_le.mp hcross_b).2.trans (mul_le_mul_of_nonneg_right hdx_le_ε (abs_nonneg dt))
  have h2 : (1 / 2 : ℝ) * ⟪Xtilde (WithLp.toLp 2 (0, dt)), WithLp.toLp 2 (0, dt)⟫_ℝ ≤
      (ε / 8) * |dt| :=
    (mul_le_mul_of_nonneg_left (abs_le.mp htime_b).2 (by norm_num)).trans <| by
      rw [show M * dt ^ 2 = (M * |dt|) * |dt| by rw [mul_assoc, ← sq, sq_abs]]
      nlinarith [abs_nonneg dt]
  have herr_quad : (ε / 2) * (‖dx‖ ^ 2 + dt ^ 2) ≤ (ε / 2) * ‖dx‖ ^ 2 + (ε / 2) * |dt| := by
    linarith only [mul_le_mul_of_nonneg_left hdt2_le (half_pos hε).le]
  have herr_sum : (ε / 4) * |dt| + (ε / 8) * |dt| + (ε / 2) * |dt| + (ε / 2) * ‖dx‖ ^ 2 ≤
      ε * (|dt| + ‖dx‖ ^ 2) := by
    linarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ ε / 8) (abs_nonneg dt),
      mul_nonneg (by positivity : (0 : ℝ) ≤ ε / 2) (sq_nonneg ‖dx‖)]
  linarith only [hz, h1, h2, herr_quad, herr_sum]

/-- **Projection from space-time elliptic lower semijet to parabolic lower semijet**. -/
theorem mem_parabolicLowerSemijet_of_mem_lowerSemijet {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t b : ℝ} {Xtilde : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)}
    (hjet : (WithLp.toLp 2 (p, b), Xtilde) ∈
      lowerSemijet ((WithLp.ofLp (p := 2)) ⁻¹' (Ω ×ˢ I))
        (fun z : WithLp 2 (E × ℝ) ↦ u (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (WithLp.toLp 2 (x, t))) :
    let inlE : E →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let prE : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
    (b, p, prE.comp (Xtilde.comp inlE)) ∈ parabolicLowerSemijet Ω I u x t := by
  intro inlE prE
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet]
  have hres : (-b, -p, prE.comp ((-Xtilde).comp inlE)) ∈
      parabolicUpperSemijet Ω I (fun y s ↦ -u y s) x t :=
    mem_parabolicUpperSemijet_of_mem_upperSemijet (u := fun y s ↦ -u y s)
      (mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hjet)
  rwa [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg] at hres

/-- **Projection from closed space-time elliptic upper semijet to closed parabolic upper semijet**.
-/
theorem mem_closedParabolicUpperSemijet_of_mem_closedUpperSemijet {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b : ℝ} {Xtilde : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)}
    (hjet : (WithLp.toLp 2 (p, b), Xtilde) ∈
      closedUpperSemijet ((WithLp.ofLp (p := 2)) ⁻¹' (Ω ×ˢ I))
        (fun z : WithLp 2 (E × ℝ) ↦ u (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (WithLp.toLp 2 (x, t))) :
    let inlE : E →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let prE : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
    (b, p, prE.comp (Xtilde.comp inlE)) ∈ closedParabolicUpperSemijet Ω I u x t := by
  intro inlE prE
  obtain ⟨hxt, hXsymm, zs, qs, Xts, hmem, hzs, hus, hqs, hXts⟩ :=
    mem_closedUpperSemijet_iff.mp hjet
  have hofLp_cont : Continuous (WithLp.ofLp (p := 2) : WithLp 2 (E × ℝ) → E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).continuous
  have hproj_cont : Continuous (fun T : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) ↦
      prE.comp (T.comp inlE)) :=
    (ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) E prE).continuous.comp
      ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) (WithLp 2 (E × ℝ))).flip inlE).continuous
  refine mem_closedParabolicUpperSemijet_iff.mpr ⟨hxt.1, hxt.2, fun v w ↦ by
      have h1 : ∀ a c : E, ⟪prE (Xtilde (inlE a)), c⟫_ℝ =
          ⟪Xtilde (WithLp.toLp 2 (a, 0)), WithLp.toLp 2 (c, 0)⟫_ℝ := fun a c ↦ by
        change ⟪(WithLp.ofLp (Xtilde (WithLp.toLp 2 (a, 0)))).1, c⟫_ℝ = _
        rw [WithLp.prod_inner_apply]; simp
      change ⟪prE (Xtilde (inlE v)), w⟫_ℝ = ⟪v, prE (Xtilde (inlE w))⟫_ℝ
      rw [real_inner_comm (prE (Xtilde (inlE w))) v, h1 v w, h1 w v]
      exact (hXsymm (WithLp.toLp 2 (v, 0)) (WithLp.toLp 2 (w, 0))).trans (real_inner_comm _ _),
    fun k ↦ (WithLp.ofLp (zs k)).1, fun k ↦ (WithLp.ofLp (zs k)).2,
    fun k ↦ (WithLp.ofLp (qs k)).2, fun k ↦ (WithLp.ofLp (qs k)).1,
    fun k ↦ prE.comp ((Xts k).comp inlE), fun k ↦ mem_parabolicUpperSemijet_of_mem_upperSemijet
      (hmem k),
    (continuous_fst.comp hofLp_cont).tendsto _ |>.comp hzs,
    (continuous_snd.comp hofLp_cont).tendsto _ |>.comp hzs, hus,
    (continuous_snd.comp hofLp_cont).tendsto _ |>.comp hqs,
    (continuous_fst.comp hofLp_cont).tendsto _ |>.comp hqs,
    (hproj_cont.tendsto Xtilde).comp hXts⟩

/-- **Projection from closed space-time elliptic lower semijet to closed parabolic lower semijet**.
-/
theorem mem_closedParabolicLowerSemijet_of_mem_closedLowerSemijet {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b : ℝ} {Xtilde : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)}
    (hjet : (WithLp.toLp 2 (p, b), Xtilde) ∈
      closedLowerSemijet ((WithLp.ofLp (p := 2)) ⁻¹' (Ω ×ˢ I))
        (fun z : WithLp 2 (E × ℝ) ↦ u (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (WithLp.toLp 2 (x, t))) :
    let inlE : E →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let prE : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
    (b, p, prE.comp (Xtilde.comp inlE)) ∈ closedParabolicLowerSemijet Ω I u x t := by
  intro inlE prE
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet]
  have hres : (-b, -p, prE.comp ((-Xtilde).comp inlE)) ∈
      closedParabolicUpperSemijet Ω I (fun y s ↦ -u y s) x t :=
    mem_closedParabolicUpperSemijet_of_mem_closedUpperSemijet (u := fun y s ↦ -u y s)
      (mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hjet)
  rwa [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg] at hres

/-- **Forward bridge from $C^{2,1}$ touching test functions (upper)**. -/
theorem mem_parabolicUpperSemijet_of_touches_from_above {Ω : Set E} {I : Set ℝ}
    {u φ : E → ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (hx : x ∈ Ω) (ht : t ∈ I)
    (hX : X.IsSymmetric) (heq : u x t = φ x t)
    (hup : ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t), u z.1 z.2 ≤ φ z.1 z.2)
    (htay : ∀ ε > 0, ∀ᶠ z in 𝓝 (x, t),
      φ z.1 z.2 ≤ φ x t + b * (z.2 - t) + ⟪p, z.1 - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪X (z.1 - x), z.1 - x⟫_ℝ + ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2)) :
    (b, p, X) ∈ parabolicUpperSemijet Ω I u x t :=
  mem_parabolicUpperSemijet_iff.mpr ⟨hx, ht, hX, fun ε hε ↦ by
    filter_upwards [hup, nhdsWithin_le_nhds (htay ε hε)] with z hzu hzt; linarith⟩

/-- **Forward bridge from $C^{2,1}$ touching test functions (lower)**. -/
theorem mem_parabolicLowerSemijet_of_touches_from_below {Ω : Set E} {I : Set ℝ}
    {u φ : E → ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E} (hx : x ∈ Ω) (ht : t ∈ I)
    (hX : X.IsSymmetric) (heq : u x t = φ x t)
    (hlo : ∀ᶠ z in 𝓝[Ω ×ˢ I] (x, t), φ z.1 z.2 ≤ u z.1 z.2)
    (htay : ∀ ε > 0, ∀ᶠ z in 𝓝 (x, t),
      φ x t + b * (z.2 - t) + ⟪p, z.1 - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪X (z.1 - x), z.1 - x⟫_ℝ - ε * (|z.2 - t| + ‖z.1 - x‖ ^ 2) ≤ φ z.1 z.2) :
    (b, p, X) ∈ parabolicLowerSemijet Ω I u x t :=
  mem_parabolicLowerSemijet_iff.mpr ⟨hx, ht, hX, fun ε hε ↦ by
    filter_upwards [hlo, nhdsWithin_le_nhds (htay ε hε)] with z hzu hzt; linarith⟩

/-- **Time-Lipschitz bound on the temporal slope `b` in `parabolicUpperSemijet`**. -/
theorem abs_le_of_mem_parabolicUpperSemijet_of_time_lipschitz {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b L_t : ℝ} {X : E →L[ℝ] E} (ht_int : t ∈ interior I)
    (hjet : (b, p, X) ∈ parabolicUpperSemijet Ω I u x t)
    (hlip : ∃ δ > 0, ∀ s ∈ ball t δ ∩ I, |u x s - u x t| ≤ L_t * |s - t|) :
    |b| ≤ L_t := by
  obtain ⟨hxΩ, -, -, hbound⟩ := mem_parabolicUpperSemijet_iff.mp hjet
  obtain ⟨δ, hδ, hlipδ⟩ := hlip
  have hI_nhds : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht_int
  have hsign : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ ε > 0, -L_t ≤ σ * b + ε := fun σ hσ ε hε ↦ by
    have ht_lim : Tendsto (fun h : ℝ ↦ t + σ * h) (𝓝[>] 0) (𝓝 t) := by
      simpa using ((show Continuous (fun h : ℝ ↦ t + σ * h) by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hcurve : Tendsto (fun h : ℝ ↦ (x, t + σ * h)) (𝓝[>] 0) (𝓝[Ω ×ˢ I] (x, t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds ht_lim)
        ((ht_lim.eventually hI_nhds).mono fun h hh ↦ ⟨hxΩ, hh⟩)
    obtain ⟨_, hres⟩ := (by
      filter_upwards [self_mem_nhdsWithin, hcurve.eventually (hbound ε hε),
        ht_lim.eventually (Filter.inter_mem (ball_mem_nhds t hδ) hI_nhds)] with h hh hj hb
      have hh0 : 0 < h := hh; have hlip_h := hlipδ (t + σ * h) hb
      have hsub : t + σ * h - t = σ * h := by ring
      have habs : |σ * h| = h := by
        rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_of_pos hh0]
      rw [hsub, habs] at hlip_h
      simp only [sub_self, inner_zero_right, map_zero, norm_zero, zero_pow two_ne_zero,
        add_zero, hsub, habs] at hj
      exact le_of_mul_le_mul_left (by linarith [(abs_le.mp hlip_h).1] :
        h * (-L_t) ≤ h * (σ * b + ε)) hh0 : ∀ᶠ h : ℝ in 𝓝[>] 0, _).exists
    exact hres
  have hle : ∀ xv : ℝ, (∀ ε > 0, -L_t ≤ xv + ε) → -L_t ≤ xv := fun xv h ↦ by
    by_contra hlt; push Not at hlt; linarith [h ((-L_t - xv) / 2) (by linarith)]
  exact abs_le.mpr
    ⟨by simpa using hle b (fun ε hε ↦ by simpa using hsign 1 (Or.inl rfl) ε hε),
     by have := hle (-b) (fun ε hε ↦ by simpa using hsign (-1) (Or.inr rfl) ε hε); linarith⟩

/-- **Time-Lipschitz bound on the temporal slope `b` in `parabolicLowerSemijet`**. -/
theorem abs_le_of_mem_parabolicLowerSemijet_of_time_lipschitz {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b L_t : ℝ} {X : E →L[ℝ] E} (ht_int : t ∈ interior I)
    (hjet : (b, p, X) ∈ parabolicLowerSemijet Ω I u x t)
    (hlip : ∃ δ > 0, ∀ s ∈ ball t δ ∩ I, |u x s - u x t| ≤ L_t * |s - t|) :
    |b| ≤ L_t := by
  obtain ⟨δ, hδ, hlipδ⟩ := hlip
  simpa [abs_neg] using abs_le_of_mem_parabolicUpperSemijet_of_time_lipschitz ht_int
    (mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet.mp hjet)
    ⟨δ, hδ, fun s hs ↦ by
      rw [show |-u x s - -u x t| = |u x s - u x t| by
        rw [show -u x s - -u x t = -(u x s - u x t) by ring, abs_neg]]
      exact hlipδ s hs⟩

/-- **Time-Lipschitz bound on the temporal slope `b` in `closedParabolicUpperSemijet`**. -/
theorem abs_le_of_mem_closedParabolicUpperSemijet_of_time_lipschitz {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b L_t r : ℝ} {X : E →L[ℝ] E} (ht_int : t ∈ interior I)
    (hr : 0 < r) (hjet : (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t)
    (hlip : ∀ y ∈ ball x r, ∀ s₁ ∈ ball t r, ∀ s₂ ∈ ball t r,
      |u y s₁ - u y s₂| ≤ L_t * |s₁ - s₂|) :
    |b| ≤ L_t := by
  obtain ⟨-, -, -, xs, ts, bs, ps, Xs, hmem, hxs, hts, -, hbs, -, -⟩ :=
    mem_closedParabolicUpperSemijet_iff.mp hjet
  refine le_of_tendsto hbs.abs ?_
  filter_upwards [hxs.eventually (ball_mem_nhds x hr),
    hts.eventually (ball_mem_nhds t (half_pos hr)),
    hts.eventually (isOpen_interior.mem_nhds ht_int)] with k hxk htk htk_int
  exact abs_le_of_mem_parabolicUpperSemijet_of_time_lipschitz htk_int (hmem k)
    ⟨r / 2, half_pos hr, fun s hs ↦ hlip (xs k) hxk s
      (mem_ball.mpr <| (dist_triangle s (ts k) t).trans_lt
        (by linarith [mem_ball.mp hs.1, mem_ball.mp htk]))
      (ts k) (ball_subset_ball (by linarith) htk)⟩

/-- **Time-Lipschitz bound on the temporal slope `b` in `closedParabolicLowerSemijet`**. -/
theorem abs_le_of_mem_closedParabolicLowerSemijet_of_time_lipschitz {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {x p : E} {t b L_t r : ℝ} {X : E →L[ℝ] E} (ht_int : t ∈ interior I)
    (hr : 0 < r) (hjet : (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t)
    (hlip : ∀ y ∈ ball x r, ∀ s₁ ∈ ball t r, ∀ s₂ ∈ ball t r,
      |u y s₁ - u y s₂| ≤ L_t * |s₁ - s₂|) :
    |b| ≤ L_t := by
  simpa [abs_neg] using abs_le_of_mem_closedParabolicUpperSemijet_of_time_lipschitz ht_int hr
    (mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet.mp hjet)
    fun y hy s₁ hs₁ s₂ hs₂ ↦ by
      rw [show |-u y s₁ - -u y s₂| = |u y s₁ - u y s₂| by
        rw [show -u y s₁ - -u y s₂ = -(u y s₁ - u y s₂) by ring, abs_neg]]
      exact hlip y hy s₁ hs₁ s₂ hs₂

/-- Adding a separable `C^{2,1}` perturbation `g_x y + g_t s` shifts `parabolicUpperSemijet` by
`(d, ∇ g_x x, hessianOperator g_x x)`. -/
theorem mem_parabolicUpperSemijet_add_smooth [CompleteSpace E] {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {g_x : E → ℝ} {g_t : ℝ → ℝ} {x p : E} {t b d : ℝ} {X : E →L[ℝ] E}
    (hjet : (b, p, X) ∈ parabolicUpperSemijet Ω I u x t)
    (hgx : ContDiffAt ℝ 2 g_x x) (hgt : HasDerivAt g_t d t) :
    (b + d, p + ∇ g_x x, X + hessianOperator g_x x) ∈
      parabolicUpperSemijet Ω I (fun y s ↦ u y s + g_x y + g_t s) x t := by
  obtain ⟨hx, ht, hX, hbu⟩ := mem_parabolicUpperSemijet_iff.mp hjet
  have hgx_jet : (∇ g_x x, hessianOperator g_x x) ∈ upperSemijet univ g_x x :=
    mem_upperSemijet_of_touchesFromAboveOn hgx
      (touchesFromAboveOn_iff.mpr ⟨mem_univ x, rfl, .of_forall fun _ ↦ le_rfl⟩)
  obtain ⟨-, hHg, hbgx⟩ := mem_upperSemijet_iff.mp hgx_jet
  have hgt_o : (fun s ↦ g_t s - g_t t - (s - t) * d) =o[𝓝 t] (fun s ↦ s - t) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_isLittleO.mp hgt
  refine mem_parabolicUpperSemijet_iff.mpr ⟨hx, ht,
    by simpa [ContinuousLinearMap.toLinearMap_add] using hX.add hHg, fun ε hε ↦ ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  have hgx_ev : ∀ᶠ z : E × ℝ in 𝓝[Ω ×ˢ I] (x, t),
      g_x z.1 ≤ g_x x + ⟪∇ g_x x, z.1 - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪hessianOperator g_x x (z.1 - x), z.1 - x⟫_ℝ + (ε / 3) * ‖z.1 - x‖ ^ 2 := by
    have h := hbgx (ε / 3) hε3; rw [nhdsWithin_univ] at h
    exact nhdsWithin_le_nhds ((continuous_fst.tendsto (x, t)).eventually h)
  have hgt_ev : ∀ᶠ z : E × ℝ in 𝓝[Ω ×ˢ I] (x, t),
      g_t z.2 ≤ g_t t + d * (z.2 - t) + (ε / 3) * |z.2 - t| := by
    have h : ∀ᶠ s in 𝓝 t, g_t s ≤ g_t t + d * (s - t) + (ε / 3) * |s - t| :=
      (hgt_o.bound hε3).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hs
        have h2 := (abs_le.mp hs).2
        rw [mul_comm (s - t) d] at h2; linarith
    exact nhdsWithin_le_nhds ((continuous_snd.tendsto (x, t)).eventually h)
  filter_upwards [hbu (ε / 3) hε3, hgx_ev, hgt_ev] with z hzu hzx hzt
  simp only [inner_add_left, FunLike.coe_add, Pi.add_apply]
  nlinarith [abs_nonneg (z.2 - t), sq_nonneg ‖z.1 - x‖]

/-- Adding a separable `C^{2,1}` perturbation `g_x y + g_t s` shifts `parabolicLowerSemijet` by
`(d, ∇ g_x x, hessianOperator g_x x)`. -/
theorem mem_parabolicLowerSemijet_add_smooth [CompleteSpace E] {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {g_x : E → ℝ} {g_t : ℝ → ℝ} {x p : E} {t b d : ℝ} {X : E →L[ℝ] E}
    (hjet : (b, p, X) ∈ parabolicLowerSemijet Ω I u x t)
    (hgx : ContDiffAt ℝ 2 g_x x) (hgt : HasDerivAt g_t d t) :
    (b + d, p + ∇ g_x x, X + hessianOperator g_x x) ∈
      parabolicLowerSemijet Ω I (fun y s ↦ u y s + g_x y + g_t s) x t := by
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet] at hjet ⊢
  have hres := mem_parabolicUpperSemijet_add_smooth (g_x := -g_x) (g_t := -g_t) hjet hgx.neg hgt.neg
  have hgrad : ∇ (-g_x) x = -∇ g_x x := TauCeti.gradient_neg
  have hhess : hessianOperator (-g_x) x = -hessianOperator g_x x := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
    have hneg : ∇ (-g_x) = -(∇ g_x) := funext fun y ↦ TauCeti.gradient_neg
    rw [hneg, fderiv_neg]
  rw [hgrad, hhess] at hres
  have hfun : (fun y s ↦ -u y s + (-g_x) y + (-g_t) s) = fun y s ↦ -(u y s + g_x y + g_t s) := by
    ext y s; simp only [Pi.neg_apply]; ring
  rw [hfun, show -b + -d = -(b + d) by ring, show -p + -∇ g_x x = -(p + ∇ g_x x) by abel,
    show -X + -hessianOperator g_x x = -(X + hessianOperator g_x x) by abel] at hres
  exact hres

/-- Adding a globally `C^{2,1}` separable perturbation shifts `closedParabolicUpperSemijet`. -/
theorem mem_closedParabolicUpperSemijet_add_smooth [CompleteSpace E] {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {g_x : E → ℝ} {g_t g_t' : ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E}
    (hjet : (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t)
    (hgx : ContDiff ℝ 2 g_x) (hgt : ∀ s, HasDerivAt g_t (g_t' s) s) (hgt' : Continuous g_t') :
    (b + g_t' t, p + ∇ g_x x, X + hessianOperator g_x x) ∈
      closedParabolicUpperSemijet Ω I (fun y s ↦ u y s + g_x y + g_t s) x t := by
  obtain ⟨hx, ht, hX, xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩ :=
    mem_closedParabolicUpperSemijet_iff.mp hjet
  have hgt_cont : Continuous g_t := continuous_iff_continuousAt.mpr fun s ↦ (hgt s).continuousAt
  refine mem_closedParabolicUpperSemijet_iff.mpr ⟨hx, ht,
    by simpa [ContinuousLinearMap.toLinearMap_add] using
      hX.add hgx.contDiffAt.isSelfAdjoint_hessianOperator.isSymmetric,
    xs, ts, fun k ↦ bs k + g_t' (ts k), fun k ↦ ps k + ∇ g_x (xs k),
    fun k ↦ Xs k + hessianOperator g_x (xs k),
    fun k ↦ mem_parabolicUpperSemijet_add_smooth (hmem k) hgx.contDiffAt (hgt (ts k)),
    hxs, hts, (hus.add ((hgx.continuous.tendsto x).comp hxs)).add ((hgt_cont.tendsto t).comp hts),
    hbs.add ((hgt'.tendsto t).comp hts),
    hps.add ((hgx.continuous_gradient (by norm_num)).tendsto x |>.comp hxs),
    hXs.add (((hgx.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.tendsto x).comp
      hxs)⟩

/-- Adding a globally `C^{2,1}` separable perturbation shifts `closedParabolicLowerSemijet`. -/
theorem mem_closedParabolicLowerSemijet_add_smooth [CompleteSpace E] {Ω : Set E} {I : Set ℝ}
    {u : E → ℝ → ℝ} {g_x : E → ℝ} {g_t g_t' : ℝ → ℝ} {x p : E} {t b : ℝ} {X : E →L[ℝ] E}
    (hjet : (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x t)
    (hgx : ContDiff ℝ 2 g_x) (hgt : ∀ s, HasDerivAt g_t (g_t' s) s) (hgt' : Continuous g_t') :
    (b + g_t' t, p + ∇ g_x x, X + hessianOperator g_x x) ∈
      closedParabolicLowerSemijet Ω I (fun y s ↦ u y s + g_x y + g_t s) x t := by
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet] at hjet ⊢
  have hres := mem_closedParabolicUpperSemijet_add_smooth
    (g_x := -g_x) (g_t := -g_t) (g_t' := -g_t') hjet hgx.neg (fun s ↦ (hgt s).neg) hgt'.neg
  have hgrad : ∇ (-g_x) x = -∇ g_x x := TauCeti.gradient_neg
  have hhess : hessianOperator (-g_x) x = -hessianOperator g_x x := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
    have hneg : ∇ (-g_x) = -(∇ g_x) := funext fun y ↦ TauCeti.gradient_neg
    rw [hneg, fderiv_neg]
  rw [hgrad, hhess] at hres
  have hfun : (fun y s ↦ -u y s + (-g_x) y + (-g_t) s) = fun y s ↦ -(u y s + g_x y + g_t s) := by
    ext y s; simp only [Pi.neg_apply]; ring
  rw [hfun, show -b + (-g_t') t = -(b + g_t' t) by simp only [Pi.neg_apply]; ring,
    show -p + -∇ g_x x = -(p + ∇ g_x x) by abel,
    show -X + -hessianOperator g_x x = -(X + hessianOperator g_x x) by abel] at hres
  exact hres

/-- Positive affine time rescaling `s ↦ t₀ + λ * s` on `parabolicUpperSemijet`. -/
theorem mem_parabolicUpperSemijet_of_time_rescale {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t₀ s₀ b l : ℝ} {X : E →L[ℝ] E} (hl : 0 < l)
    (hjet : (l * b, p, X) ∈ parabolicUpperSemijet Ω ((fun s ↦ t₀ + l * s) ⁻¹' I)
      (fun y s ↦ u y (t₀ + l * s)) x s₀) :
    (b, p, X) ∈ parabolicUpperSemijet Ω I u x (t₀ + l * s₀) := by
  obtain ⟨hx, hs₀, hX, hbound⟩ := mem_parabolicUpperSemijet_iff.mp hjet
  refine mem_parabolicUpperSemijet_iff.mpr ⟨hx, hs₀, hX, fun ε hε ↦ ?_⟩
  set ε' : ℝ := min ε (ε * l)
  have hε' : 0 < ε' := lt_min hε (mul_pos hε hl)
  have hinv_cont : Continuous (fun z : E × ℝ ↦ (z.1, (z.2 - t₀) / l)) := by fun_prop
  have hinv_pt : (x, (t₀ + l * s₀ - t₀) / l) = (x, s₀) := by
    ext
    · rfl
    · simp only [add_sub_cancel_left]; exact mul_div_cancel_left₀ s₀ hl.ne'
  have htend : Tendsto (fun z : E × ℝ ↦ (z.1, (z.2 - t₀) / l)) (𝓝[Ω ×ˢ I] (x, t₀ + l * s₀))
      (𝓝[Ω ×ˢ ((fun s ↦ t₀ + l * s) ⁻¹' I)] (x, s₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [← hinv_pt]; exact (hinv_cont.tendsto (x, t₀ + l * s₀)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun z hz ↦ ⟨hz.1, by
        change t₀ + l * ((z.2 - t₀) / l) ∈ I
        rw [mul_div_cancel₀ _ hl.ne', add_sub_cancel]; exact hz.2⟩)
  filter_upwards [htend.eventually (hbound ε' hε')] with z hz
  have hmul : t₀ + l * ((z.2 - t₀) / l) = z.2 := by rw [mul_div_cancel₀ _ hl.ne', add_sub_cancel]
  have hdiff : (z.2 - t₀) / l - s₀ = (z.2 - (t₀ + l * s₀)) / l := by field_simp [hl.ne']; ring
  have hlin : l * b * ((z.2 - t₀) / l - s₀) = b * (z.2 - (t₀ + l * s₀)) := by
    rw [hdiff]; field_simp [hl.ne']
  have habs : |(z.2 - t₀) / l - s₀| = |z.2 - (t₀ + l * s₀)| / l := by
    rw [hdiff, abs_div, abs_of_pos hl]
  have hε1 : ε' / l ≤ ε := (div_le_iff₀ hl).mpr (min_le_right _ _)
  have hε2 : ε' ≤ ε := min_le_left _ _
  have herr : ε' * (|z.2 - (t₀ + l * s₀)| / l + ‖z.1 - x‖ ^ 2) ≤
      ε * (|z.2 - (t₀ + l * s₀)| + ‖z.1 - x‖ ^ 2) := by
    have h1 : ε' * (|z.2 - (t₀ + l * s₀)| / l) = (ε' / l) * |z.2 - (t₀ + l * s₀)| := by ring
    nlinarith [abs_nonneg (z.2 - (t₀ + l * s₀)), sq_nonneg ‖z.1 - x‖]
  rw [hmul, hlin, habs] at hz
  linarith

/-- Positive affine time rescaling `s ↦ t₀ + λ * s` on `parabolicLowerSemijet`. -/
theorem mem_parabolicLowerSemijet_of_time_rescale {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t₀ s₀ b l : ℝ} {X : E →L[ℝ] E} (hl : 0 < l)
    (hjet : (l * b, p, X) ∈ parabolicLowerSemijet Ω ((fun s ↦ t₀ + l * s) ⁻¹' I)
      (fun y s ↦ u y (t₀ + l * s)) x s₀) :
    (b, p, X) ∈ parabolicLowerSemijet Ω I u x (t₀ + l * s₀) := by
  rw [mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet] at hjet ⊢
  rw [← mul_neg] at hjet
  exact mem_parabolicUpperSemijet_of_time_rescale hl hjet

/-- Positive affine time rescaling `s ↦ t₀ + λ * s` on `closedParabolicUpperSemijet`. -/
theorem mem_closedParabolicUpperSemijet_of_time_rescale {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t₀ s₀ b l : ℝ} {X : E →L[ℝ] E} (hl : 0 < l)
    (hjet : (l * b, p, X) ∈ closedParabolicUpperSemijet Ω ((fun s ↦ t₀ + l * s) ⁻¹' I)
      (fun y s ↦ u y (t₀ + l * s)) x s₀) :
    (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x (t₀ + l * s₀) := by
  obtain ⟨hx, hs₀, hX, xs, ss, bs, ps, Xs, hmem, hxs, hss, hus, hbs, hps, hXs⟩ :=
    mem_closedParabolicUpperSemijet_iff.mp hjet
  refine mem_closedParabolicUpperSemijet_iff.mpr ⟨hx, hs₀, hX, xs, fun k ↦ t₀ + l * ss k,
    fun k ↦ bs k / l, ps, Xs, fun k ↦ mem_parabolicUpperSemijet_of_time_rescale hl
      (by rw [mul_div_cancel₀ _ hl.ne']; exact hmem k),
    hxs, tendsto_const_nhds.add (hss.const_mul l), hus,
    by simpa [mul_div_cancel_left₀ b hl.ne'] using hbs.div_const l, hps, hXs⟩

/-- Positive affine time rescaling `s ↦ t₀ + λ * s` on `closedParabolicLowerSemijet`. -/
theorem mem_closedParabolicLowerSemijet_of_time_rescale {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ}
    {x p : E} {t₀ s₀ b l : ℝ} {X : E →L[ℝ] E} (hl : 0 < l)
    (hjet : (l * b, p, X) ∈ closedParabolicLowerSemijet Ω ((fun s ↦ t₀ + l * s) ⁻¹' I)
      (fun y s ↦ u y (t₀ + l * s)) x s₀) :
    (b, p, X) ∈ closedParabolicLowerSemijet Ω I u x (t₀ + l * s₀) := by
  rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet] at hjet ⊢
  rw [← mul_neg] at hjet
  exact mem_closedParabolicUpperSemijet_of_time_rescale hl hjet

end ParabolicSemijets

/-! ### Section 2: Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for the smooth paraboloid
`u(x, t) = t - (1 / 2) * ‖x‖ ^ 2`, the triple `(1, 0, -id)` belongs to both the parabolic upper
and closed parabolic upper semijets at `(0, 0)`. -/
theorem witness_mem_parabolicUpperSemijet_euclidean :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let u : E₂ → ℝ → ℝ := fun x t ↦ t - (1 / 2 : ℝ) * ‖x‖ ^ 2
    ((1 : ℝ), (0 : E₂), -(ContinuousLinearMap.id ℝ E₂)) ∈
        parabolicUpperSemijet univ univ u 0 0 ∧
      ((1 : ℝ), (0 : E₂), -(ContinuousLinearMap.id ℝ E₂)) ∈
        closedParabolicUpperSemijet univ univ u 0 0 := by
  intro E₂ u
  have hmem : ((1 : ℝ), (0 : E₂), -(ContinuousLinearMap.id ℝ E₂)) ∈
      parabolicUpperSemijet univ univ u 0 0 := by
    refine mem_parabolicUpperSemijet_iff.mpr ⟨mem_univ _, mem_univ _,
      fun v w ↦ by simp [inner_neg_left, inner_neg_right],
      fun ε hε ↦ .of_forall fun z ↦ ?_⟩
    simp only [u, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, one_mul, inner_zero_left,
      add_zero, _root_.neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
      real_inner_self_eq_norm_sq]
    nlinarith [abs_nonneg z.2, sq_nonneg ‖z.1‖]
  exact ⟨hmem, parabolicUpperSemijet_subset_closedParabolicUpperSemijet _ _ _ _ _ hmem⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the parabolic upper semijet of
`(x, t) ↦ |t|` at `(0, 0)` is empty. -/
theorem witness_notMem_parabolicUpperSemijet_euclidean :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    ∀ (b : ℝ) (p : E₂) (X : E₂ →L[ℝ] E₂),
      (b, p, X) ∉ parabolicUpperSemijet univ univ (fun (_ : E₂) (t : ℝ) ↦ |t|) 0 0 := by
  intro E₂ b p X hmem
  have hbound := (mem_parabolicUpperSemijet_iff.mp hmem).2.2.2 (1 / 2) (by norm_num)
  rw [univ_prod_univ, nhdsWithin_univ] at hbound
  have hsign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (1 / 2 : ℝ) ≤ σ * b := fun σ hσ ↦ by
    have hcurve : Tendsto (fun s : ℝ ↦ ((0 : E₂), σ * s)) (𝓝[>] 0) (𝓝 ((0 : E₂), (0 : ℝ))) := by
      simpa using ((show Continuous (fun s : ℝ ↦ ((0 : E₂), σ * s)) by fun_prop).tendsto
        0).mono_left nhdsWithin_le_nhds
    obtain ⟨_, hres⟩ := (by
      filter_upwards [self_mem_nhdsWithin, hcurve.eventually hbound] with s hs0 hle
      have hs_pos : 0 < s := hs0
      have habs : |σ * s| = s := by
        rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
          abs_of_pos hs_pos]
      simp only [sub_zero, abs_zero, zero_add, inner_zero_right, map_zero, norm_zero,
        zero_pow two_ne_zero, add_zero, habs] at hle
      exact le_of_mul_le_mul_left (by linarith : s * (1 / 2) ≤ s * (σ * b)) hs_pos :
      ∀ᶠ s : ℝ in 𝓝[>] 0, _).exists
    exact hres
  linarith [hsign 1 (Or.inl rfl), hsign (-1) (Or.inr rfl)]

end Witnesses

end TauCeti.PDE

