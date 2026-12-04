/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Generalized $\Phi$-Functions, Duality, and Convex Surrogates

This module develops generalized weak and convex $\Phi$-functions
$\phi : \alpha \times [0, \infty) \to [0, \infty]$ on measurable spaces (encoded canonically as
`α → ℝ≥0 → ℝ≥0∞`), covering:
1. Extended-nonnegative extension `phiExt` and $\Phi$-function equivalence `PhiEquivOn`/`PhiEquiv`.
2. Weak $\Phi$-functions `IsWeakPhiFunctionOnWith` / `IsWeakPhiFunction`, convex left-continuous
   $\Phi$-functions `IsConvexPhiFunctionOn` / `IsConvexPhiFunction`, and the left-continuous
   Carathéodory measurability criterion.
3. Generalized left-inverse `phiLeftInv`, Legendre–Fenchel conjugate `phiConjugate`, and the
   canonical convex left-continuous surrogate `convexSurrogatePhi`.

## Main definitions

* `PaperLib.MeasureTheory.GeneralizedOrlicz.phiExt`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.PhiEquivOn`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.PhiEquiv`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunctionOnWith`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunctionOn`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunctionWith`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunction`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.IsConvexPhiFunctionOn`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.IsConvexPhiFunction`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.phiLeftInv`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.phiConjugate`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.convexSurrogatePhi`.

## Main results

* `PaperLib.MeasureTheory.GeneralizedOrlicz.measurable_comp_of_continuousWithinAt_Iic`:
  left-continuous Carathéodory measurability criterion.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.isConvexPhiFunctionOn_phiConjugate`:
  the Legendre–Fenchel conjugate of a weak $\Phi$-function is a convex left-continuous
  $\Phi$-function.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.isConvexPhiFunctionOn_convexSurrogatePhi` and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.phiEquivOn_convexSurrogatePhi`:
  every weak $\Phi$-function is equivalent to a convex left-continuous $\Phi$-function.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, doi:10.1007/978-3-030-15100-3.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, doi:10.1007/bfb0072210.
* P. A. Hästö, *The maximal operator on generalized Orlicz spaces*, J. Funct. Anal. 269 (2015),
  4038–4048, doi:10.1016/j.jfa.2015.10.002.
* L. Diening, *Maximal function on Musielak–Orlicz spaces and generalized Lebesgue spaces*,
  Bull. Sci. Math. 129 (2005), 657–700, doi:10.1016/j.bulsci.2003.10.003.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory.GeneralizedOrlicz

section PhiExtension

variable {α : Type*}

/-- Extended evaluation of a generalized $\Phi$-function on `ℝ≥0∞`, setting
$\phi(x, t) := \sup \{ \phi(x, r) : r \in \mathbb{R}_{\ge 0},\ r \le t \}$ so that
$\phi(x, \infty) = \sup_{r \ge 0} \phi(x, r)$. -/
def phiExt (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : (r : ℝ≥0∞) ≤ t), φ x r

/-- Definitional unfolding of `PaperLib.MeasureTheory.GeneralizedOrlicz.phiExt`. -/
theorem phiExt_def (φ : α → ℝ≥0 → ℝ≥0∞) :
    phiExt φ = fun x t ↦ ⨆ (r : ℝ≥0) (_ : (r : ℝ≥0∞) ≤ t), φ x r := by
  funext x t; unfold phiExt; rfl

/-- Pointwise formula for `PaperLib.MeasureTheory.GeneralizedOrlicz.phiExt`. -/
theorem phiExt_apply (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (t : ℝ≥0∞) :
    phiExt φ x t = ⨆ (r : ℝ≥0) (_ : (r : ℝ≥0∞) ≤ t), φ x r := by
  unfold phiExt; rfl

/-- `phiExt φ x` is monotone increasing on `ℝ≥0∞`. -/
theorem phiExt_mono (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) : Monotone (phiExt φ x) := by
  intro _ _ hst
  refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r (hr.trans hst) le_rfl

/-- For a monotone profile `φ x`, `phiExt φ x` agrees with `φ x` on finite inputs `r : ℝ≥0`. -/
theorem phiExt_coe_of_monotone {φ : α → ℝ≥0 → ℝ≥0∞} {x : α} (hmono : Monotone (φ x))
    (r : ℝ≥0) : phiExt φ x (r : ℝ≥0∞) = φ x r :=
  le_antisymm
    (iSup₂_le fun _ hs ↦ hmono (ENNReal.coe_le_coe.1 hs))
    (le_iSup₂_of_le r le_rfl le_rfl)

/-- At `0`, `phiExt φ x 0 = φ x 0`. -/
@[simp] theorem phiExt_zero (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) : phiExt φ x 0 = φ x 0 :=
  le_antisymm
    (iSup₂_le fun s hs ↦ by
      have hs0 : s = 0 := NNReal.eq (by simpa using hs)
      simp [hs0])
    (le_iSup₂_of_le 0 (by simp) le_rfl)

/-- At `⊤`, `phiExt φ x ⊤ = ⨆ r : ℝ≥0, φ x r`. -/
theorem phiExt_top_eq_iSup (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) :
    phiExt φ x ⊤ = ⨆ r : ℝ≥0, φ x r := by
  simp [phiExt_apply]

/-- When `φ x r → ∞` as `r → ∞`, `phiExt φ x ⊤ = ⊤`. -/
theorem phiExt_top_of_tendsto_top {φ : α → ℝ≥0 → ℝ≥0∞} {x : α}
    (htop : Tendsto (φ x) atTop (𝓝 ⊤)) : phiExt φ x ⊤ = ⊤ := by
  rw [phiExt_top_eq_iSup, iSup_eq_top]
  intro b hb
  exact (htop.eventually (Ioi_mem_nhds hb)).exists

end PhiExtension

section PhiEquiv

variable {α : Type*}

/-- Equivalence of two generalized $\Phi$-functions on `Ω : Set α`: there exists `L ≥ 1` such
that `ψ x (t / L) ≤ φ x t ≤ ψ x (L * t)` for all `x ∈ Ω` and `t > 0`. -/
@[expose] def PhiEquivOn (Ω : Set α) (φ ψ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ L : ℝ≥0, 1 ≤ L ∧
    ∀ x ∈ Ω, ∀ t : ℝ≥0, 0 < t → ψ x (t / L) ≤ φ x t ∧ φ x t ≤ ψ x (L * t)

/-- Whole-space equivalence of two generalized $\Phi$-functions. -/
@[expose] def PhiEquiv (φ ψ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  PhiEquivOn univ φ ψ

theorem phiEquivOn_def (Ω : Set α) (φ ψ : α → ℝ≥0 → ℝ≥0∞) :
    PhiEquivOn Ω φ ψ = ∃ L : ℝ≥0, 1 ≤ L ∧
      ∀ x ∈ Ω, ∀ t : ℝ≥0, 0 < t → ψ x (t / L) ≤ φ x t ∧ φ x t ≤ ψ x (L * t) := rfl

@[grind =] theorem phiEquivOn_iff {Ω : Set α} {φ ψ : α → ℝ≥0 → ℝ≥0∞} :
    PhiEquivOn Ω φ ψ ↔ ∃ L : ℝ≥0, 1 ≤ L ∧
      ∀ x ∈ Ω, ∀ t : ℝ≥0, 0 < t → ψ x (t / L) ≤ φ x t ∧ φ x t ≤ ψ x (L * t) := Iff.rfl

@[simp, grind =] theorem phiEquiv_iff {φ ψ : α → ℝ≥0 → ℝ≥0∞} :
    PhiEquiv φ ψ ↔ PhiEquivOn univ φ ψ := Iff.rfl

/-- Subset restriction of `PaperLib.MeasureTheory.GeneralizedOrlicz.PhiEquivOn`. -/
theorem PhiEquivOn.mono {Ω₁ Ω₂ : Set α} {φ ψ : α → ℝ≥0 → ℝ≥0∞} (h : Ω₁ ⊆ Ω₂)
    (heq : PhiEquivOn Ω₂ φ ψ) : PhiEquivOn Ω₁ φ ψ :=
  let ⟨L, hL, hbound⟩ := heq
  ⟨L, hL, fun x hx t ht ↦ hbound x (h hx) t ht⟩

/-- Reflexivity of `PaperLib.MeasureTheory.GeneralizedOrlicz.PhiEquivOn`. -/
theorem PhiEquivOn.refl (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : PhiEquivOn Ω φ φ :=
  ⟨1, le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Symmetry of `PaperLib.MeasureTheory.GeneralizedOrlicz.PhiEquivOn`. -/
theorem PhiEquivOn.symm {Ω : Set α} {φ ψ : α → ℝ≥0 → ℝ≥0∞} (h : PhiEquivOn Ω φ ψ) :
    PhiEquivOn Ω ψ φ := by
  obtain ⟨L, hL, hb⟩ := h
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨L, hL, fun x hx t ht ↦ ?_⟩
  have hdiv : 0 < t / L := div_pos ht hL0
  have hmul : 0 < L * t := mul_pos hL0 ht
  refine ⟨?_, ?_⟩
  · have h1 := (hb x hx (t / L) hdiv).2
    rwa [mul_div_cancel₀ _ hL0.ne'] at h1
  · have h2 := (hb x hx (L * t) hmul).1
    rwa [mul_div_cancel_left₀ _ hL0.ne'] at h2

/-- Transitivity of `PaperLib.MeasureTheory.GeneralizedOrlicz.PhiEquivOn`. -/
theorem PhiEquivOn.trans {Ω : Set α} {φ ψ θ : α → ℝ≥0 → ℝ≥0∞} (h1 : PhiEquivOn Ω φ ψ)
    (h2 : PhiEquivOn Ω ψ θ) : PhiEquivOn Ω φ θ := by
  obtain ⟨L₁, hL₁, hb₁⟩ := h1
  obtain ⟨L₂, hL₂, hb₂⟩ := h2
  have hL₁0 : 0 < L₁ := zero_lt_one.trans_le hL₁
  refine ⟨L₁ * L₂, one_le_mul hL₁ hL₂, fun x hx t ht ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · have hstep := (hb₂ x hx (t / L₁) (div_pos ht hL₁0)).1
    rw [div_div] at hstep
    exact hstep.trans (hb₁ x hx t ht).1
  · have hstep := (hb₂ x hx (L₁ * t) (mul_pos hL₁0 ht)).2
    have hcomm : L₂ * (L₁ * t) = L₁ * L₂ * t := by ring
    rw [hcomm] at hstep
    exact (hb₁ x hx t ht).2.trans hstep

end PhiEquiv

section WeakAndConvexPhi

variable {α : Type*} [MeasurableSpace α]

/-- A generalized $\Phi$-function $\phi : \alpha \times [0, \infty) \to [0, \infty]$ is a
*weak $\Phi$-function on `Ω`* with uniform `(aInc)_1` constant `L ≥ 1` (`φ ∈ Φ_w(Ω)`) if:
1. for every measurable `f : α → ℝ≥0`, `x ↦ φ x (f x)` is measurable on `Ω`;
2. `φ x` is monotone nondecreasing on `ℝ≥0` for every `x ∈ Ω`;
3. `φ x 0 = 0`, `lim_{t → 0⁺} φ x t = 0`, and `lim_{t → ∞} φ x t = ∞` for every `x ∈ Ω`;
4. `t ↦ φ x t / t` is `L`-almost increasing on `(0, ∞)` uniformly in `x ∈ Ω`. -/
@[expose] def IsWeakPhiFunctionOnWith (Ω : Set α) (L : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ L ∧
    (∀ f : α → ℝ≥0, Measurable f → Measurable (fun x : Ω ↦ φ x.1 (f x.1))) ∧
    (∀ x ∈ Ω, Monotone (φ x)) ∧
    (∀ x ∈ Ω, φ x 0 = 0) ∧
    (∀ x ∈ Ω, Tendsto (φ x) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x ∈ Ω, Tendsto (φ x) atTop (𝓝 ⊤)) ∧
    (∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
      φ x a / (a : ℝ≥0∞) ≤ (L : ℝ≥0∞) * (φ x b / (b : ℝ≥0∞)))

/-- Definitional unfolding of `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunctionOnWith`. -/
theorem isWeakPhiFunctionOnWith_def (Ω : Set α) (L : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) :
    IsWeakPhiFunctionOnWith Ω L φ =
      (1 ≤ L ∧
        (∀ f : α → ℝ≥0, Measurable f → Measurable (fun x : Ω ↦ φ x.1 (f x.1))) ∧
        (∀ x ∈ Ω, Monotone (φ x)) ∧
        (∀ x ∈ Ω, φ x 0 = 0) ∧
        (∀ x ∈ Ω, Tendsto (φ x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x ∈ Ω, Tendsto (φ x) atTop (𝓝 ⊤)) ∧
        (∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
          φ x a / (a : ℝ≥0∞) ≤ (L : ℝ≥0∞) * (φ x b / (b : ℝ≥0∞)))) := rfl

/-- Characterization of `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunctionOnWith`. -/
@[grind =]
theorem isWeakPhiFunctionOnWith_iff {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsWeakPhiFunctionOnWith Ω L φ ↔
      1 ≤ L ∧
        (∀ f : α → ℝ≥0, Measurable f → Measurable (fun x : Ω ↦ φ x.1 (f x.1))) ∧
        (∀ x ∈ Ω, Monotone (φ x)) ∧
        (∀ x ∈ Ω, φ x 0 = 0) ∧
        (∀ x ∈ Ω, Tendsto (φ x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x ∈ Ω, Tendsto (φ x) atTop (𝓝 ⊤)) ∧
        (∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
          φ x a / (a : ℝ≥0∞) ≤ (L : ℝ≥0∞) * (φ x b / (b : ℝ≥0∞))) := Iff.rfl

/-- Existential predicate `φ ∈ Φ_w(Ω)` (`∃ L, IsWeakPhiFunctionOnWith Ω L φ`). -/
@[expose] def IsWeakPhiFunctionOn (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ L : ℝ≥0, IsWeakPhiFunctionOnWith Ω L φ

/-- Whole-space weak $\Phi$-function with explicit `(aInc)_1` constant `L`. -/
@[expose] def IsWeakPhiFunctionWith (L : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  IsWeakPhiFunctionOnWith univ L φ

/-- Whole-space existential predicate `φ ∈ Φ_w`. -/
@[expose] def IsWeakPhiFunction (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  IsWeakPhiFunctionOn univ φ

@[grind =] theorem isWeakPhiFunctionOn_iff {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsWeakPhiFunctionOn Ω φ ↔ ∃ L : ℝ≥0, IsWeakPhiFunctionOnWith Ω L φ := Iff.rfl

@[simp, grind =] theorem isWeakPhiFunctionWith_iff {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsWeakPhiFunctionWith L φ ↔ IsWeakPhiFunctionOnWith univ L φ := Iff.rfl

@[simp, grind =] theorem isWeakPhiFunction_iff {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsWeakPhiFunction φ ↔ IsWeakPhiFunctionOn univ φ := Iff.rfl

section Projections

variable {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}

theorem IsWeakPhiFunctionOnWith.one_le (h : IsWeakPhiFunctionOnWith Ω L φ) : 1 ≤ L := h.1

theorem IsWeakPhiFunctionOnWith.measurable_comp (h : IsWeakPhiFunctionOnWith Ω L φ)
    {f : α → ℝ≥0} (hf : Measurable f) : Measurable (fun x : Ω ↦ φ x.1 (f x.1)) := h.2.1 f hf

theorem IsWeakPhiFunctionOnWith.monotone (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) : Monotone (φ x) := h.2.2.1 x hx

theorem IsWeakPhiFunctionOnWith.map_zero (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) : φ x 0 = 0 := h.2.2.2.1 x hx

theorem IsWeakPhiFunctionOnWith.tendsto_zero (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) : Tendsto (φ x) (𝓝[>] 0) (𝓝 0) := h.2.2.2.2.1 x hx

theorem IsWeakPhiFunctionOnWith.tendsto_top (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) : Tendsto (φ x) atTop (𝓝 ⊤) := h.2.2.2.2.2.1 x hx

theorem IsWeakPhiFunctionOnWith.aInc_one (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) :
    φ x a / (a : ℝ≥0∞) ≤ (L : ℝ≥0∞) * (φ x b / (b : ℝ≥0∞)) := h.2.2.2.2.2.2 x hx ha hab

theorem IsWeakPhiFunctionOnWith.mono {Ω₁ Ω₂ : Set α} (h : IsWeakPhiFunctionOnWith Ω₂ L φ)
    (hsub : Ω₁ ⊆ Ω₂) : IsWeakPhiFunctionOnWith Ω₁ L φ :=
  ⟨h.one_le,
    fun _ hf ↦ (h.measurable_comp hf).comp (measurable_inclusion hsub),
    fun _ hx ↦ h.monotone (hsub hx), fun _ hx ↦ h.map_zero (hsub hx),
    fun _ hx ↦ h.tendsto_zero (hsub hx), fun _ hx ↦ h.tendsto_top (hsub hx),
    fun _ hx _ _ ha hab ↦ h.aInc_one (hsub hx) ha hab⟩

theorem IsWeakPhiFunctionOnWith.le_const {L' : ℝ≥0} (h : IsWeakPhiFunctionOnWith Ω L φ)
    (hLL' : L ≤ L') : IsWeakPhiFunctionOnWith Ω L' φ :=
  ⟨h.one_le.trans hLL', h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun _ hx _ _ ha hab ↦ (h.aInc_one hx ha hab).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hLL') bot_le)⟩

theorem IsWeakPhiFunctionOnWith.phiExt_coe (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) (r : ℝ≥0) : phiExt φ x (r : ℝ≥0∞) = φ x r :=
  phiExt_coe_of_monotone (h.monotone hx) r

theorem IsWeakPhiFunctionOnWith.phiExt_top (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) : phiExt φ x ⊤ = ⊤ :=
  phiExt_top_of_tendsto_top (h.tendsto_top hx)

/-- Scaling down by `λ ≤ 1`: `φ x (λ * t) ≤ L * λ * φ x t` for every `x ∈ Ω` and `t : ℝ≥0`. -/
theorem IsWeakPhiFunctionOnWith.mul_le_of_le_one (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) {lam : ℝ≥0} (hlam : lam ≤ 1) (t : ℝ≥0) :
    φ x (lam * t) ≤ (L : ℝ≥0∞) * (lam : ℝ≥0∞) * φ x t := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp [h.map_zero hx]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [h.map_zero hx]
  have hlt : 0 < lam * t := mul_pos (pos_iff_ne_zero.2 hlam0) (pos_iff_ne_zero.2 ht0)
  have hle : lam * t ≤ t := mul_le_of_le_one_left bot_le hlam
  have hinc := h.aInc_one hx hlt hle
  have hlt0 : ((lam * t : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hlt.ne'
  have ht0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht0
  rw [ENNReal.div_le_iff hlt0 ENNReal.coe_ne_top] at hinc
  calc φ x (lam * t)
      ≤ (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)) * ((lam : ℝ≥0∞) * (t : ℝ≥0∞)) := by
        simpa [ENNReal.coe_mul] using hinc
    _ = (L : ℝ≥0∞) * (lam : ℝ≥0∞) * ((φ x t / (t : ℝ≥0∞)) * (t : ℝ≥0∞)) := by ring
    _ = (L : ℝ≥0∞) * (lam : ℝ≥0∞) * φ x t := by
        rw [ENNReal.div_mul_cancel ht0' ENNReal.coe_ne_top]

/-- Extended-nonnegative scaling down: for `lam : ℝ≥0` with `lam ≤ 1`,
`phiExt φ x (lam * u) ≤ L * lam * phiExt φ x u` for all `u : ℝ≥0∞` and `x ∈ Ω`. -/
theorem IsWeakPhiFunctionOnWith.phiExt_mul_le_of_le_one (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) {lam : ℝ≥0} (hlam : lam ≤ 1) (u : ℝ≥0∞) :
    phiExt φ x ((lam : ℝ≥0∞) * u) ≤ (L : ℝ≥0∞) * (lam : ℝ≥0∞) * phiExt φ x u := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp [h.map_zero hx]
  cases u with
  | top =>
    have hlt : (lam : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.mul_top (ENNReal.coe_ne_zero.2 hlam0)
    rw [hlt, h.phiExt_top hx, mul_assoc, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hlam0),
      ENNReal.mul_top (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le h.one_le).ne')]
  | coe r =>
    rw [← ENNReal.coe_mul, h.phiExt_coe hx, h.phiExt_coe hx]
    exact h.mul_le_of_le_one hx hlam r

/-- Every weak `Φ`-function on `Ω` takes a finite value at some `t₀ > 0`. -/
theorem IsWeakPhiFunctionOnWith.exists_pos_lt_top (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) : ∃ t₀ : ℝ≥0, 0 < t₀ ∧ φ x t₀ < ⊤ := by
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, φ x t < 1 ∧ 0 < t :=
    ((h.tendsto_zero hx).eventually (Iio_mem_nhds zero_lt_one)).and self_mem_nhdsWithin
  obtain ⟨t₀, ht₀_lt, ht₀_pos⟩ := hev.exists
  exact ⟨t₀, ht₀_pos, ht₀_lt.trans ENNReal.one_lt_top⟩

/-- Every weak `Φ`-function on `Ω` is strictly positive at some finite `t₁ > 0`. -/
theorem IsWeakPhiFunctionOnWith.exists_pos_pos (h : IsWeakPhiFunctionOnWith Ω L φ)
    {x : α} (hx : x ∈ Ω) : ∃ t₁ : ℝ≥0, 0 < t₁ ∧ 0 < φ x t₁ := by
  have hev : ∀ᶠ t : ℝ≥0 in atTop, (0 : ℝ≥0∞) < φ x t ∧ 0 < t :=
    ((h.tendsto_top hx).eventually (Ioi_mem_nhds bot_lt_top)).and (eventually_gt_atTop (0 : ℝ≥0))
  obtain ⟨t₁, ht₁_pos_φ, ht₁_pos⟩ := hev.exists
  exact ⟨t₁, ht₁_pos, ht₁_pos_φ⟩

/-- Measurability of `phiExt φ x (g x)` on `Ω` for any measurable `g : α → ℝ≥0∞`. -/
theorem IsWeakPhiFunctionOnWith.measurable_phiExt (h : IsWeakPhiFunctionOnWith Ω L φ)
    {g : α → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : Ω ↦ phiExt φ x.1 (g x.1)) := by
  have hfin : Measurable (fun x : Ω ↦ φ x.1 (g x.1).toNNReal) :=
    h.measurable_comp hg.ennreal_toNNReal
  have htop_set : MeasurableSet {x : Ω | g x.1 = ⊤} :=
    measurableSet_eq_fun (hg.comp measurable_subtype_coe) measurable_const
  have heq : (fun x : Ω ↦ phiExt φ x.1 (g x.1)) =
      fun x : Ω ↦ if g x.1 = ⊤ then ⊤ else φ x.1 (g x.1).toNNReal := by
    funext x
    by_cases hxtop : g x.1 = ⊤
    · simp [hxtop, h.phiExt_top x.2]
    · have hcoe : ((g x.1).toNNReal : ℝ≥0∞) = g x.1 := ENNReal.coe_toNNReal hxtop
      simp only [hxtop, ↓reduceIte]
      conv_lhs => rw [← hcoe, h.phiExt_coe x.2]
  rw [heq]
  exact Measurable.ite htop_set measurable_const hfin

end Projections

/-- Countable-supremum representation of a monotone, left-continuous function `g : ℝ≥0 → ℝ≥0∞`
satisfying `g 0 = 0`: `g t = ⨆ q : ℚ≥0, if (q : ℝ≥0) < t then g (q : ℝ≥0) else 0`. -/
theorem iSup_nnrat_eq_of_monotone_continuousWithinAt_Iic {g : ℝ≥0 → ℝ≥0∞}
    (hmono : Monotone g) (hzero : g 0 = 0)
    (hlc : ∀ t : ℝ≥0, ContinuousWithinAt g (Iic t) t) (t : ℝ≥0) :
    (⨆ q : ℚ≥0, if (q : ℝ≥0) < t then g (q : ℝ≥0) else 0) = g t := by
  refine le_antisymm (iSup_le fun q ↦ by
    split_ifs with hq
    · exact hmono hq.le
    · exact bot_le) ?_
  rcases eq_or_ne t 0 with rfl | ht0'
  · simp [hzero]
  have ht0 : 0 < t := pos_iff_ne_zero.2 ht0'
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hlc t (Ioi_mem_nhds hb))
  have hlo : ((max (0 : ℝ≥0) (t - ⟨ε / 2, by positivity⟩) : ℝ≥0) : ℝ) < (t : ℝ) :=
    max_lt ht0 (tsub_lt_self ht0 (half_pos hε))
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo
  have hq0 : (0 : ℚ) ≤ q :=
    Rat.cast_nonneg.1 (((NNReal.coe_nonneg _).trans hq_lo.le))
  let qnn : ℚ≥0 := ⟨q, hq0⟩
  have hq_lt : (qnn : ℝ≥0) < t := by exact_mod_cast hq_hi
  have hq_mem : (qnn : ℝ≥0) ∈ Metric.ball t ε ∩ Iic t := by
    refine ⟨Metric.mem_ball.2 ?_, hq_lt.le⟩
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hq_lt.le)), neg_sub]
    have hsub :
        (t : ℝ) - ε / 2 ≤ ((max (0 : ℝ≥0) (t - ⟨ε / 2, by positivity⟩) : ℝ≥0) : ℝ) := by
      have h1 : t ≤ (t - ⟨ε / 2, by positivity⟩) + ⟨ε / 2, by positivity⟩ := le_tsub_add
      have h1' : (t : ℝ) ≤ ((t - ⟨ε / 2, by positivity⟩ : ℝ≥0) : ℝ) + ε / 2 := by
        exact_mod_cast h1
      exact (sub_le_iff_le_add.2 h1').trans (NNReal.coe_le_coe.2 (le_max_right _ _))
    have hq_coe : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    linarith [hsub, hq_lo, hq_coe]
  refine lt_of_lt_of_le (hball hq_mem) ?_
  exact le_iSup_of_le qnn (by simp [hq_lt])

/-- **Left-continuous Carathéodory measurability criterion**: if `φ x` is monotone, vanishes at
`0`, and is left-continuous at every `t : ℝ≥0` for all `x ∈ Ω`, and `x ↦ φ x t` is measurable on
`Ω` for each fixed `t : ℝ≥0`, then `x ↦ φ x (f x)` is measurable on `Ω` for every measurable
`f : α → ℝ≥0`. -/
theorem measurable_comp_of_continuousWithinAt_Iic {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hmeas : ∀ t : ℝ≥0, Measurable (fun x : Ω ↦ φ x.1 t))
    (hmono : ∀ x ∈ Ω, Monotone (φ x))
    (hzero : ∀ x ∈ Ω, φ x 0 = 0)
    (hlc : ∀ x ∈ Ω, ∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t)
    {f : α → ℝ≥0} (hf : Measurable f) :
    Measurable (fun x : Ω ↦ φ x.1 (f x.1)) := by
  have heq : (fun x : Ω ↦ φ x.1 (f x.1)) =
      fun x : Ω ↦ ⨆ q : ℚ≥0, if (q : ℝ≥0) < f x.1 then φ x.1 (q : ℝ≥0) else 0 := by
    funext x
    exact (iSup_nnrat_eq_of_monotone_continuousWithinAt_Iic
      (hmono x.1 x.2) (hzero x.1 x.2) (hlc x.1 x.2) (f x.1)).symm
  rw [heq]
  refine Measurable.iSup fun q ↦ Measurable.ite ?_ (hmeas (q : ℝ≥0)) measurable_const
  exact measurableSet_lt measurable_const (hf.comp measurable_subtype_coe)

/-- Constructor for `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunctionOnWith` from
fixed-`t` measurability and left-continuity. -/
theorem isWeakPhiFunctionOnWith_of_continuousWithinAt_Iic {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hL : 1 ≤ L)
    (hmeas : ∀ t : ℝ≥0, Measurable (fun x : Ω ↦ φ x.1 t))
    (hmono : ∀ x ∈ Ω, Monotone (φ x))
    (hzero : ∀ x ∈ Ω, φ x 0 = 0)
    (ht0 : ∀ x ∈ Ω, Tendsto (φ x) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ x ∈ Ω, Tendsto (φ x) atTop (𝓝 ⊤))
    (hlc : ∀ x ∈ Ω, ∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t)
    (haInc : ∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
      φ x a / (a : ℝ≥0∞) ≤ (L : ℝ≥0∞) * (φ x b / (b : ℝ≥0∞))) :
    IsWeakPhiFunctionOnWith Ω L φ :=
  ⟨hL, fun _ hf ↦ measurable_comp_of_continuousWithinAt_Iic hmeas hmono hzero hlc hf,
    hmono, hzero, ht0, htop, haInc⟩

/-- A generalized $\Phi$-function $\phi$ is a *convex $\Phi$-function on `Ω`* (`φ ∈ Φ_c(Ω)`) if
it belongs to `Φ_w(Ω)` with constant `1` and `t ↦ φ x t` is convex and left-continuous for every
`x ∈ Ω`. -/
@[expose] def IsConvexPhiFunctionOn (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  IsWeakPhiFunctionOnWith Ω 1 φ ∧
    (∀ x ∈ Ω, ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b) ∧
    (∀ x ∈ Ω, ∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t)

/-- Whole-space convex $\Phi$-function (`φ ∈ Φ_c`). -/
@[expose] def IsConvexPhiFunction (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  IsConvexPhiFunctionOn univ φ

@[grind =] theorem isConvexPhiFunctionOn_iff {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsConvexPhiFunctionOn Ω φ ↔
      IsWeakPhiFunctionOnWith Ω 1 φ ∧
        (∀ x ∈ Ω, ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
          φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b) ∧
        (∀ x ∈ Ω, ∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t) := Iff.rfl

@[simp, grind =] theorem isConvexPhiFunction_iff {φ : α → ℝ≥0 → ℝ≥0∞} :
    IsConvexPhiFunction φ ↔ IsConvexPhiFunctionOn univ φ := Iff.rfl

theorem IsConvexPhiFunctionOn.isWeakPhiFunctionOnWith {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : IsConvexPhiFunctionOn Ω φ) : IsWeakPhiFunctionOnWith Ω 1 φ := h.1

theorem IsConvexPhiFunctionOn.convex_le {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : IsConvexPhiFunctionOn Ω φ) {x : α} (hx : x ∈ Ω) {a b t₁ t₂ : ℝ≥0}
    (ht : t₁ + t₂ = 1) : φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b :=
  h.2.1 x hx a b t₁ t₂ ht

theorem IsConvexPhiFunctionOn.continuousWithinAt_Iic {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : IsConvexPhiFunctionOn Ω φ) {x : α} (hx : x ∈ Ω) (t : ℝ≥0) :
    ContinuousWithinAt (φ x) (Iic t) t := h.2.2 x hx t

omit [MeasurableSpace α] in
private lemma aInc_one_of_convex {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hzero : ∀ x ∈ Ω, φ x 0 = 0)
    (hconv : ∀ x ∈ Ω, ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b)
    {x : α} (hx : x ∈ Ω) {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) :
    φ x a / (a : ℝ≥0∞) ≤ (1 : ℝ≥0) * (φ x b / (b : ℝ≥0∞)) := by
  have hb0 : 0 < b := ha.trans_le hab
  have hθ : a / b + (1 - a / b) = 1 := add_tsub_cancel_of_le (div_le_one_of_le₀ hab hb0.le)
  have hsc : φ x a ≤ ((a / b : ℝ≥0) : ℝ≥0∞) * φ x b := by
    simpa [div_mul_cancel₀ a hb0.ne', hzero x hx] using hconv x hx b 0 (a / b) (1 - a / b) hθ
  have ha0' : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  rw [ENNReal.coe_one, one_mul, ENNReal.div_le_iff ha0' ENNReal.coe_ne_top]
  calc φ x a
      ≤ ((a / b : ℝ≥0) : ℝ≥0∞) * φ x b := hsc
    _ = (φ x b / (b : ℝ≥0∞)) * (a : ℝ≥0∞) := by
        rw [ENNReal.coe_div hb0.ne', div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- Constructor for `PaperLib.MeasureTheory.GeneralizedOrlicz.IsConvexPhiFunctionOn` from
convexity (`(Inc)_1` follows automatically from convexity and `φ x 0 = 0`). -/
theorem isConvexPhiFunctionOn_of_convex {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hmeas : ∀ f : α → ℝ≥0, Measurable f → Measurable (fun x : Ω ↦ φ x.1 (f x.1)))
    (hmono : ∀ x ∈ Ω, Monotone (φ x))
    (hzero : ∀ x ∈ Ω, φ x 0 = 0)
    (ht0 : ∀ x ∈ Ω, Tendsto (φ x) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ x ∈ Ω, Tendsto (φ x) atTop (𝓝 ⊤))
    (hconv : ∀ x ∈ Ω, ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b)
    (hlc : ∀ x ∈ Ω, ∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t) :
    IsConvexPhiFunctionOn Ω φ :=
  ⟨⟨le_rfl, hmeas, hmono, hzero, ht0, htop,
    fun _ hx _ _ ha hab ↦ aInc_one_of_convex hzero hconv hx ha hab⟩, hconv, hlc⟩

/-- Any weak $\Phi$-function `φ ∈ Φ_w(Ω)` that is convex and left-continuous belongs to `Φ_c(Ω)`. -/
theorem isConvexPhiFunctionOn_of_weak {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hconv : ∀ x ∈ Ω, ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      φ x (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * φ x a + (t₂ : ℝ≥0∞) * φ x b)
    (hlc : ∀ x ∈ Ω, ∀ t : ℝ≥0, ContinuousWithinAt (φ x) (Iic t) t) :
    IsConvexPhiFunctionOn Ω φ :=
  isConvexPhiFunctionOn_of_convex hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2.1 hφ.2.2.2.2.2.1 hconv hlc

end WeakAndConvexPhi

section LeftInvConjugateSurrogate

section Basic

variable {α : Type*}

/-- Generalized left-inverse $\phi^{-1}(x, \tau) := \inf\{t \ge 0 : \phi(x, t) \ge \tau\}$
valued in `[0, ∞]`. -/
def phiLeftInv (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : τ ≤ φ x t), (t : ℝ≥0∞)

theorem phiLeftInv_def (φ : α → ℝ≥0 → ℝ≥0∞) :
    phiLeftInv φ = fun x τ ↦ ⨅ (t : ℝ≥0) (_ : τ ≤ φ x t), (t : ℝ≥0∞) := by
  funext x τ; unfold phiLeftInv; rfl

theorem phiLeftInv_apply (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (τ : ℝ≥0∞) :
    phiLeftInv φ x τ = ⨅ (t : ℝ≥0) (_ : τ ≤ φ x t), (t : ℝ≥0∞) := by
  unfold phiLeftInv; rfl

/-- `phiLeftInv φ x` is monotone increasing on `ℝ≥0∞`. -/
theorem phiLeftInv_mono (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) : Monotone (phiLeftInv φ x) := by
  intro τ₁ τ₂ hτ
  exact le_iInf₂ fun t ht ↦ iInf₂_le t (hτ.trans ht)

@[simp] theorem phiLeftInv_zero (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) : phiLeftInv φ x 0 = 0 :=
  nonpos_iff_eq_zero.1 (iInf₂_le (0 : ℝ≥0) (zero_le : (0 : ℝ≥0∞) ≤ φ x 0))

/-- If `φ x r < τ` and `φ x` is monotone, then `r ≤ phiLeftInv φ x τ`. -/
theorem coe_le_phiLeftInv_of_lt {φ : α → ℝ≥0 → ℝ≥0∞} {x : α} (hmono : Monotone (φ x))
    {r : ℝ≥0} {τ : ℝ≥0∞} (h : φ x r < τ) : (r : ℝ≥0∞) ≤ phiLeftInv φ x τ := by
  refine le_iInf₂ fun t ht ↦ ENNReal.coe_le_coe.2 ?_
  by_contra hlt
  push Not at hlt
  exact h.not_ge (ht.trans (hmono hlt.le))

/-- If `τ ≤ φ x r`, then `phiLeftInv φ x τ ≤ r`. -/
theorem phiLeftInv_le_coe_of_le {φ : α → ℝ≥0 → ℝ≥0∞} {x : α} {r : ℝ≥0} {τ : ℝ≥0∞}
    (h : τ ≤ φ x r) : phiLeftInv φ x τ ≤ (r : ℝ≥0∞) :=
  iInf₂_le r h

/-- Left-continuity of `phiLeftInv φ x` for any monotone function `φ x`. -/
theorem phiLeftInv_continuousWithinAt_Iic {φ : α → ℝ≥0 → ℝ≥0∞} {x : α}
    (hmono : Monotone (φ x)) (τ : ℝ≥0∞) :
    ContinuousWithinAt (phiLeftInv φ x) (Iic τ) τ := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hb_top : b < ⊤ := hb.trans_le le_top
    lift b to ℝ≥0 using hb_top.ne with b₀
    have hc_exists : ∃ c : ℝ≥0, b₀ < c ∧ (c : ℝ≥0∞) < phiLeftInv φ x τ := by
      by_cases htop : phiLeftInv φ x τ = ⊤
      · exact ⟨b₀ + 1, lt_add_one b₀, htop ▸ ENNReal.coe_lt_top⟩
      · obtain ⟨c, hbc, hct⟩ := exists_between (ENNReal.coe_lt_coe.1
          (hb.trans_eq (ENNReal.coe_toNNReal htop).symm))
        exact ⟨c, hbc, (ENNReal.coe_lt_coe.2 hct).trans_eq (ENNReal.coe_toNNReal htop)⟩
    obtain ⟨c, hbc, hct⟩ := hc_exists
    have hlt : φ x c < τ := by
      by_contra hge
      push Not at hge
      exact hct.not_ge (phiLeftInv_le_coe_of_le hge)
    have hnhds : ∀ᶠ σ in 𝓝[≤] τ, φ x c < σ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hlt)
    exact hnhds.mono fun σ hσ ↦
      (ENNReal.coe_lt_coe.2 hbc).trans_le (coe_le_phiLeftInv_of_lt hmono hσ)
  · exact eventually_mem_nhdsWithin.mono fun σ hσ ↦ (phiLeftInv_mono φ x hσ).trans_lt hb

/-- Complementary (Legendre–Fenchel conjugate) $\Phi$-function:
`phiConjugate φ x s = ⨆ t : ℝ≥0, (t * s - φ x t)`. -/
def phiConjugate (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (s : ℝ≥0) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (s : ℝ≥0∞) - φ x t)

theorem phiConjugate_def (φ : α → ℝ≥0 → ℝ≥0∞) :
    phiConjugate φ = fun x (s : ℝ≥0) ↦ ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (s : ℝ≥0∞) - φ x t) := by
  funext x s; unfold phiConjugate; rfl

theorem phiConjugate_apply (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (s : ℝ≥0) :
    phiConjugate φ x s = ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (s : ℝ≥0∞) - φ x t) := by
  unfold phiConjugate; rfl

@[simp] theorem phiConjugate_zero (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) : phiConjugate φ x 0 = 0 := by
  simp [phiConjugate_apply]

/-- Young's inequality for `phiConjugate`: `t * s ≤ φ x t + phiConjugate φ x s` unconditionally. -/
theorem mul_le_add_phiConjugate (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (t s : ℝ≥0) :
    (t : ℝ≥0∞) * (s : ℝ≥0∞) ≤ φ x t + phiConjugate φ x s := by
  rw [phiConjugate_apply, add_comm]
  exact le_tsub_add.trans (add_le_add_left (le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * s - φ x u) t) _)

/-- Monotonicity of `phiConjugate φ x`. -/
theorem phiConjugate_mono (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) : Monotone (phiConjugate φ x) := by
  intro a b hab
  exact iSup_mono fun t ↦
    tsub_le_tsub_right (mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 hab) bot_le) _

/-- Countable `ℚ≥0` supremum formula for `phiConjugate φ x s` whenever `φ x` is monotone. -/
theorem phiConjugate_eq_iSup_nnrat {φ : α → ℝ≥0 → ℝ≥0∞} {x : α} (hmono : Monotone (φ x))
    (s : ℝ≥0) :
    phiConjugate φ x s = ⨆ q : ℚ≥0, (((q : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞) - φ x (q : ℝ≥0)) := by
  rw [phiConjugate_apply]
  refine le_antisymm (iSup_le fun t ↦ ?_)
    (iSup_le fun q ↦ le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * (s : ℝ≥0∞) - φ x u) (q : ℝ≥0))
  refine le_of_forall_lt fun b hb ↦ ?_
  rcases eq_or_ne t 0 with rfl | _
  · simp only [ENNReal.coe_zero, zero_mul, zero_tsub] at hb; exact (not_lt_zero hb).elim
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [ENNReal.coe_zero, mul_zero, zero_tsub] at hb; exact (not_lt_zero hb).elim
  have hlt_mul : φ x t < (t : ℝ≥0∞) * (s : ℝ≥0∞) :=
    lt_of_not_ge fun hge ↦ by simp [tsub_eq_zero_of_le hge] at hb
  have hfin_φ : φ x t ≠ ⊤ :=
    (lt_trans hlt_mul (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)).ne
  have hb_lt_top : b < ⊤ := hb.trans_le (tsub_le_self.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)).le
  lift b to ℝ≥0 using hb_lt_top.ne with b₀
  lift φ x t to ℝ≥0 using hfin_φ with c hc
  have hts : b₀ + c < t * s := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_add, ENNReal.coe_mul]
    exact lt_tsub_iff_right.1 hb
  have hrat_lo : ((b₀ + c) / s : ℝ≥0) < t := (div_lt_iff₀ (pos_iff_ne_zero.2 hs0)).2 hts
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (((b₀ + c) / s : ℝ≥0) : ℝ) < (t : ℝ) from hrat_lo)
  have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.1 ((NNReal.coe_nonneg _).trans hq1.le)
  let qnn : ℚ≥0 := ⟨q, hq0⟩
  have hqt : (qnn : ℝ≥0) ≤ t := by exact_mod_cast hq2.le
  have hq_mul : (b₀ : ℝ≥0∞) + (c : ℝ≥0∞) < ((qnn : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_lt_coe,
      ← div_lt_iff₀ (pos_iff_ne_zero.2 hs0)]
    exact_mod_cast hq1
  have hb_lt_q : (b₀ : ℝ≥0∞) < ((qnn : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞) - φ x (qnn : ℝ≥0) :=
    lt_tsub_iff_right.2 ((add_le_add le_rfl (hc ▸ hmono hqt)).trans_lt hq_mul)
  exact lt_iSup_iff.2 ⟨qnn, hb_lt_q⟩

private def surrogateKernel (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (r : ℝ) : ℝ≥0∞ :=
  ⨆ q : ℚ≥0, if 0 < q ∧ (q : ℝ) < r then φ x (q : ℝ≥0) / ((q : ℝ≥0) : ℝ≥0∞) else 0

private lemma surrogateKernel_mono (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) :
    Monotone (surrogateKernel φ x) := fun _ _ h ↦ iSup_mono fun _ ↦ by
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans_le h⟩ h2
  · exact bot_le
  · exact le_rfl

/-- Canonical convex left-continuous surrogate of a weak $\Phi$-function:
`convexSurrogatePhi φ x t = ∫⁻ r in Ioc 0 t, sup_{0 < q < r} φ(x, q) / q`, satisfying
$\phi(x, t/2) \le \psi(x, t) \le L\,\phi(x, t)$ and `IsConvexPhiFunctionOn`. -/
def convexSurrogatePhi (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
    ⨆ q : ℚ≥0, if 0 < q ∧ (q : ℝ) < r then φ x (q : ℝ≥0) / ((q : ℝ≥0) : ℝ≥0∞) else 0

theorem convexSurrogatePhi_def (φ : α → ℝ≥0 → ℝ≥0∞) :
    convexSurrogatePhi φ = fun x (t : ℝ≥0) ↦ ∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
      ⨆ q : ℚ≥0, if 0 < q ∧ (q : ℝ) < r then φ x (q : ℝ≥0) / ((q : ℝ≥0) : ℝ≥0∞) else 0 := by
  funext x t; unfold convexSurrogatePhi; rfl

theorem convexSurrogatePhi_apply (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) (t : ℝ≥0) :
    convexSurrogatePhi φ x t = ∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
      ⨆ q : ℚ≥0, if 0 < q ∧ (q : ℝ) < r then φ x (q : ℝ≥0) / ((q : ℝ≥0) : ℝ≥0∞) else 0 := by
  unfold convexSurrogatePhi; rfl

@[simp] theorem convexSurrogatePhi_zero (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) :
    convexSurrogatePhi φ x 0 = 0 := by
  simp [convexSurrogatePhi_apply]

theorem convexSurrogatePhi_mono (φ : α → ℝ≥0 → ℝ≥0∞) (x : α) :
    Monotone (convexSurrogatePhi φ x) := fun _ _ h ↦
  lintegral_mono_set (Ioc_subset_Ioc_right h)

private lemma convexSurrogatePhi_convex_ordered {φ : α → ℝ≥0 → ℝ≥0∞} (x : α)
    {u v t₁ t₂ : ℝ≥0} (huv : u ≤ v) (ht : t₁ + t₂ = 1) :
    convexSurrogatePhi φ x (t₁ * u + t₂ * v) ≤
      (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x u + (t₂ : ℝ≥0∞) * convexSurrogatePhi φ x v := by
  let w : ℝ≥0 := t₁ * u + t₂ * v
  have huw : u ≤ w := by
    have hsum : u = t₁ * u + t₂ * u := by rw [← add_mul, ht, one_mul]
    calc u = t₁ * u + t₂ * u := hsum
      _ ≤ t₁ * u + t₂ * v := add_le_add le_rfl (mul_le_mul_of_nonneg_left huv bot_le)
  have hwv : w ≤ v := by
    have hsum : v = t₁ * v + t₂ * v := by rw [← add_mul, ht, one_mul]
    calc t₁ * u + t₂ * v
        ≤ t₁ * v + t₂ * v := add_le_add (mul_le_mul_of_nonneg_left huv bot_le) le_rfl
      _ = v := hsum.symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) (u : ℝ)) (Ioc (u : ℝ) (w : ℝ)) :=
    disjoint_iff_forall_ne.2 fun a ha b hb hab ↦ absurd (hab ▸ ha.2) (not_le_of_gt hb.1)
  have hunion1 : Ioc (0 : ℝ) (u : ℝ) ∪ Ioc (u : ℝ) (w : ℝ) = Ioc (0 : ℝ) (w : ℝ) :=
    Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg u) (NNReal.coe_le_coe.2 huw)
  have hsplit1 : convexSurrogatePhi φ x w =
      convexSurrogatePhi φ x u + ∫⁻ r in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x r := by
    change ∫⁻ r in Ioc (0 : ℝ) (w : ℝ), surrogateKernel φ x r = _
    rw [← hunion1, lintegral_union measurableSet_Ioc hdisj1]
    rfl
  have hdisj2 : Disjoint (Ioc (0 : ℝ) (w : ℝ)) (Ioc (w : ℝ) (v : ℝ)) :=
    disjoint_iff_forall_ne.2 fun a ha b hb hab ↦ absurd (hab ▸ ha.2) (not_le_of_gt hb.1)
  have hunion2 : Ioc (0 : ℝ) (w : ℝ) ∪ Ioc (w : ℝ) (v : ℝ) = Ioc (0 : ℝ) (v : ℝ) :=
    Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg w) (NNReal.coe_le_coe.2 hwv)
  have hsplit2 : convexSurrogatePhi φ x v =
      convexSurrogatePhi φ x w + ∫⁻ r in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x r := by
    change ∫⁻ r in Ioc (0 : ℝ) (v : ℝ), surrogateKernel φ x r = _
    rw [← hunion2, lintegral_union measurableSet_Ioc hdisj2]
    rfl
  have hlhs_eq : convexSurrogatePhi φ x w =
      (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x w + (t₂ : ℝ≥0∞) * convexSurrogatePhi φ x w := by
    rw [← add_mul, ← ENNReal.coe_add, ht, ENNReal.coe_one, one_mul]
  have hwu_diff : (w : ℝ) - (u : ℝ) = (t₂ : ℝ) * ((v : ℝ) - (u : ℝ)) := by
    have ht1 : (t₁ : ℝ) = 1 - (t₂ : ℝ) := by
      have : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
      linarith
    have hw_coe : (w : ℝ) = (t₁ : ℝ) * u + (t₂ : ℝ) * v := by simp [w]
    rw [hw_coe, ht1]; ring
  have hvw_diff : (v : ℝ) - (w : ℝ) = (t₁ : ℝ) * ((v : ℝ) - (u : ℝ)) := by
    have ht2 : (t₂ : ℝ) = 1 - (t₁ : ℝ) := by
      have : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
      linarith
    have hw_coe : (w : ℝ) = (t₁ : ℝ) * u + (t₂ : ℝ) * v := by simp [w]
    rw [hw_coe, ht2]; ring
  have hI1 : ∫⁻ r in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x r ≤
      surrogateKernel φ x (w : ℝ) * ((t₂ : ℝ≥0∞) * ENNReal.ofReal ((v : ℝ) - (u : ℝ))) := by
    calc ∫⁻ r in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x r
        ≤ ∫⁻ _ in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x (w : ℝ) :=
          setLIntegral_mono' measurableSet_Ioc fun r hr ↦ surrogateKernel_mono φ x hr.2
      _ = surrogateKernel φ x (w : ℝ) * volume (Ioc (u : ℝ) (w : ℝ)) :=
          setLIntegral_const _ _
      _ = surrogateKernel φ x (w : ℝ) * ((t₂ : ℝ≥0∞) * ENNReal.ofReal ((v : ℝ) - (u : ℝ))) := by
          rw [Real.volume_Ioc, hwu_diff, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal]
  have hI2 : surrogateKernel φ x (w : ℝ) * ((t₁ : ℝ≥0∞) * ENNReal.ofReal ((v : ℝ) - (u : ℝ))) ≤
      ∫⁻ r in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x r := by
    calc surrogateKernel φ x (w : ℝ) * ((t₁ : ℝ≥0∞) * ENNReal.ofReal ((v : ℝ) - (u : ℝ)))
        = surrogateKernel φ x (w : ℝ) * volume (Ioc (w : ℝ) (v : ℝ)) := by
          rw [Real.volume_Ioc, hvw_diff, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal]
      _ = ∫⁻ _ in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x (w : ℝ) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ r in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x r :=
          setLIntegral_mono' measurableSet_Ioc fun r hr ↦ surrogateKernel_mono φ x hr.1.le
  have hmid : (t₁ : ℝ≥0∞) * ∫⁻ r in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x r ≤
      (t₂ : ℝ≥0∞) * ∫⁻ r in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x r := by
    calc (t₁ : ℝ≥0∞) * ∫⁻ r in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x r
        ≤ (t₁ : ℝ≥0∞) * (surrogateKernel φ x w * ((t₂ : ℝ≥0∞) * ENNReal.ofReal (v - u))) :=
          mul_le_mul_of_nonneg_left hI1 bot_le
      _ = (t₂ : ℝ≥0∞) * (surrogateKernel φ x w * ((t₁ : ℝ≥0∞) * ENNReal.ofReal (v - u))) := by ring
      _ ≤ (t₂ : ℝ≥0∞) * ∫⁻ r in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x r :=
          mul_le_mul_of_nonneg_left hI2 bot_le
  have hstep1 :
      (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x u +
          ((t₁ : ℝ≥0∞) * ∫⁻ r in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x r) ≤
        (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x u +
          ((t₂ : ℝ≥0∞) * ∫⁻ r in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x r) :=
    add_le_add le_rfl hmid
  calc convexSurrogatePhi φ x w
      = (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x w + (t₂ : ℝ≥0∞) * convexSurrogatePhi φ x w := hlhs_eq
    _ = (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x u +
          ((t₁ : ℝ≥0∞) * ∫⁻ r in Ioc (u : ℝ) (w : ℝ), surrogateKernel φ x r) +
          (t₂ : ℝ≥0∞) * convexSurrogatePhi φ x w := by
        rw [hsplit1, mul_add]
    _ ≤ (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x u +
          ((t₂ : ℝ≥0∞) * ∫⁻ r in Ioc (w : ℝ) (v : ℝ), surrogateKernel φ x r) +
          (t₂ : ℝ≥0∞) * convexSurrogatePhi φ x w :=
        add_le_add hstep1 le_rfl
    _ = (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x u + (t₂ : ℝ≥0∞) * convexSurrogatePhi φ x v := by
        rw [hsplit2, mul_add]; ring

end Basic

variable {α : Type*} [MeasurableSpace α]

/-- Measurability of `x ↦ phiLeftInv φ x τ` on `Ω` for every weak `Φ`-function `φ` on `Ω`. -/
theorem IsWeakPhiFunctionOnWith.measurable_phiLeftInv {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (τ : ℝ≥0∞) :
    Measurable (fun x : Ω ↦ phiLeftInv φ x.1 τ) := by
  refine measurable_of_Iio fun s ↦ ?_
  have heq : (fun x : Ω ↦ phiLeftInv φ x.1 τ) ⁻¹' Iio s =
      ⋃ (q : ℚ≥0) (_ : ((q : ℝ≥0) : ℝ≥0∞) < s), {x : Ω | τ ≤ φ x.1 (q : ℝ≥0)} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hlt
      rw [phiLeftInv_apply, iInf_lt_iff] at hlt
      obtain ⟨t, ht⟩ := hlt
      rw [iInf_lt_iff] at ht
      obtain ⟨ht_le, hts⟩ := ht
      have hts' : (t : ℝ≥0∞) < s := hts
      obtain ⟨q, hq_lo, hq_hi⟩ : ∃ q : ℚ≥0, t ≤ (q : ℝ≥0) ∧ ((q : ℝ≥0) : ℝ≥0∞) < s := by
        cases s with
        | top =>
          obtain ⟨q, hq⟩ := exists_nat_ge (t : ℝ)
          exact ⟨(q : ℚ≥0), by exact_mod_cast hq, ENNReal.coe_lt_top⟩
        | coe s₀ =>
          have hts0 : (t : ℝ) < (s₀ : ℝ) := ENNReal.coe_lt_coe.1 hts'
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hts0
          have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.1 ((NNReal.coe_nonneg t).trans hq1.le)
          exact ⟨⟨q, hq0⟩, by exact_mod_cast hq1.le, ENNReal.coe_lt_coe.2 (by exact_mod_cast hq2)⟩
      exact ⟨q, hq_hi, ht_le.trans (hφ.monotone x.2 hq_lo)⟩
    · rintro ⟨q, hqs, hτ⟩
      exact (phiLeftInv_le_coe_of_le hτ).trans_lt hqs
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le measurable_const (hφ.measurable_comp measurable_const)

/-- The Legendre–Fenchel conjugate `phiConjugate φ` of any weak $\Phi$-function
`φ ∈ Φ_w(Ω)` is a convex left-continuous $\Phi$-function on `Ω` (`Φ_c(Ω)`). -/
theorem isConvexPhiFunctionOn_phiConjugate {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) : IsConvexPhiFunctionOn Ω (phiConjugate φ) := by
  have hconv : ∀ x ∈ Ω, ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      phiConjugate φ x (t₁ * a + t₂ * b) ≤
        (t₁ : ℝ≥0∞) * phiConjugate φ x a + (t₂ : ℝ≥0∞) * phiConjugate φ x b := by
    intro x _ a b t₁ t₂ ht
    rw [phiConjugate_apply]
    refine iSup_le fun r ↦ ?_
    have hsplit : (r : ℝ≥0∞) * ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) - φ x r ≤
        (t₁ : ℝ≥0∞) * ((r : ℝ≥0∞) * a - φ x r) + (t₂ : ℝ≥0∞) * ((r : ℝ≥0∞) * b - φ x r) := by
      refine tsub_le_iff_right.2 ?_
      have hmul : (r : ℝ≥0∞) * ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) =
          (t₁ : ℝ≥0∞) * ((r : ℝ≥0∞) * a) + (t₂ : ℝ≥0∞) * ((r : ℝ≥0∞) * b) := by
        push_cast; ring
      have hφsum : φ x r = (t₁ : ℝ≥0∞) * φ x r + (t₂ : ℝ≥0∞) * φ x r := by
        rw [← add_mul, ← ENNReal.coe_add, ht, ENNReal.coe_one, one_mul]
      calc (r : ℝ≥0∞) * ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞)
          = (t₁ : ℝ≥0∞) * ((r : ℝ≥0∞) * a) + (t₂ : ℝ≥0∞) * ((r : ℝ≥0∞) * b) := hmul
        _ ≤ (t₁ : ℝ≥0∞) * (((r : ℝ≥0∞) * a - φ x r) + φ x r) +
              (t₂ : ℝ≥0∞) * (((r : ℝ≥0∞) * b - φ x r) + φ x r) :=
            add_le_add (mul_le_mul_of_nonneg_left le_tsub_add bot_le)
              (mul_le_mul_of_nonneg_left le_tsub_add bot_le)
        _ = ((t₁ : ℝ≥0∞) * ((r : ℝ≥0∞) * a - φ x r) +
              (t₂ : ℝ≥0∞) * ((r : ℝ≥0∞) * b - φ x r)) +
              ((t₁ : ℝ≥0∞) * φ x r + (t₂ : ℝ≥0∞) * φ x r) := by ring
        _ = ((t₁ : ℝ≥0∞) * ((r : ℝ≥0∞) * a - φ x r) +
              (t₂ : ℝ≥0∞) * ((r : ℝ≥0∞) * b - φ x r)) + φ x r := by rw [← hφsum]
    rw [phiConjugate_apply, phiConjugate_apply]
    exact hsplit.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * a - φ x u) r) bot_le)
      (mul_le_mul_of_nonneg_left (le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * b - φ x u) r) bot_le))
  have hlc : ∀ x ∈ Ω, ∀ s : ℝ≥0, ContinuousWithinAt (phiConjugate φ x) (Iic s) s := by
    intro x _ s
    refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦
      eventually_mem_nhdsWithin.mono fun u hu ↦ (phiConjugate_mono φ x hu).trans_lt hb⟩
    rw [phiConjugate_apply, lt_iSup_iff] at hb
    obtain ⟨t, hbt⟩ := hb
    have hlt_prod : φ x t < (t : ℝ≥0∞) * (s : ℝ≥0∞) :=
      lt_of_not_ge fun hge ↦ by simp [tsub_eq_zero_of_le hge] at hbt
    have hfin_φ : φ x t ≠ ⊤ :=
      (lt_trans hlt_prod (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)).ne
    have hb_top : b < ⊤ :=
      hbt.trans_le (tsub_le_self.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        ENNReal.coe_lt_top)).le
    lift b to ℝ≥0 using hb_top.ne with b₀
    lift φ x t to ℝ≥0 using hfin_φ with c hc
    have hbc : b₀ + c < t * s := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_add, ENNReal.coe_mul]
      exact lt_tsub_iff_right.1 hbt
    have hcont_t : Continuous (fun u : ℝ≥0 ↦ t * u) := continuous_const.mul continuous_id
    have hnhds : ∀ᶠ u in 𝓝[≤] s, b₀ + c < t * u :=
      nhdsWithin_le_nhds (hcont_t.continuousAt (Ioi_mem_nhds hbc))
    refine hnhds.mono fun u hu ↦ ?_
    have hu_enn : (b₀ : ℝ≥0∞) < (t : ℝ≥0∞) * (u : ℝ≥0∞) - φ x t := by
      refine lt_tsub_iff_right.2 ?_
      rw [← hc, ← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      exact hu
    rw [phiConjugate_apply]
    exact hu_enn.trans_le (le_iSup (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) * u - φ x r) t)
  refine isConvexPhiFunctionOn_of_convex ?_ (fun x _ ↦ phiConjugate_mono φ x)
    (fun x _ ↦ phiConjugate_zero φ x) ?_ ?_ hconv hlc
  · intro f hf
    have heq : (fun x : Ω ↦ phiConjugate φ x.1 (f x.1)) =
        fun x : Ω ↦ ⨆ q : ℚ≥0, (((q : ℝ≥0) : ℝ≥0∞) * (f x.1 : ℝ≥0∞) - φ x.1 (q : ℝ≥0)) := by
      funext x
      exact phiConjugate_eq_iSup_nnrat (hφ.monotone x.2) (f x.1)
    rw [heq]
    refine Measurable.iSup fun q ↦ ?_
    exact (measurable_const.mul ((hf.comp measurable_subtype_coe).coe_nnreal_ennreal)).sub
      (hφ.measurable_comp measurable_const)
  · intro x hx
    obtain ⟨T, hT1, hT0⟩ := (((hφ.tendsto_top hx).eventually
      (Ioi_mem_nhds (show (1 : ℝ≥0∞) < ⊤ from ENNReal.one_lt_top))).and
      (eventually_gt_atTop (0 : ℝ≥0))).exists
    have hL0 : 0 < L := zero_lt_one.trans_le hφ.one_le
    have hL0' : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hL0.ne'
    have hbound : ∀ s : ℝ≥0, s ≤ (L * T)⁻¹ → phiConjugate φ x s ≤ (T : ℝ≥0∞) * (s : ℝ≥0∞) := by
      intro s hs
      rw [phiConjugate_apply]
      refine iSup_le fun t ↦ ?_
      rcases le_or_gt t T with htT | hTt
      · exact tsub_le_self.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 htT) bot_le)
      · have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hT0.trans hTt).ne'
        have hTinv : (T : ℝ≥0∞)⁻¹ ≤ φ x T / (T : ℝ≥0∞) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hT1.le bot_le
        have hinc : (T : ℝ≥0∞)⁻¹ ≤ (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)) :=
          hTinv.trans (hφ.aInc_one hx hT0 hTt.le)
        have hs' : (s : ℝ≥0∞) ≤ (L : ℝ≥0∞)⁻¹ * (T : ℝ≥0∞)⁻¹ := by
          have : (((L * T)⁻¹ : ℝ≥0) : ℝ≥0∞) = (L : ℝ≥0∞)⁻¹ * (T : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.coe_inv (mul_pos hL0 hT0).ne', ENNReal.coe_mul,
              ENNReal.mul_inv (Or.inl hL0') (Or.inl ENNReal.coe_ne_top), mul_comm]
          exact (ENNReal.coe_le_coe.2 hs).trans_eq this
        have hts : (t : ℝ≥0∞) * (s : ℝ≥0∞) ≤ φ x t := by
          calc (t : ℝ≥0∞) * (s : ℝ≥0∞)
              ≤ (t : ℝ≥0∞) * ((L : ℝ≥0∞)⁻¹ * (T : ℝ≥0∞)⁻¹) :=
                mul_le_mul_of_nonneg_left hs' bot_le
            _ ≤ (t : ℝ≥0∞) * ((L : ℝ≥0∞)⁻¹ * ((L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinc bot_le) bot_le
            _ = ((t : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞))) * ((L : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞)) := by ring
            _ = φ x t * 1 := by
                rw [ENNReal.mul_div_cancel ht0 ENNReal.coe_ne_top,
                  ENNReal.inv_mul_cancel hL0' ENNReal.coe_ne_top]
            _ = φ x t := mul_one _
        exact (tsub_eq_zero_of_le hts).le.trans bot_le
    have h0 : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.coe_zero] using
        (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
    have hlt : Tendsto (fun s : ℝ≥0 ↦ (T : ℝ≥0∞) * (s : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.coe_ne_top)
    have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), s ≤ (L * T)⁻¹ := by
      have hmem : Iic (L * T)⁻¹ ∈ 𝓝 (0 : ℝ≥0) :=
        Iic_mem_nhds (inv_pos.2 (mul_pos hL0 hT0))
      exact nhdsWithin_le_nhds hmem
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlt
      (Eventually.of_forall fun _ ↦ bot_le) (hev'.mono fun s hs ↦ hbound s hs)
  · intro x hx
    obtain ⟨t₀, ht₀_pos, ht₀_top⟩ := hφ.exists_pos_lt_top hx
    lift φ x t₀ to ℝ≥0 using ht₀_top.ne with c hc
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    refine (Filter.eventually_ge_atTop ((M + 1 + c) / t₀)).mono fun s hs ↦ ?_
    have hlt : M + c < t₀ * s := by
      calc M + c < M + c + 1 := lt_add_one _
        _ = t₀ * ((M + 1 + c) / t₀) := by rw [mul_div_cancel₀ _ ht₀_pos.ne']; ring
        _ ≤ t₀ * s := mul_le_mul_of_nonneg_left hs bot_le
    have hlt_enn : (M : ℝ≥0∞) < (t₀ : ℝ≥0∞) * (s : ℝ≥0∞) - φ x t₀ := by
      rw [← hc, lt_tsub_iff_right, ← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      exact hlt
    rw [phiConjugate_apply]
    exact hlt_enn.trans_le (le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * s - φ x t) t₀)

/-- Lower comparison bound `φ x (t / 2) ≤ convexSurrogatePhi φ x t` for every `φ ∈ Φ_w(Ω)`,
`x ∈ Ω`, and `t : ℝ≥0`. -/
theorem le_convexSurrogatePhi {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) {x : α} (hx : x ∈ Ω) (t : ℝ≥0) :
    φ x (t / 2) ≤ convexSurrogatePhi φ x t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [hφ.map_zero hx]
  let s : ℝ≥0 := t / 2
  have hs0 : 0 < s := half_pos (pos_iff_ne_zero.2 ht0)
  have hs0' : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs0.ne'
  have hker : ∀ r ∈ Ioo (s : ℝ) (t : ℝ), φ x s / (s : ℝ≥0∞) ≤ surrogateKernel φ x r := by
    intro r hr
    refine le_of_forall_lt fun b hb ↦ ?_
    have hbs : b * (s : ℝ≥0∞) < φ x s :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hs0') (Or.inl ENNReal.coe_ne_top)).1 hb
    have hq_exists : ∃ q : ℚ≥0, s < (q : ℝ≥0) ∧ ((q : ℝ≥0) : ℝ) < r ∧
        b * ((q : ℝ≥0) : ℝ≥0∞) < φ x s := by
      cases hval : φ x s with
      | top =>
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr.1
        have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.1 ((NNReal.coe_nonneg s).trans hq1.le)
        have hb_top : b < ⊤ := hb.trans_le le_top
        exact ⟨⟨q, hq0⟩, by exact_mod_cast hq1, hq2,
          ENNReal.mul_lt_top hb_top ENNReal.coe_lt_top⟩
      | coe c =>
        have hbs' : b * (s : ℝ≥0∞) < (c : ℝ≥0∞) := hval ▸ hbs
        have hb_top : b < ⊤ := lt_top_iff_ne_top.2 fun hb' ↦ by
          simp [hb', hs0'] at hbs'
        lift b to ℝ≥0 using hb_top.ne with b₀
        have hbs0 : b₀ * s < c := by
          rw [← ENNReal.coe_lt_coe, ENNReal.coe_mul]
          exact hbs'
        rcases eq_or_ne b₀ 0 with rfl | hb₀
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr.1
          have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.1 ((NNReal.coe_nonneg s).trans hq1.le)
          refine ⟨⟨q, hq0⟩, by exact_mod_cast hq1, hq2, ?_⟩
          simp [ENNReal.coe_pos.2 (pos_of_gt hbs0)]
        · have hsc : s < c / b₀ :=
            (lt_div_iff₀ (pos_iff_ne_zero.2 hb₀)).2 (by simpa [mul_comm] using hbs0)
          have hhi : (s : ℝ) < min r ((c / b₀ : ℝ≥0) : ℝ) := lt_min hr.1 hsc
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hhi
          have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.1 ((NNReal.coe_nonneg s).trans hq1.le)
          let qnn : ℚ≥0 := ⟨q, hq0⟩
          have hqb : (qnn : ℝ≥0) < c / b₀ := by
            exact_mod_cast (hq2.trans_le (min_le_right _ _))
          refine ⟨qnn, by exact_mod_cast hq1, hq2.trans_le (min_le_left _ _), ?_⟩
          rw [← ENNReal.coe_mul, ENNReal.coe_lt_coe, mul_comm]
          exact (lt_div_iff₀ (pos_iff_ne_zero.2 hb₀)).1 hqb
    obtain ⟨q, hsq, hqr, hbq⟩ := hq_exists
    have hq0 : 0 < q := by exact_mod_cast (hs0.trans hsq)
    have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
    have hq0' : ((q : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hs0.trans hsq).ne'
    have hlt_q : b < φ x (q : ℝ≥0) / ((q : ℝ≥0) : ℝ≥0∞) := by
      refine (ENNReal.lt_div_iff_mul_lt (Or.inl hq0') (Or.inl ENNReal.coe_ne_top)).2 ?_
      exact hbq.trans_le (hφ.monotone hx hsq.le)
    refine hlt_q.trans_le ?_
    exact le_iSup_of_le q (by simp [hq0, hqr'])
  have hsub : Ioo (s : ℝ) (t : ℝ) ⊆ Ioc (0 : ℝ) (t : ℝ) :=
    fun r hr ↦ ⟨(NNReal.coe_nonneg s).trans_lt hr.1, hr.2.le⟩
  calc φ x s
      = (φ x s / (s : ℝ≥0∞)) * (s : ℝ≥0∞) := (ENNReal.div_mul_cancel hs0' ENNReal.coe_ne_top).symm
    _ = (φ x s / (s : ℝ≥0∞)) * volume (Ioo (s : ℝ) (t : ℝ)) := by
        rw [Real.volume_Ioo]
        congr 1
        have hhalf : (t : ℝ) - (s : ℝ) = (s : ℝ) := by simp [s]; ring
        rw [hhalf, ENNReal.ofReal_coe_nnreal]
    _ = ∫⁻ _ in Ioo (s : ℝ) (t : ℝ), φ x s / (s : ℝ≥0∞) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ r in Ioo (s : ℝ) (t : ℝ), surrogateKernel φ x r :=
        setLIntegral_mono' measurableSet_Ioo hker
    _ ≤ convexSurrogatePhi φ x t := lintegral_mono_set hsub

/-- Upper comparison bound `convexSurrogatePhi φ x t ≤ L * φ x t` for every `φ ∈ Φ_w(Ω)`,
`x ∈ Ω`, and `t : ℝ≥0`. -/
theorem convexSurrogatePhi_le {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) {x : α} (hx : x ∈ Ω) (t : ℝ≥0) :
    convexSurrogatePhi φ x t ≤ (L : ℝ≥0∞) * φ x t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have ht0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht0
  have hker : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ),
      surrogateKernel φ x r ≤ (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)) := by
    intro r hr
    refine iSup_le fun q ↦ ?_
    split_ifs with hq
    · have hqt : (q : ℝ≥0) ≤ t := by exact_mod_cast (hq.2.le.trans hr.2)
      exact hφ.aInc_one hx (by exact_mod_cast hq.1) hqt
    · exact bot_le
  calc convexSurrogatePhi φ x t
      ≤ ∫⁻ _ in Ioc (0 : ℝ) (t : ℝ), (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)) :=
        setLIntegral_mono' measurableSet_Ioc hker
    _ = (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)) * volume (Ioc (0 : ℝ) (t : ℝ)) :=
        setLIntegral_const _ _
    _ = (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)) * (t : ℝ≥0∞) := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
    _ = (L : ℝ≥0∞) * φ x t := by
        rw [mul_assoc, ENNReal.div_mul_cancel ht0' ENNReal.coe_ne_top]

/-- The canonical surrogate `convexSurrogatePhi φ` of any weak $\Phi$-function `φ ∈ Φ_w(Ω)` is a
convex left-continuous $\Phi$-function on `Ω` (`Φ_c(Ω)`). -/
theorem isConvexPhiFunctionOn_convexSurrogatePhi {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) :
    IsConvexPhiFunctionOn Ω (convexSurrogatePhi φ) := by
  have hmeas : ∀ f : α → ℝ≥0, Measurable f →
      Measurable (fun x : Ω ↦ convexSurrogatePhi φ x.1 (f x.1)) := by
    intro f hf
    let K : Ω × ℝ → ℝ≥0∞ := fun p ↦ surrogateKernel φ p.1.1 p.2
    have hK : Measurable K := by
      refine Measurable.iSup fun q ↦ ?_
      refine Measurable.ite ?_
        (((hφ.measurable_comp measurable_const).comp measurable_fst).div_const _) measurable_const
      by_cases hq0 : 0 < q
      · simp only [hq0, true_and]
        exact measurableSet_lt measurable_const measurable_snd
      · simp [hq0]
    let S : Set (Ω × ℝ) := {p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ (f p.1.1 : ℝ)}
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd ((hf.comp measurable_subtype_coe).coe_nnreal_real.comp
          measurable_fst))
    have hind : Measurable (S.indicator K) := hK.indicator hS
    have heq : (fun x : Ω ↦ convexSurrogatePhi φ x.1 (f x.1)) =
        fun x : Ω ↦ ∫⁻ r : ℝ, (S.indicator K) (x, r) ∂volume := by
      funext x
      rw [convexSurrogatePhi_apply, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Ioc (0 : ℝ) (f x.1 : ℝ)
      · have hxS : (x, r) ∈ S := hr
        simp [indicator_of_mem hr, indicator_of_mem hxS, K, surrogateKernel]
      · have hxS : (x, r) ∉ S := hr
        simp [indicator_of_notMem hr, indicator_of_notMem hxS]
    rw [heq]
    exact hind.lintegral_prod_right'
  have ht0 : ∀ x ∈ Ω, Tendsto (convexSurrogatePhi φ x) (𝓝[>] 0) (𝓝 0) := by
    intro x hx
    have hlim : Tendsto (fun t : ℝ≥0 ↦ (L : ℝ≥0∞) * φ x t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (hφ.tendsto_zero hx) (Or.inr ENNReal.coe_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) (fun t ↦ convexSurrogatePhi_le hφ hx t)
  have htop : ∀ x ∈ Ω, Tendsto (convexSurrogatePhi φ x) atTop (𝓝 ⊤) := by
    intro x hx
    have hhalf : Tendsto (fun t : ℝ≥0 ↦ t / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun t ht ↦
        (le_div_iff₀ two_pos).2 (by simpa [mul_comm] using ht)⟩
    have hlim : Tendsto (fun t : ℝ≥0 ↦ φ x (t / 2)) atTop (𝓝 ⊤) := (hφ.tendsto_top hx).comp hhalf
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.1 hlim M] with t ht
    exact ht.trans_le (le_convexSurrogatePhi hφ hx t)
  have hconv : ∀ x ∈ Ω, ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      convexSurrogatePhi φ x (t₁ * a + t₂ * b) ≤
        (t₁ : ℝ≥0∞) * convexSurrogatePhi φ x a + (t₂ : ℝ≥0∞) * convexSurrogatePhi φ x b := by
    intro x _ a b t₁ t₂ ht
    rcases le_total a b with hab | hba
    · exact convexSurrogatePhi_convex_ordered x hab ht
    · have ht' : t₂ + t₁ = 1 := by rw [add_comm]; exact ht
      simpa [add_comm] using convexSurrogatePhi_convex_ordered x hba ht'
  have hlc : ∀ x ∈ Ω, ∀ t : ℝ≥0, ContinuousWithinAt (convexSurrogatePhi φ x) (Iic t) t := by
    intro x _ t
    rcases eq_or_ne t 0 with rfl | ht0''
    · refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦
        eventually_mem_nhdsWithin.mono fun u hu ↦
          (convexSurrogatePhi_mono φ x hu).trans_lt hb⟩
      simp only [convexSurrogatePhi_zero] at hb
      exact (not_lt_zero hb).elim
    · have ht0' : 0 < t := pos_iff_ne_zero.2 ht0''
      refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦
        eventually_mem_nhdsWithin.mono fun u hu ↦
          (convexSurrogatePhi_mono φ x hu).trans_lt hb⟩
      let s : ℕ → ℝ≥0 := fun n ↦ t * (1 - ((n : ℝ≥0) + 2)⁻¹)
      have hs_lt : ∀ n : ℕ, s n < t := fun n ↦
        mul_lt_of_lt_one_right ht0' (tsub_lt_self zero_lt_one (inv_pos.2 (by positivity)))
      have hs_mono : Monotone s := fun m n hmn ↦ mul_le_mul_of_nonneg_left
        (tsub_le_tsub_left (inv_anti₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 2)) 1)
        bot_le
      have hsub_union : ⋃ n : ℕ, Ioc (0 : ℝ) (s n : ℝ) = Ioo (0 : ℝ) (t : ℝ) := by
        ext r
        simp only [mem_iUnion, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨n, hr0, hrn⟩
          exact ⟨hr0, hrn.trans_lt (hs_lt n)⟩
        · rintro ⟨hr0, hrt⟩
          have hr_lt : r < (t : ℝ) := hrt
          have hgap : 0 < (t : ℝ) - r := sub_pos.2 hr_lt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ((t : ℝ) - r) / (t : ℝ) from
            div_pos hgap ht0')
          refine ⟨n, hr0, ?_⟩
          have hs_coe : (s n : ℝ) = (t : ℝ) - (t : ℝ) / ((n : ℝ) + 2) := by
            have hinv : ((n : ℝ≥0) + 2)⁻¹ ≤ (1 : ℝ≥0) :=
              inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 2))
            simp only [s, NNReal.coe_mul, NNReal.coe_sub hinv, NNReal.coe_one, NNReal.coe_inv,
              NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat]
            ring
          rw [hs_coe]
          have h1 : (t : ℝ) / ((n : ℝ) + 2) < (t : ℝ) - r := by
            have hdiv : (1 : ℝ) / ((n : ℝ) + 2) < ((t : ℝ) - r) / (t : ℝ) := by
              refine lt_trans ?_ hn
              have hp1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hp2 : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
              exact one_div_lt_one_div_of_lt hp1 hp2
            calc (t : ℝ) / ((n : ℝ) + 2) = (t : ℝ) * (1 / ((n : ℝ) + 2)) := by ring
              _ < (t : ℝ) * (((t : ℝ) - r) / (t : ℝ)) :=
                  mul_lt_mul_of_pos_left hdiv ht0'
              _ = (t : ℝ) - r := mul_div_cancel₀ _ (NNReal.coe_pos.2 ht0').ne'
          linarith
      have hm_meas : ∀ n : ℕ, Measurable ((Ioc (0 : ℝ) (s n : ℝ)).indicator
          (surrogateKernel φ x)) := fun n ↦ by
        have hK'_meas : Measurable (surrogateKernel φ x) := by
          refine Measurable.iSup fun q ↦ ?_
          by_cases hq0 : 0 < q
          · have hset : MeasurableSet {r : ℝ | (q : ℝ) < r} := measurableSet_Ioi
            have hm : Measurable (fun r : ℝ ↦
                if (q : ℝ) < r then φ x (q : ℝ≥0) / ((q : ℝ≥0) : ℝ≥0∞) else 0) :=
              Measurable.ite hset measurable_const measurable_const
            simpa only [surrogateKernel, hq0, true_and] using hm
          · simp [hq0]
        exact hK'_meas.indicator measurableSet_Ioc
      have hm_mono : Monotone (fun n r ↦ (Ioc (0 : ℝ) (s n : ℝ)).indicator
          (surrogateKernel φ x) r) := fun m n hmn r ↦ by
        by_cases hrm : r ∈ Ioc (0 : ℝ) (s m : ℝ)
        · have hrn : r ∈ Ioc (0 : ℝ) (s n : ℝ) :=
            ⟨hrm.1, hrm.2.trans (NNReal.coe_le_coe.2 (hs_mono hmn))⟩
          simp [indicator_of_mem hrm, indicator_of_mem hrn]
        · simp [indicator_of_notMem hrm]
      have hsup_pt : ∀ r, (⨆ n : ℕ, (Ioc (0 : ℝ) (s n : ℝ)).indicator (surrogateKernel φ x) r) =
          (Ioo (0 : ℝ) (t : ℝ)).indicator (surrogateKernel φ x) r := fun r ↦ by
        by_cases hr : r ∈ Ioo (0 : ℝ) (t : ℝ)
        · obtain ⟨n, hn⟩ := mem_iUnion.1 (hsub_union ▸ hr)
          refine le_antisymm (iSup_le fun m ↦ ?_) ?_
          · by_cases hm : r ∈ Ioc (0 : ℝ) (s m : ℝ)
            · simp [indicator_of_mem hm, indicator_of_mem hr]
            · simp [indicator_of_notMem hm]
          · refine le_iSup_of_le n ?_
            simp [indicator_of_mem hn, indicator_of_mem hr]
        · have hnot : ∀ m : ℕ, r ∉ Ioc (0 : ℝ) (s m : ℝ) := fun m hm ↦
            hr (hsub_union ▸ mem_iUnion.2 ⟨m, hm⟩)
          rw [indicator_of_notMem hr]
          exact iSup_eq_bot.2 fun m ↦ by simp [indicator_of_notMem (hnot m)]
      have hsup_eq : (⨆ n : ℕ, convexSurrogatePhi φ x (s n)) = convexSurrogatePhi φ x t := by
        have hmct := lintegral_iSup (μ := volume) (fun n ↦ hm_meas n) hm_mono
        simp_rw [hsup_pt] at hmct
        have hae : (Ioo (0 : ℝ) (t : ℝ)).indicator (surrogateKernel φ x) =ᵐ[volume]
            (Ioc (0 : ℝ) (t : ℝ)).indicator (surrogateKernel φ x) := by
          filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := (t : ℝ))] with r hr
          by_cases hr1 : r ∈ Ioc (0 : ℝ) (t : ℝ) <;> simp [indicator, hr, hr1]
        calc (⨆ n : ℕ, convexSurrogatePhi φ x (s n))
            = ⨆ n : ℕ, ∫⁻ r, (Ioc (0 : ℝ) (s n : ℝ)).indicator (surrogateKernel φ x) r := by
              congr 1; funext n
              change ∫⁻ r in Ioc (0 : ℝ) (s n : ℝ), surrogateKernel φ x r = _
              rw [lintegral_indicator measurableSet_Ioc]
          _ = ∫⁻ r, (Ioo (0 : ℝ) (t : ℝ)).indicator (surrogateKernel φ x) r := hmct.symm
          _ = ∫⁻ r, (Ioc (0 : ℝ) (t : ℝ)).indicator (surrogateKernel φ x) r :=
              lintegral_congr_ae hae
          _ = convexSurrogatePhi φ x t := by
              change _ = ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), surrogateKernel φ x r
              rw [lintegral_indicator measurableSet_Ioc]
      rw [← hsup_eq, lt_iSup_iff] at hb
      obtain ⟨n, hbn⟩ := hb
      have hnhds : ∀ᶠ u in 𝓝[≤] t, s n < u := nhdsWithin_le_nhds (Ioi_mem_nhds (hs_lt n))
      exact hnhds.mono fun u hu ↦ hbn.trans_le (convexSurrogatePhi_mono φ x hu.le)
  exact isConvexPhiFunctionOn_of_convex hmeas (fun x _ ↦ convexSurrogatePhi_mono φ x)
    (fun x _ ↦ convexSurrogatePhi_zero φ x) ht0 htop hconv hlc

/-- `convexSurrogatePhi φ` is `PhiEquivOn Ω` equivalent to `φ` with constant `max 2 L`. -/
theorem phiEquivOn_convexSurrogatePhi {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) :
    PhiEquivOn Ω φ (convexSurrogatePhi φ) := by
  let M : ℝ≥0 := max 2 L
  have hM1 : 1 ≤ M := one_le_two.trans (le_max_left 2 L)
  have h2M : 2 ≤ M := le_max_left 2 L
  have hLM : L ≤ M := le_max_right 2 L
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hconv := isConvexPhiFunctionOn_convexSurrogatePhi hφ
  refine ⟨M, hM1, fun x hx t _ ↦ ⟨?_, ?_⟩⟩
  · have hle_L : t / M ≤ t / L :=
      div_le_div_of_nonneg_left bot_le (zero_lt_one.trans_le hφ.one_le) hLM
    have hψL : convexSurrogatePhi φ x (t / L) ≤ φ x t := by
      have hL0 : L ≠ 0 := (zero_lt_one.trans_le hφ.one_le).ne'
      have hsc : convexSurrogatePhi φ x (L⁻¹ * t) ≤
          ((L⁻¹ : ℝ≥0) : ℝ≥0∞) * convexSurrogatePhi φ x t := by
        simpa [convexSurrogatePhi_zero] using hconv.convex_le hx (a := t) (b := 0)
          (add_tsub_cancel_of_le (inv_le_one_of_one_le₀ hφ.one_le))
      rw [div_eq_inv_mul]
      calc convexSurrogatePhi φ x (L⁻¹ * t)
          ≤ ((L⁻¹ : ℝ≥0) : ℝ≥0∞) * convexSurrogatePhi φ x t := hsc
        _ = (L : ℝ≥0∞)⁻¹ * convexSurrogatePhi φ x t := by rw [ENNReal.coe_inv hL0]
        _ ≤ (L : ℝ≥0∞)⁻¹ * ((L : ℝ≥0∞) * φ x t) :=
            mul_le_mul_of_nonneg_left (convexSurrogatePhi_le hφ hx t) bot_le
        _ = φ x t := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hL0) ENNReal.coe_ne_top,
              one_mul]
    exact (convexSurrogatePhi_mono φ x hle_L).trans hψL
  · calc φ x t = φ x ((M * t) / M) := by rw [mul_div_cancel_left₀ _ hM0.ne']
      _ ≤ φ x ((M * t) / 2) := hφ.monotone hx (div_le_div_of_nonneg_left bot_le two_pos h2M)
      _ ≤ convexSurrogatePhi φ x (M * t) := le_convexSurrogatePhi hφ hx (M * t)

end LeftInvConjugateSurrogate

end PaperLib.MeasureTheory.GeneralizedOrlicz
