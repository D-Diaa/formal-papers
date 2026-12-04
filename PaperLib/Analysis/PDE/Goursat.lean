/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Planar Linear Hyperbolic Goursat Problem on Open Rectangles

This module develops the classical local existence and `C^∞` regularity theory for the planar
linear hyperbolic Goursat characteristic initial-value problem (Courant–Hilbert Vol. II, Ch. V §6,
items 1–3):
$$
  \partial_l \partial_r B(r, l) = a(r, l)\,\partial_r B(r, l) + b(r, l)\,\partial_l B(r, l)
    + c(r, l)\,B(r, l) + f(r, l),
$$
with prescribed `C^∞` characteristic traces $B(r, l_0) = \varphi(r)$ and $B(r_0, l) = \psi(l)$
satisfying the corner compatibility condition $\varphi(r_0) = \psi(l_0)$.

Existence is established on a sufficiently small compact rectangle
$R = [r_0 - \delta, r_0 + \delta] \times [l_0 - \delta, l_0 + \delta]$ by Picard successive
approximations (`ContractingWith.fixedPoint` on $C(R, \mathbb{R} \times \mathbb{R} \times
\mathbb{R})$) applied to the equivalent first-order Volterra integral system for
$(u, v, w) = (B, \partial_r B, \partial_l B)$. Smoothness $B \in C^{\infty}(U)$ on the open
rectangle $U = (r_0 - \delta, r_0 + \delta) \times (l_0 - \delta, l_0 + \delta)$ is then proved by
inductive $C^k \to C^{k+1}$ bootstrapping via the integrating-factor representations for $v, w$.

## Main declarations

* `TauCeti.PDE.IsLinearGoursatSolOn`: smooth Goursat solution predicate on `U`, with
  `isLinearGoursatSolOn_def`, `@[simp, grind =] isLinearGoursatSolOn_iff`, `.mono`, `.zero`,
  `.add`, and `.smul`.
* `TauCeti.PDE.exists_isLinearGoursatSolOn_of_contDiffOn`: local existence and `C^∞` regularity of
  a Goursat solution on `(r₀ - δ, r₀ + δ) ×ˢ (l₀ - δ, l₀ + δ)` matching compatible smooth
  characteristic traces `φ`, `ψ`.
* Characteristic tangential derivative evaluation lemmas up to order `3`:
  `partialFst_eq_deriv_of_eqOn_horizontal`, `partialFst_partialFst_eq_deriv_of_eqOn_horizontal`,
  `partialFst_partialFst_partialFst_eq_deriv_of_eqOn_horizontal`, and their `partialSnd` vertical
  counterparts.
* Concrete positive and negative `[Nontrivial]` witnesses: `isLinearGoursatSolOn_exp_add_witness`,
  `isLinearGoursatSolOn_prod_witness`, `not_isLinearGoursatSolOn_prod_wave_witness`,
  `exists_isLinearGoursatSolOn_and_not`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

/-! ### 1. Linear Goursat Solution Predicate and Basic API -/

section Predicate

/-- A function `B : ℝ × ℝ → ℝ` is a smooth solution of the planar linear hyperbolic Goursat
equation `∂_l ∂_r B = a * ∂_r B + b * ∂_l B + c * B + f` on a planar domain `U ⊆ ℝ × ℝ` if `B` is
`C^∞` on `U` and satisfies the PDE pointwise at every `p ∈ U`. -/
def IsLinearGoursatSolOn (a b c f B : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ ∞ B U ∧
    ∀ p ∈ U, partialSnd (partialFst B) p =
      a p * partialFst B p + b p * partialSnd B p + c p * B p + f p

/-- Definitional unfolding of `IsLinearGoursatSolOn`. -/
theorem isLinearGoursatSolOn_def (a b c f B : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsLinearGoursatSolOn a b c f B U =
      (ContDiffOn ℝ ∞ B U ∧
        ∀ p ∈ U, partialSnd (partialFst B) p =
          a p * partialFst B p + b p * partialSnd B p + c p * B p + f p) :=
  rfl

/-- Characterization of `IsLinearGoursatSolOn`. -/
@[simp, grind =]
theorem isLinearGoursatSolOn_iff {a b c f B : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} :
    IsLinearGoursatSolOn a b c f B U ↔
      ContDiffOn ℝ ∞ B U ∧
        ∀ p ∈ U, partialSnd (partialFst B) p =
          a p * partialFst B p + b p * partialSnd B p + c p * B p + f p :=
  Iff.rfl

/-- Domain monotonicity for solutions of the planar linear Goursat equation. -/
theorem IsLinearGoursatSolOn.mono {a b c f B : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hB : IsLinearGoursatSolOn a b c f B V) (hUV : U ⊆ V) :
    IsLinearGoursatSolOn a b c f B U :=
  ⟨hB.1.mono hUV, fun p hp ↦ hB.2 p (hUV hp)⟩

/-- The zero function solves the homogeneous planar linear Goursat equation on any planar set. -/
theorem IsLinearGoursatSolOn.zero (a b c : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsLinearGoursatSolOn a b c 0 0 U := by
  have h0 : (0 : ℝ × ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  refine ⟨contDiffOn_const, fun p _ ↦ ?_⟩
  rw [show partialFst (0 : ℝ × ℝ → ℝ) = fun _ ↦ (0 : ℝ) from h0 ▸ funext (partialFst_const 0),
    h0, partialSnd_const]; simp

/-- On an open domain `U`, the sum of two solutions of the homogeneous planar linear Goursat
equation is again a solution. -/
theorem IsLinearGoursatSolOn.add {a b c B₁ B₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h₁ : IsLinearGoursatSolOn a b c 0 B₁ U)
    (h₂ : IsLinearGoursatSolOn a b c 0 B₂ U) :
    IsLinearGoursatSolOn a b c 0 (B₁ + B₂) U := by
  refine ⟨h₁.1.add h₂.1, fun p hp ↦ ?_⟩
  have hB₁1 : ContDiffOn ℝ 1 B₁ U := h₁.1.of_le (by simp)
  have hB₂1 : ContDiffOn ℝ 1 B₂ U := h₂.1.of_le (by simp)
  have hF₁ : ContDiffOn ℝ 1 (partialFst B₁) U :=
    (h₁.1.of_le (by simp : (1 + 1 : WithTop ℕ∞) ≤ ∞)).partialFst hU
  have hF₂ : ContDiffOn ℝ 1 (partialFst B₂) U :=
    (h₂.1.of_le (by simp : (1 + 1 : WithTop ℕ∞) ≤ ∞)).partialFst hU
  have hadd : (B₁ + B₂ : ℝ × ℝ → ℝ) = fun q ↦ B₁ q + B₂ q := rfl
  have hEqFst : EqOn (partialFst (B₁ + B₂)) (fun q ↦ partialFst B₁ q + partialFst B₂ q) U :=
    fun q hq ↦ by rw [hadd]; exact hB₁1.partialFst_add hB₂1 hU hq
  rw [partialSnd_congrOn hU hp hEqFst, hF₁.partialSnd_add hF₂ hU hp, hadd,
    hB₁1.partialFst_add hB₂1 hU hp, hB₁1.partialSnd_add hB₂1 hU hp]
  have hp1 := h₁.2 p hp; have hp2 := h₂.2 p hp
  simp only [Pi.zero_apply, add_zero] at hp1 hp2 ⊢
  rw [hp1, hp2]; ring

/-- On an open domain `U`, a real scalar multiple of a solution of the homogeneous planar linear
Goursat equation is again a solution. -/
theorem IsLinearGoursatSolOn.smul {a b c B : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (μ : ℝ) (hB : IsLinearGoursatSolOn a b c 0 B U) :
    IsLinearGoursatSolOn a b c 0 (μ • B) U := by
  refine ⟨contDiffOn_const.smul hB.1, fun p hp ↦ ?_⟩
  have hsmul : (μ • B : ℝ × ℝ → ℝ) = fun q ↦ μ • B q := rfl
  have hEqFst : EqOn (partialFst (μ • B)) (fun q ↦ μ • partialFst B q) U :=
    fun q _ ↦ by rw [hsmul]; exact partialFst_const_smul μ B q
  rw [partialSnd_congrOn hU hp hEqFst, partialSnd_const_smul, hsmul,
    partialFst_const_smul, partialSnd_const_smul]
  have hpB := hB.2 p hp
  simp only [Pi.zero_apply, smul_eq_mul, add_zero] at hpB ⊢
  rw [hpB]; ring

end Predicate

/-! ### 2. Characteristic Tangential Derivative Evaluation Lemmas -/

section CharacteristicDerivatives

/-- If `B` agrees with `φ` along the horizontal characteristic `(r, l₀)` for `r ∈ I` (`I` open),
then `partialFst B (r, l₀) = deriv φ r` on `I`. -/
theorem partialFst_eq_deriv_of_eqOn_horizontal {I : Set ℝ} (hI : IsOpen I) {l₀ : ℝ}
    {B : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (hB : ∀ r ∈ I, B (r, l₀) = φ r) {r : ℝ} (hr : r ∈ I) :
    partialFst B (r, l₀) = deriv φ r := by
  rw [partialFst_def]
  exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hI.mem_nhds hr) hB)

/-- Second horizontal tangential derivative along `(r, l₀)`: if `B (r, l₀) = φ r` on open `I`, then
`partialFst (partialFst B) (r, l₀) = deriv (deriv φ) r` on `I`. -/
theorem partialFst_partialFst_eq_deriv_of_eqOn_horizontal {I : Set ℝ} (hI : IsOpen I) {l₀ : ℝ}
    {B : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (hB : ∀ r ∈ I, B (r, l₀) = φ r) {r : ℝ} (hr : r ∈ I) :
    partialFst (partialFst B) (r, l₀) = deriv (deriv φ) r :=
  partialFst_eq_deriv_of_eqOn_horizontal hI
    (fun s hs ↦ partialFst_eq_deriv_of_eqOn_horizontal (r := s) hI hB hs) hr

/-- Third horizontal tangential derivative along `(r, l₀)`: if `B (r, l₀) = φ r` on open `I`, then
`partialFst (partialFst (partialFst B)) (r, l₀) = deriv (deriv (deriv φ)) r` on `I`. -/
theorem partialFst_partialFst_partialFst_eq_deriv_of_eqOn_horizontal {I : Set ℝ} (hI : IsOpen I)
    {l₀ : ℝ} {B : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (hB : ∀ r ∈ I, B (r, l₀) = φ r) {r : ℝ} (hr : r ∈ I) :
    partialFst (partialFst (partialFst B)) (r, l₀) = deriv (deriv (deriv φ)) r :=
  partialFst_eq_deriv_of_eqOn_horizontal hI
    (fun s hs ↦ partialFst_partialFst_eq_deriv_of_eqOn_horizontal (r := s) hI hB hs) hr

/-- If `B` agrees with `ψ` along the vertical characteristic `(r₀, l)` for `l ∈ J` (`J` open),
then `partialSnd B (r₀, l) = deriv ψ l` on `J`. -/
theorem partialSnd_eq_deriv_of_eqOn_vertical {J : Set ℝ} (hJ : IsOpen J) {r₀ : ℝ}
    {B : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} (hB : ∀ l ∈ J, B (r₀, l) = ψ l) {l : ℝ} (hl : l ∈ J) :
    partialSnd B (r₀, l) = deriv ψ l := by
  rw [partialSnd_def]
  exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hJ.mem_nhds hl) hB)

/-- Second vertical tangential derivative along `(r₀, l)`: if `B (r₀, l) = ψ l` on open `J`, then
`partialSnd (partialSnd B) (r₀, l) = deriv (deriv ψ) l` on `J`. -/
theorem partialSnd_partialSnd_eq_deriv_of_eqOn_vertical {J : Set ℝ} (hJ : IsOpen J) {r₀ : ℝ}
    {B : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} (hB : ∀ l ∈ J, B (r₀, l) = ψ l) {l : ℝ} (hl : l ∈ J) :
    partialSnd (partialSnd B) (r₀, l) = deriv (deriv ψ) l :=
  partialSnd_eq_deriv_of_eqOn_vertical hJ
    (fun s hs ↦ partialSnd_eq_deriv_of_eqOn_vertical (l := s) hJ hB hs) hl

/-- Third vertical tangential derivative along `(r₀, l)`: if `B (r₀, l) = ψ l` on open `J`, then
`partialSnd (partialSnd (partialSnd B)) (r₀, l) = deriv (deriv (deriv ψ)) l` on `J`. -/
theorem partialSnd_partialSnd_partialSnd_eq_deriv_of_eqOn_vertical {J : Set ℝ} (hJ : IsOpen J)
    {r₀ : ℝ} {B : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} (hB : ∀ l ∈ J, B (r₀, l) = ψ l) {l : ℝ} (hl : l ∈ J) :
    partialSnd (partialSnd (partialSnd B)) (r₀, l) = deriv (deriv (deriv ψ)) l :=
  partialSnd_eq_deriv_of_eqOn_vertical hJ
    (fun s hs ↦ partialSnd_partialSnd_eq_deriv_of_eqOn_vertical (l := s) hJ hB hs) hl

end CharacteristicDerivatives

/-! ### 3. Analytic Helpers: Continuity, Fubini, Partial Integrals, and Smoothness Upgrade -/

section Helpers

private lemma dist_fst_le_dist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _

private lemma dist_snd_le_dist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _

private lemma contDiffOn_succ_of_hasDerivAt_slices {k : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ k P U) (hQ : ContDiffOn ℝ k Q U)
    (hF_fst : ∀ p ∈ U, HasDerivAt (fun x ↦ F (x, p.2)) (P p) p.1)
    (hF_snd : ∀ p ∈ U, HasDerivAt (fun y ↦ F (p.1, y)) (Q p) p.2) :
    ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) F U := by
  have hmvt : ∀ (g : ℝ → ℝ) {d : ℝ → ℝ} {d₀ z w c₀ : ℝ},
      (∀ t ∈ Set.uIcc z (z + w), HasDerivAt g (d t) t) →
      (∀ t ∈ Set.uIcc z (z + w), ‖d t - d₀‖ ≤ c₀) → ‖g (z + w) - g z - d₀ * w‖ ≤ c₀ * |w| := by
    intro g d d₀ z w c₀ hg hd
    have hle := (convex_uIcc z (z + w)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ g t - d₀ * t) (f' := fun t ↦ d t - d₀) (C := c₀)
      (fun t ht ↦
        ((hg t ht).sub (by simpa using (hasDerivAt_id t).const_mul d₀)).hasDerivWithinAt)
      hd Set.left_mem_uIcc Set.right_mem_uIcc
    have heq : (g (z + w) - d₀ * (z + w)) - (g z - d₀ * z) = g (z + w) - g z - d₀ * w := by ring
    rwa [heq, (show ‖z + w - z‖ = |w| by simp [Real.norm_eq_abs])] at hle
  have hF_fderiv : ∀ p ∈ U, HasFDerivAt F
      (P p • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rintro ⟨x₀, y₀⟩ hp
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
      (hP.continuousOn.continuousAt (hU.mem_nhds hp)) (c / 2) (half_pos hc)
    obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.continuousAt_iff.mp
      (hQ.continuousOn.continuousAt (hU.mem_nhds hp)) (c / 2) (half_pos hc)
    let δ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with ⟨v₁, v₂⟩ hv
    have hv_norm : ‖(v₁, v₂)‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hv1 : |v₁| < δ := (norm_fst_le (v₁, v₂)).trans_lt hv_norm
    have hv2 : |v₂| < δ := (norm_snd_le (v₁, v₂)).trans_lt hv_norm
    have huIcc_le : ∀ {z w t : ℝ}, t ∈ Set.uIcc z (z + w) → |t - z| ≤ |w| := fun {z w t} ht ↦ by
      rcases le_total z (z + w) with hle | hle
      · rw [Set.uIcc_of_le hle] at ht
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
      · rw [Set.uIcc_of_ge hle] at ht
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
    have hseg1 : ∀ t ∈ Set.uIcc x₀ (x₀ + v₁), dist (t, y₀) (x₀, y₀) < δ := fun t ht ↦
      max_lt ((Real.dist_eq t x₀ ▸ huIcc_le ht).trans_lt hv1) (by simpa using hδ)
    have hseg2 : ∀ s ∈ Set.uIcc y₀ (y₀ + v₂), dist (x₀ + v₁, s) (x₀, y₀) < δ := fun s hs ↦
      max_lt (by simpa [Real.dist_eq] using hv1) ((Real.dist_eq s y₀ ▸ huIcc_le hs).trans_lt hv2)
    have hmv1 : ‖F (x₀ + v₁, y₀) - F (x₀, y₀) - P (x₀, y₀) * v₁‖ ≤ (c / 2) * ‖(v₁, v₂)‖ :=
      (hmvt (fun t ↦ F (t, y₀))
        (fun t ht ↦ hF_fst (t, y₀) (hball₁ ((hseg1 t ht).trans_le (min_le_left _ _))))
        fun t ht ↦ by
          simpa [Real.dist_eq] using
            (hball₂ ((hseg1 t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (v₁, v₂)) (half_pos hc).le)
    have hmv2 : ‖F (x₀ + v₁, y₀ + v₂) - F (x₀ + v₁, y₀) - Q (x₀, y₀) * v₂‖ ≤
        (c / 2) * ‖(v₁, v₂)‖ :=
      (hmvt (fun s ↦ F (x₀ + v₁, s))
        (fun s hs ↦ hF_snd (x₀ + v₁, s) (hball₁ ((hseg2 s hs).trans_le (min_le_left _ _))))
        fun s hs ↦ by
          simpa [Real.dist_eq] using
            (hball₃ ((hseg2 s hs).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le (v₁, v₂)) (half_pos hc).le)
    have hsplit : F ((x₀, y₀) + (v₁, v₂)) - F (x₀, y₀) -
        (P (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Q (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v₁, v₂) =
        (F (x₀ + v₁, y₀) - F (x₀, y₀) - P (x₀, y₀) * v₁) +
        (F (x₀ + v₁, y₀ + v₂) - F (x₀ + v₁, y₀) - Q (x₀, y₀) * v₂) := by
      change F (x₀ + v₁, y₀ + v₂) - F (x₀, y₀) - (P (x₀, y₀) * v₁ + Q (x₀, y₀) * v₂) = _; ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hmv1 hmv2).trans_eq (by ring))
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun p hp ↦ (hF_fderiv p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp),
    ((hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)).congr
      fun p hp ↦ (hF_fderiv p hp).fderiv⟩

private lemma continuousOn_verticalIntegral_rect {a b c d l₀ : ℝ} (hl₀ : l₀ ∈ Icc c d)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in l₀..p.2, H (p.1, s)) (Icc a b ×ˢ Icc c d) := by
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hH
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have huc := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hH)
  let L : ℝ := d - c + 1
  have hL : 0 < L := by have := hl₀.1.trans hl₀.2; dsimp [L]; linarith
  obtain ⟨η₁, hη₁, hH_uc⟩ := huc (ε / (2 * L)) (div_pos hε (by positivity))
  let η₂ : ℝ := ε / (2 * (|M| + 1))
  have hη₂ : 0 < η₂ := div_pos hε (by positivity)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun q hq hdist ↦ ?_⟩
  have hHslice : ∀ r ∈ Icc a b, ∀ s₁ ∈ Icc c d, ∀ s₂ ∈ Icc c d,
      IntervalIntegrable (fun s ↦ H (r, s)) volume s₁ s₂ := fun r hr s₁ hs₁ s₂ hs₂ ↦
    (hH.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨hr, (convex_Icc c d).ordConnected.uIcc_subset hs₁ hs₂ hs⟩).intervalIntegrable
  have hsplit : (∫ s in l₀..q.2, H (q.1, s)) - (∫ s in l₀..p.2, H (p.1, s)) =
      (∫ s in l₀..p.2, (H (q.1, s) - H (p.1, s))) + (∫ s in p.2..q.2, H (q.1, s)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hHslice q.1 hq.1 l₀ hl₀ p.2 hp.2) (hHslice q.1 hq.1 p.2 hp.2 q.2 hq.2),
      intervalIntegral.integral_sub (hHslice q.1 hq.1 l₀ hl₀ p.2 hp.2)
        (hHslice p.1 hp.1 l₀ hl₀ p.2 hp.2)]; ring
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ s in l₀..p.2, (H (q.1, s) - H (p.1, s))| ≤ (ε / (2 * L)) * |p.2 - l₀| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ H (q.1, s) - H (p.1, s)) (a := l₀) (b := p.2) (C := ε / (2 * L)) fun s hs ↦ by
        have hsI : s ∈ Icc c d :=
          (convex_Icc c d).ordConnected.uIcc_subset hl₀ hp.2 (Set.uIoc_subset_uIcc hs)
        have hd : dist (q.1, s) (p.1, s) < η₁ := max_lt
          ((dist_fst_le_dist q p).trans_lt (hdist.trans_le (min_le_left _ _))) (by simpa using hη₁)
        have hlt := hH_uc (q.1, s) ⟨hq.1, hsI⟩ (p.1, s) ⟨hp.1, hsI⟩ hd
        rw [Real.dist_eq] at hlt; rw [Real.norm_eq_abs]; exact hlt.le
    rwa [Real.norm_eq_abs] at hnorm
  have hlen : |p.2 - l₀| ≤ d - c := by
    rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hl₀.1, hl₀.2]
  have hterm1' : |∫ s in l₀..p.2, (H (q.1, s) - H (p.1, s))| < ε / 2 :=
    hterm1.trans_lt <| calc
      (ε / (2 * L)) * |p.2 - l₀| ≤ (ε / (2 * L)) * (d - c) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ < (ε / (2 * L)) * L := mul_lt_mul_of_pos_left (by dsimp [L]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hL.ne']
  have hterm2 : |∫ s in p.2..q.2, H (q.1, s)| ≤ |M| * |q.2 - p.2| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ H (q.1, s)) (a := p.2) (b := q.2) (C := |M|) fun s hs ↦
        (hM (q.1, s) ⟨hq.1, (convex_Icc c d).ordConnected.uIcc_subset hp.2 hq.2
          (Set.uIoc_subset_uIcc hs)⟩).trans (le_abs_self M)
    rwa [Real.norm_eq_abs] at hnorm
  have hterm2' : |∫ s in p.2..q.2, H (q.1, s)| < ε / 2 := by
    have hq2p2 : |q.2 - p.2| < η₂ := by
      simpa [Real.dist_eq] using (dist_snd_le_dist q p).trans_lt (hdist.trans_le (min_le_right _ _))
    calc |∫ s in p.2..q.2, H (q.1, s)| ≤ |M| * |q.2 - p.2| := hterm2
      _ ≤ (|M| + 1) * |q.2 - p.2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|M| + 1) * η₂ := mul_lt_mul_of_pos_left hq2p2 (by positivity)
      _ = ε / 2 := by dsimp [η₂]; field_simp
  exact (abs_add_le _ _).trans_lt ((add_lt_add hterm1' hterm2').trans_eq (by ring))

private lemma continuousOn_horizontalIntegral_rect {a b c d r₀ : ℝ} (hr₀ : r₀ ∈ Icc a b)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in r₀..p.1, H (t, p.2)) (Icc a b ×ˢ Icc c d) :=
  (continuousOn_verticalIntegral_rect hr₀
    (hH.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)).comp
    continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩

private lemma intervalIntegral_swap_of_continuousOn {a b c d r₀ r l₀ l : ℝ}
    (hr₀ : r₀ ∈ Icc a b) (hr : r ∈ Icc a b) (hl₀ : l₀ ∈ Icc c d) (hl : l ∈ Icc c d)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) :
    (∫ t in r₀..r, ∫ s in l₀..l, H (t, s)) = ∫ s in l₀..l, ∫ t in r₀..r, H (t, s) := by
  have hIntIoc : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ y₁ ∈ Icc c d, ∀ y₂ ∈ Icc c d,
      Integrable H ((volume.restrict (Ioc x₁ x₂)).prod (volume.restrict (Ioc y₁ y₂))) := by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂; rw [Measure.prod_restrict]
    exact (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx₁.1 hx₂.2))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hy₁.1 hy₂.2)))
  have hswap_ioc : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ y₁ ∈ Icc c d, ∀ y₂ ∈ Icc c d,
      (∫ t in Ioc x₁ x₂, ∫ s in Ioc y₁ y₂, H (t, s)) =
        ∫ s in Ioc y₁ y₂, ∫ t in Ioc x₁ x₂, H (t, s) := fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ ↦
    MeasureTheory.integral_integral_swap (hIntIoc x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂)
  simp only [intervalIntegral]
  rw [integral_sub (hIntIoc r₀ hr₀ r hr l₀ hl₀ l hl).integral_prod_left
        (hIntIoc r₀ hr₀ r hr l hl l₀ hl₀).integral_prod_left,
    integral_sub (hIntIoc r hr r₀ hr₀ l₀ hl₀ l hl).integral_prod_left
        (hIntIoc r hr r₀ hr₀ l hl l₀ hl₀).integral_prod_left,
    integral_sub (hIntIoc r₀ hr₀ r hr l₀ hl₀ l hl).integral_prod_right
        (hIntIoc r hr r₀ hr₀ l₀ hl₀ l hl).integral_prod_right,
    integral_sub (hIntIoc r₀ hr₀ r hr l hl l₀ hl₀).integral_prod_right
        (hIntIoc r hr r₀ hr₀ l hl l₀ hl₀).integral_prod_right,
    hswap_ioc r₀ hr₀ r hr l₀ hl₀ l hl, hswap_ioc r₀ hr₀ r hr l hl l₀ hl₀,
    hswap_ioc r hr r₀ hr₀ l₀ hl₀ l hl, hswap_ioc r hr r₀ hr₀ l hl l₀ hl₀]; ring

private lemma hasDerivAt_verticalIntegral_fst_of_hasDerivAt {I J : Set ℝ}
    (hI : IsOpen I) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {R Rx : ℝ × ℝ → ℝ} (hR : ContinuousOn R (I ×ˢ J)) (hRx : ContinuousOn Rx (I ×ˢ J))
    (hdiff : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ R (x, p.2)) (Rx p) p.1)
    {r l : ℝ} (hr : r ∈ I) (hl : l ∈ J) :
    HasDerivAt (fun x ↦ ∫ s in l₀..l, R (x, s)) (∫ s in l₀..l, Rx (r, s)) r := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hr)
  have hK_sub : Metric.closedBall r (ε / 2) ×ˢ Set.uIcc l₀ l ⊆ I ×ˢ J := fun q hq ↦
    ⟨hball (Metric.closedBall_subset_ball (half_lt_self hε) hq.1),
      hJc.ordConnected.uIcc_subset hl₀ hl hq.2⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r (ε / 2)).prod isCompact_uIcc)
    |>.exists_bound_of_continuousOn (hRx.mono hK_sub)
  have hslice : ∀ {x : ℝ}, x ∈ I → ∀ {W : ℝ × ℝ → ℝ}, ContinuousOn W (I ×ˢ J) →
      ContinuousOn (fun s ↦ W (x, s)) (Set.uIcc l₀ l) := fun {_} hx {_} hW ↦
    hW.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨hx, hJc.ordConnected.uIcc_subset hl₀ hl hs⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x s ↦ R (x, s)) (F' := fun x s ↦ Rx (x, s)) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds r (half_pos hε)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hI.mem_nhds hr] with x hx
    exact ((hslice hx hR).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice hr hR).intervalIntegrable
  · exact ((hslice hr hRx).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun s hs x hx ↦ hC (x, s) ⟨hx, Set.uIoc_subset_uIcc hs⟩
  · exact Filter.Eventually.of_forall fun s hs x hx ↦
      hdiff (x, s) (hK_sub ⟨hx, Set.uIoc_subset_uIcc hs⟩)

private lemma verticalIntegral_step {k : ℕ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {R Rx : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ k R (I ×ˢ J)) (hRx : ContDiffOn ℝ k Rx (I ×ˢ J))
    (hIntRx : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ ∫ s in l₀..p.2, Rx (p.1, s)) (I ×ˢ J))
    (hdiff : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ R (x, p.2)) (Rx p) p.1) :
    ContDiffOn ℝ ((k : WithTop ℕ∞) + 1)
      (fun p : ℝ × ℝ ↦ ∫ s in l₀..p.2, R (p.1, s)) (I ×ˢ J) := by
  refine contDiffOn_succ_of_hasDerivAt_slices (hI.prod hJ) hIntRx hR
    (fun p hp ↦ hasDerivAt_verticalIntegral_fst_of_hasDerivAt hI hJc hl₀
      hR.continuousOn hRx.continuousOn hdiff hp.1 hp.2) fun p hp ↦ ?_
  have hslice : ContinuousOn (fun s ↦ R (p.1, s)) J :=
    hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hp.1, hs⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hslice.mono (hJc.ordConnected.uIcc_subset hl₀ hp.2)).intervalIntegrable
    (hslice.stronglyMeasurableAtFilter hJ p.2 hp.2) (hslice.continuousAt (hJ.mem_nhds hp.2))

private lemma contDiffOn_verticalIntegral {k : ℕ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ k R (I ×ˢ J)) :
    ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ ∫ s in l₀..p.2, R (p.1, s)) (I ×ˢ J) := by
  induction k generalizing R with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]; intro p hp
    obtain ⟨ε, hε, hIball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hp.1)
    obtain ⟨η, hη, hJball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hp.2)
    let a := p.1 - ε / 2; let b := p.1 + ε / 2
    let c := min l₀ (p.2 - η / 2); let d := max l₀ (p.2 + η / 2)
    have hIsub : Icc a b ⊆ I := fun x hx ↦ hIball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [a, b] at hx
      constructor <;> linarith [hx.1, hx.2, hε])
    have hJsub : Icc c d ⊆ J := hJc.ordConnected.out
      (min_rec' (· ∈ J) hl₀ (hJball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hη])))
      (max_rec' (· ∈ J) hl₀ (hJball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hη])))
    have hcont_rect := continuousOn_verticalIntegral_rect (a := a) (b := b) (c := c) (d := d)
      ⟨min_le_left _ _, le_max_left _ _⟩ (hR.continuousOn.mono (Set.prod_mono hIsub hJsub))
    have hp_mem : p ∈ Ioo a b ×ˢ Ioo c d :=
      ⟨⟨by dsimp [a]; linarith [hε], by dsimp [b]; linarith [hε]⟩,
        ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [hη]),
         lt_of_lt_of_le (by linarith [hη]) (le_max_right _ _)⟩⟩
    exact (hcont_rect.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_mem)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).continuousWithinAt
  | succ k ih =>
    have hR1 : ContDiffOn ℝ 1 R (I ×ˢ J) :=
      hR.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hRx : ContDiffOn ℝ k (partialFst R) (I ×ˢ J) :=
      (by exact_mod_cast hR : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) R (I ×ˢ J)).partialFst
        (hI.prod hJ)
    exact_mod_cast verticalIntegral_step hI hJ hJc hl₀
      (hR.of_le (by exact_mod_cast Nat.le_succ k)) hRx (ih hRx) fun q hq ↦ by
        rw [partialFst_def]; exact (hR1.differentiableAt_fst (hI.prod hJ) le_rfl hq).hasDerivAt

private lemma integrating_factor_eq_on_interval {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {l₀ : ℝ} (hl₀ : l₀ ∈ J) {v a g : ℝ → ℝ} (ha : ContinuousOn a J) (hg : ContinuousOn g J)
    (hv : ∀ l ∈ J, HasDerivAt v (a l * v l + g l) l) {l : ℝ} (hl : l ∈ J) :
    v l = Real.exp (∫ s in l₀..l, a s) *
      (v l₀ + ∫ s in l₀..l, Real.exp (-(∫ τ in l₀..s, a τ)) * g s) := by
  let A : ℝ → ℝ := fun s ↦ ∫ τ in l₀..s, a τ; let e : ℝ → ℝ := fun s ↦ Real.exp (-A s)
  have hA_deriv : ∀ s ∈ J, HasDerivAt A (a s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      (ha.mono (hJc.ordConnected.uIcc_subset hl₀ hs)).intervalIntegrable
      (ha.stronglyMeasurableAtFilter hJ s hs) (ha.continuousAt (hJ.mem_nhds hs))
  have he_deriv : ∀ s ∈ J, HasDerivAt e (-a s * e s) s := fun s hs ↦ by
    simpa [e, mul_comm] using (hA_deriv s hs).neg.exp
  have he_cont : ContinuousOn e J := fun s hs ↦ (he_deriv s hs).continuousAt.continuousWithinAt
  have hprod_deriv : ∀ s ∈ J, HasDerivAt (fun τ ↦ e τ * v τ) (e s * g s) s := fun s hs ↦ by
    convert (he_deriv s hs).mul (hv s hs) using 1; ring
  have hsub : Set.uIcc l₀ l ⊆ J := hJc.ordConnected.uIcc_subset hl₀ hl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hprod_deriv s (hsub hs)) (((he_cont.mul hg).mono hsub).intervalIntegrable)
  rw [(show e l₀ = 1 by simp [e, A]), one_mul] at hftc
  have hval : e l * v l = v l₀ + ∫ s in l₀..l, e s * g s := by linarith
  calc v l = Real.exp (A l) * (e l * v l) := by rw [← mul_assoc]; simp [e, ← Real.exp_add]
    _ = Real.exp (A l) * (v l₀ + ∫ s in l₀..l, e s * g s) := by rw [hval]

private lemma contDiffOn_succ_of_vertical_ode {k : ℕ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {a b c f v w u wx ux : ℝ × ℝ → ℝ} {v₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (I ×ˢ J)) (hb : ContDiffOn ℝ ∞ b (I ×ˢ J))
    (hc : ContDiffOn ℝ ∞ c (I ×ˢ J)) (hf : ContDiffOn ℝ ∞ f (I ×ˢ J)) (hv₀ : ContDiffOn ℝ ∞ v₀ I)
    (hwk : ContDiffOn ℝ k w (I ×ˢ J)) (huk : ContDiffOn ℝ k u (I ×ˢ J))
    (hwx : ContDiffOn ℝ k wx (I ×ˢ J)) (hux : ContDiffOn ℝ k ux (I ×ˢ J))
    (hv_init : ∀ r ∈ I, v (r, l₀) = v₀ r)
    (hv_snd : ∀ p ∈ I ×ˢ J, HasDerivAt (fun y ↦ v (p.1, y))
      (a p * v p + b p * w p + c p * u p + f p) p.2)
    (hw_fst : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ w (x, p.2)) (wx p) p.1)
    (hu_fst : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ u (x, p.2)) (ux p) p.1) :
    ContDiffOn ℝ (k + 1 : ℕ) v (I ×ˢ J) := by
  let U := I ×ˢ J; have hU : IsOpen U := hI.prod hJ
  let A : ℝ × ℝ → ℝ := fun p ↦ ∫ s in l₀..p.2, a (p.1, s)
  let e : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-A p)
  have hA_smooth : ContDiffOn ℝ ∞ A U :=
    contDiffOn_infty.mpr fun m ↦ contDiffOn_verticalIntegral hI hJ hJc hl₀ (ha.of_le (by simp))
  have he_smooth : ContDiffOn ℝ ∞ e U := hA_smooth.neg.exp
  have hv_if : ∀ p ∈ U, v p = Real.exp (A p) * (v₀ p.1 + ∫ s in l₀..p.2,
      e (p.1, s) * (b (p.1, s) * w (p.1, s) + c (p.1, s) * u (p.1, s) + f (p.1, s))) := by
    intro p hp
    have hslice : ∀ {W : ℝ × ℝ → ℝ}, ContinuousOn W U → ContinuousOn (fun s ↦ W (p.1, s)) J :=
      fun hW ↦ hW.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hp.1, hs⟩
    have hg_s : ContinuousOn
        (fun s ↦ b (p.1, s) * w (p.1, s) + c (p.1, s) * u (p.1, s) + f (p.1, s)) J :=
      (((hslice hb.continuousOn).mul (hslice hwk.continuousOn)).add
        ((hslice hc.continuousOn).mul (hslice huk.continuousOn))).add (hslice hf.continuousOn)
    have hvd : ∀ s ∈ J, HasDerivAt (fun y ↦ v (p.1, y))
        (a (p.1, s) * v (p.1, s) +
          (b (p.1, s) * w (p.1, s) + c (p.1, s) * u (p.1, s) + f (p.1, s))) s := fun s hs ↦ by
      convert hv_snd (p.1, s) ⟨hp.1, hs⟩ using 1; ring
    have hres := integrating_factor_eq_on_interval hJ hJc hl₀ (hslice ha.continuousOn) hg_s hvd hp.2
    rwa [hv_init p.1 hp.1] at hres
  let R : ℝ × ℝ → ℝ := fun p ↦ e p * (b p * w p + c p * u p + f p)
  let Rx : ℝ × ℝ → ℝ := fun p ↦ partialFst e p * (b p * w p + c p * u p + f p) +
    e p * ((partialFst b p * w p + b p * wx p) + (partialFst c p * u p + c p * ux p) +
      partialFst f p)
  have hdx : ∀ {W : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ W U → ContDiffOn ℝ k (partialFst W) U :=
    fun hW ↦ (hW.of_le (by simp : ((k : WithTop ℕ∞) + 1) ≤ ∞)).partialFst hU
  have hR_k : ContDiffOn ℝ k R U := (he_smooth.of_le (by simp)).mul
    ((((hb.of_le (by simp)).mul hwk).add ((hc.of_le (by simp)).mul huk)).add (hf.of_le (by simp)))
  have hRx_k : ContDiffOn ℝ k Rx U :=
    ((hdx he_smooth).mul ((((hb.of_le (by simp)).mul hwk).add
      ((hc.of_le (by simp)).mul huk)).add (hf.of_le (by simp)))).add
      ((he_smooth.of_le (by simp)).mul (((((hdx hb).mul hwk).add ((hb.of_le (by simp)).mul hwx)).add
        (((hdx hc).mul huk).add ((hc.of_le (by simp)).mul hux))).add (hdx hf)))
  have hR_diff : ∀ p ∈ U, HasDerivAt (fun x ↦ R (x, p.2)) (Rx p) p.1 := fun p hp ↦ by
    have hd_smooth : ∀ {W : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ W U →
        HasDerivAt (fun x ↦ W (x, p.2)) (partialFst W p) p.1 := fun hW ↦ by
      rw [partialFst_def]; exact (hW.differentiableAt_fst hU (by simp) hp).hasDerivAt
    exact (hd_smooth he_smooth).mul
      ((((hd_smooth hb).mul (hw_fst p hp)).add ((hd_smooth hc).mul (hu_fst p hp))).add
        (hd_smooth hf))
  have hRHS : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1)
      (fun p : ℝ × ℝ ↦ Real.exp (A p) * (v₀ p.1 + ∫ s in l₀..p.2, R (p.1, s))) U :=
    (hA_smooth.exp.of_le (by simp)).mul
      (((hv₀.of_le (by simp)).comp contDiff_fst.contDiffOn (fun _ (hp : _ ∈ U) ↦ hp.1)).add
        (verticalIntegral_step hI hJ hJc hl₀ hR_k hRx_k
          (contDiffOn_verticalIntegral hI hJ hJc hl₀ hRx_k) hR_diff))
  exact_mod_cast hRHS.congr fun p hp ↦ hv_if p hp

end Helpers

/-! ### 4. Local Existence and `C^∞` Regularity via Banach Contraction and Bootstrap -/

section Existence

private lemma sliceIntervalIntegral_sub_le {K₁ K₂ : Set ℝ} {k₀ δ C : ℝ}
    (hk₀ : k₀ ∈ K₂) (hKlen : ∀ y ∈ K₂, |y - k₀| ≤ δ) (hKc : Convex ℝ K₂) (hC : 0 ≤ C)
    {W₁ W₂ : ℝ × ℝ → ℝ} (hW₁ : ContinuousOn W₁ (K₁ ×ˢ K₂)) (hW₂ : ContinuousOn W₂ (K₁ ×ˢ K₂))
    (hWdiff : ∀ p ∈ K₁ ×ˢ K₂, |W₁ p - W₂ p| ≤ C) (p : ℝ × ℝ) (hp : p ∈ K₁ ×ˢ K₂) :
    |(∫ s in k₀..p.2, W₁ (p.1, s)) - ∫ s in k₀..p.2, W₂ (p.1, s)| ≤ C * δ := by
  have hint : ∀ {W : ℝ × ℝ → ℝ}, ContinuousOn W (K₁ ×ˢ K₂) →
      IntervalIntegrable (fun s ↦ W (p.1, s)) volume k₀ p.2 := fun hW ↦
    (hW.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨hp.1, hKc.ordConnected.uIcc_subset hk₀ hp.2 hs⟩).intervalIntegrable
  rw [← intervalIntegral.integral_sub (hint hW₁) (hint hW₂)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ W₁ (p.1, s) - W₂ (p.1, s)) (a := k₀) (b := p.2) (C := C) fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hWdiff (p.1, s) ⟨hp.1, hKc.ordConnected.uIcc_subset hk₀ hp.2 (Set.uIoc_subset_uIcc hs)⟩
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left (hKlen p.2 hp.2) hC)

private lemma exists_volterra_fixedPoint_on_rect {r₀ l₀ δ : ℝ} (hδ : 0 < δ) {I J : Set ℝ}
    (hI_eq : I = Icc (r₀ - δ) (r₀ + δ)) (hJ_eq : J = Icc (l₀ - δ) (l₀ + δ))
    {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (ha : ContinuousOn a (I ×ˢ J)) (hb : ContinuousOn b (I ×ˢ J))
    (hc : ContinuousOn c (I ×ˢ J)) (hf : ContinuousOn f (I ×ˢ J))
    (hφ : ContinuousOn φ I) (hφ' : ContinuousOn (deriv φ) I) (hψ' : ContinuousOn (deriv ψ) J)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ p ∈ I ×ˢ J, |a p| + |b p| + |c p| ≤ M)
    (hsmall : M * δ * (1 + δ) ≤ 1 / 2) :
    ∃ (u v w : ℝ × ℝ → ℝ),
      ContinuousOn u (I ×ˢ J) ∧ ContinuousOn v (I ×ˢ J) ∧ ContinuousOn w (I ×ˢ J) ∧
      ∀ p ∈ I ×ˢ J,
        v p = deriv φ p.1 + ∫ s in l₀..p.2, (a (p.1, s) * v (p.1, s) + b (p.1, s) * w (p.1, s) +
          c (p.1, s) * u (p.1, s) + f (p.1, s)) ∧
        w p = deriv ψ p.2 + ∫ t in r₀..p.1, (a (t, p.2) * v (t, p.2) + b (t, p.2) * w (t, p.2) +
          c (t, p.2) * u (t, p.2) + f (t, p.2)) ∧
        u p = φ p.1 + ∫ s in l₀..p.2, w (p.1, s) := by
  classical
  subst hI_eq hJ_eq
  let R : Set (ℝ × ℝ) := Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ)
  have hr₀I : r₀ ∈ Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hl₀J : l₀ ∈ Icc (l₀ - δ) (l₀ + δ) := ⟨by linarith, by linarith⟩
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let extR (X : C(R, ℝ × ℝ × ℝ)) (p : ℝ × ℝ) : ℝ × ℝ × ℝ := if hp : p ∈ R then X ⟨p, hp⟩ else 0
  have hext_cont : ∀ X : C(R, ℝ × ℝ × ℝ), ContinuousOn (extR X) R := fun X ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : R.domRestrict (extR X) = fun q : R ↦ X q := by funext q; simp [extR, q.2]
    rw [heq]; exact X.continuous
  let G (X : C(R, ℝ × ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
    a p * (extR X p).2.1 + b p * (extR X p).2.2 + c p * (extR X p).1 + f p
  have hG_cont : ∀ X : C(R, ℝ × ℝ × ℝ), ContinuousOn (G X) R := fun X ↦
    (((ha.mul ((continuous_fst.comp continuous_snd).comp_continuousOn (hext_cont X))).add
      (hb.mul ((continuous_snd.comp continuous_snd).comp_continuousOn (hext_cont X)))).add
      (hc.mul (continuous_fst.comp_continuousOn (hext_cont X)))).add hf
  let Tv (X : C(R, ℝ × ℝ × ℝ)) (p : ℝ × ℝ) : ℝ := deriv φ p.1 + ∫ s in l₀..p.2, G X (p.1, s)
  let Tw (X : C(R, ℝ × ℝ × ℝ)) (p : ℝ × ℝ) : ℝ := deriv ψ p.2 + ∫ t in r₀..p.1, G X (t, p.2)
  let Tu (X : C(R, ℝ × ℝ × ℝ)) (p : ℝ × ℝ) : ℝ := φ p.1 + ∫ s in l₀..p.2, Tw X (p.1, s)
  have hTv_cont : ∀ X : C(R, ℝ × ℝ × ℝ), ContinuousOn (Tv X) R := fun X ↦
    (hφ'.comp (continuous_fst.continuousOn (s := R)) (fun _ (hp : _ ∈ R) ↦ hp.1)).add
      (continuousOn_verticalIntegral_rect hl₀J (hG_cont X))
  have hTw_cont : ∀ X : C(R, ℝ × ℝ × ℝ), ContinuousOn (Tw X) R := fun X ↦
    (hψ'.comp (continuous_snd.continuousOn (s := R)) (fun _ (hp : _ ∈ R) ↦ hp.2)).add
      (continuousOn_horizontalIntegral_rect hr₀I (hG_cont X))
  have hTu_cont : ∀ X : C(R, ℝ × ℝ × ℝ), ContinuousOn (Tu X) R := fun X ↦
    (hφ.comp (continuous_fst.continuousOn (s := R)) (fun _ (hp : _ ∈ R) ↦ hp.1)).add
      (continuousOn_verticalIntegral_rect hl₀J (hTw_cont X))
  let T : C(R, ℝ × ℝ × ℝ) → C(R, ℝ × ℝ × ℝ) := fun X ↦
    ⟨fun q ↦ (Tu X q.1, Tv X q.1, Tw X q.1),
      ((hTu_cont X).comp_continuous continuous_subtype_val fun q ↦ q.2).prodMk
        (((hTv_cont X).comp_continuous continuous_subtype_val fun q ↦ q.2).prodMk
          ((hTw_cont X).comp_continuous continuous_subtype_val fun q ↦ q.2))⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
    intro q
    have hG_diff : ∀ p ∈ R, |G X p - G Y p| ≤ M * dist X Y := by
      intro p hp
      have hX_le : dist (X ⟨p, hp⟩) (Y ⟨p, hp⟩) ≤ dist X Y :=
        ContinuousMap.dist_apply_le_dist (f := X) (g := Y) ⟨p, hp⟩
      have hexX : extR X p = X ⟨p, hp⟩ := by simp [extR, hp]
      have hexY : extR Y p = Y ⟨p, hp⟩ := by simp [extR, hp]
      have hu_d : |(extR X p).1 - (extR Y p).1| ≤ dist X Y := by
        rw [hexX, hexY, ← Real.dist_eq]; exact (dist_fst_le_dist _ _).trans hX_le
      have hv_d : |(extR X p).2.1 - (extR Y p).2.1| ≤ dist X Y := by
        rw [hexX, hexY, ← Real.dist_eq]
        exact ((dist_fst_le_dist _ _).trans (dist_snd_le_dist _ _)).trans hX_le
      have hw_d : |(extR X p).2.2 - (extR Y p).2.2| ≤ dist X Y := by
        rw [hexX, hexY, ← Real.dist_eq]
        exact ((dist_snd_le_dist _ _).trans (dist_snd_le_dist _ _)).trans hX_le
      rw [show G X p - G Y p = a p * ((extR X p).2.1 - (extR Y p).2.1) +
        b p * ((extR X p).2.2 - (extR Y p).2.2) + c p * ((extR X p).1 - (extR Y p).1) by
          dsimp only [G]; ring]
      calc |a p * ((extR X p).2.1 - (extR Y p).2.1) + b p * ((extR X p).2.2 - (extR Y p).2.2) +
              c p * ((extR X p).1 - (extR Y p).1)|
          ≤ (|a p * ((extR X p).2.1 - (extR Y p).2.1)| +
              |b p * ((extR X p).2.2 - (extR Y p).2.2)|) +
              |c p * ((extR X p).1 - (extR Y p).1)| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ = |a p| * |(extR X p).2.1 - (extR Y p).2.1| +
              |b p| * |(extR X p).2.2 - (extR Y p).2.2| +
              |c p| * |(extR X p).1 - (extR Y p).1| := by simp only [abs_mul]
        _ ≤ |a p| * dist X Y + |b p| * dist X Y + |c p| * dist X Y := by gcongr
        _ = (|a p| + |b p| + |c p|) * dist X Y := by ring
        _ ≤ M * dist X Y := mul_le_mul_of_nonneg_right (hbound p hp) dist_nonneg
    have hJlen : ∀ y ∈ Icc (l₀ - δ) (l₀ + δ), |y - l₀| ≤ δ := fun _ hy ↦
      abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hIlen : ∀ x ∈ Icc (r₀ - δ) (r₀ + δ), |x - r₀| ≤ δ := fun _ hx ↦
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hTv_d : ∀ p ∈ R, |Tv X p - Tv Y p| ≤ M * δ * dist X Y := fun p hp ↦ by
      simpa only [Tv, add_sub_add_left_eq_sub, mul_right_comm] using
        sliceIntervalIntegral_sub_le hl₀J hJlen (convex_Icc _ _) (mul_nonneg hM dist_nonneg)
          (hG_cont X) (hG_cont Y) hG_diff p hp
    have hTw_d : ∀ p ∈ R, |Tw X p - Tw Y p| ≤ M * δ * dist X Y := fun p hp ↦ by
      simpa only [Tw, Function.comp_apply, Prod.swap_prod_mk, add_sub_add_left_eq_sub,
        mul_right_comm] using
        sliceIntervalIntegral_sub_le hr₀I hIlen (convex_Icc _ _) (mul_nonneg hM dist_nonneg)
          ((hG_cont X).comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
          ((hG_cont Y).comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
          (fun z hz ↦ hG_diff (z.2, z.1) ⟨hz.2, hz.1⟩) (p.2, p.1) ⟨hp.2, hp.1⟩
    have hTu_d : ∀ p ∈ R, |Tu X p - Tu Y p| ≤ M * δ * δ * dist X Y := fun p hp ↦ by
      have hbnd := sliceIntervalIntegral_sub_le hl₀J hJlen (convex_Icc _ _)
        (mul_nonneg (mul_nonneg hM hδ.le) dist_nonneg) (hTw_cont X) (hTw_cont Y) hTw_d p hp
      simpa only [Tu, add_sub_add_left_eq_sub] using hbnd.trans_eq (by ring)
    have hMδ_le : M * δ ≤ 1 / 2 := by nlinarith [hM, hδ, hsmall]
    have hMδ2_le : M * δ * δ ≤ 1 / 2 := by nlinarith [hM, hδ, hsmall]
    refine max_le ?_ (max_le ?_ ?_) <;> rw [Real.dist_eq]
    · exact (hTu_d q.1 q.2).trans (mul_le_mul_of_nonneg_right hMδ2_le dist_nonneg)
    · exact (hTv_d q.1 q.2).trans (mul_le_mul_of_nonneg_right hMδ_le dist_nonneg)
    · exact (hTw_d q.1 q.2).trans (mul_le_mul_of_nonneg_right hMδ_le dist_nonneg)
  have : Nonempty C(R, ℝ × ℝ × ℝ) := ⟨ContinuousMap.const R (0, 0, 0)⟩
  let Xstar : C(R, ℝ × ℝ × ℝ) := ContractingWith.fixedPoint T hcontr
  have hfix : T Xstar = Xstar := ContractingWith.fixedPoint_isFixedPt hcontr
  let u : ℝ × ℝ → ℝ := fun p ↦ (extR Xstar p).1
  let v : ℝ × ℝ → ℝ := fun p ↦ (extR Xstar p).2.1; let w : ℝ × ℝ → ℝ := fun p ↦ (extR Xstar p).2.2
  refine ⟨u, v, w, continuous_fst.comp_continuousOn (hext_cont Xstar),
    (continuous_fst.comp continuous_snd).comp_continuousOn (hext_cont Xstar),
    (continuous_snd.comp continuous_snd).comp_continuousOn (hext_cont Xstar), fun p hp ↦ ?_⟩
  have hpt : ∀ z (hz : z ∈ R), T Xstar ⟨z, hz⟩ = Xstar ⟨z, hz⟩ ∧ extR Xstar z = Xstar ⟨z, hz⟩ :=
    fun z hz ↦ ⟨DFunLike.congr_fun hfix ⟨z, hz⟩, by simp [extR, hz]⟩
  have h1 : Tu Xstar p = u p := by simpa [T, u, (hpt p hp).2] using congrArg Prod.fst (hpt p hp).1
  have h2 : Tv Xstar p = v p := by
    simpa [T, v, (hpt p hp).2] using congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (hpt p hp).1
  have h3 : Tw Xstar p = w p := by
    simpa [T, w, (hpt p hp).2] using congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (hpt p hp).1
  have hTw_eq_w : ∀ s ∈ Set.uIcc l₀ p.2, Tw Xstar (p.1, s) = w (p.1, s) := fun s hs ↦ by
    have hp' : (p.1, s) ∈ R := ⟨hp.1, (convex_Icc _ _).ordConnected.uIcc_subset hl₀J hp.2 hs⟩
    simpa [T, w, (hpt (p.1, s) hp').2] using
      congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (hpt (p.1, s) hp').1
  refine ⟨h2.symm, h3.symm, ?_⟩
  rw [← h1]; dsimp only [Tu]; rw [intervalIntegral.integral_congr hTw_eq_w]

private lemma exists_small_goursat_rect {r₀ l₀ : ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hp₀ : (r₀, l₀) ∈ Ω) {a b c : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω) (hc : ContinuousOn c Ω)
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hr₀ : r₀ ∈ I₀) (hJ₀ : IsOpen J₀) (hl₀ : l₀ ∈ J₀) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧
      Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ) ⊆ Ω ∧
      Icc (r₀ - δ) (r₀ + δ) ⊆ I₀ ∧ Icc (l₀ - δ) (l₀ + δ) ⊆ J₀ ∧
      (∀ p ∈ Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ), |a p| + |b p| + |c p| ≤ M) ∧
      M * δ * (1 + δ) ≤ 1 / 2 := by
  obtain ⟨ε₁, hε₁, hballΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp₀)
  obtain ⟨ε₂, hε₂, hballI⟩ := Metric.mem_nhds_iff.mp (hI₀.mem_nhds hr₀)
  obtain ⟨ε₃, hε₃, hballJ⟩ := Metric.mem_nhds_iff.mp (hJ₀.mem_nhds hl₀)
  let δ₀ : ℝ := min ε₁ (min ε₂ ε₃) / 2
  have hδ₀ : 0 < δ₀ := div_pos (lt_min hε₁ (lt_min hε₂ hε₃)) two_pos
  have hδ₀_lt : δ₀ < min ε₁ (min ε₂ ε₃) := div_lt_self (lt_min hε₁ (lt_min hε₂ hε₃)) one_lt_two
  let R₀ : Set (ℝ × ℝ) := Icc (r₀ - δ₀) (r₀ + δ₀) ×ˢ Icc (l₀ - δ₀) (l₀ + δ₀)
  have hR₀_sub_I₀ : Icc (r₀ - δ₀) (r₀ + δ₀) ⊆ I₀ := fun r hr ↦ hballI (by
    have := hδ₀_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hR₀_sub_J₀ : Icc (l₀ - δ₀) (l₀ + δ₀) ⊆ J₀ := fun l hl ↦ hballJ (by
    have := hδ₀_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hl.1, hl.2])
  have hR₀_sub_Ω : R₀ ⊆ Ω := fun p hp ↦ hballΩ (by
    have := hδ₀_lt.trans_le (min_le_left _ _)
    rw [Metric.mem_ball, Prod.dist_eq]; refine max_lt ?_ ?_ <;>
      rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])
  have hsum_cont : ContinuousOn (fun p ↦ |a p| + |b p| + |c p|) R₀ :=
    ((ha.mono hR₀_sub_Ω).abs.add (hb.mono hR₀_sub_Ω).abs).add (hc.mono hR₀_sub_Ω).abs
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hsum_cont
  let M : ℝ := max M₀ 0 + 1; have hM_pos : 0 < M := by dsimp [M]; positivity
  have hbound₀ : ∀ p ∈ R₀, |a p| + |b p| + |c p| ≤ M := fun p hp ↦ by
    have h1 := (le_abs_self (|a p| + |b p| + |c p|)).trans (Real.norm_eq_abs _ ▸ hM₀ p hp)
    dsimp [M]; linarith [le_max_left M₀ 0]
  let δ : ℝ := min δ₀ (min 1 (1 / (4 * M)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min one_pos (by positivity))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hsmall : M * δ * (1 + δ) ≤ 1 / 2 := by
    have hδ_le_1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      δ ≤ 1 / (4 * M)) hM_pos.le
    have hsimp : M * (1 / (4 * M)) = 1 / 4 := by field_simp [hM_pos.ne']
    nlinarith
  have hR_sub_R₀ : Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ) ⊆ R₀ := Set.prod_mono
    (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
  exact ⟨δ, M, hδ, hM_pos.le, hR_sub_R₀.trans hR₀_sub_Ω,
    (Icc_subset_Icc (by linarith) (by linarith)).trans hR₀_sub_I₀,
    (Icc_subset_Icc (by linarith) (by linarith)).trans hR₀_sub_J₀,
    fun p hp ↦ hbound₀ p (hR_sub_R₀ hp), hsmall⟩

private lemma isLinearGoursatSolOn_of_volterra_on_open_rect {r₀ l₀ : ℝ} {I J : Set ℝ}
    (hIo : IsOpen I) (hIc : Convex ℝ I) (hr₀I : r₀ ∈ I)
    (hJo : IsOpen J) (hJc : Convex ℝ J) (hl₀J : l₀ ∈ J)
    {a b c f u v w : ℝ × ℝ → ℝ} {φ' ψ' : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (I ×ˢ J)) (hb : ContDiffOn ℝ ∞ b (I ×ˢ J))
    (hc : ContDiffOn ℝ ∞ c (I ×ˢ J)) (hf : ContDiffOn ℝ ∞ f (I ×ˢ J))
    (hφ' : ContDiffOn ℝ ∞ φ' I) (hψ' : ContDiffOn ℝ ∞ ψ' J)
    (hu_cont : ContinuousOn u (I ×ˢ J)) (hv_cont : ContinuousOn v (I ×ˢ J))
    (hw_cont : ContinuousOn w (I ×ˢ J))
    (hv_eq : ∀ p ∈ I ×ˢ J, v p = φ' p.1 + ∫ s in l₀..p.2,
      (a (p.1, s) * v (p.1, s) + b (p.1, s) * w (p.1, s) + c (p.1, s) * u (p.1, s) + f (p.1, s)))
    (hw_eq : ∀ p ∈ I ×ˢ J, w p = ψ' p.2 + ∫ t in r₀..p.1,
      (a (t, p.2) * v (t, p.2) + b (t, p.2) * w (t, p.2) + c (t, p.2) * u (t, p.2) + f (t, p.2)))
    (hu_snd_eq : ∀ p ∈ I ×ˢ J, u p = u (p.1, l₀) + ∫ s in l₀..p.2, w (p.1, s))
    (hu_fst_eq : ∀ p ∈ I ×ˢ J, u p = u (r₀, p.2) + ∫ t in r₀..p.1, v (t, p.2)) :
    IsLinearGoursatSolOn a b c f u (I ×ˢ J) := by
  let U : Set (ℝ × ℝ) := I ×ˢ J
  let G : ℝ × ℝ → ℝ := fun p ↦ a p * v p + b p * w p + c p * u p + f p
  have hG_cont : ContinuousOn G U :=
    (((ha.continuousOn.mul hv_cont).add (hb.continuousOn.mul hw_cont)).add
      (hc.continuousOn.mul hu_cont)).add hf.continuousOn
  have hftc_slice : ∀ {K : Set ℝ}, IsOpen K → Convex ℝ K → ∀ {k₀ : ℝ}, k₀ ∈ K →
      ∀ (f₀ g₀ : ℝ → ℝ), ContinuousOn g₀ K → (∀ s ∈ K, f₀ s = f₀ k₀ + ∫ τ in k₀..s, g₀ τ) →
      ∀ {s : ℝ}, s ∈ K → HasDerivAt f₀ (g₀ s) s := by
    intro K hKo hKc k₀ hk₀ f₀ g₀ hg₀ hf₀ s hs
    have hd := (hasDerivAt_const s (f₀ k₀)).add (intervalIntegral.integral_hasDerivAt_right
      (hg₀.mono (hKc.ordConnected.uIcc_subset hk₀ hs)).intervalIntegrable
      (hg₀.stronglyMeasurableAtFilter hKo s hs) (hg₀.continuousAt (hKo.mem_nhds hs)))
    rw [zero_add] at hd
    exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hKo.mem_nhds hs) hf₀)
  have hftc_snd : ∀ {F W : ℝ × ℝ → ℝ} {c₀ : ℝ → ℝ}, ContinuousOn W U →
      (∀ p ∈ U, F p = c₀ p.1 + ∫ s in l₀..p.2, W (p.1, s)) →
      ∀ p ∈ U, HasDerivAt (fun y ↦ F (p.1, y)) (W p) p.2 := fun {F W c₀} hW hF p hp ↦
    hftc_slice hJo hJc hl₀J (fun y ↦ F (p.1, y)) (fun y ↦ W (p.1, y))
      (hW.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hp.1, hs⟩)
      (fun s hs ↦ by rw [hF (p.1, s) ⟨hp.1, hs⟩, hF (p.1, l₀) ⟨hp.1, hl₀J⟩]; simp) hp.2
  have hftc_fst : ∀ {F W : ℝ × ℝ → ℝ} {c₀ : ℝ → ℝ}, ContinuousOn W U →
      (∀ p ∈ U, F p = c₀ p.2 + ∫ t in r₀..p.1, W (t, p.2)) →
      ∀ p ∈ U, HasDerivAt (fun x ↦ F (x, p.2)) (W p) p.1 := fun {F W c₀} hW hF p hp ↦
    hftc_slice hIo hIc hr₀I (fun x ↦ F (x, p.2)) (fun x ↦ W (x, p.2))
      (hW.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hp.2⟩)
      (fun t ht ↦ by rw [hF (t, p.2) ⟨ht, hp.2⟩, hF (r₀, p.2) ⟨hr₀I, hp.2⟩]; simp) hp.1
  have hu_hasDeriv_snd := hftc_snd (F := u) (c₀ := fun r ↦ u (r, l₀)) hw_cont hu_snd_eq
  have hu_hasDeriv_fst := hftc_fst (F := u) (c₀ := fun l ↦ u (r₀, l)) hv_cont hu_fst_eq
  have hv_hasDeriv_snd := hftc_snd (F := v) (c₀ := φ') hG_cont hv_eq
  have hw_hasDeriv_fst := hftc_fst (F := w) (c₀ := ψ') hG_cont hw_eq
  have hswap_cd : ∀ {n : WithTop ℕ∞} {W : ℝ × ℝ → ℝ},
      ContDiffOn ℝ n W U → ContDiffOn ℝ n (W ∘ Prod.swap) (J ×ˢ I) := fun hW ↦
    hW.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have hboot : ∀ k : ℕ, ContDiffOn ℝ k u U ∧ ContDiffOn ℝ k v U ∧ ContDiffOn ℝ k w U := by
    intro k; induction k with
    | zero => simp only [Nat.cast_zero, contDiffOn_zero]; exact ⟨hu_cont, hv_cont, hw_cont⟩
    | succ k ih =>
      rcases ih with ⟨huk, hvk, hwk⟩
      have hG_k : ContDiffOn ℝ k G U :=
        ((((ha.of_le (by simp)).mul hvk).add ((hb.of_le (by simp)).mul hwk)).add
          ((hc.of_le (by simp)).mul huk)).add (hf.of_le (by simp))
      have hu_succ : ContDiffOn ℝ (k + 1 : ℕ) u U := by
        exact_mod_cast contDiffOn_succ_of_hasDerivAt_slices (hIo.prod hJo)
          hvk hwk hu_hasDeriv_fst hu_hasDeriv_snd
      have hv_succ : ContDiffOn ℝ (k + 1 : ℕ) v U :=
        contDiffOn_succ_of_vertical_ode hIo hJo hJc hl₀J ha hb hc hf hφ' hwk huk hG_k hvk
          (fun r hr ↦ by simpa using hv_eq (r, l₀) ⟨hr, hl₀J⟩)
          hv_hasDeriv_snd hw_hasDeriv_fst hu_hasDeriv_fst
      have hw_swap_succ : ContDiffOn ℝ (k + 1 : ℕ) (w ∘ Prod.swap) (J ×ˢ I) :=
        contDiffOn_succ_of_vertical_ode hJo hIo hIc hr₀I (hswap_cd hb) (hswap_cd ha)
          (hswap_cd hc) (hswap_cd hf) hψ' (hswap_cd hvk) (hswap_cd huk) (hswap_cd hG_k)
          (hswap_cd hwk) (fun l hl ↦ by simpa using hw_eq (r₀, l) ⟨hr₀I, hl⟩)
          (fun q hq ↦ by
            have hd : HasDerivAt (fun y ↦ w (y, q.1)) (G (q.2, q.1)) q.2 :=
              hw_hasDeriv_fst (q.2, q.1) ⟨hq.2, hq.1⟩
            rwa [show (b ∘ Prod.swap) q * (w ∘ Prod.swap) q +
                (a ∘ Prod.swap) q * (v ∘ Prod.swap) q +
                (c ∘ Prod.swap) q * (u ∘ Prod.swap) q + (f ∘ Prod.swap) q = G (q.2, q.1) by
              change b (q.2, q.1) * w (q.2, q.1) + a (q.2, q.1) * v (q.2, q.1) +
                c (q.2, q.1) * u (q.2, q.1) + f (q.2, q.1) = _; dsimp only [G]; ring])
          (fun q hq ↦ hv_hasDeriv_snd (q.2, q.1) ⟨hq.2, hq.1⟩)
          (fun q hq ↦ hu_hasDeriv_snd (q.2, q.1) ⟨hq.2, hq.1⟩)
      exact ⟨hu_succ, hv_succ, (hw_swap_succ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
        (fun _ (hp : _ ∈ U) ↦ ⟨hp.2, hp.1⟩)).congr fun _ _ ↦ rfl⟩
  have hpfst : EqOn (partialFst u) v U := fun p hp ↦ by
    rw [partialFst_def]; exact (hu_hasDeriv_fst p hp).deriv
  have hpsnd : EqOn (partialSnd u) w U := fun p hp ↦ by
    rw [partialSnd_def]; exact (hu_hasDeriv_snd p hp).deriv
  refine ⟨contDiffOn_infty.mpr fun k ↦ (hboot k).1, fun p hp ↦ ?_⟩
  rw [partialSnd_congrOn (hIo.prod hJo) hp hpfst, partialSnd_def,
    (hv_hasDeriv_snd p hp).deriv, hpfst hp, hpsnd hp]

/-- **Classical local existence and `C^∞` regularity for the planar linear Goursat problem**
(Courant–Hilbert Vol. II, Ch. V §6, items 1–3):
Given `C^∞` coefficients `a, b, c, f` on an open neighborhood `Ω` of `(r₀, l₀)` and `C^∞`
characteristic traces `φ` on open `I₀ ∋ r₀` and `ψ` on open `J₀ ∋ l₀` satisfying the compatibility
condition `φ r₀ = ψ l₀`, there exist `δ > 0` and a `C^∞` solution `B` on the open rectangle
`U = (r₀ - δ, r₀ + δ) ×ˢ (l₀ - δ, l₀ + δ) ⊆ Ω` with `(r₀ - δ, r₀ + δ) ⊆ I₀`,
`(l₀ - δ, l₀ + δ) ⊆ J₀`, `IsLinearGoursatSolOn a b c f B U`, `B (r, l₀) = φ r` for
`r ∈ (r₀ - δ, r₀ + δ)`, and `B (r₀, l) = ψ l` for `l ∈ (l₀ - δ, l₀ + δ)`. -/
theorem exists_isLinearGoursatSolOn_of_contDiffOn {r₀ l₀ : ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hp₀ : (r₀, l₀) ∈ Ω) {a b c f : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hr₀ : r₀ ∈ I₀) (hJ₀ : IsOpen J₀) (hl₀ : l₀ ∈ J₀)
    {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ I₀) (hψ : ContDiffOn ℝ ∞ ψ J₀)
    (hcompat : φ r₀ = ψ l₀) :
    ∃ (δ : ℝ) (B : ℝ × ℝ → ℝ),
      0 < δ ∧
      Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ) ⊆ Ω ∧
      Ioo (r₀ - δ) (r₀ + δ) ⊆ I₀ ∧
      Ioo (l₀ - δ) (l₀ + δ) ⊆ J₀ ∧
      IsLinearGoursatSolOn a b c f B (Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (l₀ - δ) (l₀ + δ)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), B (r, l₀) = φ r) ∧
      (∀ l ∈ Ioo (l₀ - δ) (l₀ + δ), B (r₀, l) = ψ l) := by
  obtain ⟨δ, M, hδ, hM, hR_sub_Ω, hIcl_I₀, hJcl_J₀, hbound, hsmall⟩ :=
    exists_small_goursat_rect hΩ hp₀ ha.continuousOn hb.continuousOn hc.continuousOn
      hI₀ hr₀ hJ₀ hl₀
  let I_cl : Set ℝ := Icc (r₀ - δ) (r₀ + δ); let J_cl : Set ℝ := Icc (l₀ - δ) (l₀ + δ)
  let R : Set (ℝ × ℝ) := I_cl ×ˢ J_cl
  let I : Set ℝ := Ioo (r₀ - δ) (r₀ + δ); let J : Set ℝ := Ioo (l₀ - δ) (l₀ + δ)
  let U : Set (ℝ × ℝ) := I ×ˢ J
  have hU_sub_R : U ⊆ R := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hU_sub_Ω : U ⊆ Ω := hU_sub_R.trans hR_sub_Ω
  have hI_sub_I₀ : I ⊆ I₀ := Ioo_subset_Icc_self.trans hIcl_I₀
  have hJ_sub_J₀ : J ⊆ J₀ := Ioo_subset_Icc_self.trans hJcl_J₀
  have hr₀I : r₀ ∈ I := ⟨by linarith, by linarith⟩; have hl₀J : l₀ ∈ J := ⟨by linarith, by linarith⟩
  have hr₀Icl : r₀ ∈ I_cl := Ioo_subset_Icc_self hr₀I
  have hl₀Jcl : l₀ ∈ J_cl := Ioo_subset_Icc_self hl₀J
  have hφ'_cd : ContDiffOn ℝ ∞ (deriv φ) I₀ := (contDiffOn_infty_iff_deriv_of_isOpen hI₀).mp hφ |>.2
  have hψ'_cd : ContDiffOn ℝ ∞ (deriv ψ) J₀ := (contDiffOn_infty_iff_deriv_of_isOpen hJ₀).mp hψ |>.2
  obtain ⟨u, v, w, hu_cont, hv_cont, hw_cont, hvol⟩ :=
    exists_volterra_fixedPoint_on_rect hδ rfl rfl
      (ha.continuousOn.mono hR_sub_Ω) (hb.continuousOn.mono hR_sub_Ω)
      (hc.continuousOn.mono hR_sub_Ω) (hf.continuousOn.mono hR_sub_Ω)
      (hφ.continuousOn.mono hIcl_I₀) (hφ'_cd.continuousOn.mono hIcl_I₀)
      (hψ'_cd.continuousOn.mono hJcl_J₀) hM hbound hsmall
  let G : ℝ × ℝ → ℝ := fun p ↦ a p * v p + b p * w p + c p * u p + f p
  have hG_contR : ContinuousOn G R :=
    ((((ha.continuousOn.mono hR_sub_Ω).mul hv_cont).add
      ((hb.continuousOn.mono hR_sub_Ω).mul hw_cont)).add
      ((hc.continuousOn.mono hR_sub_Ω).mul hu_cont)).add (hf.continuousOn.mono hR_sub_Ω)
  have hu_horiz : ∀ r ∈ I_cl, u (r, l₀) = φ r := fun r hr ↦ by
    simpa using (hvol (r, l₀) ⟨hr, hl₀Jcl⟩).2.2
  have hu_vert : ∀ l ∈ J_cl, u (r₀, l) = ψ l := by
    intro l hl
    have hweq : ∀ s ∈ Set.uIcc l₀ l, w (r₀, s) = deriv ψ s := fun s hs ↦ by
      simpa using (hvol (r₀, s)
        ⟨hr₀Icl, (convex_Icc _ _).ordConnected.uIcc_subset hl₀Jcl hl hs⟩).2.1
    rw [(hvol (r₀, l) ⟨hr₀Icl, hl⟩).2.2, intervalIntegral.integral_congr hweq,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc ((hψ.of_le (by simp)).mono
        (((convex_Icc _ _).ordConnected.uIcc_subset hl₀Jcl hl).trans hJcl_J₀)), hcompat]; ring
  have hu_alt : ∀ p ∈ R, u p = ψ p.2 + ∫ t in r₀..p.1, v (t, p.2) := by
    intro p hp
    have huJ : Set.uIcc l₀ p.2 ⊆ J_cl := (convex_Icc _ _).ordConnected.uIcc_subset hl₀Jcl hp.2
    have huI : Set.uIcc r₀ p.1 ⊆ I_cl := (convex_Icc _ _).ordConnected.uIcc_subset hr₀Icl hp.1
    have hint_Gt : IntervalIntegrable (fun s ↦ ∫ t in r₀..p.1, G (t, s)) volume l₀ p.2 :=
      ((continuousOn_horizontalIntegral_rect hr₀Icl hG_contR).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp.1, huJ hs⟩).intervalIntegrable
    have hint_Gs : IntervalIntegrable (fun t ↦ ∫ s in l₀..p.2, G (t, s)) volume r₀ p.1 :=
      ((continuousOn_verticalIntegral_rect hl₀Jcl hG_contR).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨huI ht, hp.2⟩).intervalIntegrable
    rw [(hvol p hp).2.2,
      intervalIntegral.integral_congr (fun s hs ↦ (hvol (p.1, s) ⟨hp.1, huJ hs⟩).2.1),
      intervalIntegral.integral_add
        (hψ'_cd.continuousOn.mono (huJ.trans hJcl_J₀)).intervalIntegrable hint_Gt,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc
        ((hψ.of_le (by simp)).mono (huJ.trans hJcl_J₀)),
      intervalIntegral.integral_congr (fun t ht ↦ (hvol (t, p.2) ⟨huI ht, hp.2⟩).1),
      intervalIntegral.integral_add
        (hφ'_cd.continuousOn.mono (huI.trans hIcl_I₀)).intervalIntegrable hint_Gs,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc
        ((hφ.of_le (by simp)).mono (huI.trans hIcl_I₀)),
      ← intervalIntegral_swap_of_continuousOn hr₀Icl hp.1 hl₀Jcl hp.2 hG_contR, hcompat]; ring
  refine ⟨δ, u, hδ, hU_sub_Ω, hI_sub_I₀, hJ_sub_J₀,
    isLinearGoursatSolOn_of_volterra_on_open_rect isOpen_Ioo (convex_Ioo _ _) hr₀I
      isOpen_Ioo (convex_Ioo _ _) hl₀J
      (ha.mono hU_sub_Ω) (hb.mono hU_sub_Ω) (hc.mono hU_sub_Ω) (hf.mono hU_sub_Ω)
      (hφ'_cd.mono hI_sub_I₀) (hψ'_cd.mono hJ_sub_J₀)
      (hu_cont.mono hU_sub_R) (hv_cont.mono hU_sub_R) (hw_cont.mono hU_sub_R)
      (fun p hp ↦ (hvol p (hU_sub_R hp)).1) (fun p hp ↦ (hvol p (hU_sub_R hp)).2.1)
      (fun p hp ↦ by rw [(hvol p (hU_sub_R hp)).2.2, hu_horiz p.1 (Ioo_subset_Icc_self hp.1)])
      (fun p hp ↦ by rw [hu_alt p (hU_sub_R hp), hu_vert p.2 (Ioo_subset_Icc_self hp.2)]),
    fun r hr ↦ hu_horiz r (Ioo_subset_Icc_self hr),
    fun l hl ↦ hu_vert l (Ioo_subset_Icc_self hl)⟩

end Existence

/-! ### 5. Concrete Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

private lemma partialFst_mul_coords : partialFst (fun q : ℝ × ℝ ↦ q.1 * q.2) = Prod.snd := by
  funext q; rw [partialFst_def]
  exact (by simpa using (hasDerivAt_id q.1).mul_const q.2 :
    HasDerivAt (fun x : ℝ ↦ x * q.2) q.2 q.1).deriv

/-- Positive witness: `B (r, l) = exp (r + l)` solves the homogeneous linear Goursat equation
`∂_l ∂_r B = B` (`a = 0`, `b = 0`, `c = 1`, `f = 0`) globally on `ℝ × ℝ`. -/
theorem isLinearGoursatSolOn_exp_add_witness :
    IsLinearGoursatSolOn 0 0 (fun _ ↦ (1 : ℝ)) 0 (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2)) univ := by
  refine ⟨(contDiffOn_fst.add contDiffOn_snd).exp, fun p _ ↦ ?_⟩
  have hfst : partialFst (fun x : ℝ × ℝ ↦ Real.exp (x.1 + x.2)) =
      fun q : ℝ × ℝ ↦ Real.exp (q.1 + q.2) := by
    funext q; rw [partialFst_def]
    exact (by simpa using ((hasDerivAt_id q.1).add (hasDerivAt_const q.1 q.2)).exp :
      HasDerivAt (fun x : ℝ ↦ Real.exp (x + q.2)) (Real.exp (q.1 + q.2)) q.1).deriv
  rw [hfst, partialSnd_def]
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (p.1 + y)) (Real.exp (p.1 + p.2)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).exp
  rw [hd.deriv]; simp

/-- Positive inhomogeneous witness: `B (r, l) = r * l` solves `∂_l ∂_r B = 1` globally on
`ℝ × ℝ`. -/
theorem isLinearGoursatSolOn_prod_witness :
    IsLinearGoursatSolOn 0 0 0 (fun _ ↦ (1 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 * p.2) univ := by
  refine ⟨contDiffOn_fst.mul contDiffOn_snd, fun p _ ↦ ?_⟩
  rw [partialFst_mul_coords, partialSnd_snd]; simp

/-- Negative witness: `B (r, l) = r * l` does NOT solve the homogeneous wave equation
`∂_l ∂_r B = 0` on `ℝ × ℝ` (since `∂_l ∂_r (r * l) = 1 ≠ 0`). -/
theorem not_isLinearGoursatSolOn_prod_wave_witness :
    ¬ IsLinearGoursatSolOn 0 0 0 0 (fun p : ℝ × ℝ ↦ p.1 * p.2) univ := by
  intro h
  have hp := h.2 (0, 0) (mem_univ _)
  rw [partialFst_mul_coords, partialSnd_snd] at hp
  norm_num at hp

/-- Non-vacuity and non-tautology witness on the nontrivial planar carrier `ℝ × ℝ`: for the
homogeneous wave equation `∂_l ∂_r B = 0` on `univ`, there exists both a solution (`B = 0`) and a
non-solution (`B (r, l) = r * l`). -/
theorem exists_isLinearGoursatSolOn_and_not :
    (∃ B : ℝ × ℝ → ℝ, IsLinearGoursatSolOn 0 0 0 0 B univ) ∧
    (∃ B : ℝ × ℝ → ℝ, ¬ IsLinearGoursatSolOn 0 0 0 0 B univ) :=
  ⟨⟨0, IsLinearGoursatSolOn.zero 0 0 0 univ⟩,
   ⟨fun p ↦ p.1 * p.2, not_isLinearGoursatSolOn_prod_wave_witness⟩⟩

end Witnesses

end TauCeti.PDE

end
