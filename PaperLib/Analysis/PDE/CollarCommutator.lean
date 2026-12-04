/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.CollarPullback
public import PaperLib.Analysis.PDE.SmoothDomainGreen

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Topology.Instances.Matrix

/-!
# Shifted Robin Bilinear Form and Collar-Chart Commutator Identities

This module sets up the shifted Robin bilinear form on bounded Lipschitz domains `Ω₀`, proves
coercivity with constant `1/2` and Lax–Milgram well-posedness on smooth bounded convex domains
`Ω₀ = {ψ < 0}` with `B(0, r) ⊆ Ω₀ ⊆ B(0, R)` for any shift `Λ ≥ robinShift E r R σ`, and derives
the localized half-space Robin weak PDE by pulling back a weak solution along a collar chart and
commuting the cutoff `χ` past the divergence-form elliptic operator `div(A ∇ ·)`.

## Main declarations

* `PaperLib.robinShift`: coercive zero-order shift `Λ` depending only on `dim E`, `r`, `R`, `σ`.
* `PaperLib.robinBilinearForm`: bounded bilinear form of the shifted Robin problem on
  `W^{1,2}(Ω₀)` for an arbitrary bounded Lipschitz domain `Ω₀` and shift `Λ : ℝ`.
* `PaperLib.robinBilinearForm_ge_half_norm_sq`, `PaperLib.isCoercive_robinBilinearForm`:
  quantitative `1/2`-coercivity and `IsCoercive` instance for any `Λ ≥ robinShift E r R σ`.
* `PaperLib.existsUnique_robin_weak_solution`: Lax–Milgram existence, uniqueness, and energy bound.
* `PaperLib.memLp_mul_of_hasCompactSupport`, `PaperLib.memLp_inner_of_hasCompactSupport`:
  `L^p(μ)` closure under multiplication or inner product with continuous compactly supported
  weights.
* `PaperLib.exists_smooth_boundary_weight`: smooth compactly supported boundary Robin weight.
* `PaperLib.collar_energy_commutator`: commutator of `χ` with the collar energy form on
  `halfSpaceD`.
* `PaperLib.collar_localized_robin_pde`: localized weak Robin PDE on `halfSpaceD`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap Module
open TauCeti
open scoped Topology ContDiff InnerProductSpace NNReal ENNReal Matrix Distributions Gradient

namespace PaperLib

/-! ### Section 1: Shifted Robin bilinear form and Lax–Milgram existence -/

section RobinWeakForm

/-- Coercive zero-order shift `Λ` guaranteeing coercivity constant `1/2` for the shifted Robin
bilinear form on any smooth convex domain `Ω₀` satisfying `B(0, r) ⊆ Ω₀ ⊆ B(0, R)`. -/
@[expose] def robinShift (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r R σ : ℝ) : ℝ :=
  1 + ((max σ 0 + 1) / r) *
    ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * R ^ 2 * (max σ 0 + 1) / r)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem robinShift_def (r R σ : ℝ) :
    robinShift E r R σ =
      1 + ((max σ 0 + 1) / r) *
        ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * R ^ 2 * (max σ 0 + 1) / r) := rfl

/-- `robinShift E r R σ ≥ 1` whenever `0 < r`. -/
theorem robinShift_ge_one {r R σ : ℝ} (hr : 0 < r) : 1 ≤ robinShift E r R σ := by
  have hM : 0 < max σ 0 + 1 := by linarith [le_max_right σ 0]
  have hterm : 0 ≤ ((max σ 0 + 1) / r) *
      ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * R ^ 2 * (max σ 0 + 1) / r) := by positivity
  rw [robinShift_def]; linarith

/-- `robinShift E r R σ > 0` whenever `0 < r`. -/
theorem robinShift_pos {r R σ : ℝ} (hr : 0 < r) : 0 < robinShift E r R σ :=
  lt_of_lt_of_le zero_lt_one (robinShift_ge_one hr)

variable [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

/-- Bounded bilinear form of the shifted Robin problem on `W^{1,2}(Ω₀)` for a bounded Lipschitz
domain `Ω₀`, zero-order shift `Λ`, and boundary Robin weight `σ`:
`B(u, v) = ⟨∇u, ∇v⟩ + Λ ⟨u, v⟩ - σ ⟨Tr u, Tr v⟩`. -/
@[expose] def robinBilinearForm
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (Λ σ : ℝ) :
    W1p volume Ω₀ 2 →L[ℝ] W1p volume Ω₀ 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2))
      (W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)) +
    Λ •
      ((innerSL ℝ).bilinearComp (W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2))
        (W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2))) -
    σ • ((innerSL ℝ).bilinearComp
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb)
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb))

@[simp]
theorem robinBilinearForm_apply
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (Λ σ : ℝ) (u v : W1p volume Ω₀ 2) :
    robinBilinearForm hΩ₀ hb Λ σ u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        Λ * ⟪W1p.value u, W1p.value v⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb u,
              W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb v⟫_ℝ := by
  simp [robinBilinearForm, ContinuousLinearMap.bilinearComp_apply, W1p.gradientL_apply,
    W1p.valueL_apply]

/-- Integral expansion of `robinBilinearForm hΩ₀ hb Λ σ u v`. -/
theorem robinBilinearForm_eq_integral
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (Λ σ : ℝ) (u v : W1p volume Ω₀ 2) :
    robinBilinearForm hΩ₀ hb Λ σ u v =
      (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
        Λ *
          (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), W1p.value u x * W1p.value v x) -
        σ * (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb u x *
            W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb v x
          ∂μHE[finrank ℝ E]) := by
  have hinner : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [robinBilinearForm_apply, L2.inner_def, L2.inner_def, L2.inner_def]
  have hval : (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.value u x, W1p.value v x⟫_ℝ) =
      ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), W1p.value u x * W1p.value v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ hinner _ _)
  have htr : (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb u x,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb v x⟫_ℝ
        ∂μHE[finrank ℝ E]) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb u x *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb v x
        ∂μHE[finrank ℝ E] :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ hinner _ _)
  rw [hval, htr]

/-- Pure scalar algebra for the `1/2` coercivity estimate of `robinBilinearForm`. -/
private theorem robin_coercivity_scalar {a b c n c₀ σ M : ℝ}
    (hσM : σ ≤ M) (hc : 0 ≤ c) (hnorm : n ^ 2 = a + b) (ha : 0 ≤ a)
    (hM_tr : M * c ≤ c₀ * a + (1 / 2 : ℝ) * b) :
    (1 / 2 : ℝ) * n * n ≤ b + (1 + c₀) * a - σ * c := by
  have hσ_tr : σ * c ≤ M * c := mul_le_mul_of_nonneg_right hσM hc
  have hn : (1 / 2 : ℝ) * n * n = (1 / 2 : ℝ) * (a + b) := by
    have : n * n = n ^ 2 := by ring
    linarith
  linarith

/-- **Quantitative `1/2`-coercivity estimate** for `robinBilinearForm` whenever
`Λ ≥ robinShift E r R σ`: `(1 / 2) * ‖u‖ * ‖u‖ ≤ robinBilinearForm hΩ₀ h.isBounded Λ σ u u`. -/
theorem robinBilinearForm_ge_half_norm_sq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (σ : ℝ) {Λ : ℝ} (hΛ : robinShift E r R σ ≤ Λ)
    (u : W1p volume Ω₀ 2) :
    (1 / 2 : ℝ) * ‖u‖ * ‖u‖ ≤ robinBilinearForm hΩ₀ h.isBounded Λ σ u u := by
  let M : ℝ := max σ 0 + 1
  have hM : 0 < M := by dsimp only [M]; linarith [le_max_right σ 0]
  have hσM : σ ≤ M := by dsimp only [M]; linarith [le_max_left σ 0]
  have hr : 0 < r := h.hr
  have hR : 0 < R := h.R_pos
  let ε : ℝ := r / (2 * R * M)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have htr := PaperLib.norm_frontierTrace_sq_le_of_isSmoothConvexDomain h hΩ₀ hε u
  have hR_div : R / ε = 2 * R ^ 2 * M / r := by
    dsimp only [ε]; field_simp [hr.ne', hR.ne', hM.ne']
  have hR_mul : R * ε = r / (2 * M) := by
    dsimp only [ε]; field_simp [hr.ne', hR.ne', hM.ne']
  rw [hR_div, hR_mul] at htr
  let c₀ : ℝ := (M / r) * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * R ^ 2 * M / r)
  have hM_tr :
      M * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u‖ ^ 2 ≤
      c₀ * ‖W1p.value u‖ ^ 2 + (1 / 2 : ℝ) * ‖W1p.gradient u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ M / r)
    have hlhs : M / r *
        (r * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u‖ ^ 2) =
        M * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u‖ ^ 2 := by
      field_simp [hr.ne']
    have hrhs : M / r * (((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * R ^ 2 * M / r) *
          ‖W1p.value u‖ ^ 2 + r / (2 * M) * ‖W1p.gradient u‖ ^ 2) =
        c₀ * ‖W1p.value u‖ ^ 2 + (1 / 2 : ℝ) * ‖W1p.gradient u‖ ^ 2 := by
      dsimp only [c₀]; field_simp [hr.ne', hM.ne']
    linarith
  have hB : robinBilinearForm hΩ₀ h.isBounded Λ σ u u =
      ‖W1p.gradient u‖ ^ 2 + Λ * ‖W1p.value u‖ ^ 2 -
        σ * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u‖ ^ 2 := by
    rw [robinBilinearForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hc₀_le : 1 + c₀ ≤ Λ := by
    dsimp only [c₀]
    rw [robinShift_def] at hΛ
    exact hΛ
  have hval_mul : (1 + c₀) * ‖W1p.value u‖ ^ 2 ≤ Λ * ‖W1p.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc₀_le (sq_nonneg _)
  have hbase : (1 / 2 : ℝ) * ‖u‖ * ‖u‖ ≤
      ‖W1p.gradient u‖ ^ 2 + (1 + c₀) * ‖W1p.value u‖ ^ 2 -
        σ * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u‖ ^ 2 :=
    robin_coercivity_scalar hσM (sq_nonneg _)
      (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u) (sq_nonneg _) hM_tr
  rw [hB]
  linarith

/-- **Coercivity of the shifted Robin form** with universal constant `1/2` for any
`Λ ≥ robinShift E r R σ`. -/
theorem isCoercive_robinBilinearForm
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (σ : ℝ) {Λ : ℝ} (hΛ : robinShift E r R σ ≤ Λ) :
    IsCoercive (robinBilinearForm hΩ₀ h.isBounded Λ σ) :=
  ⟨1 / 2, by norm_num, fun u ↦ robinBilinearForm_ge_half_norm_sq h hΩ₀ σ hΛ u⟩

/-- **Lax–Milgram existence, uniqueness, and energy bound** for the shifted Robin problem
whenever `Λ ≥ robinShift E r R σ`. -/
theorem existsUnique_robin_weak_solution
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (σ : ℝ) {Λ : ℝ} (hΛ : robinShift E r R σ ≤ Λ)
    (f : Lp ℝ 2 (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))) :
    ∃! u₀ : W1p volume Ω₀ 2,
      (∀ v : W1p volume Ω₀ 2,
        robinBilinearForm hΩ₀ h.isBounded Λ σ u₀ v = ⟪f, W1p.value v⟫_ℝ) ∧
      ‖u₀‖ ≤ 2 * ‖f‖ := by
  have hcoerc := isCoercive_robinBilinearForm h hΩ₀ σ hΛ
  let ℓ : StrongDual ℝ (W1p volume Ω₀ 2) :=
    (innerSL ℝ f).comp (W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2))
  refine (hcoerc.existsUnique_forall_eq ℓ).elim fun u₀ hu₀_1 hu₀_2 ↦ ?_
  have hu₀ : ∀ v : W1p volume Ω₀ 2,
      robinBilinearForm hΩ₀ h.isBounded Λ σ u₀ v = ⟪f, W1p.value v⟫_ℝ :=
    fun v ↦ by simpa [ℓ, W1p.valueL_apply] using hu₀_1 v
  have hbd : ‖u₀‖ ≤ 2 * ‖f‖ := by
    have h1 := robinBilinearForm_ge_half_norm_sq h hΩ₀ σ hΛ u₀
    have hval_le : ‖W1p.value u₀‖ ≤ ‖u₀‖ := by
      have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₀
      nlinarith [norm_nonneg (W1p.value u₀), norm_nonneg u₀, sq_nonneg ‖W1p.gradient u₀‖]
    have h2 : ⟪f, W1p.value u₀⟫_ℝ ≤ ‖f‖ * ‖u₀‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hval_le (norm_nonneg f)))
    have h3 : (1 / 2 : ℝ) * ‖u₀‖ * ‖u₀‖ ≤ ‖f‖ * ‖u₀‖ :=
      h1.trans ((hu₀ u₀).trans_le h2)
    by_cases h0 : ‖u₀‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖u₀‖ := lt_of_le_of_ne (norm_nonneg u₀) (Ne.symm h0)
      nlinarith
  exact ⟨u₀, ⟨hu₀, hbd⟩,
    fun w ⟨hw, _⟩ ↦ hu₀_2 w fun v ↦ by simpa [ℓ, W1p.valueL_apply] using hw v⟩

end RobinWeakForm

/-! ### Section 2: General `C_c · L^p ⊆ L^p` helpers and collar commutator -/

section CompactSupportLpHelpers

/-- Product `a * g` of a continuous compactly supported function `a` and `g ∈ L^p(μ)` lies in
`L^p(μ)` for any topological measurable space `(X, μ)`. -/
theorem memLp_mul_of_hasCompactSupport
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {a : X → ℝ}
    (ha_cont : Continuous a) (ha_cpt : HasCompactSupport a)
    (g : Lp ℝ p μ) :
    MemLp (fun x ↦ a x * g x) p μ := by
  refine (ha_cpt.exists_bound_of_continuous ha_cont).elim fun Ma hMa ↦ ?_
  refine ((Lp.memLp g).norm.const_mul Ma).mono'
    (ha_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hMa x) (norm_nonneg _)

/-- Pointwise inner product `⟪W x, G x⟫_ℝ` of a continuous compactly supported vector field `W`
and `G ∈ L^p(μ; F)` lies in `L^p(μ)` for any topological measurable space `(X, μ)`. -/
theorem memLp_inner_of_hasCompactSupport
    {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [SecondCountableTopologyEither X F]
    {μ : Measure X} {p : ℝ≥0∞} {W : X → F}
    (hW_cont : Continuous W) (hW_cpt : HasCompactSupport W)
    (G : Lp F p μ) :
    MemLp (fun x ↦ ⟪W x, G x⟫_ℝ) p μ := by
  refine (hW_cpt.exists_bound_of_continuous hW_cont).elim fun Mw hMw ↦ ?_
  refine (((Lp.memLp G).norm).const_mul Mw).mono'
    (hW_cont.aestronglyMeasurable.inner (Lp.aestronglyMeasurable G))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (W x) (G x)).trans
    (mul_le_mul_of_nonneg_right (hMw x) (norm_nonneg _))

end CompactSupportLpHelpers

section CollarCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth compactly supported boundary Robin weight `β` matching
`σ √(1 + ‖∇ C.φ y‖²)` on `closedBall 0 r₂` (`0 < r₂ < C.δ`). -/
theorem exists_smooth_boundary_weight
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {r₂ : ℝ} (hr₂_pos : 0 < r₂) (hr₂_δ : r₂ < C.δ) (σ : ℝ) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      ∀ y : E, ‖y‖ ≤ r₂ → β y = σ * √(1 + ‖gradient C.φ y‖ ^ 2) := by
  have hr₂_b : r₂ < C.b := by linarith [C.h2δ_lt_b, C.hδ]
  let η_b : ContDiffBump (0 : E) := ⟨r₂, (r₂ + C.b) / 2, hr₂_pos, by linarith⟩
  have hts_sub : tsupport η_b ⊆ Metric.ball (0 : E) C.b := by
    rw [η_b.tsupport_eq]
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    have hrOut : η_b.rOut = (r₂ + C.b) / 2 := rfl
    linarith
  let β : E → ℝ := Set.indicator (Metric.ball (0 : E) C.b)
    (fun y ↦ σ * η_b y * √(1 + ‖gradient C.φ y‖ ^ 2))
  have hβ_zero_out : ∀ y ∉ tsupport η_b, β y = 0 := fun y hy ↦ by
    dsimp only [β]
    by_cases hyb : y ∈ Metric.ball (0 : E) C.b
    · rw [Set.indicator_of_mem hyb, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]
    · exact Set.indicator_of_notMem hyb _
  have hgrad_cd : ContDiffOn ℝ ∞ (gradient C.φ) (Metric.ball (0 : E) C.b) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ C.φ) (Metric.ball (0 : E) C.b) :=
      C.hφ_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hfd
  have hsq_cd : ContDiffOn ℝ ∞ (fun y ↦ 1 + ‖gradient C.φ y‖ ^ 2)
      (Metric.ball (0 : E) C.b) := by
    have heq : (fun y ↦ 1 + ‖gradient C.φ y‖ ^ 2) =
        fun y ↦ 1 + ⟪gradient C.φ y, gradient C.φ y⟫_ℝ :=
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiffOn_const.add (hgrad_cd.inner ℝ hgrad_cd)
  have hβ_cd : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hyb : y ∈ Metric.ball (0 : E) C.b
    · have hloc : ContDiffOn ℝ ∞ (fun z ↦ σ * η_b z * √(1 + ‖gradient C.φ z‖ ^ 2))
          (Metric.ball (0 : E) C.b) :=
        (contDiffOn_const.mul η_b.contDiff.contDiffOn).mul
          (hsq_cd.sqrt fun z _ ↦ by positivity)
      exact (hloc.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hyb) fun z hz ↦ by
          dsimp only [β]; rw [Set.indicator_of_mem hz])
    · have hnot : y ∉ tsupport η_b := fun hm ↦ hyb (hts_sub hm)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport η_b).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ hβ_zero_out z hz)
  have hβ_cpt : HasCompactSupport β :=
    HasCompactSupport.of_support_subset_isCompact (K := tsupport η_b)
      (by rw [η_b.tsupport_eq]; exact isCompact_closedBall 0 _)
      fun y hy ↦ by by_contra hnot; exact hy (hβ_zero_out y hnot)
  refine ⟨β, hβ_cd, hβ_cpt, fun y hy ↦ ?_⟩
  have hyb : y ∈ Metric.ball (0 : E) C.b := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hη1 : η_b y = 1 := η_b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hy)
  dsimp only [β]
  rw [Set.indicator_of_mem hyb, hη1, mul_one]

/-- Commutator vector field `A(∇χ)` associated with an orthogonal collar chart `C` and cutoff
`χ` on `ℝ^{d+1}`. -/
@[expose] def collarCommVec
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    (χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) :=
  WithLp.toLp 2 (C.A x *ᵥ WithLp.ofLp (gradient χ x))

theorem collarCommVec_apply
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    (χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    collarCommVec C χ x = WithLp.toLp 2 (C.A x *ᵥ WithLp.ofLp (gradient χ x)) := rfl

/-- Divergence `div(A ∇χ)` of the commutator vector field `collarCommVec C χ`. -/
@[expose] def collarCommDiv
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    (χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) : ℝ :=
  ∑ i : Fin (finrank ℝ E + 1),
    fderiv ℝ (fun z ↦ collarCommVec C χ z i) x
      (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ i)

theorem collarCommDiv_apply
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    (χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    collarCommDiv C χ x =
      ∑ i : Fin (finrank ℝ E + 1),
        fderiv ℝ (fun z ↦ collarCommVec C χ z i) x
          (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ i) := rfl

/-- Smoothness and compact support of `collarCommVec C χ` and `collarCommDiv C χ`. -/
theorem collarComm_smooth
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ) :
    (∀ i, ContDiff ℝ ∞ (fun x ↦ collarCommVec C χ x i) ∧
      HasCompactSupport (fun x ↦ collarCommVec C χ x i)) ∧
    ContDiff ℝ ∞ (collarCommDiv C χ) ∧ HasCompactSupport (collarCommDiv C χ) ∧
    Continuous (collarCommVec C χ) ∧ HasCompactSupport (collarCommVec C χ) := by
  let D := EuclideanSpace ℝ (Fin (finrank ℝ E + 1))
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  have hgradχ_cd : ContDiff ℝ ∞ (gradient χ) :=
    (InnerProductSpace.toDual ℝ D).symm.contDiff.comp (hχ_cd.fderiv_right (by simp))
  have hgradχ_zero : ∀ x ∉ tsupport χ, gradient χ x = 0 := fun x hx ↦ by
    have hev : χ =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ χ x = 0 :=
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
    simp [gradient, hfd]
  have hW_coord : ∀ x i,
      collarCommVec C χ x i = ∑ j, C.A x i j * gradient χ x j := fun x i ↦ by
    simp [collarCommVec, Matrix.mulVec, dotProduct]
  have hW_cd : ∀ i, ContDiff ℝ ∞ (fun x ↦ collarCommVec C χ x i) := fun i ↦ by
    have hfun : (fun x ↦ collarCommVec C χ x i) = fun x ↦ ∑ j, C.A x i j * gradient χ x j :=
      funext fun x ↦ hW_coord x i
    rw [hfun]
    refine ContDiff.sum fun j _ ↦ (C.ha_cd i j).mul ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgradχ_cd
  have hW_cpt : ∀ i, HasCompactSupport (fun x ↦ collarCommVec C χ x i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact hχ_cpt fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [collarCommVec, hgradχ_zero x hnot])
  have hW_d_cd : ∀ i,
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i)) :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
      ((hW_cd i).fderiv_right (by simp))
  have hW_d_cpt :
      ∀ i, HasCompactSupport (fun x ↦ fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i)) :=
    fun i ↦ ((hW_cpt i).fderiv ℝ).comp_left (g := fun L : D →L[ℝ] ℝ ↦ L (b i)) rfl
  have hW_vec_cont : Continuous (collarCommVec C χ) :=
    ((EuclideanSpace.equiv (Fin (finrank ℝ E + 1)) ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun i ↦ hW_cd i)).continuous
  have hW_vec_cpt : HasCompactSupport (collarCommVec C χ) :=
    HasCompactSupport.of_support_subset_isCompact hχ_cpt fun x hx ↦ by
      by_contra hnot
      exact hx (by ext i; simp [collarCommVec, hgradχ_zero x hnot])
  have hdiv_cpt : HasCompactSupport (collarCommDiv C χ) := by
    have heq : collarCommDiv C χ = ∑ i : Fin (finrank ℝ E + 1),
        fun x ↦ fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i) := by
      ext x; simp [collarCommDiv, b]
    rw [heq]
    exact HasCompactSupport.finset_sum fun i _ ↦ hW_d_cpt i
  exact ⟨fun i ↦ ⟨hW_cd i, hW_cpt i⟩, ContDiff.sum fun i _ ↦ hW_d_cd i,
    hdiv_cpt, hW_vec_cont, hW_vec_cpt⟩

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Integrability of `PDE.matrixBilinearForm (C.A x) (∇v x) (∇u x)` on `halfSpaceD`. -/
private theorem integrable_matrixBilinearForm_collar
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    (u v : W1p volume (halfSpaceD (E := E)) 2) :
    Integrable (fun x ↦ PDE.matrixBilinearForm (C.A x) (W1p.gradient v x) (W1p.gradient u x))
      (volume.restrict (halfSpaceD (E := E) : Set _)) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ PDE.matrixBilinearForm (C.A x) (W1p.gradient v x) (W1p.gradient u x))
      (volume.restrict (halfSpaceD (E := E) : Set _)) := by
    have heq : (fun x ↦ PDE.matrixBilinearForm (C.A x) (W1p.gradient v x) (W1p.gradient u x)) =
        fun x ↦ ∑ i : Fin (finrank ℝ E + 1), ∑ j : Fin (finrank ℝ E + 1),
          C.A x i j * W1p.gradient v x i * W1p.gradient u x j := by
      funext x
      rw [PDE.matrixBilinearForm_apply]
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact (((C.ha_cd i j).continuous.aestronglyMeasurable).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))
  have hdom : Integrable (fun x ↦ C.Lam * (‖W1p.gradient v x‖ * ‖W1p.gradient u x‖))
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    (((Lp.memLp (W1p.gradient v)).norm).integrable_mul
      ((Lp.memLp (W1p.gradient u)).norm)).const_mul C.Lam
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (halfSpaceD (E := E)).isOpen.measurableSet] with x hx
  rw [PDE.matrixBilinearForm_apply, Real.norm_eq_abs, ← mul_assoc]
  exact C.ha.upper_bound hx (W1p.gradient v x) (W1p.gradient u x)

/-- Integration-by-parts step of the collar commutator identity for a test function `φ_v`. -/
private theorem collar_commutator_ibp_testFun
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_bdry : ∀ y : E, fderiv ℝ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
      (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0) = 0)
    (u : W1p volume (halfSpaceD (E := E)) 2)
    (φ_v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ)) :
    (∫ x in (halfSpaceD (E := E) : Set _),
        (W1p.value u x * ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ -
          φ_v x * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ)) =
      ∫ x in (halfSpaceD (E := E) : Set _),
        (- collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) * φ_v x := by
  let D := EuclideanSpace ℝ (Fin (finrank ℝ E + 1))
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  have hsm := collarComm_smooth C hχ_cd hχ_cpt
  have hW_cd : ∀ i, ContDiff ℝ ∞ (fun x ↦ collarCommVec C χ x i) := fun i ↦ (hsm.1 i).1
  have hW_cpt : ∀ i, HasCompactSupport (fun x ↦ collarCommVec C χ x i) := fun i ↦ (hsm.1 i).2
  have hdiv_cd : ContDiff ℝ ∞ (collarCommDiv C χ) := hsm.2.1
  have hdiv_cpt : HasCompactSupport (collarCommDiv C χ) := hsm.2.2.1
  have hW_vec_cont : Continuous (collarCommVec C χ) := hsm.2.2.2.1
  have hW_vec_cpt : HasCompactSupport (collarCommVec C χ) := hsm.2.2.2.2
  have hW_d_cd : ∀ i,
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i)) :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
      ((hW_cd i).fderiv_right (by simp))
  have hW_d_cpt :
      ∀ i, HasCompactSupport (fun x ↦ fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i)) :=
    fun i ↦ ((hW_cpt i).fderiv ℝ).comp_left (g := fun L : D →L[ℝ] ℝ ↦ L (b i)) rfl
  have hW_bdry0 : ∀ y : E, collarCommVec C χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 = 0 :=
    fun y ↦ by
      let p := eSplit (WithLp.toLp 2 ((0 : ℝ), y))
      have hcoord : collarCommVec C χ p 0 = ∑ j, C.A p 0 j * gradient χ p j := by
        simp [collarCommVec, Matrix.mulVec, dotProduct]
      have hsum : (∑ j : Fin (finrank ℝ E + 1), C.A p 0 j * gradient χ p j) =
          gradient χ p 0 := by
        calc ∑ j, C.A p 0 j * gradient χ p j
            = ∑ j, (if j = 0 then (1 : ℝ) else 0) * gradient χ p j :=
                Finset.sum_congr rfl fun j _ ↦ by rw [C.ha_bdry y j]
          _ = gradient χ p 0 := by simp
      have h0 : gradient χ p 0 = ⟪gradient χ p, b 0⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [b, EuclideanSpace.basisFun_apply]
      rw [hcoord, hsum, h0, inner_gradient_left]
      exact hχ_bdry y
  have hibp_i : ∀ i : Fin (finrank ℝ E + 1),
      ∫ x in (halfSpaceD (E := E) : Set _),
        ((fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i) * φ_v x +
          collarCommVec C χ x i * ⟪gradient φ_v x, b i⟫_ℝ) * W1p.value u x +
          (collarCommVec C χ x i * φ_v x) * ⟪b i, W1p.gradient u x⟫_ℝ) = 0 := fun i ↦ by
    have hprod_cd : ContDiff ℝ 1 (fun x ↦ collarCommVec C χ x i * φ_v x) :=
      ((hW_cd i).mul φ_v.contDiff).of_le (by simp)
    have hprod_cpt : HasCompactSupport (fun x ↦ collarCommVec C χ x i * φ_v x) :=
      (hW_cpt i).mul_right
    have hibp := setIntegral_fderiv_mul_value_add_mul_inner_gradient_halfSpaceD u
      (fun x ↦ collarCommVec C χ x i * φ_v x) hprod_cd hprod_cpt (b i)
    have hbdry0 : (b i) 0 * ∫ y : E, halfSpaceTraceD u y *
        (collarCommVec C χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) i *
          φ_v (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))) = 0 := by
      by_cases hi : i = 0
      · subst hi
        have h0 : (∫ y : E, halfSpaceTraceD u y *
            (collarCommVec C χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 *
              φ_v (eSplit (WithLp.toLp 2 ((0 : ℝ), y))))) = 0 := by
          simp_rw [hW_bdry0, zero_mul, mul_zero, integral_zero]
        rw [h0, mul_zero]
      · have hbi0 : (b i) 0 = 0 := by simp [b, EuclideanSpace.basisFun_apply, Ne.symm hi]
        rw [hbi0, zero_mul]
    rw [hbdry0, neg_zero] at hibp
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hibp
    have hfd : fderiv ℝ (fun z ↦ collarCommVec C χ z i * φ_v z) x (b i) =
        fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i) * φ_v x +
          collarCommVec C χ x i * ⟪gradient φ_v x, b i⟫_ℝ := by
      have h1 := ((hW_cd i).differentiable (by simp) x).hasFDerivAt.fun_mul
        (φ_v.contDiff.differentiable (by simp) x).hasFDerivAt
      rw [h1.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_left]
      ring
    rw [hfd]
  have hint_term : ∀ (f : D → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E) : Set _)),
      Integrable (fun x ↦ f x * g x) (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    fun f hf_cd hf_cpt g ↦
      ((hf_cd.continuous.memLp_of_hasCompactSupport (p := 2) hf_cpt).restrict
        (halfSpaceD (E := E) : Set _)).integrable_mul (Lp.memLp g)
  have hint_i : ∀ i : Fin (finrank ℝ E + 1),
      Integrable (fun x ↦ (fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i) * φ_v x +
          collarCommVec C χ x i * ⟪gradient φ_v x, b i⟫_ℝ) * W1p.value u x +
          (collarCommVec C χ x i * φ_v x) * ⟪b i, W1p.gradient u x⟫_ℝ)
        (volume.restrict (halfSpaceD (E := E) : Set _)) := fun i ↦ by
    have hgradv_cd : ContDiff ℝ ∞ (gradient φ_v) :=
      (InnerProductSpace.toDual ℝ D).symm.contDiff.comp (φ_v.contDiff.fderiv_right (by simp))
    have h1 := hint_term (fun x ↦ fderiv ℝ (fun z ↦ collarCommVec C χ z i) x (b i) * φ_v x +
        collarCommVec C χ x i * ⟪gradient φ_v x, b i⟫_ℝ)
      (((hW_d_cd i).mul φ_v.contDiff).add
        ((hW_cd i).mul (hgradv_cd.inner ℝ contDiff_const)))
      (((hW_d_cpt i).mul_right).add ((hW_cpt i).mul_right)) (W1p.value u)
    have h2 : Integrable (fun x ↦ (collarCommVec C χ x i * φ_v x) * ⟪b i, W1p.gradient u x⟫_ℝ)
        (volume.restrict (halfSpaceD (E := E) : Set _)) := by
      have hm1 : MemLp (fun x ↦ collarCommVec C χ x i * φ_v x) 2
          (volume.restrict (halfSpaceD (E := E) : Set _)) :=
        (((hW_cd i).mul φ_v.contDiff).continuous.memLp_of_hasCompactSupport
          ((hW_cpt i).mul_right)).restrict _
      have hm2 : MemLp (fun x ↦ ⟪b i, W1p.gradient u x⟫_ℝ) 2
          (volume.restrict (halfSpaceD (E := E) : Set _)) :=
        ((Lp.memLp (W1p.gradient u)).norm).mono'
          (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable _))
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
            simpa [hbi] using abs_real_inner_le_norm (b i) (W1p.gradient u x))
      exact hm1.integrable_mul hm2
    exact h1.add h2
  have hsum_ibp : (∫ x in (halfSpaceD (E := E) : Set _),
      (collarCommDiv C χ x * φ_v x * W1p.value u x +
        ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ * W1p.value u x +
        φ_v x * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ)) = 0 := by
    have htot := (integral_finsetSum Finset.univ fun i _ ↦ hint_i i).trans
      (Finset.sum_eq_zero fun i _ ↦ hibp_i i)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans htot
    have hsum1 : ∑ i : Fin (finrank ℝ E + 1),
        collarCommVec C χ x i * ⟪gradient φ_v x, b i⟫_ℝ =
        ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show b i = EuclideanSpace.single i (1 : ℝ) by simp [b, EuclideanSpace.basisFun_apply],
        EuclideanSpace.inner_single_right]
      simp [mul_comm]
    have hsum2 : ∑ i : Fin (finrank ℝ E + 1),
        collarCommVec C χ x i * ⟪b i, W1p.gradient u x⟫_ℝ =
        ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, mul_comm]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, mul_assoc]
    have h2 : (∑ i : Fin (finrank ℝ E + 1),
          collarCommVec C χ x i * (⟪gradient φ_v x, b i⟫_ℝ * W1p.value u x)) =
        ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ * W1p.value u x := by
      rw [← hsum1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : (∑ i : Fin (finrank ℝ E + 1),
          collarCommVec C χ x i * (φ_v x * ⟪b i, W1p.gradient u x⟫_ℝ)) =
        φ_v x * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ := by
      rw [← hsum2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2, h3, collarCommDiv_apply]
  have hint_diff : Integrable (fun x ↦ W1p.value u x * ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ -
      φ_v x * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ)
      (volume.restrict (halfSpaceD (E := E) : Set _)) := by
    have hgradv_cd : ContDiff ℝ ∞ (gradient φ_v) :=
      (InnerProductSpace.toDual ℝ D).symm.contDiff.comp (φ_v.contDiff.fderiv_right (by simp))
    have hW_vec_cd : ContDiff ℝ ∞ (collarCommVec C χ) :=
      (EuclideanSpace.equiv (Fin (finrank ℝ E + 1)) ℝ).symm.contDiff.comp
        (contDiff_pi.2 fun i ↦ hW_cd i)
    have hm1 : Integrable (fun x ↦ ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ * W1p.value u x)
        (volume.restrict (halfSpaceD (E := E) : Set _)) :=
      hint_term (fun x ↦ ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ)
        (hW_vec_cd.inner ℝ hgradv_cd)
        (HasCompactSupport.of_support_subset_isCompact hW_vec_cpt fun x hx ↦ by
          by_contra hnot
          exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left]))
        (W1p.value u)
    have hm2 : Integrable (fun x ↦ φ_v x * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ)
        (volume.restrict (halfSpaceD (E := E) : Set _)) := by
      have ha : MemLp (fun x ↦ φ_v x • collarCommVec C χ x) 2
          (volume.restrict (halfSpaceD (E := E) : Set _)) :=
        ((φ_v.continuous.smul hW_vec_cont).memLp_of_hasCompactSupport
          (hW_vec_cpt.smul_left)).restrict _
      exact (ha.norm.integrable_mul (Lp.memLp (W1p.gradient u)).norm).mono'
        (φ_v.continuous.aestronglyMeasurable.mul
          (hW_vec_cont.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _)))
        (Filter.Eventually.of_forall fun x ↦ by
          rw [← real_inner_smul_left, Real.norm_eq_abs]
          exact abs_real_inner_le_norm _ _)
    exact (hm1.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)).sub hm2
  have hF_mem :
      MemLp (fun x ↦ - collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) 2
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    (memLp_mul_of_hasCompactSupport hdiv_cd.neg.continuous hdiv_cpt.neg (W1p.value u)).sub
      ((memLp_inner_of_hasCompactSupport hW_vec_cont hW_vec_cpt (W1p.gradient u)).const_mul 2)
  have hint_rhs : Integrable (fun x ↦
      (- collarCommDiv C χ x * W1p.value u x -
        2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) * φ_v x)
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    hF_mem.integrable_mul ((φ_v.continuous.memLp_of_hasCompactSupport (p := 2)
      φ_v.hasCompactSupport).restrict _)
  have hsub0 : (∫ x in (halfSpaceD (E := E) : Set _),
        (W1p.value u x * ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ -
          φ_v x * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ)) -
      (∫ x in (halfSpaceD (E := E) : Set _),
        (- collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) * φ_v x) = 0 := by
    rw [← integral_sub hint_diff hint_rhs]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)).trans hsum_ibp
  exact sub_eq_zero.1 hsub0

/-- Test-function case of `collar_energy_commutator`. -/
private theorem collar_energy_commutator_testFun
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {Mχ : ℝ} (hMχ0 : 0 ≤ Mχ)
    (hχ_bd : ∀ y, |χ y| ≤ Mχ) (hχ_grad : ∀ y, ‖∇ χ y‖ ≤ Mχ)
    (hχ_bdry : ∀ y : E, fderiv ℝ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
      (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0) = 0)
    (u : W1p volume (halfSpaceD (E := E)) 2)
    (φ_v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ)) :
    let v := W1p.restrictL (le_top (a := halfSpaceD (E := E)))
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ_v)
    PDE.energyFormH1 C.A 0 0
        (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) u) v =
      PDE.energyFormH1 C.A 0 0 u
        (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) v) +
      ∫ x in (halfSpaceD (E := E) : Set _),
        (- collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) * W1p.value v x := by
  intro v
  let D := EuclideanSpace ℝ (Fin (finrank ℝ E + 1))
  let u_χ := W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) u
  let v_χ := W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) v
  rw [PDE.energyFormH1_zero_zero_eq_setIntegral, PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hv_val : (W1p.value v : D → ℝ) =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
      φ_v :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (le_top (a := halfSpaceD (E := E))) φ_v
  have hv_grad : (W1p.gradient v : D → D) =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
      gradient φ_v := by
    refine (W1p.gradient_restrictL_ae (le_top (a := halfSpaceD (E := E))) _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ_v).filter_mono
      (ae_mono (Measure.restrict_mono (le_top : halfSpaceD (E := E) ≤ ⊤) le_rfl))
  have hdiff : (∫ x in (halfSpaceD (E := E) : Set _),
        PDE.matrixBilinearForm (C.A x) (W1p.gradient v x) (W1p.gradient u_χ x)) -
      (∫ x in (halfSpaceD (E := E) : Set _),
        PDE.matrixBilinearForm (C.A x) (W1p.gradient v_χ x) (W1p.gradient u x)) =
      ∫ x in (halfSpaceD (E := E) : Set _),
        (W1p.value u x * ⟪collarCommVec C χ x, gradient φ_v x⟫_ℝ -
          φ_v x * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) := by
    rw [← integral_sub (integrable_matrixBilinearForm_collar C u_χ v)
      (integrable_matrixBilinearForm_collar C u v_χ)]
    refine integral_congr_ae ?_
    have hbilin : ∀ (B : D →L[ℝ] D →L[ℝ] ℝ) (a b₁ b₂ : ℝ) (x₁ y₁ y₂ : D),
        B x₁ (a • y₁ + b₁ • y₂) - B (a • x₁ + b₂ • y₂) y₁ =
          b₁ * B x₁ y₂ - b₂ * B y₂ y₁ := fun B a b₁ b₂ x₁ y₁ y₂ ↦ by
      simp
    filter_upwards [W1p.gradient_contDiffSMul_ae hχ_cd hMχ0 (fun x _ ↦ hχ_bd x)
        (fun x _ ↦ hχ_grad x) u,
      W1p.gradient_contDiffSMul_ae hχ_cd hMχ0 (fun x _ ↦ hχ_bd x)
        (fun x _ ↦ hχ_grad x) v, hv_val, hv_grad] with x hgu hgv hv1 hv2
    have hsym : ∀ ξ η : D,
        PDE.matrixBilinearForm (C.A x) ξ η =
          PDE.matrixBilinearForm (C.A x) η ξ := fun ξ η ↦ by
      rw [PDE.matrixBilinearForm_apply, PDE.matrixBilinearForm_apply,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, C.ha_symm x, dotProduct_comm]
    have hW_in : ∀ ξ : D,
        PDE.matrixBilinearForm (C.A x) ξ (gradient χ x) = ⟪collarCommVec C χ x, ξ⟫_ℝ :=
      fun ξ ↦ by
        rw [PDE.matrixBilinearForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [collarCommVec, dotProduct]
    change PDE.matrixBilinearForm (C.A x) (W1p.gradient v x) (W1p.gradient u_χ x) -
        PDE.matrixBilinearForm (C.A x) (W1p.gradient v_χ x) (W1p.gradient u x) = _
    rw [hgu, hgv, hbilin, hsym (gradient χ x) (W1p.gradient u x), hW_in, hW_in, hv1, hv2]
  have hibp := collar_commutator_ibp_testFun C hχ_cd hχ_cpt hχ_bdry u φ_v
  have hcongr_v : (∫ x in (halfSpaceD (E := E) : Set _),
        (- collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) * φ_v x) =
      ∫ x in (halfSpaceD (E := E) : Set _),
        (- collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) * W1p.value v x := by
    refine integral_congr_ae ?_
    filter_upwards [hv_val] with x hx
    rw [hx]
  have hadd : ∀ a b c d : ℝ, a - b = c → c = d → a = b + d :=
    fun _ _ _ _ h1 h2 ↦ by linarith
  exact hadd _ _ _ _ hdiff (hibp.trans hcongr_v)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Bounded coefficient `MemLp` witness for `C.A` on `halfSpaceD`. -/
private theorem collar_energyIntegrand_memLp
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀) :
    MemLp (fun x ↦ PDE.energyIntegrand (C.A x) 0 0) ⊤
      (volume.restrict (halfSpaceD (E := E) : Set _)) := by
  have hmeas_A : AEStronglyMeasurable C.A (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    (PDE.continuousOn_of_continuousOn_matrixBilinearForm C.hK.continuousOn).aestronglyMeasurable
      (halfSpaceD (E := E)).isOpen.measurableSet
  exact PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) C.ha.upper_nonneg hmeas_A
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx ↦ C.ha.upper_bound hx) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Commutator identity for `C.A` and a smooth cutoff `χ` with vanishing normal derivative
on `{0} × E`:
`energyFormH1 C.A 0 0 (χ • u) v = energyFormH1 C.A 0 0 u (χ • v) +
  ∫_{halfSpaceD} (- collarCommDiv C χ * u - 2 ⟪collarCommVec C χ, ∇u⟫) * v`. -/
theorem collar_energy_commutator
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {Mχ : ℝ} (hMχ0 : 0 ≤ Mχ)
    (hχ_bd : ∀ y, |χ y| ≤ Mχ) (hχ_grad : ∀ y, ‖∇ χ y‖ ≤ Mχ)
    (hχ_bdry : ∀ y : E, fderiv ℝ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
      (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0) = 0)
    (u : W1p volume (halfSpaceD (E := E)) 2) :
    ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 C.A 0 0
          (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) u) v =
        PDE.energyFormH1 C.A 0 0 u
          (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) v) +
        ∫ x in (halfSpaceD (E := E) : Set _),
          (- collarCommDiv C χ x * W1p.value u x -
            2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) *
            W1p.value v x := by
  have hsm := collarComm_smooth C hχ_cd hχ_cpt
  have hF_mem :
      MemLp (fun x ↦ - collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) 2
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    (memLp_mul_of_hasCompactSupport hsm.2.1.neg.continuous hsm.2.2.1.neg (W1p.value u)).sub
      ((memLp_inner_of_hasCompactSupport hsm.2.2.2.1 hsm.2.2.2.2 (W1p.gradient u)).const_mul 2)
  have hF_ex : ∃ F_c : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E) : Set _)),
      (F_c : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
      fun x ↦ - collarCommDiv C χ x * W1p.value u x -
        2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ :=
    ⟨hF_mem.toLp _, hF_mem.coeFn_toLp⟩
  refine hF_ex.elim fun F_c hFc_ae ↦ ?_
  have hcoeff := collar_energyIntegrand_memLp C
  have hinner : ∀ a b : ℝ, a * b = ⟪a, b⟫_ℝ := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hRHS_inner : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∫ x in (halfSpaceD (E := E) : Set _),
        (- collarCommDiv C χ x * W1p.value u x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u x⟫_ℝ) * W1p.value v x) =
        ⟪F_c, W1p.value v⟫_ℝ := fun v ↦ by
    refine (integral_congr_ae ?_).trans (L2.inner_def F_c (W1p.value v)).symm
    filter_upwards [hFc_ae] with x hx
    exact (congrArg (· * W1p.value v x) hx.symm).trans (hinner _ _)
  have hMχ_eq : ∀ w : W1p volume (halfSpaceD (E := E)) 2,
      W1p.contDiffSMulL (mu := volume) (Omega := halfSpaceD (E := E)) (p := 2)
          χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) w =
        W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) w :=
    fun w ↦ W1p.contDiffSMulL_apply hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) w
  have hcontL : Continuous (fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
      PDE.energyFormH1L hcoeff
        (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) u) v) :=
    (PDE.energyFormH1L hcoeff _).continuous
  have hcontR : Continuous (fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
      PDE.energyFormH1L hcoeff u
        (W1p.contDiffSMulL (mu := volume) (Omega := halfSpaceD (E := E)) (p := 2)
          χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) v) +
        ⟪F_c, W1p.value v⟫_ℝ) := by
    have hval_c : Continuous
        (fun v : W1p volume (halfSpaceD (E := E)) 2 ↦ ⟪F_c, W1p.value v⟫_ℝ) := by
      have h1 := (continuous_const : Continuous
          fun _ : W1p volume (halfSpaceD (E := E)) 2 ↦ F_c).inner (𝕜 := ℝ)
        (W1p.valueL (mu := volume) (Omega := halfSpaceD (E := E)) (p := 2)).continuous
      simpa only [W1p.valueL_apply] using h1
    exact ((PDE.energyFormH1L hcoeff u).continuous.comp
      (W1p.contDiffSMulL (mu := volume) (Omega := halfSpaceD (E := E)) (p := 2)
        χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x)).continuous).add hval_c
  have heq := (denseRange_restrictL_ofTestFunction_halfSpaceD (E := E)).equalizer hcontL hcontR
    (funext fun φ_v ↦ by
      have htf := collar_energy_commutator_testFun C hχ_cd hχ_cpt hMχ0 hχ_bd hχ_grad hχ_bdry u φ_v
      change PDE.energyFormH1L hcoeff _ _ = PDE.energyFormH1L hcoeff u _ + _
      refine (PDE.energyFormH1L_apply hcoeff _ _).trans (htf.trans ?_)
      refine congrArg₂ (· + ·) ?_ (hRHS_inner _)
      exact (congrArg (PDE.energyFormH1 C.A 0 0 u) (hMχ_eq _).symm).trans
        (PDE.energyFormH1L_apply hcoeff u _).symm)
  intro v
  have hv := congrFun heq v
  exact (PDE.energyFormH1L_apply hcoeff _ v).symm.trans
    (hv.trans (congrArg₂ (· + ·)
      ((PDE.energyFormH1L_apply hcoeff u _).trans
        (congrArg (PDE.energyFormH1 C.A 0 0 u) (hMχ_eq v)))
      (hRHS_inner v).symm))

/-- Trace term identification for `collar_localized_robin_pde`. -/
private theorem collar_localized_trace_eq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {r₂ : ℝ} {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    {β : E → ℝ} (hβ_on : ∀ y : E, ‖y‖ ≤ r₂ → β y = σ * √(1 + ‖gradient C.φ y‖ ^ 2))
    {u₀ w : W1p volume Ω₀ 2} {u_tr : E → ℝ} {t₀ v_tr : E → ℝ}
    (htr_pb : (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀ x *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded w x
        ∂μHE[finrank ℝ E]) =
      ∫ y : E, χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) *
        √(1 + ‖gradient C.φ y‖ ^ 2) * t₀ y * v_tr y)
    (hucut_tr : u_tr =ᵐ[volume] fun y ↦ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * t₀ y) :
    σ * (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀ x *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded w x
        ∂μHE[finrank ℝ E]) =
      ∫ y : E, β y * u_tr y * v_tr y := by
  have hmul_swap : ∀ a b c d e : ℝ, a * (b * c * d * e) = (a * c) * (b * d) * e :=
    fun _ _ _ _ _ ↦ by ring
  have hmul_z : ∀ a c d e f : ℝ, a * (0 * c * d * e) = f * (0 * d) * e :=
    fun _ _ _ _ _ ↦ by ring
  refine (congrArg (σ * ·) htr_pb).trans ((integral_const_mul σ _).symm.trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [hucut_tr] with y hy
  by_cases hyr : ‖y‖ ≤ r₂
  · rw [hy, hβ_on y hyr]
    exact hmul_swap _ _ _ _ _
  · have hnot : eSplit (WithLp.toLp 2 ((0 : ℝ), y)) ∉ tsupport χ := fun hm ↦ by
      have ⟨_, h2⟩ := hχ_tsupp hm
      rw [eSplit.symm_apply_apply] at h2
      exact hyr h2
    have hχ0 : χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) = 0 :=
      image_eq_zero_of_notMem_tsupport hnot
    rw [hy, hχ0]
    exact hmul_z _ _ _ _ _

omit [MeasurableSpace E] [BorelSpace E] in
/-- Right-hand side integral combination for `collar_localized_robin_pde`. -/
private theorem collar_localized_rhs_combine
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (Λ : ℝ) (TF u_cut v : W1p volume (halfSpaceD (E := E)) 2) :
    (∫ x in (halfSpaceD (E := E) : Set _),
        C.jacExt x * W1p.value TF x * (χ x * W1p.value v x)) -
      Λ * (∫ x in (halfSpaceD (E := E) : Set _),
        C.jacExt x * W1p.value u_cut x * (χ x * W1p.value v x)) +
      (∫ x in (halfSpaceD (E := E) : Set _),
        (- collarCommDiv C χ x * W1p.value u_cut x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u_cut x⟫_ℝ) * W1p.value v x) =
      ∫ x in (halfSpaceD (E := E) : Set _),
        ((C.jacExt x * χ x) * W1p.value TF x -
          (Λ * C.jacExt x * χ x + collarCommDiv C χ x) * W1p.value u_cut x -
          2 * ⟪collarCommVec C χ x, W1p.gradient u_cut x⟫_ℝ) * W1p.value v x := by
  have hsm := collarComm_smooth C hχ_cd hχ_cpt
  have hint1 : Integrable (fun x ↦ C.jacExt x * W1p.value TF x * (χ x * W1p.value v x))
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    ((memLp_mul_of_hasCompactSupport (C.hjac_cd.mul hχ_cd).continuous (C.hjac_cpt.mul_right)
      (W1p.value TF)).integrable_mul (Lp.memLp (W1p.value v))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint2 : Integrable (fun x ↦
      Λ * (C.jacExt x * W1p.value u_cut x * (χ x * W1p.value v x)))
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    (((memLp_mul_of_hasCompactSupport (C.hjac_cd.mul hχ_cd).continuous (C.hjac_cpt.mul_right)
      (W1p.value u_cut)).integrable_mul (Lp.memLp (W1p.value v))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)).const_mul _
  have hint3 : Integrable (fun x ↦
      (- collarCommDiv C χ x * W1p.value u_cut x -
        2 * ⟪collarCommVec C χ x, W1p.gradient u_cut x⟫_ℝ) * W1p.value v x)
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    ((memLp_mul_of_hasCompactSupport hsm.2.1.neg.continuous hsm.2.2.1.neg (W1p.value u_cut)).sub
      ((memLp_inner_of_hasCompactSupport hsm.2.2.2.1 hsm.2.2.2.2
        (W1p.gradient u_cut)).const_mul 2)).integrable_mul (Lp.memLp (W1p.value v))
  have hint12 : Integrable (fun x ↦
      C.jacExt x * W1p.value TF x * (χ x * W1p.value v x) -
        Λ * (C.jacExt x * W1p.value u_cut x * (χ x * W1p.value v x)))
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    hint1.sub hint2
  rw [← integral_const_mul, ← integral_sub hint1 hint2,
    ← integral_add hint12 hint3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Localized shifted Robin weak PDE on `halfSpaceD` for `χ • u_cut` with arbitrary zero-order
shift `Λ`. -/
theorem collar_localized_robin_pde
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (Λ σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ w : W1p volume Ω₀ 2,
      robinBilinearForm hΩ₀ h.isBounded Λ σ u₀ w = ⟪W1p.value F_dom, W1p.value w⟫_ℝ)
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {r₂ r_cut r_cut₂ : ℝ} (hr₂_pos : 0 < r₂)
    (hr₂_cut : r₂ < r_cut) (hrcut : r_cut < C.δ) (hrcut₂ : r_cut₂ < C.δ)
    {χ η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {Mχ : ℝ} (hMχ0 : 0 ≤ Mχ)
    (hχ_bd : ∀ y, |χ y| ≤ Mχ) (hχ_grad : ∀ y, ‖∇ χ y‖ ≤ Mχ)
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    (hχ_bdry : ∀ y : E, fderiv ℝ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
      (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0) = 0)
    (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_one : ∀ z ∈ normalCylinder (E := E) r_cut r_cut, η (eSplit z) = 1)
    (hη_tsupp : tsupport η ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r_cut₂ ∧ ‖z.snd‖ ≤ r_cut₂})
    {T : W1p volume Ω₀ 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2}
    (hT : ∀ u : W1p volume Ω₀ 2,
      (∀ᵐ x ∂volume.restrict
          (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
            (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
            halfSpaceD (E := E) : Opens _) : Set _)),
        W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))) ∧
      (∀ᵐ x ∂volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)),
        W1p.value (T u) x = 0))
    {E_Ω : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume Ω₀ 2}
    (hE : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.value (E_Ω v) x =
          χ (eSplit (C.invMap x)) * W1p.value v (eSplit (C.invMap x))) ∧
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.gradient (E_Ω v) x =
          (fderiv ℝ C.invMap x).adjoint (eSplit.symm (W1p.gradient
            (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v)
            (eSplit (C.invMap x))))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.value (E_Ω v) x = 0) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.gradient (E_Ω v) x = 0))
    {β : E → ℝ}
    (hβ_on : ∀ y : E, ‖y‖ ≤ r₂ → β y = σ * √(1 + ‖gradient C.φ y‖ ^ 2))
    {u_cut : W1p volume (halfSpaceD (E := E)) 2}
    (hucut_eq : ∀ᵐ x ∂volume.restrict
        (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder r_cut r_cut,
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.value u_cut x = W1p.value u₀ (C.Φ (eSplit.symm x)))
    (hucut_tr : (halfSpaceTraceD
        (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) u_cut) :
        E → ℝ) =ᵐ[volume]
      fun y ↦ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * halfSpaceTraceD (T u₀) y) :
    ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 C.A 0 0
          (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) u_cut) v -
        ∫ y : E, β y *
          halfSpaceTraceD
            (W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχ_bd x) (fun x _ ↦ hχ_grad x) u_cut) y *
          halfSpaceTraceD v y =
        ∫ x in (halfSpaceD (E := E) : Set _),
          ((C.jacExt x * χ x) * W1p.value (T F_dom) x -
            (Λ * C.jacExt x * χ x + collarCommDiv C χ x) *
              W1p.value u_cut x -
            2 * ⟪collarCommVec C χ x, W1p.gradient u_cut x⟫_ℝ) * W1p.value v x := by
  intro v
  have hcomm_v := collar_energy_commutator C hχ_cd hχ_cpt hMχ0 hχ_bd hχ_grad hχ_bdry u_cut v
  have hE_val : ∀ w : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.value (E_Ω w) x = χ (eSplit (C.invMap x)) * W1p.value w (eSplit (C.invMap x))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.value (E_Ω w) x = 0) := fun w ↦ ⟨(hE w).1, (hE w).2.2.1⟩
  have hE_grad : ∀ w : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.gradient (E_Ω w) x =
          (fderiv ℝ C.invMap x).adjoint (eSplit.symm (W1p.gradient
            (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) w)
            (eSplit (C.invMap x))))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.gradient (E_Ω w) x = 0) := fun w ↦ ⟨(hE w).2.1, (hE w).2.2.2⟩
  have hdir := collar_dirichlet_pullback C hr₂_cut hrcut hχ_cd hMχ0 hχ_bd hχ_grad hχ_tsupp
    hE_grad hucut_eq v
  have hTF_eq : ∀ᵐ x ∂volume.restrict
      (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder r_cut r_cut,
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.value (T F_dom) x = W1p.value F_dom (C.Φ (eSplit.symm x)) := by
    have hle : (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder r_cut r_cut,
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) : Opens _) ≤
        ⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) := by
      intro x ⟨hx1, hx2⟩
      have hm := mem_normalCylinder.1 hx1
      exact ⟨mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩, hx2⟩
    filter_upwards [(hT F_dom).1.filter_mono (ae_mono (Measure.restrict_mono hle le_rfl)),
      ae_restrict_mem (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder r_cut r_cut,
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E)).isOpen.measurableSet] with x hx ⟨hxc, _⟩
    have hη1 : η x = 1 := by
      simpa only [eSplit.apply_symm_apply] using hη_one (eSplit.symm x) hxc
    rw [hx, hη1, one_mul]
  have hval_F := collar_value_pullback C hr₂_cut hrcut hχ_tsupp hE_val hTF_eq v
  have hval_u := collar_value_pullback C hr₂_cut hrcut hχ_tsupp hE_val hucut_eq v
  have htr_pb := collar_trace_pullback h hΩ₀ C hr₂_cut hrcut hrcut₂ hχ_cd hχ_cpt hχ_tsupp
    hη_cd hη_cpt hη_one hη_tsupp hT hE_val u₀ v
  have htr_eq := collar_localized_trace_eq h hΩ₀ σ C hχ_tsupp hβ_on htr_pb hucut_tr
  have hweak := (robinBilinearForm_eq_integral hΩ₀ h.isBounded Λ σ u₀ (E_Ω v)).symm.trans
    ((hu₀ (E_Ω v)).trans (L2.inner_def (W1p.value F_dom) (W1p.value (E_Ω v))))
  have hinner_real : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_F : (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.value F_dom x, W1p.value (E_Ω v) x⟫_ℝ) =
      ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), W1p.value F_dom x * W1p.value (E_Ω v) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ hinner_real _ _)
  have hweak' := ((congrArg₂ (· - ·)
      (congrArg₂ (· + ·) hdir (congrArg (Λ * ·) hval_u))
      htr_eq).symm.trans hweak).trans (hinner_F.trans hval_F)
  have hcomb := collar_localized_rhs_combine C hχ_cd hχ_cpt Λ (T F_dom) u_cut v
  have hlin : ∀ e1 e2 t f u c rhs : ℝ,
      e1 = e2 + c → e2 + u - t = f → f - u + c = rhs → e1 - t = rhs :=
    fun _ _ _ _ _ _ _ h1 h2 h3 ↦ by linarith
  exact hlin _ _ _ _ _ _ _ hcomm_v hweak' hcomb

end CollarCommutator

end PaperLib
