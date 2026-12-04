/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveHomogeneous.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Subhomogeneous Functions, Strong Subhomogeneity, and Weighted Power Series

This module develops subhomogeneity and strong subhomogeneity of order `l : ℕ` with respect to
contracting one-parameter operator groups `r ^ E := E.rpowEnd r` (`r > 0`) on real normed spaces,
following `PaperLib.Analysis.PositiveHomogeneous.Basic`.

Given an open neighborhood `U` of `0` in a real normed space `V` and a contracting-group generator
`E : V →L[ℝ] V`, a function `P : V → F` into a real normed space `F` (covering `F = ℝ` and
`F = ℂ`) is:
* **subhomogeneous** on `U` with respect to `E` (`IsSubhomogeneousOn U E P`) if `P` is continuous
  on `U` and `‖P (E.rpowEnd t ξ)‖ = o(t)` as `t → 0+` uniformly for `ξ` in compact subsets of `V`;
* **strongly subhomogeneous of order `l`** on `U` with respect to `E`
  (`IsStronglySubhomogeneousOn l U E P`) if `P` is `C^l` on `U` and
  `‖t ^ k • iteratedDeriv k (fun s ↦ P (E.rpowEnd s ξ)) t‖ = o(t)` as `t → 0+` uniformly on
  compact sets for every `k ≤ l`.

We establish:
* closure properties (`mono_open`, `add`, `neg`, `sub`, `smul`, `norm`, `ofReal`), vanishing at `0`
  (`map_zero`), creation from little-o decay (`IsSubhomogeneousOn.of_isLittleO`), and `κ⁻¹`-rescaled
  radial bounds (`IsSubhomogeneousOn.rpow_norm_le`);
* in finite dimensions, the three-way characterization `isLittleO_tfae_isSubhomogeneousOn` and
  equivalences (`isLittleO_iff_isSubhomogeneousOn`, `isLittleO_iff_forall_isSubhomogeneousOn`,
  `isLittleO_iff_exists_isSubhomogeneousOn`) identifying subhomogeneity with `Q =o[𝓝 0] P` for a
  positive homogeneous function `P`;
* derivative extraction lemmas (`IsStronglySubhomogeneousOn.deriv_norm_le`,
  `IsStronglySubhomogeneousOn.iteratedDeriv_two_norm_le`) and the `κ⁻¹`-rescaled chain rule and
  bounds (`deriv_rpowEnd_apply_eq_smul_inv_smul`, `IsStronglySubhomogeneousOn.deriv_rpow_norm_le`);
* the weighted multivariate power-series criterion
  (`isStronglySubhomogeneousOn_of_weightedPowerSeries`,
  `forall_isStronglySubhomogeneousOn_of_weightedPowerSeries`, and
  `forall_isStronglySubhomogeneousOn_of_weightedPowerSeries_open`) on `EuclideanSpace ℝ (Fin d)`;
* concrete positive and negative witnesses (`isStronglySubhomogeneousOn_pow_three`,
  `isStronglySubhomogeneousOn_pow_four_add_pow_five`,
  `isStronglySubhomogeneousOn_exp_pow_three_sub_one`, `not_isSubhomogeneousOn_sq`, and
  `not_isSubhomogeneousOn_pow_four_add_pow_four`).

## Main declarations

* `ContinuousLinearMap.IsSubhomogeneousOn`, `ContinuousLinearMap.isSubhomogeneousOn_def`,
  `ContinuousLinearMap.isSubhomogeneousOn_iff`, `ContinuousLinearMap.IsSubhomogeneousOn.map_zero`,
  `ContinuousLinearMap.IsSubhomogeneousOn.mono_open`, `ContinuousLinearMap.IsSubhomogeneousOn.add`,
  `ContinuousLinearMap.IsSubhomogeneousOn.neg`, `ContinuousLinearMap.IsSubhomogeneousOn.sub`,
  `ContinuousLinearMap.IsSubhomogeneousOn.smul`, `ContinuousLinearMap.IsSubhomogeneousOn.norm`,
  `ContinuousLinearMap.IsSubhomogeneousOn.ofReal`,
  `ContinuousLinearMap.IsSubhomogeneousOn.of_isLittleO`,
  `ContinuousLinearMap.IsSubhomogeneousOn.rpow_norm_le`.
* `ContinuousLinearMap.isLittleO_tfae_isSubhomogeneousOn`,
  `ContinuousLinearMap.isLittleO_iff_isSubhomogeneousOn`,
  `ContinuousLinearMap.isLittleO_iff_forall_isSubhomogeneousOn`,
  `ContinuousLinearMap.isLittleO_iff_exists_isSubhomogeneousOn`.
* `ContinuousLinearMap.IsStronglySubhomogeneousOn`,
  `ContinuousLinearMap.isStronglySubhomogeneousOn_def`,
  `ContinuousLinearMap.isStronglySubhomogeneousOn_iff`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.to_isSubhomogeneousOn`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.mono`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.mono_open`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.add`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.neg`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.sub`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.smul`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.ofReal`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.map_zero`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.deriv_norm_le`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.iteratedDeriv_two_norm_le`,
  `ContinuousLinearMap.deriv_rpowEnd_apply_eq_smul_inv_smul`,
  `ContinuousLinearMap.IsStronglySubhomogeneousOn.deriv_rpow_norm_le`.
* `ContinuousLinearMap.isStronglySubhomogeneousOn_of_weightedPowerSeries`,
  `ContinuousLinearMap.forall_isStronglySubhomogeneousOn_of_weightedPowerSeries`,
  `ContinuousLinearMap.forall_isStronglySubhomogeneousOn_of_weightedPowerSeries_open`.
* `ContinuousLinearMap.isStronglySubhomogeneousOn_pow_three`,
  `ContinuousLinearMap.isStronglySubhomogeneousOn_pow_four_add_pow_five`,
  `ContinuousLinearMap.isStronglySubhomogeneousOn_exp_pow_three_sub_one`,
  `ContinuousLinearMap.not_isSubhomogeneousOn_sq`,
  `ContinuousLinearMap.not_isSubhomogeneousOn_pow_four_add_pow_four`.
-/

@[expose] public section

open Asymptotics Filter Metric Set Topology
open scoped ContDiff

namespace ContinuousLinearMap

/-! ### 1. Subhomogeneous Functions -/

section Subhomogeneous

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]

/-- A function `P : V → F` is subhomogeneous on an open neighborhood `U` of `0` with respect to
a contracting-group generator `E : V →L[ℝ] V` if `P` is continuous on `U` and
`‖P (E.rpowEnd t ξ)‖ ≤ ε * t` uniformly on compact subsets of `V` for small `t > 0`. -/
structure IsSubhomogeneousOn (U : Set V) (E : V →L[ℝ] V) (P : V → F) : Prop where
  /-- The domain `U` is open. -/
  isOpen : IsOpen U
  /-- The origin `0` belongs to `U`. -/
  zero_mem : (0 : V) ∈ U
  /-- `E` generates a contracting one-parameter group. -/
  contracting : E.IsContractingGroup
  /-- `P` is continuous on `U`. -/
  continuousOn : ContinuousOn P U
  /-- Uniform sublinear decay along `E.rpowEnd t ξ` on compact subsets `K ⊆ V`. -/
  bound : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃K : Set V⦄, IsCompact K →
    ∃ τ > 0, ∀ ⦃t : ℝ⦄, t ∈ Ioo 0 τ → ∀ ⦃ξ : V⦄, ξ ∈ K →
      E.rpowEnd t ξ ∈ U ∧ ‖P (E.rpowEnd t ξ)‖ ≤ ε * t

/-- Definitional characterization of `IsSubhomogeneousOn`. -/
theorem isSubhomogeneousOn_def (U : Set V) (E : V →L[ℝ] V) (P : V → F) :
    IsSubhomogeneousOn U E P ↔
      IsOpen U ∧ (0 : V) ∈ U ∧ E.IsContractingGroup ∧ ContinuousOn P U ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃K : Set V⦄, IsCompact K →
          ∃ τ > 0, ∀ ⦃t : ℝ⦄, t ∈ Ioo 0 τ → ∀ ⦃ξ : V⦄, ξ ∈ K →
            E.rpowEnd t ξ ∈ U ∧ ‖P (E.rpowEnd t ξ)‖ ≤ ε * t :=
  ⟨fun h ↦ ⟨h.isOpen, h.zero_mem, h.contracting, h.continuousOn, h.bound⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Equivalent characterization of `IsSubhomogeneousOn`. -/
theorem isSubhomogeneousOn_iff (U : Set V) (E : V →L[ℝ] V) (P : V → F) :
    IsSubhomogeneousOn U E P ↔
      IsOpen U ∧ (0 : V) ∈ U ∧ E.IsContractingGroup ∧ ContinuousOn P U ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃K : Set V⦄, IsCompact K →
          ∃ τ > 0, ∀ ⦃t : ℝ⦄, t ∈ Ioo 0 τ → ∀ ⦃ξ : V⦄, ξ ∈ K →
            E.rpowEnd t ξ ∈ U ∧ ‖P (E.rpowEnd t ξ)‖ ≤ ε * t :=
  isSubhomogeneousOn_def U E P

/-- Every subhomogeneous function vanishes at `0`. -/
theorem IsSubhomogeneousOn.map_zero {U : Set V} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsSubhomogeneousOn U E P) : P 0 = 0 := by
  by_contra hne
  have hpos : 0 < ‖P 0‖ := norm_pos_iff.mpr hne
  obtain ⟨τ, hτ, hbound⟩ := hP.bound one_pos (isCompact_singleton (x := (0 : V)))
  let t : ℝ := min (τ / 2) (‖P 0‖ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hτ) (half_pos hpos)
  have hle := (hbound ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hτ)⟩
    (mem_singleton (0 : V))).2
  have ht_lt : t < ‖P 0‖ := (min_le_right _ _).trans_lt (half_lt_self hpos)
  rw [ContinuousLinearMap.map_zero, one_mul] at hle
  linarith

/-- Shrinking the open neighborhood of `0` preserves `IsSubhomogeneousOn`. -/
theorem IsSubhomogeneousOn.mono_open {U U' : Set V} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsSubhomogeneousOn U E P) (hU' : IsOpen U') (h0' : (0 : V) ∈ U')
    (hsub : U' ⊆ U) : IsSubhomogeneousOn U' E P where
  isOpen := hU'
  zero_mem := h0'
  contracting := hP.contracting
  continuousOn := hP.continuousOn.mono hsub
  bound := by
    intro ε hε K hK
    obtain ⟨τ₁, hτ₁, hbound₁⟩ := hP.bound hε hK
    obtain ⟨τ₂, hτ₂, hbound₂⟩ := hP.contracting.eventually_mem_of_isCompact (hU'.mem_nhds h0') hK
    exact ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun t ht ξ hξ ↦
      ⟨hbound₂ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ ξ hξ,
        (hbound₁ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ hξ).2⟩⟩

/-- Sums of subhomogeneous functions on `U` with respect to `E` are subhomogeneous. -/
theorem IsSubhomogeneousOn.add {U : Set V} {E : V →L[ℝ] V} {P Q : V → F}
    (hP : IsSubhomogeneousOn U E P) (hQ : IsSubhomogeneousOn U E Q) :
    IsSubhomogeneousOn U E (P + Q) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  continuousOn := hP.continuousOn.add hQ.continuousOn
  bound := by
    intro ε hε K hK
    obtain ⟨τ₁, hτ₁, hbound₁⟩ := hP.bound (half_pos hε) hK
    obtain ⟨τ₂, hτ₂, hbound₂⟩ := hQ.bound (half_pos hε) hK
    refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun t ht ξ hξ ↦ ?_⟩
    have h₁ := hbound₁ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ hξ
    have h₂ := hbound₂ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ hξ
    refine ⟨h₁.1, (norm_add_le _ _).trans ?_⟩
    linarith [h₁.2, h₂.2]

/-- Negation preserves subhomogeneity. -/
theorem IsSubhomogeneousOn.neg {U : Set V} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsSubhomogeneousOn U E P) : IsSubhomogeneousOn U E (-P) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  continuousOn := hP.continuousOn.neg
  bound := fun _ hε _ hK ↦
    let ⟨τ, hτ, hbd⟩ := hP.bound hε hK
    ⟨τ, hτ, fun _ ht _ hξ ↦ by simpa [norm_neg] using hbd ht hξ⟩

/-- Differences of subhomogeneous functions on `U` with respect to `E` are subhomogeneous. -/
theorem IsSubhomogeneousOn.sub {U : Set V} {E : V →L[ℝ] V} {P Q : V → F}
    (hP : IsSubhomogeneousOn U E P) (hQ : IsSubhomogeneousOn U E Q) :
    IsSubhomogeneousOn U E (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

/-- Taking norms of a subhomogeneous function preserves subhomogeneity. -/
theorem IsSubhomogeneousOn.norm {U : Set V} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsSubhomogeneousOn U E P) : IsSubhomogeneousOn U E (fun x ↦ ‖P x‖) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  continuousOn := hP.continuousOn.norm
  bound := fun _ hε _ hK ↦
    let ⟨τ, hτ, hbd⟩ := hP.bound hε hK
    ⟨τ, hτ, fun _ ht _ hξ ↦ by simpa only [Real.norm_eq_abs, abs_norm] using hbd ht hξ⟩

/-- Lifting a real-valued subhomogeneous function into `ℂ` preserves subhomogeneity. -/
theorem IsSubhomogeneousOn.ofReal {U : Set V} {E : V →L[ℝ] V} {P : V → ℝ}
    (hP : IsSubhomogeneousOn U E P) : IsSubhomogeneousOn U E (fun x ↦ (P x : ℂ)) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  continuousOn := Complex.continuous_ofReal.comp_continuousOn hP.continuousOn
  bound := fun _ hε _ hK ↦
    let ⟨τ, hτ, hbd⟩ := hP.bound hε hK
    ⟨τ, hτ, fun _ ht _ hξ ↦ by simpa only [Complex.norm_real] using hbd ht hξ⟩

/-- Rescaled decay for a subhomogeneous function wrt `κ⁻¹ • E` (`κ > 0`):
`‖P (E.rpowEnd r ξ)‖ ≤ ε * r ^ κ` uniformly on compact sets for small `r > 0`. -/
theorem IsSubhomogeneousOn.rpow_norm_le {U : Set V} {E : V →L[ℝ] V} {P : V → F}
    {κ : ℝ} (hP : IsSubhomogeneousOn U (κ⁻¹ • E) P) (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε)
    {K : Set V} (hK : IsCompact K) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∀ ξ ∈ K, E.rpowEnd r ξ ∈ U ∧ ‖P (E.rpowEnd r ξ)‖ ≤ ε * r ^ κ := by
  obtain ⟨τ, hτ, hbound⟩ := hP.bound hε hK
  refine ⟨τ ^ κ⁻¹, Real.rpow_pos_of_pos hτ _, fun r hr ξ hξ ↦ ?_⟩
  have hrκ_pos : 0 < r ^ κ := Real.rpow_pos_of_pos hr.1 κ
  have hrκ_lt : r ^ κ < τ :=
    (Real.rpow_lt_rpow hr.1.le hr.2 hκ).trans_eq (Real.rpow_inv_rpow hτ.le hκ.ne')
  have heq : (κ⁻¹ • E).rpowEnd (r ^ κ) ξ = E.rpowEnd r ξ := by
    rw [rpowEnd_smul E κ⁻¹ hrκ_pos, ← Real.rpow_mul hr.1.le, mul_inv_cancel₀ hκ.ne',
      Real.rpow_one]
  simpa only [heq] using hbound ⟨hrκ_pos, hrκ_lt⟩ hξ

/-- A function `Q : V → F` that is continuous on an open neighborhood `U` of `0` and satisfies
`Q =o[𝓝 0] P` for a continuous function `P : V → ℝ` is subhomogeneous on `U` with respect to every
contracting generator `E ∈ exponentSet P`. -/
theorem IsSubhomogeneousOn.of_isLittleO {P : V → ℝ} (hP : Continuous P) {E : V →L[ℝ] V}
    (hE : E ∈ exponentSet P) (hEc : E.IsContractingGroup) {U : Set V} (hU : IsOpen U)
    (h0 : (0 : V) ∈ U) {Q : V → F} (hcont : ContinuousOn Q U) (hQ : Q =o[𝓝 (0 : V)] P) :
    IsSubhomogeneousOn U E Q where
  isOpen := hU
  zero_mem := h0
  contracting := hEc
  continuousOn := hcont
  bound := by
    intro ε hε K hK
    obtain ⟨M, hM⟩ := hK.bddAbove_image hP.norm.continuousOn
    let M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by dsimp [M']; positivity
    have hO : {ζ : V | ‖Q ζ‖ ≤ (ε / M') * ‖P ζ‖} ∈ 𝓝 (0 : V) :=
      hQ.bound (div_pos hε hM'_pos)
    obtain ⟨τ, hτ, hbound⟩ := hEc.eventually_mem_of_isCompact (inter_mem hO (hU.mem_nhds h0)) hK
    refine ⟨τ, hτ, fun t ht ξ hξ ↦ ?_⟩
    obtain ⟨hmemO, hmemU⟩ := hbound t ht ξ hξ
    refine ⟨hmemU, ?_⟩
    have hPξ : ‖P ξ‖ ≤ M' :=
      (hM ⟨ξ, hξ, rfl⟩).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
    have hscale : ‖P (E.rpowEnd t ξ)‖ = t * ‖P ξ‖ := by
      rw [hE ht.1 ξ, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      rfl
    calc ‖Q (E.rpowEnd t ξ)‖
        ≤ (ε / M') * ‖P (E.rpowEnd t ξ)‖ := hmemO
      _ = (ε / M') * (t * ‖P ξ‖) := by rw [hscale]
      _ ≤ (ε / M') * (t * M') := by gcongr; exact ht.1.le
      _ = ε * t := by field_simp [hM'_pos.ne']

section NormedSpaceCodomain

variable [NormedSpace ℝ F]

/-- Real scalar multiplication preserves subhomogeneity. -/
theorem IsSubhomogeneousOn.smul (c : ℝ) {U : Set V} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsSubhomogeneousOn U E P) : IsSubhomogeneousOn U E (fun x ↦ c • P x) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  continuousOn := hP.continuousOn.const_smul c
  bound := by
    intro ε hε K hK
    have hc1 : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨τ, hτ, hbound⟩ := hP.bound (div_pos hε hc1) hK
    refine ⟨τ, hτ, fun t ht ξ hξ ↦ ?_⟩
    have h := hbound ht hξ
    refine ⟨h.1, ?_⟩
    calc ‖c • P (E.rpowEnd t ξ)‖
        = ‖c‖ * ‖P (E.rpowEnd t ξ)‖ := norm_smul c _
      _ ≤ ‖c‖ * ((ε / (‖c‖ + 1)) * t) := by gcongr; exact h.2
      _ = (‖c‖ / (‖c‖ + 1)) * (ε * t) := by ring
      _ ≤ ε * t :=
          mul_le_of_le_one_left (mul_nonneg hε.le ht.1.le)
            ((div_le_one hc1).mpr (le_add_of_nonneg_right zero_le_one))

end NormedSpaceCodomain

end Subhomogeneous

/-! ### 2. Equivalence Between Subhomogeneity and `o(P)` in Finite Dimensions -/

section LittleOEquiv

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F]

/-- Characterization of subhomogeneity via `o(P(ξ))` as `ξ → 0`: for a positive homogeneous
function `P : V → ℝ` on a finite-dimensional real normed space and `Q : V → F` continuous on an
open neighborhood `U` of `0`, the little-o relation `Q =o[𝓝 0] P`, subhomogeneity wrt every
`E ∈ exponentSet P`, and subhomogeneity wrt some `E ∈ exponentSet P` are equivalent. -/
theorem isLittleO_tfae_isSubhomogeneousOn {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {U : Set V} (hU : IsOpen U) (h0 : (0 : V) ∈ U) {Q : V → F} (hcont : ContinuousOn Q U) :
    List.TFAE
      [ Q =o[𝓝 (0 : V)] P
      , ∀ E ∈ exponentSet P, IsSubhomogeneousOn U E Q
      , ∃ E ∈ exponentSet P, IsSubhomogeneousOn U E Q
      ] := by
  have := FiniteDimensional.completeSpace ℝ V
  tfae_have 1 → 2 := fun hQ E hE ↦
    IsSubhomogeneousOn.of_isLittleO hP.continuous hE (hP.isContractingGroup hE) hU h0 hcont hQ
  tfae_have 2 → 3 := fun h2 ↦
    let ⟨E, hE⟩ := hP.nonempty_exponentSet
    ⟨E, hE, h2 E hE⟩
  tfae_have 3 → 1 := by
    rintro ⟨E, hE, hQsub⟩
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨τ, hτ, hbound⟩ := hQsub.bound hε hP.isCompact_unitalLevelSet
    have hsub_mem : sublevelSet P τ ∈ 𝓝 (0 : V) :=
      (hP.isOpen_sublevelSet τ).mem_nhds (by simpa [hP.map_zero] using hτ)
    filter_upwards [hsub_mem] with ζ hζ
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp [hQsub.map_zero, hP.map_zero]
    · have hPζ_pos : 0 < P ζ := hP.posDef.pos_of_ne_zero hζ0
      have hPζ_lt : P ζ < τ := by simpa only [mem_sublevelSet_iff] using hζ
      have hbd := (hbound ⟨hPζ_pos, hPζ_lt⟩
        (rpowEnd_symm_mem_unitalLevelSet hP.posDef hE hζ0)).2
      rw [rpowEnd_apply_inv] at hbd
      simpa only [Real.norm_eq_abs, abs_of_pos hPζ_pos] using hbd
  tfae_finish

/-- Equivalence between `Q =o[𝓝 0] P` and subhomogeneity wrt every `E ∈ exponentSet P`. -/
theorem isLittleO_iff_forall_isSubhomogeneousOn {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {U : Set V} (hU : IsOpen U) (h0 : (0 : V) ∈ U) {Q : V → F} (hcont : ContinuousOn Q U) :
    Q =o[𝓝 (0 : V)] P ↔ ∀ E ∈ exponentSet P, IsSubhomogeneousOn U E Q :=
  (isLittleO_tfae_isSubhomogeneousOn hP hU h0 hcont).out 1 2

/-- Equivalence between `Q =o[𝓝 0] P` and subhomogeneity wrt some `E ∈ exponentSet P`. -/
theorem isLittleO_iff_exists_isSubhomogeneousOn {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {U : Set V} (hU : IsOpen U) (h0 : (0 : V) ∈ U) {Q : V → F} (hcont : ContinuousOn Q U) :
    Q =o[𝓝 (0 : V)] P ↔ ∃ E ∈ exponentSet P, IsSubhomogeneousOn U E Q :=
  (isLittleO_tfae_isSubhomogeneousOn hP hU h0 hcont).out 1 3

/-- Equivalence between `Q =o[𝓝 0] P` and subhomogeneity wrt a given `E ∈ exponentSet P`. -/
theorem isLittleO_iff_isSubhomogeneousOn {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {U : Set V} (hU : IsOpen U) (h0 : (0 : V) ∈ U)
    {Q : V → F} (hcont : ContinuousOn Q U) :
    Q =o[𝓝 (0 : V)] P ↔ IsSubhomogeneousOn U E Q :=
  ⟨fun hQ ↦ (isLittleO_iff_forall_isSubhomogeneousOn hP hU h0 hcont).mp hQ E hE,
    fun hQsub ↦ (isLittleO_iff_exists_isSubhomogeneousOn hP hU h0 hcont).mpr ⟨E, hE, hQsub⟩⟩

end LittleOEquiv

/-! ### 3. Strongly Subhomogeneous Functions and Radial Derivative Bounds -/

section StronglySubhomogeneous

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function `P : V → F` is strongly subhomogeneous of order `l : ℕ` on an open neighborhood `U`
of `0` with respect to a contracting-group generator `E : V →L[ℝ] V` if `P` is `C^l` on `U` and
`‖t ^ k • iteratedDeriv k (fun s ↦ P (E.rpowEnd s ξ)) t‖ ≤ ε * t` uniformly on compact sets
for every `k ≤ l`. -/
structure IsStronglySubhomogeneousOn (l : ℕ) (U : Set V) (E : V →L[ℝ] V) (P : V → F) : Prop where
  /-- The domain `U` is open. -/
  isOpen : IsOpen U
  /-- The origin `0` belongs to `U`. -/
  zero_mem : (0 : V) ∈ U
  /-- `E` generates a contracting one-parameter group. -/
  contracting : E.IsContractingGroup
  /-- `P` is `C^l` on `U`. -/
  contDiffOn : ContDiffOn ℝ l P U
  /-- Uniform weighted decay of radial derivatives of order `k ≤ l` on compact sets. -/
  bound : ∀ k ≤ l, ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃K : Set V⦄, IsCompact K →
    ∃ τ > 0, ∀ ⦃t : ℝ⦄, t ∈ Ioo 0 τ → ∀ ⦃ξ : V⦄, ξ ∈ K →
      E.rpowEnd t ξ ∈ U ∧
        ‖t ^ k • iteratedDeriv k (fun s : ℝ ↦ P (E.rpowEnd s ξ)) t‖ ≤ ε * t

/-- Definitional characterization of `IsStronglySubhomogeneousOn`. -/
theorem isStronglySubhomogeneousOn_def (l : ℕ) (U : Set V) (E : V →L[ℝ] V) (P : V → F) :
    IsStronglySubhomogeneousOn l U E P ↔
      IsOpen U ∧ (0 : V) ∈ U ∧ E.IsContractingGroup ∧ ContDiffOn ℝ l P U ∧
        ∀ k ≤ l, ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃K : Set V⦄, IsCompact K →
          ∃ τ > 0, ∀ ⦃t : ℝ⦄, t ∈ Ioo 0 τ → ∀ ⦃ξ : V⦄, ξ ∈ K →
            E.rpowEnd t ξ ∈ U ∧
              ‖t ^ k • iteratedDeriv k (fun s : ℝ ↦ P (E.rpowEnd s ξ)) t‖ ≤ ε * t :=
  ⟨fun h ↦ ⟨h.isOpen, h.zero_mem, h.contracting, h.contDiffOn, h.bound⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Equivalent characterization of `IsStronglySubhomogeneousOn`. -/
theorem isStronglySubhomogeneousOn_iff (l : ℕ) (U : Set V) (E : V →L[ℝ] V) (P : V → F) :
    IsStronglySubhomogeneousOn l U E P ↔
      IsOpen U ∧ (0 : V) ∈ U ∧ E.IsContractingGroup ∧ ContDiffOn ℝ l P U ∧
        ∀ k ≤ l, ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃K : Set V⦄, IsCompact K →
          ∃ τ > 0, ∀ ⦃t : ℝ⦄, t ∈ Ioo 0 τ → ∀ ⦃ξ : V⦄, ξ ∈ K →
            E.rpowEnd t ξ ∈ U ∧
              ‖t ^ k • iteratedDeriv k (fun s : ℝ ↦ P (E.rpowEnd s ξ)) t‖ ≤ ε * t :=
  isStronglySubhomogeneousOn_def l U E P

/-- Every strongly subhomogeneous function is subhomogeneous. -/
theorem IsStronglySubhomogeneousOn.to_isSubhomogeneousOn {l : ℕ} {U : Set V} {E : V →L[ℝ] V}
    {P : V → F} (hP : IsStronglySubhomogeneousOn l U E P) : IsSubhomogeneousOn U E P where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  continuousOn := hP.contDiffOn.continuousOn
  bound := fun _ hε _ hK ↦ by
    simpa only [pow_zero, one_smul, iteratedDeriv_zero] using hP.bound 0 (Nat.zero_le l) hε hK

/-- Strong subhomogeneity is monotone downward in the derivative order `l`. -/
theorem IsStronglySubhomogeneousOn.mono {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) {U : Set V}
    {E : V →L[ℝ] V} {P : V → F} (hP : IsStronglySubhomogeneousOn l₂ U E P) :
    IsStronglySubhomogeneousOn l₁ U E P where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  contDiffOn := hP.contDiffOn.of_le (mod_cast hl)
  bound k hk := hP.bound k (hk.trans hl)

/-- Shrinking the open neighborhood of `0` preserves `IsStronglySubhomogeneousOn`. -/
theorem IsStronglySubhomogeneousOn.mono_open {l : ℕ} {U U' : Set V} {E : V →L[ℝ] V}
    {P : V → F} (hP : IsStronglySubhomogeneousOn l U E P) (hU' : IsOpen U')
    (h0' : (0 : V) ∈ U') (hsub : U' ⊆ U) : IsStronglySubhomogeneousOn l U' E P where
  isOpen := hU'
  zero_mem := h0'
  contracting := hP.contracting
  contDiffOn := hP.contDiffOn.mono hsub
  bound := by
    intro k hk ε hε K hK
    obtain ⟨τ₁, hτ₁, hbound₁⟩ := hP.bound k hk hε hK
    obtain ⟨τ₂, hτ₂, hbound₂⟩ := hP.contracting.eventually_mem_of_isCompact (hU'.mem_nhds h0') hK
    exact ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun t ht ξ hξ ↦
      ⟨hbound₂ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ ξ hξ,
        (hbound₁ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ hξ).2⟩⟩

/-- Every strongly subhomogeneous function vanishes at `0`. -/
theorem IsStronglySubhomogeneousOn.map_zero {l : ℕ} {U : Set V} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsStronglySubhomogeneousOn l U E P) : P 0 = 0 :=
  hP.to_isSubhomogeneousOn.map_zero

/-- Negation preserves strong subhomogeneity. -/
theorem IsStronglySubhomogeneousOn.neg {l : ℕ} {U : Set V} {E : V →L[ℝ] V} {P : V → F}
    (hP : IsStronglySubhomogeneousOn l U E P) : IsStronglySubhomogeneousOn l U E (-P) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  contDiffOn := hP.contDiffOn.neg
  bound := fun k hk _ hε _ hK ↦
    let ⟨τ, hτ, hbd⟩ := hP.bound k hk hε hK
    ⟨τ, hτ, fun _ ht _ hξ ↦ by
      simpa [Pi.neg_apply, iteratedDeriv_fun_neg, smul_neg, norm_neg] using hbd ht hξ⟩

/-- Real scalar multiplication preserves strong subhomogeneity. -/
theorem IsStronglySubhomogeneousOn.smul (c : ℝ) {l : ℕ} {U : Set V} {E : V →L[ℝ] V}
    {P : V → F} (hP : IsStronglySubhomogeneousOn l U E P) :
    IsStronglySubhomogeneousOn l U E (fun x ↦ c • P x) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  contDiffOn := hP.contDiffOn.const_smul c
  bound := by
    intro k hk ε hε K hK
    have hc1 : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨τ, hτ, hbound⟩ := hP.bound k hk (div_pos hε hc1) hK
    refine ⟨τ, hτ, fun t ht ξ hξ ↦ ?_⟩
    have h := hbound ht hξ
    refine ⟨h.1, ?_⟩
    rw [iteratedDeriv_fun_const_smul_field c, smul_comm, norm_smul]
    calc ‖c‖ * ‖t ^ k • iteratedDeriv k (fun s : ℝ ↦ P (E.rpowEnd s ξ)) t‖
        ≤ ‖c‖ * ((ε / (‖c‖ + 1)) * t) := by gcongr; exact h.2
      _ = (‖c‖ / (‖c‖ + 1)) * (ε * t) := by ring
      _ ≤ ε * t :=
          mul_le_of_le_one_left (mul_nonneg hε.le ht.1.le)
            ((div_le_one hc1).mpr (le_add_of_nonneg_right zero_le_one))

private lemma deriv_ofReal (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s : ℝ ↦ (g s : ℂ)) t = ((deriv g t : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g t
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (g s : ℂ)) t := fun h ↦
      hg ((Complex.reCLM.differentiableAt.comp t h).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hg,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal (g : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (g s : ℂ)) t = ((iteratedDeriv k g t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun s : ℝ ↦ (g s : ℂ)) =
        fun s : ℝ ↦ ((iteratedDeriv k g s : ℝ) : ℂ) := funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    exact deriv_ofReal (iteratedDeriv k g) t

/-- Lifting a real-valued strongly subhomogeneous function into `ℂ` preserves strong
subhomogeneity. -/
theorem IsStronglySubhomogeneousOn.ofReal {l : ℕ} {U : Set V} {E : V →L[ℝ] V} {P : V → ℝ}
    (hP : IsStronglySubhomogeneousOn l U E P) :
    IsStronglySubhomogeneousOn l U E (fun x ↦ (P x : ℂ)) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  contDiffOn := Complex.ofRealCLM.contDiff.comp_contDiffOn hP.contDiffOn
  bound := by
    intro k hk ε hε K hK
    obtain ⟨τ, hτ, hbound⟩ := hP.bound k hk hε hK
    refine ⟨τ, hτ, fun t ht ξ hξ ↦ ?_⟩
    have h := hbound ht hξ
    refine ⟨h.1, ?_⟩
    rw [iteratedDeriv_ofReal (fun s : ℝ ↦ P (E.rpowEnd s ξ)) k t,
      Complex.real_smul, ← Complex.ofReal_mul, Complex.norm_real]
    simpa [smul_eq_mul] using h.2

/-- First-derivative uniform bound extracted from strong subhomogeneity of order `l ≥ 1`. -/
theorem IsStronglySubhomogeneousOn.deriv_norm_le {l : ℕ} {U : Set V} {E : V →L[ℝ] V}
    {P : V → F} (hP : IsStronglySubhomogeneousOn l U E P) (hl : 1 ≤ l) {ε : ℝ} (hε : 0 < ε)
    {K : Set V} (hK : IsCompact K) :
    ∃ τ > 0, ∀ r ∈ Ioo 0 τ, ∀ ξ ∈ K,
      E.rpowEnd r ξ ∈ U ∧ ‖deriv (fun s : ℝ ↦ P (E.rpowEnd s ξ)) r‖ ≤ ε := by
  obtain ⟨τ, hτ, hbound⟩ := hP.bound 1 hl hε hK
  refine ⟨τ, hτ, fun r hr ξ hξ ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbound hr hξ
  rw [pow_one, iteratedDeriv_one, norm_smul, Real.norm_of_nonneg hr.1.le, mul_comm ε r] at hle
  exact ⟨hmem, le_of_mul_le_mul_left hle hr.1⟩

/-- Second-derivative uniform bound extracted from strong subhomogeneity of order `l ≥ 2`. -/
theorem IsStronglySubhomogeneousOn.iteratedDeriv_two_norm_le {l : ℕ} {U : Set V}
    {E : V →L[ℝ] V} {P : V → F} (hP : IsStronglySubhomogeneousOn l U E P) (hl : 2 ≤ l)
    {ε : ℝ} (hε : 0 < ε) {K : Set V} (hK : IsCompact K) :
    ∃ τ > 0, ∀ r ∈ Ioo 0 τ, ∀ ξ ∈ K,
      E.rpowEnd r ξ ∈ U ∧ ‖r • iteratedDeriv 2 (fun s : ℝ ↦ P (E.rpowEnd s ξ)) r‖ ≤ ε := by
  obtain ⟨τ, hτ, hbound⟩ := hP.bound 2 hl hε hK
  refine ⟨τ, hτ, fun r hr ξ hξ ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbound hr hξ
  rw [sq, mul_smul, norm_smul, Real.norm_of_nonneg hr.1.le, mul_comm ε r] at hle
  exact ⟨hmem, le_of_mul_le_mul_left hle hr.1⟩

section CompleteBase

variable [CompleteSpace V]

private lemma contDiffAt_comp_rpowEnd {l : ℕ} {U : Set V} (hU : IsOpen U) {E : V →L[ℝ] V}
    {P : V → F} (hP : ContDiffOn ℝ l P U) {t : ℝ} (ht : 0 < t) {ξ : V}
    (hmem : E.rpowEnd t ξ ∈ U) :
    ContDiffAt ℝ l (fun s : ℝ ↦ P (E.rpowEnd s ξ)) t :=
  (hP.contDiffAt (hU.mem_nhds hmem)).comp t
    (((E.contDiffOn_rpowEnd (n := l)).clm_apply contDiffOn_const).contDiffAt
      (isOpen_Ioi.mem_nhds ht))

/-- Sums of strongly subhomogeneous functions of order `l` on `U` with respect to `E` are
strongly subhomogeneous of order `l`. -/
theorem IsStronglySubhomogeneousOn.add {l : ℕ} {U : Set V} {E : V →L[ℝ] V} {P Q : V → F}
    (hP : IsStronglySubhomogeneousOn l U E P) (hQ : IsStronglySubhomogeneousOn l U E Q) :
    IsStronglySubhomogeneousOn l U E (P + Q) where
  isOpen := hP.isOpen
  zero_mem := hP.zero_mem
  contracting := hP.contracting
  contDiffOn := hP.contDiffOn.add hQ.contDiffOn
  bound := by
    intro k hk ε hε K hK
    obtain ⟨τ₁, hτ₁, hbound₁⟩ := hP.bound k hk (half_pos hε) hK
    obtain ⟨τ₂, hτ₂, hbound₂⟩ := hQ.bound k hk (half_pos hε) hK
    refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun t ht ξ hξ ↦ ?_⟩
    have h₁ := hbound₁ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ hξ
    have h₂ := hbound₂ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ hξ
    have hcP := (contDiffAt_comp_rpowEnd hP.isOpen hP.contDiffOn ht.1 h₁.1).of_le
      (Nat.cast_le.mpr hk)
    have hcQ := (contDiffAt_comp_rpowEnd hQ.isOpen hQ.contDiffOn ht.1 h₂.1).of_le
      (Nat.cast_le.mpr hk)
    have hadd : iteratedDeriv k (fun s : ℝ ↦ (P + Q) (E.rpowEnd s ξ)) t =
        iteratedDeriv k (fun s : ℝ ↦ P (E.rpowEnd s ξ)) t +
          iteratedDeriv k (fun s : ℝ ↦ Q (E.rpowEnd s ξ)) t := by
      simpa only [Pi.add_apply] using iteratedDeriv_fun_add hcP hcQ
    refine ⟨h₁.1, ?_⟩
    rw [hadd, smul_add]
    exact (norm_add_le _ _).trans (by linarith [h₁.2, h₂.2])

/-- Differences of strongly subhomogeneous functions of order `l` on `U` with respect to `E` are
strongly subhomogeneous of order `l`. -/
theorem IsStronglySubhomogeneousOn.sub {l : ℕ} {U : Set V} {E : V →L[ℝ] V} {P Q : V → F}
    (hP : IsStronglySubhomogeneousOn l U E P) (hQ : IsStronglySubhomogeneousOn l U E Q) :
    IsStronglySubhomogeneousOn l U E (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

/-- Chain rule for `κ⁻¹`-rescaled radial orbits:
`d/dr [P (E.rpowEnd r ξ)] = (κ * r ^ (κ - 1)) • d/du [P ((κ⁻¹ • E).rpowEnd u ξ)]|_{u = r ^ κ}`
for `κ > 0`, `r > 0`, and `P` differentiable at `E.rpowEnd r ξ`. -/
theorem deriv_rpowEnd_apply_eq_smul_inv_smul (E : V →L[ℝ] V) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) (ξ : V) {P : V → F} (hP : DifferentiableAt ℝ P (E.rpowEnd r ξ)) :
    deriv (fun s : ℝ ↦ P (E.rpowEnd s ξ)) r =
      (κ * r ^ (κ - 1)) • deriv (fun u : ℝ ↦ P ((κ⁻¹ • E).rpowEnd u ξ)) (r ^ κ) := by
  have hev : (fun s : ℝ ↦ P (E.rpowEnd s ξ)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ P ((κ⁻¹ • E).rpowEnd (s ^ κ) ξ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    have hsκ : 0 < s ^ κ := Real.rpow_pos_of_pos hs κ
    rw [rpowEnd_smul E κ⁻¹ hsκ, ← Real.rpow_mul hs.le, mul_inv_cancel₀ hκ.ne', Real.rpow_one]
  have hrκ : 0 < r ^ κ := Real.rpow_pos_of_pos hr κ
  have horb := ((κ⁻¹ • E).hasDerivAt_rpowEnd_apply hrκ ξ).differentiableAt
  have hP' : DifferentiableAt ℝ P ((κ⁻¹ • E).rpowEnd (r ^ κ) ξ) := by
    rwa [rpowEnd_smul E κ⁻¹ hrκ, ← Real.rpow_mul hr.le, mul_inv_cancel₀ hκ.ne', Real.rpow_one]
  have hg : HasDerivAt (fun u : ℝ ↦ P ((κ⁻¹ • E).rpowEnd u ξ))
      (deriv (fun u : ℝ ↦ P ((κ⁻¹ • E).rpowEnd u ξ)) (r ^ κ)) (r ^ κ) :=
    (hP'.comp (r ^ κ) horb).hasDerivAt
  rw [hev.deriv_eq]
  exact (hg.scomp r (Real.hasDerivAt_rpow_const (Or.inl hr.ne'))).deriv

/-- Combined `κ⁻¹`-rescaled function and radial-derivative estimates for a strongly subhomogeneous
function of order `l ≥ 1` with respect to `κ⁻¹ • E` (`κ > 0`). -/
theorem IsStronglySubhomogeneousOn.deriv_rpow_norm_le {l : ℕ} {U : Set V} {E : V →L[ℝ] V}
    {P : V → F} {κ : ℝ} (hP : IsStronglySubhomogeneousOn l U (κ⁻¹ • E) P) (hl : 1 ≤ l)
    (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) {K : Set V} (hK : IsCompact K) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∀ ξ ∈ K,
      E.rpowEnd r ξ ∈ U ∧
        ‖P (E.rpowEnd r ξ)‖ ≤ ε * r ^ κ ∧
        ‖deriv (fun s : ℝ ↦ P (E.rpowEnd s ξ)) r‖ ≤ ε * κ * r ^ (κ - 1) := by
  obtain ⟨δ₀, hδ₀, hbound₀⟩ := hP.to_isSubhomogeneousOn.rpow_norm_le hκ hε hK
  obtain ⟨τ₁, hτ₁, hbound₁⟩ := hP.deriv_norm_le hl hε hK
  refine ⟨min δ₀ (τ₁ ^ κ⁻¹), lt_min hδ₀ (Real.rpow_pos_of_pos hτ₁ _), fun r hr ξ hξ ↦ ?_⟩
  have h0 := hbound₀ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ ξ hξ
  have hrκ_pos : 0 < r ^ κ := Real.rpow_pos_of_pos hr.1 κ
  have hrκ_lt : r ^ κ < τ₁ :=
    (Real.rpow_lt_rpow hr.1.le (hr.2.trans_le (min_le_right _ _)) hκ).trans_eq
      (Real.rpow_inv_rpow hτ₁.le hκ.ne')
  have h1 := hbound₁ (r ^ κ) ⟨hrκ_pos, hrκ_lt⟩ ξ hξ
  have hdiff : DifferentiableAt ℝ P (E.rpowEnd r ξ) :=
    ((hP.contDiffOn.of_le (mod_cast hl)).differentiableOn one_ne_zero).differentiableAt
      (hP.isOpen.mem_nhds h0.1)
  refine ⟨h0.1, h0.2, ?_⟩
  have hnonneg : 0 ≤ κ * r ^ (κ - 1) := mul_nonneg hκ.le (Real.rpow_nonneg hr.1.le _)
  rw [deriv_rpowEnd_apply_eq_smul_inv_smul E hκ hr.1 ξ hdiff, norm_smul,
    Real.norm_of_nonneg hnonneg]
  calc κ * r ^ (κ - 1) * ‖deriv (fun u : ℝ ↦ P ((κ⁻¹ • E).rpowEnd u ξ)) (r ^ κ)‖
      ≤ κ * r ^ (κ - 1) * ε := mul_le_mul_of_nonneg_left h1.2 hnonneg
    _ = ε * κ * r ^ (κ - 1) := by ring

end CompleteBase

end StronglySubhomogeneous

/-! ### 4. Weighted Multivariate Power Series Strong Subhomogeneity Lemma -/

section WeightedPowerSeries

private lemma iteratedDeriv_rpow_const (w : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ w) t =
      (∏ i ∈ Finset.range k, (w - (i : ℝ))) * t ^ (w - (k : ℝ)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun s : ℝ ↦ s ^ w) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (∏ i ∈ Finset.range k, (w - (i : ℝ))) * s ^ (w - (k : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact ih hs
    rw [hev.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _).deriv,
      Finset.prod_range_succ, mul_assoc]
    congr 2
    push_cast
    ring_nf

private lemma exists_bound_add_pow_mul_half_pow (k : ℕ) :
    ∃ C > 0, ∀ B : ℕ, ((B : ℝ) + (k : ℝ)) ^ k * (1 / 2 : ℝ) ^ B ≤ C := by
  obtain ⟨M, hM⟩ :=
    (tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).bddAbove_range
  refine ⟨max M 1 * (2 : ℝ) ^ k, by positivity, fun B ↦ ?_⟩
  have hle : ((B + k : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ (B + k) ≤ max M 1 :=
    (hM ⟨B + k, rfl⟩).trans (le_max_left M 1)
  have hpow_half : ((1 / 2 : ℝ) ^ (B + k)) * (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ B := by
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  calc ((B : ℝ) + (k : ℝ)) ^ k * (1 / 2 : ℝ) ^ B
      = ((B : ℝ) + (k : ℝ)) ^ k * (((1 / 2 : ℝ) ^ (B + k)) * (2 : ℝ) ^ k) := by rw [hpow_half]
    _ = (((B + k : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ (B + k)) * (2 : ℝ) ^ k := by
        rw [Nat.cast_add]; ring
    _ ≤ max M 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hle (by positivity)

private lemma abs_prod_range_sub_le {B : ℝ} (hB : 0 ≤ B) {w : ℝ} (hw0 : 0 ≤ w) (hwB : w ≤ B)
    (k : ℕ) :
    |∏ i ∈ Finset.range k, (w - (i : ℝ))| ≤ (B + (k : ℝ)) ^ k := by
  calc |∏ i ∈ Finset.range k, (w - (i : ℝ))|
      = ∏ i ∈ Finset.range k, |w - (i : ℝ)| := Finset.abs_prod _ _
    _ ≤ ∏ _i ∈ Finset.range k, (B + (k : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ by
          have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
          rw [abs_le]
          constructor <;> linarith
    _ = (B + (k : ℝ)) ^ k := by simp

private lemma weight_ge_one_add_inv_prod {d : ℕ} (n : Fin d → ℕ) (hn : ∀ j, 0 < n j)
    {β : Fin d → ℕ} (hw : 1 < ∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) :
    1 + ((∏ j : Fin d, n j : ℕ) : ℝ)⁻¹ ≤ ∑ j : Fin d, (β j : ℝ) / (n j : ℝ) := by
  let N : ℕ := ∏ j : Fin d, n j
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ hn j)
  let M : ℕ := ∑ j : Fin d, β j * (N / n j)
  have hmul : (N : ℝ) * (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) = (M : ℝ) := by
    rw [Finset.mul_sum]
    dsimp [M]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnj : (n j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn j)).ne'
    rw [Nat.cast_div (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hnj]
    have hN : (↑(∏ i : Fin d, n i) : ℝ) = (N : ℝ) := rfl
    rw [hN]
    field_simp [hnj]
  have hNM_nat : N + 1 ≤ M := by
    exact_mod_cast (hmul ▸ lt_mul_of_one_lt_right hN_real hw : (N : ℝ) < (M : ℝ))
  have hNM_real : (N : ℝ) + 1 ≤ (N : ℝ) * (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) := by
    rw [hmul]
    exact_mod_cast hNM_nat
  rw [← mul_le_mul_iff_right₀ hN_real, mul_add, mul_one, mul_inv_cancel₀ hN_real.ne']
  exact hNM_real

private lemma prod_rpowEnd_diagonal_apply {d : ℕ} (n : Fin d → ℕ) {s : ℝ} (hs : 0 < s)
    (ξ : EuclideanSpace ℝ (Fin d)) (β : Fin d → ℕ) :
    (∏ j : Fin d,
        (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)).rpowEnd s ξ)
          j) ^ (β j)) =
      s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) * (∏ j : Fin d, (ξ j) ^ (β j)) := by
  have hterm (j : Fin d) :
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)).rpowEnd s ξ)
        j) ^ (β j) =
        s ^ ((β j : ℝ) / (n j : ℝ)) * (ξ j) ^ (β j) := by
    rw [rpowEnd_toEuclideanCLM_diagonal _ hs ξ j, mul_pow]
    congr 1
    rw [← Real.rpow_natCast (s ^ (n j : ℝ)⁻¹) (β j), ← Real.rpow_mul hs.le,
      mul_comm, ← div_eq_mul_inv]
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hs]

private lemma term_norm_le_of_rpowEnd_norm_le {d : ℕ} (n : Fin d → ℕ) {s : ℝ} (hs : 0 < s)
    {ξ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hnorm : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)).rpowEnd s ξ‖ ≤ R)
    (β : Fin d → ℕ) :
    s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) * |∏ j : Fin d, (ξ j) ^ (β j)| ≤
      R ^ (∑ j : Fin d, β j) := by
  have hprod := prod_rpowEnd_diagonal_apply n hs ξ β
  have h_abs : s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) * |∏ j : Fin d, (ξ j) ^ (β j)| =
      ∏ j : Fin d, |((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)).rpowEnd s ξ) j| ^ (β j) := by
    rw [← abs_of_pos (Real.rpow_pos_of_pos hs _), ← abs_mul, ← hprod, Finset.abs_prod]
    simp [abs_pow]
  rw [h_abs, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  gcongr
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le _ j).trans hnorm

private lemma weighted_monomial_term_bound {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    (n : Fin d → ℕ) (hn : ∀ j, 0 < n j) {k : ℕ} {Ck r₀ s : ℝ} (hs : 0 ≤ s) (hr₀ : 0 ≤ r₀)
    (hCk : ∀ B : ℕ, ((B : ℝ) + (k : ℝ)) ^ k * (1 / 2 : ℝ) ^ B ≤ Ck)
    {ξ : EuclideanSpace ℝ (Fin d)} (a : G) (β : Fin d → ℕ)
    (hterm : s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) * |∏ j : Fin d, (ξ j) ^ (β j)| ≤
      (r₀ / 2) ^ (∑ j : Fin d, β j)) :
    |∏ i ∈ Finset.range k, ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) - (i : ℝ))| *
        (s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) * |∏ j : Fin d, (ξ j) ^ (β j)|) * ‖a‖ ≤
      Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖a‖) := by
  have hw0 : 0 ≤ ∑ j : Fin d, (β j : ℝ) / (n j : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hwB : ∑ j : Fin d, (β j : ℝ) / (n j : ℝ) ≤ (∑ j : Fin d, β j : ℕ) := by
    push_cast
    exact Finset.sum_le_sum fun j _ ↦
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hn j)
  have hP := abs_prod_range_sub_le (Nat.cast_nonneg _) hw0 hwB k
  have hnonneg : 0 ≤ s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) * |∏ j : Fin d, (ξ j) ^ (β j)| :=
    mul_nonneg (Real.rpow_nonneg hs _) (abs_nonneg _)
  calc |∏ i ∈ Finset.range k, ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) - (i : ℝ))| *
          (s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) * |∏ j : Fin d, (ξ j) ^ (β j)|) * ‖a‖
      ≤ ((∑ j : Fin d, β j : ℕ) + (k : ℝ)) ^ k *
          (r₀ / 2) ^ (∑ j : Fin d, β j) * ‖a‖ := by gcongr
    _ = (((∑ j : Fin d, β j : ℕ) : ℝ) + (k : ℝ)) ^ k * (1 / 2 : ℝ) ^ (∑ j : Fin d, β j) *
          (r₀ ^ (∑ j : Fin d, β j) * ‖a‖) := by
        rw [div_eq_mul_inv, one_div, mul_pow]
        ring
    _ ≤ Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖a‖) :=
        mul_le_mul_of_nonneg_right (hCk (∑ j : Fin d, β j))
          (mul_nonneg (pow_nonneg hr₀ _) (norm_nonneg _))

section CompleteCodomain

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma iteratedDeriv_weighted_rpowEnd (n : Fin d → ℕ) (hn : ∀ j, 0 < n j)
    {A : (Fin d → ℕ) → F} {Q : EuclideanSpace ℝ (Fin d) → F} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsum : Summable fun β : Fin d → ℕ ↦ r₀ ^ (∑ j : Fin d, β j) * ‖A β‖)
    (hQ_sum : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      HasSum (fun β : Fin d → ℕ ↦ (∏ j : Fin d, (x j) ^ (β j)) • A β) (Q x))
    {δ₁ : ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ_lt : ∀ t ∈ Ioo 0 δ₁,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)).rpowEnd t ξ‖ < r₀ / 2)
    (k : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 δ₁) :
    iteratedDeriv k (fun s : ℝ ↦
        Q ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)).rpowEnd s ξ)) r =
      ∑' β : Fin d → ℕ,
        ((∏ i ∈ Finset.range k,
            ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) - (i : ℝ))) *
          r ^ ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) - (k : ℝ))) •
          ((∏ j : Fin d, (ξ j) ^ (β j)) • A β) := by
  let E := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)
  let w : (Fin d → ℕ) → ℝ := fun β ↦ ∑ j : Fin d, (β j : ℝ) / (n j : ℝ)
  let c : (Fin d → ℕ) → F := fun β ↦ (∏ j : Fin d, (ξ j) ^ (β j)) • A β
  let f : (Fin d → ℕ) → ℝ → F := fun β s ↦ (s ^ w β) • c β
  let a : ℝ := r / 2
  let b : ℝ := (r + δ₁) / 2
  have ha_pos : 0 < a := half_pos hr.1
  have hb_lt : b < δ₁ := by dsimp [b]; linarith [hr.2]
  have h_sub_Ioi : Ioo a b ⊆ Ioi 0 := fun _ hs ↦ ha_pos.trans hs.1
  have hr_mem : r ∈ Ioo a b := ⟨half_lt_self hr.1, by dsimp [b]; linarith [hr.2]⟩
  have h_tsum_eq : EqOn (fun s : ℝ ↦ Q (E.rpowEnd s ξ)) (fun s : ℝ ↦ ∑' β, f β s) (Ioo a b) := by
    intro s hs
    have hs_mem : s ∈ Ioo 0 δ₁ := ⟨ha_pos.trans hs.1, hs.2.trans hb_lt⟩
    have hHas := hQ_sum (E.rpowEnd s ξ) (mem_closedBall_zero_iff.mpr
      ((hξ_lt s hs_mem).le.trans (half_le_self hr₀.le)))
    dsimp [E] at hHas ⊢
    rw [← hHas.tsum_eq]
    exact tsum_congr fun β ↦ by
      dsimp [f, c, w]
      rw [prod_rpowEnd_diagonal_apply n hs_mem.1 ξ β, smul_smul]
  have hf_smooth (β : Fin d → ℕ) : ContDiffOn ℝ ∞ (f β) (Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne (fun _ hx ↦ ne_of_gt hx)).smul contDiffOn_const
  have hf_iter (β : Fin d → ℕ) (m : ℕ) {s : ℝ} (hs : s ∈ Ioo a b) :
      iteratedDerivWithin m (f β) (Ioo a b) s =
        ((∏ i ∈ Finset.range m, (w β - (i : ℝ))) * s ^ (w β - (m : ℝ))) • c β := by
    have hs0 : 0 < s := h_sub_Ioi hs
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hs]
    have hcd : ContDiffAt ℝ m (fun t : ℝ ↦ t ^ w β) s :=
      (contDiffOn_id.rpow_const_of_ne (fun _ hx ↦ ne_of_gt hx)).contDiffAt
        (isOpen_Ioi.mem_nhds hs0)
    rw [iteratedDeriv_smul_const hcd (c β), iteratedDeriv_rpow_const (w β) m hs0]
  have hsum_Ioo (s : ℝ) (hs : s ∈ Ioo a b) : Summable (fun β ↦ f β s) := by
    have hs_mem : s ∈ Ioo 0 δ₁ := ⟨ha_pos.trans hs.1, hs.2.trans hb_lt⟩
    have hhalf : Summable fun β : Fin d → ℕ ↦ (r₀ / 2) ^ (∑ j : Fin d, β j) * ‖A β‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun β ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (half_le_self hr₀.le) _) (norm_nonneg _)) hsum
    refine Summable.of_norm_bounded hhalf fun β ↦ ?_
    dsimp [f, c, w]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hs_mem.1 _).le, norm_smul,
      Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (term_norm_le_of_rpowEnd_norm_le n hs_mem.1 (hξ_lt s hs_mem).le β) (norm_nonneg _)
  have hloc (m : ℕ) :
      SummableLocallyUniformlyOn (fun β ↦ iteratedDerivWithin m (fun s ↦ f β s) (Ioo a b))
        (Ioo a b) := by
    refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_Ioo fun K' hK' _ ↦ ?_
    obtain ⟨Cm, _, hCm⟩ := exists_bound_add_pow_mul_half_pow m
    refine ⟨fun β ↦ (Cm * (a⁻¹ ^ m)) * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖),
      hsum.mul_left _, fun β s hsK' ↦ ?_⟩
    have hs : s ∈ Ioo a b := hK' hsK'
    have hs0 : 0 < s := h_sub_Ioi hs
    rw [hf_iter β m hs]
    have hs_inv_le : s ^ (-(m : ℝ)) ≤ a⁻¹ ^ m := by
      rw [Real.rpow_neg hs0.le, Real.rpow_natCast, inv_pow]
      gcongr
      exact hs.1.le
    have hsplit_s : s ^ (w β - (m : ℝ)) = s ^ (-(m : ℝ)) * s ^ (w β) := by
      rw [← Real.rpow_add hs0, neg_add_eq_sub]
    have hmb := weighted_monomial_term_bound n hn hs0.le hr₀.le hCm (A β) β
      (term_norm_le_of_rpowEnd_norm_le n hs0
        (hξ_lt s ⟨ha_pos.trans hs.1, hs.2.trans hb_lt⟩).le β)
    dsimp only [w] at hmb ⊢
    rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hs0 _).le,
      Real.norm_eq_abs, hsplit_s]
    calc |∏ i ∈ Finset.range m, ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) - (i : ℝ))| *
            (s ^ (-(m : ℝ)) * s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ))) *
            (|∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖)
        = s ^ (-(m : ℝ)) * (|∏ i ∈ Finset.range m, ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) -
            (i : ℝ))| * (s ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) *
            |∏ j : Fin d, (ξ j) ^ (β j)|) * ‖A β‖) := by ring
      _ ≤ (a⁻¹ ^ m) * (Cm * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖)) := by
          refine mul_le_mul hs_inv_le hmb ?_ (by positivity)
          exact mul_nonneg (mul_nonneg (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hs0.le _) (abs_nonneg _))) (norm_nonneg _)
      _ = Cm * (a⁻¹ ^ m) * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖) := by ring
  have hdiff (β : Fin d → ℕ) (m : ℕ) (s : ℝ) (_ : m ≤ k) (hs : s ∈ Ioo a b) :
      DifferentiableAt ℝ (iteratedDerivWithin m (fun z ↦ f β z) (Ioo a b)) s :=
    (((hf_smooth β).mono h_sub_Ioi).differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) isOpen_Ioo.uniqueDiffOn
        s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hcongr : iteratedDeriv k (fun s : ℝ ↦ Q (E.rpowEnd s ξ)) r =
      iteratedDerivWithin k (fun s : ℝ ↦ ∑' β, f β s) (Ioo a b) r := by
    rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hr_mem]
    exact iteratedDerivWithin_congr h_tsum_eq hr_mem
  rw [hcongr, iteratedDerivWithin_tsum k isOpen_Ioo hr_mem hsum_Ioo (fun m _ hm ↦ hloc m) hdiff]
  exact tsum_congr fun β ↦ hf_iter β k hr_mem

end CompleteCodomain

section NormedCodomain

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F]

private lemma weighted_tail_sum_le
    (n : Fin d → ℕ) (A : (Fin d → ℕ) → F) (S : Finset (Fin d → ℕ))
    {r r₀ ε Ck : ℝ} (hr_pos : 0 < r) (hr_lt1 : r < 1) (hr₀ : 0 < r₀) (hCk_pos : 0 < Ck)
    (hε : 0 < ε) (hsum : Summable fun β : Fin d → ℕ ↦ r₀ ^ (∑ j : Fin d, β j) * ‖A β‖)
    (hnotS : ∀ β ∉ S, 4 ≤ ∑ j : Fin d, (β j : ℝ) / (n j : ℝ))
    (T : (Fin d → ℕ) → F)
    (hT_all : ∀ β : Fin d → ℕ,
      ‖T β‖ ≤ r ^ ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) / 2) * Ck *
        (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖))
    (hT_summable : Summable (fun β ↦ ‖T β‖))
    (hr_le_δb : r ≤ (ε / 2) / (Ck * (∑' β : Fin d → ℕ, r₀ ^ (∑ j : Fin d, β j) * ‖A β‖) + 1)) :
    ∑' β : {β : Fin d → ℕ // β ∉ S}, ‖T β.1‖ ≤ r * (ε / 2) := by
  let M₂ : ℝ := Ck * ∑' β : Fin d → ℕ, r₀ ^ (∑ j : Fin d, β j) * ‖A β‖
  let δb : ℝ := (ε / 2) / (M₂ + 1)
  have hM₂0 : 0 ≤ M₂ := mul_nonneg hCk_pos.le (tsum_nonneg fun _ ↦ by positivity)
  have hterm_c (β : {β : Fin d → ℕ // β ∉ S}) :
      ‖T β.1‖ ≤ r * δb * Ck * (r₀ ^ (∑ j : Fin d, β.1 j) * ‖A β.1‖) := by
    have hr_sq := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le
      (by linarith [hnotS β.1 β.2] : (2 : ℝ) ≤ (∑ j : Fin d, (β.1 j : ℝ) / (n j : ℝ)) / 2)
    have hr_le : r ^ (2 : ℝ) ≤ r * δb := by
      rw [Real.rpow_two, sq]
      exact mul_le_mul_of_nonneg_left hr_le_δb hr_pos.le
    exact (hT_all β.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr_sq.trans hr_le) hCk_pos.le)
        (by positivity))
  have hle_all : ∑' β : {β : Fin d → ℕ // β ∉ S}, r₀ ^ (∑ j : Fin d, β.1 j) * ‖A β.1‖ ≤
      ∑' β : Fin d → ℕ, r₀ ^ (∑ j : Fin d, β j) * ‖A β‖ :=
    (hsum.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum
  calc ∑' β : {β : Fin d → ℕ // β ∉ S}, ‖T β.1‖
      ≤ ∑' β : {β : Fin d → ℕ // β ∉ S},
          r * δb * Ck * (r₀ ^ (∑ j : Fin d, β.1 j) * ‖A β.1‖) :=
        (hT_summable.subtype _).tsum_le_tsum hterm_c
          ((hsum.subtype (fun β ↦ β ∉ S)).mul_left (r * δb * Ck))
    _ = r * δb * Ck *
          ∑' β : {β : Fin d → ℕ // β ∉ S}, r₀ ^ (∑ j : Fin d, β.1 j) * ‖A β.1‖ := tsum_mul_left
    _ ≤ r * (M₂ * δb) := by
        have hle' : r * δb * Ck *
            ∑' β : {β : Fin d → ℕ // β ∉ S}, r₀ ^ (∑ j : Fin d, β.1 j) * ‖A β.1‖ ≤
            r * δb * M₂ := by
          dsimp [M₂]; rw [mul_assoc (r * δb) Ck _]; gcongr
        exact hle'.trans_eq (by ring)
    _ ≤ r * (ε / 2) := by
        gcongr
        dsimp [δb]
        rw [show M₂ * ((ε / 2) / (M₂ + 1)) = (ε / 2) * (M₂ / (M₂ + 1)) by ring]
        exact mul_le_of_le_one_right (half_pos hε).le
          ((div_le_one (by linarith)).mpr (by linarith))

variable [NormedSpace ℝ F]

private lemma weighted_finite_sum_le
    (n : Fin d → ℕ) (hn : ∀ j, 0 < n j) (A : (Fin d → ℕ) → F)
    (hQ_wt : ∀ β : Fin d → ℕ, A β ≠ 0 → 1 < ∑ j : Fin d, (β j : ℝ) / (n j : ℝ))
    (S : Finset (Fin d → ℕ)) (k : ℕ) {r ε M₁ δa : ℝ} (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hM₁0 : 0 ≤ M₁) (hε : 0 < ε) (hr_le_δa : r ≤ δa)
    (hδa_pow : δa ^ ((∏ j : Fin d, n j : ℕ) : ℝ)⁻¹ = (ε / 2) / (M₁ + 1))
    (ξ : EuclideanSpace ℝ (Fin d))
    (hM : (∑ β ∈ S, |∏ i ∈ Finset.range k, ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) - (i : ℝ))| *
      |∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖) ≤ M₁) :
    ∑ β ∈ S, ‖((∏ i ∈ Finset.range k, ((∑ j : Fin d, (β j : ℝ) / (n j : ℝ)) - (i : ℝ))) *
      r ^ (∑ j : Fin d, (β j : ℝ) / (n j : ℝ))) • ((∏ j : Fin d, (ξ j) ^ (β j)) • A β)‖ ≤
      r * (ε / 2) := by
  let w : (Fin d → ℕ) → ℝ := fun β ↦ ∑ j : Fin d, (β j : ℝ) / (n j : ℝ)
  let ρ : ℝ := ((∏ j : Fin d, n j : ℕ) : ℝ)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ hn j))
  have hterm (β : Fin d → ℕ) :
      ‖((∏ i ∈ Finset.range k, (w β - (i : ℝ))) * r ^ (w β)) •
          ((∏ j : Fin d, (ξ j) ^ (β j)) • A β)‖ ≤
        r * δa ^ ρ *
          (|∏ i ∈ Finset.range k, (w β - (i : ℝ))| * |∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖) := by
    by_cases hA : A β = 0
    · simp [hA]
    · have hrw := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le
        (weight_ge_one_add_inv_prod n hn (hQ_wt β hA))
      have hr1ρ : r ^ (1 + ρ) ≤ r * δa ^ ρ := by
        rw [Real.rpow_add hr_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le hr_le_δa hρ_pos.le) hr_pos.le
      rw [norm_smul, norm_smul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hr_pos _).le, Real.norm_eq_abs]
      calc |∏ i ∈ Finset.range k, (w β - (i : ℝ))| * r ^ (w β) *
              (|∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖)
          = r ^ (w β) * (|∏ i ∈ Finset.range k, (w β - (i : ℝ))| *
              |∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖) := by ring
        _ ≤ (r * δa ^ ρ) * (|∏ i ∈ Finset.range k, (w β - (i : ℝ))| *
              |∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖) := by gcongr; exact hrw.trans hr1ρ
  have hδa_nonneg : 0 ≤ δa := hr_pos.le.trans hr_le_δa
  calc ∑ β ∈ S, ‖((∏ i ∈ Finset.range k, (w β - (i : ℝ))) * r ^ (w β)) •
          ((∏ j : Fin d, (ξ j) ^ (β j)) • A β)‖
      ≤ ∑ β ∈ S, r * δa ^ ρ *
          (|∏ i ∈ Finset.range k, (w β - (i : ℝ))| * |∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖) :=
        Finset.sum_le_sum fun β _ ↦ hterm β
    _ = r * δa ^ ρ *
          ∑ β ∈ S, |∏ i ∈ Finset.range k, (w β - (i : ℝ))| * |∏ j : Fin d, (ξ j) ^ (β j)| *
            ‖A β‖ := by rw [← Finset.mul_sum]
    _ ≤ r * (M₁ * δa ^ ρ) := by
        nlinarith [mul_nonneg hr_pos.le (Real.rpow_nonneg hδa_nonneg ρ)]
    _ ≤ r * (ε / 2) := by
        gcongr
        rw [show δa ^ ρ = (ε / 2) / (M₁ + 1) from hδa_pow,
          show M₁ * ((ε / 2) / (M₁ + 1)) = (ε / 2) * (M₁ / (M₁ + 1)) by ring]
        exact mul_le_of_le_one_right (half_pos hε).le
          ((div_le_one (by linarith)).mpr (by linarith))

end NormedCodomain

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Weighted multivariate power-series criterion for strong subhomogeneity of fixed order `l`:
if `Q : EuclideanSpace ℝ (Fin d) → F` is `C^l` on an open neighborhood `U` of `0` and agrees on
`closedBall 0 r₀ ⊆ U` with an absolutely convergent power series
`∑' β, (∏ j, (ξ j) ^ (β j)) • A β` whose nonzero terms all satisfy `∑ j, β j / n j > 1`, then
`Q` is strongly subhomogeneous of order `l` on `U` with respect to `diag(n₁⁻¹, ..., n_d⁻¹)`. -/
theorem isStronglySubhomogeneousOn_of_weightedPowerSeries (l : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    (n : Fin d → ℕ) (hn : ∀ j, 0 < n j) (A : (Fin d → ℕ) → F)
    {Q : EuclideanSpace ℝ (Fin d) → F} (hQ_cd : ContDiffOn ℝ l Q U)
    (hQ_wt : ∀ β : Fin d → ℕ, A β ≠ 0 → 1 < ∑ j : Fin d, (β j : ℝ) / (n j : ℝ))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ ⊆ U)
    (hsum : Summable fun β : Fin d → ℕ ↦ r₀ ^ (∑ j : Fin d, β j) * ‖A β‖)
    (hQ_sum : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      HasSum (fun β : Fin d → ℕ ↦ (∏ j : Fin d, (ξ j) ^ (β j)) • A β) (Q ξ)) :
    IsStronglySubhomogeneousOn l U
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)) Q where
  isOpen := hU
  zero_mem := h0
  contracting :=
    isContractingGroup_toEuclideanCLM_diagonal fun j ↦ inv_pos.mpr (Nat.cast_pos.mpr (hn j))
  contDiffOn := hQ_cd
  bound := by
    intro k _ ε hε K hK
    let E := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)
    have hEc : E.IsContractingGroup :=
      isContractingGroup_toEuclideanCLM_diagonal fun j ↦ inv_pos.mpr (Nat.cast_pos.mpr (hn j))
    let w : (Fin d → ℕ) → ℝ := fun β ↦ ∑ j : Fin d, (β j : ℝ) / (n j : ℝ)
    let ρ : ℝ := ((∏ j : Fin d, n j : ℕ) : ℝ)⁻¹
    have hρ_pos : 0 < ρ := inv_pos.mpr (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ hn j))
    let S : Finset (Fin d → ℕ) := Fintype.piFinset fun j ↦ Finset.range (4 * n j + 1)
    have hnotS (β : Fin d → ℕ) (hβ : β ∉ S) : 4 ≤ w β := by
      simp only [S, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hβ
      obtain ⟨j₀, hj₀⟩ := hβ
      have h4_le : 4 ≤ (β j₀ : ℝ) / (n j₀ : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (hn j₀))]
        have hj₀' : (4 * n j₀ + 1 : ℝ) ≤ (β j₀ : ℝ) := by exact_mod_cast hj₀
        linarith
      dsimp only [w]
      exact h4_le.trans (Finset.single_le_sum (f := fun j ↦ (β j : ℝ) / (n j : ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_univ j₀))
    let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
      ∑ β ∈ S, |∏ i ∈ Finset.range k, (w β - (i : ℝ))| * |∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖
    have hg₁_cont : Continuous g₁ := continuous_finsetSum S fun β _ ↦ (continuous_const.mul
      (continuous_abs.comp (continuous_finsetProd Finset.univ fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).continuous.pow _)))).mul continuous_const
    obtain ⟨M, hM⟩ := hK.bddAbove_image hg₁_cont.continuousOn
    let M₁ : ℝ := max M 0
    obtain ⟨Ck, hCk_pos, hCk⟩ := exists_bound_add_pow_mul_half_pow k
    let M₂ : ℝ := Ck * ∑' β : Fin d → ℕ, r₀ ^ (∑ j : Fin d, β j) * ‖A β‖
    obtain ⟨δ₁, hδ₁, hξ_lt⟩ := hEc.exists_norm_rpowEnd_apply_lt_of_isCompact (half_pos hr₀) hK
    let δa : ℝ := ((ε / 2) / (M₁ + 1)) ^ ρ⁻¹
    let δb : ℝ := (ε / 2) / (M₂ + 1)
    let δ : ℝ := min (min 1 δ₁) (min (δ₁ ^ 2) (min δa δb))
    have hM₁0 : 0 ≤ M₁ := le_max_right _ _
    have hM₂0 : 0 ≤ M₂ := mul_nonneg hCk_pos.le (tsum_nonneg fun _ ↦ by positivity)
    have hδa_pos : 0 < δa := Real.rpow_pos_of_pos (div_pos (half_pos hε) (by positivity)) _
    have hδb_pos : 0 < δb := div_pos (half_pos hε) (by positivity)
    refine ⟨δ, lt_min (lt_min one_pos hδ₁) (lt_min (sq_pos_of_pos hδ₁) (lt_min hδa_pos hδb_pos)),
      fun r hr ξ hξ ↦ ?_⟩
    have hr_pos : 0 < r := hr.1
    have hr_lt1 : r < 1 := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hr_ltδ₁ : r < δ₁ := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hsqrt_pos : 0 < √r := Real.sqrt_pos.mpr hr_pos
    have hsqrt_ltδ₁ : √r < δ₁ :=
      (Real.sqrt_lt' hδ₁).mpr (hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_le_δa : r ≤ δa :=
      (hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hr_le_δb : r ≤ δb :=
      (hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
    refine ⟨hball (mem_closedBall_zero_iff.mpr
      ((hξ_lt r ⟨hr_pos, hr_ltδ₁⟩ ξ hξ).le.trans (half_le_self hr₀.le))), ?_⟩
    let T : (Fin d → ℕ) → F := fun β ↦
      ((∏ i ∈ Finset.range k, (w β - (i : ℝ))) * r ^ (w β)) •
        ((∏ j : Fin d, (ξ j) ^ (β j)) • A β)
    have hT_all (β : Fin d → ℕ) :
        ‖T β‖ ≤ r ^ (w β / 2) * Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖) := by
      have hsplit : r ^ (w β) = r ^ (w β / 2) * (√r) ^ (w β) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; ring
      have hmb := weighted_monomial_term_bound n hn hsqrt_pos.le hr₀.le hCk (A β) β
        (term_norm_le_of_rpowEnd_norm_le n hsqrt_pos
          (hξ_lt (√r) ⟨hsqrt_pos, hsqrt_ltδ₁⟩ ξ hξ).le β)
      dsimp [T]
      rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hr_pos _).le,
        Real.norm_eq_abs, hsplit]
      calc |∏ i ∈ Finset.range k, (w β - (i : ℝ))| * (r ^ (w β / 2) * (√r) ^ (w β)) *
              (|∏ j : Fin d, (ξ j) ^ (β j)| * ‖A β‖)
          = r ^ (w β / 2) * (|∏ i ∈ Finset.range k, (w β - (i : ℝ))| *
              ((√r) ^ (w β) * |∏ j : Fin d, (ξ j) ^ (β j)|) * ‖A β‖) := by ring
        _ ≤ r ^ (w β / 2) * (Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖)) := by gcongr
        _ = r ^ (w β / 2) * Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖) := by ring
    have hT_summable : Summable (fun β ↦ ‖T β‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun β ↦ ?_) (hsum.mul_left Ck)
      have hr_le1 : r ^ (w β / 2) ≤ 1 :=
        Real.rpow_le_one hr_pos.le hr_lt1.le
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) two_pos.le)
      calc ‖T β‖ ≤ r ^ (w β / 2) * Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖) := hT_all β
        _ ≤ 1 * Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖) := by gcongr
        _ = Ck * (r₀ ^ (∑ j : Fin d, β j) * ‖A β‖) := by ring
    have hsmul_eq : r ^ k • iteratedDeriv k (fun s : ℝ ↦ Q (E.rpowEnd s ξ)) r = ∑' β, T β := by
      rw [iteratedDeriv_weighted_rpowEnd n hn hr₀ hsum hQ_sum
        (fun t ht ↦ hξ_lt t ht ξ hξ) k ⟨hr_pos, hr_ltδ₁⟩]
      have hT_sum_base : Summable fun β : Fin d → ℕ ↦
          ((∏ i ∈ Finset.range k, (w β - (i : ℝ))) * r ^ (w β - (k : ℝ))) •
            ((∏ j : Fin d, (ξ j) ^ (β j)) • A β) := by
        refine Summable.of_norm_bounded (hT_summable.mul_left (r⁻¹ ^ k)) fun β ↦ ?_
        have hr_sub : r ^ (w β - (k : ℝ)) = r⁻¹ ^ k * r ^ (w β) := by
          rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg hr_pos.le,
            Real.rpow_natCast, inv_pow, mul_comm]
        dsimp [T]
        simp only [norm_smul, norm_mul, Real.norm_eq_abs, hr_sub,
          abs_of_pos (Real.rpow_pos_of_pos hr_pos _), abs_of_pos (pow_pos (inv_pos.mpr hr_pos) k)]
        exact le_of_eq (by ring)
      have hmap := (r ^ k • ContinuousLinearMap.id ℝ F).map_tsum hT_sum_base
      change r ^ k • ∑' β : Fin d → ℕ,
          ((∏ i ∈ Finset.range k, (w β - (i : ℝ))) * r ^ (w β - (k : ℝ))) •
            ((∏ j : Fin d, (ξ j) ^ (β j)) • A β) =
          ∑' β : Fin d → ℕ, (r ^ k : ℝ) •
            (((∏ i ∈ Finset.range k, (w β - (i : ℝ))) * r ^ (w β - (k : ℝ))) •
              ((∏ j : Fin d, (ξ j) ^ (β j)) • A β)) at hmap
      dsimp only [w] at hmap
      rw [hmap]
      refine tsum_congr fun β ↦ ?_
      dsimp [T, w]
      rw [smul_smul]
      congr 1
      have hpow_mul : r ^ k * r ^ (w β - (k : ℝ)) = r ^ (w β) := by
        rw [← Real.rpow_natCast r k, ← Real.rpow_add hr_pos]
        congr 1; ring
      dsimp only [w] at hpow_mul
      rw [mul_left_comm, hpow_mul]
    have hS_bound : ∑ β ∈ S, ‖T β‖ ≤ r * (ε / 2) :=
      weighted_finite_sum_le n hn A hQ_wt S k hr_pos hr_lt1 hM₁0 hε hr_le_δa
        (by dsimp [δa, ρ]; exact Real.rpow_inv_rpow (by positivity) hρ_pos.ne') ξ
        ((hM ⟨ξ, hξ, rfl⟩).trans (le_max_left M 0))
    have hSc_bound : ∑' β : {β : Fin d → ℕ // β ∉ S}, ‖T β.1‖ ≤ r * (ε / 2) :=
      weighted_tail_sum_le n A S hr_pos hr_lt1 hr₀ hCk_pos hε hsum hnotS T hT_all hT_summable
        hr_le_δb
    calc ‖r ^ k • iteratedDeriv k (fun s : ℝ ↦ Q (E.rpowEnd s ξ)) r‖
        = ‖∑' β, T β‖ := by rw [hsmul_eq]
      _ ≤ ∑' β, ‖T β‖ := norm_tsum_le_tsum_norm hT_summable
      _ = (∑ β ∈ S, ‖T β‖) + ∑' β : {β : Fin d → ℕ // β ∉ S}, ‖T β.1‖ :=
          (hT_summable.sum_add_tsum_subtype_compl S).symm
      _ ≤ r * (ε / 2) + r * (ε / 2) := add_le_add hS_bound hSc_bound
      _ = ε * r := by ring

/-- Weighted multivariate power-series criterion for strong subhomogeneity of every order `l : ℕ`
(from a closed ball around `0` contained in `U`). -/
theorem forall_isStronglySubhomogeneousOn_of_weightedPowerSeries
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    (n : Fin d → ℕ) (hn : ∀ j, 0 < n j) (A : (Fin d → ℕ) → F)
    {Q : EuclideanSpace ℝ (Fin d) → F} (hQ_cd : ContDiffOn ℝ ∞ Q U)
    (hQ_wt : ∀ β : Fin d → ℕ, A β ≠ 0 → 1 < ∑ j : Fin d, (β j : ℝ) / (n j : ℝ))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ ⊆ U)
    (hsum : Summable fun β : Fin d → ℕ ↦ r₀ ^ (∑ j : Fin d, β j) * ‖A β‖)
    (hQ_sum : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      HasSum (fun β : Fin d → ℕ ↦ (∏ j : Fin d, (ξ j) ^ (β j)) • A β) (Q ξ)) :
    ∀ l : ℕ, IsStronglySubhomogeneousOn l U
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)) Q :=
  fun l ↦ isStronglySubhomogeneousOn_of_weightedPowerSeries l hU h0 n hn A
    (hQ_cd.of_le (mod_cast le_top)) hQ_wt hr₀ hball hsum hQ_sum

/-- Open-neighborhood weighted multivariate power-series criterion for strong subhomogeneity of
every order `l : ℕ`: if `Q` is smooth on `U` and expands on an open neighborhood `O ⊆ U` of `0`
as an absolutely convergent weighted power series with all nonzero terms of weighted degree
`> 1`, then `Q` is strongly subhomogeneous of every order on `U`. -/
theorem forall_isStronglySubhomogeneousOn_of_weightedPowerSeries_open
    {U O : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hO : IsOpen O) (h0O : (0 : EuclideanSpace ℝ (Fin d)) ∈ O) (hOU : O ⊆ U)
    (n : Fin d → ℕ) (hn : ∀ j, 0 < n j) (A : (Fin d → ℕ) → F)
    {Q : EuclideanSpace ℝ (Fin d) → F} (hQ_cd : ContDiffOn ℝ ∞ Q U)
    (hQ_wt : ∀ β : Fin d → ℕ, A β ≠ 0 → 1 < ∑ j : Fin d, (β j : ℝ) / (n j : ℝ))
    (hsum : ∀ ξ ∈ O, Summable fun β : Fin d → ℕ ↦ ‖(∏ j : Fin d, (ξ j) ^ (β j)) • A β‖)
    (hQ_sum : ∀ ξ ∈ O, HasSum (fun β : Fin d → ℕ ↦ (∏ j : Fin d, (ξ j) ^ (β j)) • A β) (Q ξ)) :
    ∀ l : ℕ, IsStronglySubhomogeneousOn l U
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ (n j : ℝ)⁻¹)) Q := by
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hO 0 h0O
  let r₀ : ℝ := R / (2 * (√(d : ℝ) + 1))
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  let ξ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ r₀)
  have hξ₀_norm : ‖ξ₀‖ = √(d : ℝ) * r₀ := by
    rw [EuclideanSpace.norm_eq]
    have hsum_sq : ∑ _j : Fin d, ‖ξ₀ _j‖ ^ 2 = (d : ℝ) * r₀ ^ 2 := by
      simp [ξ₀, Real.norm_of_nonneg hr₀.le]
    rw [hsum_sq, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr₀.le]
  have hfrac : √(d : ℝ) / (2 * (√(d : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith [Real.sqrt_nonneg (d : ℝ)]
  have hξ₀_mem_O : ξ₀ ∈ O := by
    refine hballR (mem_ball_zero_iff.mpr ?_)
    rw [hξ₀_norm]
    calc √(d : ℝ) * r₀
        = R * (√(d : ℝ) / (2 * (√(d : ℝ) + 1))) := by dsimp [r₀]; ring
      _ < R * (1 / 2) := mul_lt_mul_of_pos_left hfrac hR
      _ < R := by linarith
  have hball_r₀_O : closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ ⊆ O := by
    intro x hx
    refine hballR (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt ?_))
    dsimp [r₀]
    rw [div_lt_iff₀ (by positivity)]
    have hge1 : 1 ≤ √(d : ℝ) + 1 := by linarith [Real.sqrt_nonneg (d : ℝ)]
    nlinarith
  have hsum_r₀ : Summable fun β : Fin d → ℕ ↦ r₀ ^ (∑ j : Fin d, β j) * ‖A β‖ := by
    refine (hsum ξ₀ hξ₀_mem_O).congr fun β ↦ ?_
    have hprod : ∏ j : Fin d, (ξ₀ j) ^ (β j) = r₀ ^ (∑ j : Fin d, β j) := by
      simp [ξ₀, Finset.prod_pow_eq_pow_sum]
    rw [hprod, norm_smul, Real.norm_of_nonneg (pow_nonneg hr₀.le _)]
  exact forall_isStronglySubhomogeneousOn_of_weightedPowerSeries hU (hOU h0O) n hn A hQ_cd hQ_wt
    hr₀ (hball_r₀_O.trans hOU) hsum_r₀ fun ξ hξ ↦ hQ_sum ξ (hball_r₀_O hξ)

end WeightedPowerSeries

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Positive 1D polynomial witness: `x ↦ x ^ 3` on `ℝ` is strongly subhomogeneous of every order
`l : ℕ` on `Set.univ` with respect to `2⁻¹ • 1`. -/
theorem isStronglySubhomogeneousOn_pow_three :
    ∀ l : ℕ, IsStronglySubhomogeneousOn l univ ((2⁻¹ : ℝ) • (1 : ℝ →L[ℝ] ℝ))
      (fun x : ℝ ↦ x ^ 3) := by
  intro l
  refine ⟨isOpen_univ, mem_univ _, isContractingGroup_smul_one (by norm_num),
    (contDiff_id.pow 3).contDiffOn, ?_⟩
  intro k _ ε hε K hK
  let Ck : ℝ := |∏ i ∈ Finset.range k, ((3 / 2 : ℝ) - (i : ℝ))| + 1
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_id.pow 3).norm.continuousOn
  let M' : ℝ := max M 0 + 1
  have hC_pos : 0 < Ck * M' := mul_pos (by dsimp [Ck]; positivity) (by dsimp [M']; positivity)
  let τ : ℝ := (ε / (Ck * M')) ^ (2 : ℝ)
  refine ⟨τ, Real.rpow_pos_of_pos (div_pos hε hC_pos) _, fun t ht ξ hξ ↦ ⟨mem_univ _, ?_⟩⟩
  have ht0 : 0 < t := ht.1
  have hev : (fun s : ℝ ↦ (((2⁻¹ : ℝ) • (1 : ℝ →L[ℝ] ℝ)).rpowEnd s ξ) ^ 3) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (s ^ (3 / 2 : ℝ)) * ξ ^ 3 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht0] with s hs
    rw [rpowEnd_smul_one 2⁻¹ hs, smul_apply, one_apply_eq_self, smul_eq_mul, mul_pow,
      ← Real.rpow_natCast (s ^ (2⁻¹ : ℝ)) 3, ← Real.rpow_mul hs.le]
    norm_num
  have hiter : iteratedDeriv k
      (fun s : ℝ ↦ (((2⁻¹ : ℝ) • (1 : ℝ →L[ℝ] ℝ)).rpowEnd s ξ) ^ 3) t =
      ((∏ i ∈ Finset.range k, ((3 / 2 : ℝ) - (i : ℝ))) * t ^ ((3 / 2 : ℝ) - (k : ℝ))) *
        ξ ^ 3 := by
    rw [hev.iteratedDeriv_eq, iteratedDeriv_mul_const_field,
      iteratedDeriv_rpow_const (3 / 2 : ℝ) k ht0]
  have h1 : t ^ k * t ^ ((3 / 2 : ℝ) - (k : ℝ)) = t * t ^ (1 / 2 : ℝ) := by
    calc t ^ k * t ^ ((3 / 2 : ℝ) - (k : ℝ))
        = t ^ (k : ℝ) * t ^ ((3 / 2 : ℝ) - (k : ℝ)) := by rw [Real.rpow_natCast]
      _ = t ^ ((k : ℝ) + ((3 / 2 : ℝ) - (k : ℝ))) := (Real.rpow_add ht0 _ _).symm
      _ = t ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by congr 1; ring
      _ = t * t ^ (1 / 2 : ℝ) := by rw [Real.rpow_add ht0, Real.rpow_one]
  have ht_half : t ^ (1 / 2 : ℝ) ≤ ε / (Ck * M') := by
    have hτ_half : τ ^ (1 / 2 : ℝ) = ε / (Ck * M') := by
      dsimp [τ]
      rw [← Real.rpow_mul (div_pos hε hC_pos).le]
      norm_num
    exact (Real.rpow_le_rpow ht0.le ht.2.le (by norm_num)).trans_eq hτ_half
  have hξ_le : |ξ ^ 3| ≤ M' :=
    (hM ⟨ξ, hξ, rfl⟩).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
  rw [hiter, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (pow_pos ht0 k), abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  calc t ^ k * (|∏ i ∈ Finset.range k, ((3 / 2 : ℝ) - (i : ℝ))| * t ^ ((3 / 2 : ℝ) - (k : ℝ)) *
          |ξ ^ 3|)
      = (t ^ k * t ^ ((3 / 2 : ℝ) - (k : ℝ))) *
          |∏ i ∈ Finset.range k, ((3 / 2 : ℝ) - (i : ℝ))| * |ξ ^ 3| := by ring
    _ ≤ (t ^ k * t ^ ((3 / 2 : ℝ) - (k : ℝ))) * Ck * |ξ ^ 3| := by
        have hCk_le : |∏ i ∈ Finset.range k, ((3 / 2 : ℝ) - (i : ℝ))| ≤ Ck :=
          le_add_of_nonneg_right zero_le_one
        have hpos_t : 0 ≤ t ^ k * t ^ ((3 / 2 : ℝ) - (k : ℝ)) :=
          mul_nonneg (pow_pos ht0 k).le (Real.rpow_pos_of_pos ht0 _).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCk_le hpos_t) (abs_nonneg _)
    _ = t * (t ^ (1 / 2 : ℝ) * Ck * |ξ ^ 3|) := by rw [h1]; ring
    _ ≤ t * ((ε / (Ck * M')) * Ck * M') := by gcongr
    _ = ε * t := by rw [mul_assoc (ε / (Ck * M')) Ck M', div_mul_cancel₀ _ hC_pos.ne', mul_comm]

/-- Positive 2D weighted polynomial witness via the weighted power-series theorem:
`(x, y) ↦ x ^ 4 + y ^ 5` on `EuclideanSpace ℝ (Fin 2)` is strongly subhomogeneous of every order
with respect to `diag(1/2, 1/4)`. -/
theorem isStronglySubhomogeneousOn_pow_four_add_pow_five :
    ∀ l : ℕ, IsStronglySubhomogeneousOn l univ
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun j : Fin 2 ↦ (([2, 4][j] : ℕ) : ℝ)⁻¹))
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0) ^ 4 + (ξ 1) ^ 5) := by
  let n : Fin 2 → ℕ := fun j ↦ [2, 4][j]
  have hn : ∀ j, 0 < n j := fun j ↦ by fin_cases j <;> simp [n]
  let β₁ : Fin 2 → ℕ := fun j ↦ if j = 0 then 4 else 0
  let β₂ : Fin 2 → ℕ := fun j ↦ if j = 0 then 0 else 5
  have hne : β₁ ≠ β₂ := fun h ↦ by have := congrFun h 0; simp [β₁, β₂] at this
  let A : (Fin 2 → ℕ) → ℝ := fun β ↦ if β = β₁ ∨ β = β₂ then 1 else 0
  have hQ_cd : ContDiffOn ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0) ^ 4 + (ξ 1) ^ 5) univ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 4).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 5)).contDiffOn
  have hQ_wt : ∀ β : Fin 2 → ℕ, A β ≠ 0 → 1 < ∑ j : Fin 2, (β j : ℝ) / (n j : ℝ) := by
    intro β hA
    have hmem : β = β₁ ∨ β = β₂ := by by_contra h; simp [A, h] at hA
    rcases hmem with rfl | rfl <;> · simp [Fin.sum_univ_two, β₁, β₂, n]; norm_num
  have hsum : Summable fun β : Fin 2 → ℕ ↦ (1 : ℝ) ^ (∑ j : Fin 2, β j) * ‖A β‖ :=
    summable_of_ne_finset_zero (s := {β₁, β₂}) fun β hβ ↦ by
      have hnot : ¬ (β = β₁ ∨ β = β₂) := by simpa using hβ
      simp [A, hnot]
  have hQ_sum : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      HasSum (fun β : Fin 2 → ℕ ↦ (∏ j : Fin 2, (ξ j) ^ (β j)) • A β)
        ((ξ 0) ^ 4 + (ξ 1) ^ 5) := by
    intro ξ _
    have hfin : ∑ β ∈ ({β₁, β₂} : Finset (Fin 2 → ℕ)),
        (∏ j : Fin 2, (ξ j) ^ (β j)) • A β = (ξ 0) ^ 4 + (ξ 1) ^ 5 := by
      rw [Finset.sum_pair hne]; simp [A, β₁, β₂, Fin.prod_univ_two]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun β hβ ↦ by
      have hnot : ¬ (β = β₁ ∨ β = β₂) := by simpa using hβ
      simp [A, hnot]
  exact forall_isStronglySubhomogeneousOn_of_weightedPowerSeries isOpen_univ (mem_univ _)
    n hn A hQ_cd hQ_wt one_pos (subset_univ _) hsum hQ_sum

/-- Positive non-polynomial analytic witness via the weighted power-series theorem:
`ξ ↦ Real.exp ((ξ 0) ^ 3) - 1` on `EuclideanSpace ℝ (Fin 1)` is strongly subhomogeneous of every
order with respect to `diag(1/2)`. -/
theorem isStronglySubhomogeneousOn_exp_pow_three_sub_one :
    ∀ l : ℕ, IsStronglySubhomogeneousOn l univ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun _ : Fin 1 ↦ (2⁻¹ : ℝ)))
      (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp ((ξ 0) ^ 3) - 1) := by
  let n : Fin 1 → ℕ := fun _ ↦ 2
  have hn : ∀ j : Fin 1, 0 < n j := fun _ ↦ by norm_num
  let A : (Fin 1 → ℕ) → ℝ := fun β ↦
    if 3 ∣ β 0 ∧ β 0 ≠ 0 then ((β 0 / 3).factorial : ℝ)⁻¹ else 0
  have hQ_cd : ContDiffOn ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp ((ξ 0) ^ 3) - 1) univ :=
    ((Real.contDiff_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.pow 3)).sub
      contDiff_const).contDiffOn
  have hQ_wt : ∀ β : Fin 1 → ℕ, A β ≠ 0 → 1 < ∑ j : Fin 1, (β j : ℝ) / (n j : ℝ) := by
    intro β hA
    have hcond : 3 ∣ β 0 ∧ β 0 ≠ 0 := by by_contra h; simp [A, h] at hA
    obtain ⟨m, hm⟩ := hcond.1
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hcond.2 (by simp [hm, hm0])
    have h3_le : (3 : ℝ) ≤ (β 0 : ℝ) := by rw [hm]; exact_mod_cast (by omega : 3 ≤ 3 * m)
    simp only [Fin.sum_univ_one, Fin.isValue, n, Nat.cast_ofNat]
    linarith
  let emb : ℕ ↪ (Fin 1 → ℕ) :=
    ⟨fun k _ ↦ 3 * (k + 1), fun a b h ↦ by
      have h0 : (3 * (a + 1) : ℕ) = 3 * (b + 1) := congrFun h 0
      omega⟩
  have hnot_range {β : Fin 1 → ℕ} (hβ : β ∉ Set.range emb) : ¬ (3 ∣ β 0 ∧ β 0 ≠ 0) := by
    rintro ⟨⟨m, hm⟩, hne⟩
    have hm0 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0' ↦ hne (by simp [hm, hm0'])
    refine hβ ⟨m - 1, funext fun j ↦ ?_⟩
    fin_cases j
    change 3 * (m - 1 + 1) = β 0
    omega
  have hk_cond (k : ℕ) : 3 ∣ emb k 0 ∧ emb k 0 ≠ 0 :=
    ⟨⟨k + 1, rfl⟩, by change 3 * (k + 1) ≠ 0; omega⟩
  have hk_div (k : ℕ) : emb k 0 / 3 = k + 1 := by
    change 3 * (k + 1) / 3 = k + 1
    exact Nat.mul_div_right _ (by decide)
  have hsum_nat : Summable fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ :=
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial 1)).congr fun k ↦ by
      simp [one_div]
  have hsum : Summable fun β : Fin 1 → ℕ ↦ (1 : ℝ) ^ (∑ j : Fin 1, β j) * ‖A β‖ := by
    refine (Function.Injective.summable_iff emb.injective fun β hβ ↦ by
      simp [A, hnot_range hβ]).mp (hsum_nat.congr fun k ↦ by simp [A, hk_cond k, hk_div k])
  have hQ_sum : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      HasSum (fun β : Fin 1 → ℕ ↦ (∏ j : Fin 1, (ξ j) ^ (β j)) • A β)
        (Real.exp ((ξ 0) ^ 3) - 1) := by
    intro ξ _
    have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ((ξ 0) ^ 3) ^ k)
        (Real.exp ((ξ 0) ^ 3)) := by
      simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((ξ 0) ^ 3)
    have hshift : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * ((ξ 0) ^ 3) ^ (k + 1))
        (Real.exp ((ξ 0) ^ 3) - 1) := by
      have h0 : ((0 : ℕ).factorial : ℝ)⁻¹ * ((ξ 0) ^ 3) ^ 0 = 1 := by simp
      simpa [h0, add_sub_cancel_left] using (hasSum_nat_add_iff' 1).mpr hexp
    refine (Function.Injective.hasSum_iff emb.injective fun β hβ ↦ by
      simp [A, hnot_range hβ]).mp (hshift.congr_fun fun k ↦ ?_)
    simp only [Function.comp_apply, Fin.prod_univ_one, Fin.isValue, smul_eq_mul, A,
      ite_eq_left_iff.mpr fun h ↦ absurd (hk_cond k) h, hk_div k]
    have hemb : emb k 0 = 3 * (k + 1) := rfl
    rw [hemb, ← pow_mul, mul_comm 3 (k + 1), mul_comm]
  simpa only [Nat.cast_ofNat, n] using
    forall_isStronglySubhomogeneousOn_of_weightedPowerSeries isOpen_univ (mem_univ _)
      n hn A hQ_cd hQ_wt one_pos (subset_univ _) hsum hQ_sum

/-- Negative witness: `x ↦ x ^ 2` on `ℝ` is NOT subhomogeneous with respect to `2⁻¹ • 1`. -/
theorem not_isSubhomogeneousOn_sq :
    ¬ IsSubhomogeneousOn univ ((2⁻¹ : ℝ) • (1 : ℝ →L[ℝ] ℝ)) (fun x : ℝ ↦ x ^ 2) := by
  intro hsub
  obtain ⟨τ, hτ, hbound⟩ := hsub.bound (by norm_num : (0 : ℝ) < 1 / 2)
    (isCompact_singleton (x := (1 : ℝ)))
  let t : ℝ := τ / 2
  have ht : t ∈ Ioo 0 τ := ⟨half_pos hτ, half_lt_self hτ⟩
  have hle := (hbound ht (mem_singleton (1 : ℝ))).2
  rw [rpowEnd_smul_one 2⁻¹ ht.1, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
    ← Real.rpow_natCast (t ^ (2⁻¹ : ℝ)) 2, ← Real.rpow_mul ht.1.le,
    show (2⁻¹ : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, Real.norm_of_nonneg ht.1.le] at hle
  linarith [ht.1]

/-- Negative sharpness witness for weights: `(x, y) ↦ x ^ 4 + y ^ 4` on
`EuclideanSpace ℝ (Fin 2)` is NOT subhomogeneous with respect to `diag(1/2, 1/4)` because `y ^ 4`
has weighted degree `4 / 4 = 1` (not `> 1`). -/
theorem not_isSubhomogeneousOn_pow_four_add_pow_four :
    ¬ IsSubhomogeneousOn univ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j : Fin 2 ↦ (([2, 4][j] : ℕ) : ℝ)⁻¹))
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0) ^ 4 + (ξ 1) ^ 4) := by
  intro hsub
  let η₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  obtain ⟨τ, hτ, hbound⟩ := hsub.bound (by norm_num : (0 : ℝ) < 1 / 2)
    (isCompact_singleton (x := η₀))
  let t : ℝ := τ / 2
  have ht : t ∈ Ioo 0 τ := ⟨half_pos hτ, half_lt_self hτ⟩
  have hle := (hbound ht (mem_singleton η₀)).2
  rw [rpowEnd_toEuclideanCLM_diagonal _ ht.1 η₀ 0,
    rpowEnd_toEuclideanCLM_diagonal _ ht.1 η₀ 1] at hle
  have h0 : η₀ 0 = 0 := rfl
  have h1 : η₀ 1 = 1 := rfl
  have hval : ([2, 4][(1 : Fin 2)] : ℕ) = 4 := rfl
  rw [h0, h1, mul_zero, zero_pow (by norm_num), zero_add, mul_one, hval, Nat.cast_ofNat,
    ← Real.rpow_natCast (t ^ (4 : ℝ)⁻¹) 4, ← Real.rpow_mul ht.1.le,
    show (4 : ℝ)⁻¹ * (4 : ℕ) = 1 by norm_num, Real.rpow_one, Real.norm_of_nonneg ht.1.le] at hle
  linarith [ht.1]

end Witnesses

end ContinuousLinearMap
