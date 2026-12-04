/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Upper Courant--Fischer--Weyl Minimax and Discrete Eigenvalues Above `essentialSup`

Upper minimax theory above the top of the essential spectrum (`essentialSup T`) for bounded
self-adjoint operators `T : H →L[ℂ] H`, operator-norm Lipschitz continuity of minimax values,
and geometric multiplicity counting above `essentialSup T`.

## Main declarations

* `ContinuousLinearMap.subspaceRayleighSup`, `ContinuousLinearMap.rayleighSup`,
  `ContinuousLinearMap.courantMax`, `ContinuousLinearMap.discreteEigenvaluesAbove`,
  `ContinuousLinearMap.spectralSubspaceAbove`, `ContinuousLinearMap.eigenvalueCountAbove`
* `ContinuousLinearMap.courantMax_zero`, `ContinuousLinearMap.courantMax_antitone_index`,
  `ContinuousLinearMap.essentialSup_le_courantMax`, `ContinuousLinearMap.courantMax_mono`,
  `ContinuousLinearMap.courantMax_conj`, `ContinuousLinearMap.courantMax_add_smul`,
  `ContinuousLinearMap.courantMax_smul_of_nonneg`,
  `ContinuousLinearMap.le_courantMax_of_finrank_le`,
  `ContinuousLinearMap.lt_courantMax_of_finrank_le`,
  `ContinuousLinearMap.tendsto_courantMax_essentialSup`,
  `ContinuousLinearMap.essentialSup_mono`,
  `ContinuousLinearMap.abs_courantMinimax_sub_le`, `ContinuousLinearMap.abs_courantMax_sub_le`
* `ContinuousLinearMap.lt_eigenvalueCountBelow_iff_courantMinimax_lt`,
  `ContinuousLinearMap.eigenvalueCountBelow_eq_nat_iff`,
  `ContinuousLinearMap.lt_eigenvalueCountAbove_iff_lt_courantMax`,
  `ContinuousLinearMap.eigenvalueCountAbove_eq_nat_iff`,
  `ContinuousLinearMap.eigenvalueCountAbove_eq_tsum_finrank_ker`,
  `ContinuousLinearMap.lt_re_inner_of_mem_spectralSubspaceAbove`,
  `ContinuousLinearMap.finrank_spectralSubspaceAbove_eq_sum_finrank_ker`,
  `ContinuousLinearMap.courantMax_gt_iff_lt_finrank_spectralSubspaceAbove`,
  `ContinuousLinearMap.finrank_spectralSubspaceAbove_le_eigenvalueCountAbove`,
  `ContinuousLinearMap.eigenvalueCountAbove_harmonicDiagOp`
-/

public section

noncomputable section

open Filter Set Submodule Function
open scoped Topology ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Upper Rayleigh suprema and Courant--Fischer--Weyl max-min values -/

section UpperRayleighAndMinimax

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **subspace Rayleigh supremum** `sup {Re ⟪T x, x⟫ | x ∈ L, ‖x‖ = 1}`. -/
def subspaceRayleighSup (T : H →L[ℂ] H) (L : Submodule ℂ H) : ℝ :=
  -subspaceRayleighInf (-T) L

/-- Definitional unfolding of `ContinuousLinearMap.subspaceRayleighSup`. -/
theorem subspaceRayleighSup_def (T : H →L[ℂ] H) (L : Submodule ℂ H) :
    subspaceRayleighSup T L = -subspaceRayleighInf (-T) L := (rfl)

/-- The global **Rayleigh supremum** `S_max(T) := sup {Re ⟪T x, x⟫ | ‖x‖ = 1}`. -/
def rayleighSup (T : H →L[ℂ] H) : ℝ := -rayleighInf (-T)

/-- Definitional unfolding of `ContinuousLinearMap.rayleighSup`. -/
theorem rayleighSup_def (T : H →L[ℂ] H) : rayleighSup T = -rayleighInf (-T) := (rfl)

/-- The 0-indexed **upper Courant--Fischer--Weyl max-min value**
`M_n(T) := inf {subspaceRayleighSup T Lᗮ | dim L ≤ n}` for `T : H →L[ℂ] H`. -/
def courantMax (T : H →L[ℂ] H) (n : ℕ) : ℝ := -courantMinimax (-T) n

/-- Definitional unfolding of `ContinuousLinearMap.courantMax`. -/
theorem courantMax_def (T : H →L[ℂ] H) (n : ℕ) :
    courantMax T n = -courantMinimax (-T) n := (rfl)

@[simp] theorem subspaceRayleighSup_top (T : H →L[ℂ] H) :
    subspaceRayleighSup T ⊤ = rayleighSup T := by
  rw [subspaceRayleighSup_def, subspaceRayleighInf_top, rayleighSup_def]

@[simp] theorem rayleighSup_neg (T : H →L[ℂ] H) : rayleighSup (-T) = -rayleighInf T := by
  rw [rayleighSup_def, neg_neg]

@[simp] theorem rayleighInf_neg (T : H →L[ℂ] H) : rayleighInf (-T) = -rayleighSup T := by
  rw [rayleighSup_def, neg_neg]

/-- For every unit vector `x ∈ L`, `(⟪T x, x⟫_ℂ).re ≤ subspaceRayleighSup T L`. -/
theorem re_inner_le_subspaceRayleighSup {T : H →L[ℂ] H} {L : Submodule ℂ H} {x : H}
    (hxL : x ∈ L) (hx : ‖x‖ = 1) : (⟪T x, x⟫_ℂ).re ≤ subspaceRayleighSup T L := by
  have h := subspaceRayleighInf_le (T := -T) hxL hx
  simp only [neg_apply, inner_neg_left, Complex.neg_re] at h
  rw [subspaceRayleighSup_def]; linarith

/-- Upper bound criterion for `subspaceRayleighSup T L` on a nonzero subspace `L`. -/
theorem subspaceRayleighSup_le {T : H →L[ℂ] H} {L : Submodule ℂ H} (hL : L ≠ ⊥) {c : ℝ}
    (hc : ∀ x ∈ L, ‖x‖ = 1 → (⟪T x, x⟫_ℂ).re ≤ c) : subspaceRayleighSup T L ≤ c := by
  rw [subspaceRayleighSup_def, _root_.neg_le]
  exact le_subspaceRayleighInf hL fun x hxL hx1 ↦ by
    simp only [neg_apply, inner_neg_left, Complex.neg_re]; linarith [hc x hxL hx1]

/-- On an inner product space, `subspaceRayleighSup T L` equals the `sSup` of unit-sphere
Rayleigh quotients on `L` when `L ≠ ⊥`. -/
theorem subspaceRayleighSup_eq_sSup {T : H →L[ℂ] H} {L : Submodule ℂ H} (hL : L ≠ ⊥) :
    subspaceRayleighSup T L =
      sSup {r : ℝ | ∃ x : H, x ∈ L ∧ ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re} := by
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hne : {r : ℝ | ∃ x : H, x ∈ L ∧ ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re}.Nonempty := by
    let u : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    refine ⟨(⟪T u, u⟫_ℂ).re, u, L.smul_mem _ hvL, ?_, rfl⟩
    simp only [u, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hbdd : BddAbove {r : ℝ | ∃ x : H, x ∈ L ∧ ‖x‖ = 1 ∧ r = (⟪T x, x⟫_ℂ).re} := by
    refine ⟨‖T‖, ?_⟩
    rintro r ⟨x, _, hx1, rfl⟩
    calc (⟪T x, x⟫_ℂ).re ≤ ‖⟪T x, x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
      _ = ‖T‖ := by rw [hx1, mul_one, mul_one]
  exact le_antisymm
    (subspaceRayleighSup_le hL fun x hxL hx1 ↦ le_csSup hbdd ⟨x, hxL, hx1, rfl⟩)
    (csSup_le hne fun _ ⟨x, hxL, hx1, hr⟩ ↦ hr ▸ re_inner_le_subspaceRayleighSup hxL hx1)

/-- Homogeneous form of `re_inner_le_subspaceRayleighSup` for all `x ∈ L`. -/
theorem re_inner_le_subspaceRayleighSup_mul_norm_sq {T : H →L[ℂ] H} {L : Submodule ℂ H} {x : H}
    (hxL : x ∈ L) : (⟪T x, x⟫_ℂ).re ≤ subspaceRayleighSup T L * ‖x‖ ^ 2 := by
  have h := subspaceRayleighInf_mul_norm_sq_le (T := -T) hxL
  simp only [neg_apply, inner_neg_left, Complex.neg_re] at h
  rw [subspaceRayleighSup_def]; linarith

/-- For every unit vector `x : H`, `(⟪T x, x⟫_ℂ).re ≤ rayleighSup T`. -/
theorem re_inner_le_rayleighSup (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    (⟪T x, x⟫_ℂ).re ≤ rayleighSup T := by
  simpa using re_inner_le_subspaceRayleighSup Submodule.mem_top hx

/-- For every `x : H`, `(⟪T x, x⟫_ℂ).re ≤ rayleighSup T * ‖x‖ ^ 2`. -/
theorem re_inner_le_rayleighSup_mul_norm_sq (T : H →L[ℂ] H) (x : H) :
    (⟪T x, x⟫_ℂ).re ≤ rayleighSup T * ‖x‖ ^ 2 := by
  simpa using re_inner_le_subspaceRayleighSup_mul_norm_sq (T := T) (L := ⊤) Submodule.mem_top

/-- Upper bound criterion for `rayleighSup T` on a nontrivial inner product space. -/
theorem rayleighSup_le_of_forall_re_inner_le [Nontrivial H] (T : H →L[ℂ] H) {c : ℝ}
    (hc : ∀ x : H, ‖x‖ = 1 → (⟪T x, x⟫_ℂ).re ≤ c) : rayleighSup T ≤ c := by
  rw [← subspaceRayleighSup_top]
  exact subspaceRayleighSup_le top_ne_bot fun x _ hx ↦ hc x hx

/-- At index `0`, `courantMax T 0 = rayleighSup T`. -/
@[simp] theorem courantMax_zero (T : H →L[ℂ] H) : courantMax T 0 = rayleighSup T := by
  rw [courantMax_def, courantMinimax_zero, rayleighSup_def]

/-- `courantMax T` is antitone in the index `n`. -/
theorem courantMax_antitone_index (T : H →L[ℂ] H) : Antitone (courantMax T) := fun _ _ hmn ↦
  neg_le_neg (courantMinimax_mono_index (-T) hmn)

/-- `courantMax T n ≤ rayleighSup T` for every `n`. -/
theorem courantMax_le_rayleighSup (T : H →L[ℂ] H) (n : ℕ) : courantMax T n ≤ rayleighSup T := by
  simpa using courantMax_antitone_index T (Nat.zero_le n)

/-- Upper bound from a finite-dimensional constraint subspace of dimension `≤ n`. -/
theorem courantMax_le_of_subspace (T : H →L[ℂ] H) {L : Submodule ℂ H}
    (hL : FiniteDimensional ℂ L) {n : ℕ} (hdim : Module.finrank ℂ L ≤ n) :
    courantMax T n ≤ subspaceRayleighSup T Lᗮ := by
  rw [courantMax_def, subspaceRayleighSup_def]
  exact neg_le_neg (le_courantMinimax_of_subspace (-T) hL hdim)

/-- **Glazman trial-subspace lower bound**: if `V` is finite-dimensional with `n + 1 ≤ finrank V`
and `c * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re` on `V`, then `c ≤ courantMax T n`. -/
theorem le_courantMax_of_finrank_le (T : H →L[ℂ] H) {V : Submodule ℂ H}
    (hV : FiniteDimensional ℂ V) {n : ℕ} (hdim : n + 1 ≤ Module.finrank ℂ V) {c : ℝ}
    (hc : ∀ x ∈ V, c * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re) : c ≤ courantMax T n := by
  rw [courantMax_def, _root_.le_neg]
  exact courantMinimax_le_of_finrank_le (-T) hV hdim fun x hx ↦ by
    simp only [neg_apply, inner_neg_left, Complex.neg_re]; linarith [hc x hx]

/-- **Strict Glazman trial-subspace lower bound**: if `V` is finite-dimensional with
`n + 1 ≤ finrank V` and `c * ‖x‖ ^ 2 < (⟪T x, x⟫_ℂ).re` for nonzero `x ∈ V`, then
`c < courantMax T n`. -/
theorem lt_courantMax_of_finrank_le (T : H →L[ℂ] H) {V : Submodule ℂ H}
    (hV : FiniteDimensional ℂ V) {n : ℕ} (hdim : n + 1 ≤ Module.finrank ℂ V) {c : ℝ}
    (hc : ∀ x ∈ V, x ≠ 0 → c * ‖x‖ ^ 2 < (⟪T x, x⟫_ℂ).re) : c < courantMax T n := by
  rw [courantMax_def, _root_.lt_neg]
  exact courantMinimax_lt_of_finrank_le (-T) hV hdim fun x hx hx0 ↦ by
    simp only [neg_apply, inner_neg_left, Complex.neg_re]; linarith [hc x hx hx0]

/-- Loewner monotonicity of `courantMax` on infinite-dimensional inner product spaces. -/
theorem courantMax_mono (hH : ¬ FiniteDimensional ℂ H) {A B : H →L[ℂ] H}
    (hAB : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re) (n : ℕ) :
    courantMax A n ≤ courantMax B n := by
  rw [courantMax_def, courantMax_def, neg_le_neg_iff]
  exact courantMinimax_mono hH (fun x ↦ by
    simp only [neg_apply, inner_neg_left, Complex.neg_re]; linarith [hAB x]) n

/-- Shifting `T` by `(c : ℂ) • 1` shifts `courantMax T n` by `+ c`. -/
theorem courantMax_add_smul (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) (c : ℝ) (n : ℕ) :
    courantMax (T + (c : ℂ) • (1 : H →L[ℂ] H)) n = courantMax T n + c := by
  have heq : -(T + (c : ℂ) • (1 : H →L[ℂ] H)) = -T + ((-c : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    ext x; simp [Complex.ofReal_neg, neg_smul]; abel
  rw [courantMax_def, heq, courantMinimax_add_smul hH (-T) (-c) n, courantMax_def]
  ring

/-- Nonnegative real scaling of `courantMax`. -/
theorem courantMax_smul_of_nonneg (T : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    courantMax ((c : ℂ) • T) n = c * courantMax T n := by
  have heq : -((c : ℂ) • T) = (c : ℂ) • (-T) := by ext x; simp
  rw [courantMax_def, heq, courantMinimax_smul_of_nonneg (-T) hc n, courantMax_def]; ring

end UpperRayleighAndMinimax

section CompleteUpperMinimax

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private lemma neg_mem_spectrum_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {z : ℂ} : -z ∈ spectrum ℂ (-T) ↔ z ∈ spectrum ℂ T := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add]
  rw [show -(z • (1 : E →L[ℂ] E)) + T = -(z • 1 - T) by abel, IsUnit.neg_iff]

omit [CompleteSpace H] in
/-- `essentialSup (-T) = -essentialInf T`. -/
theorem essentialSup_neg (T : H →L[ℂ] H) : essentialSup (-T) = -essentialInf T := by
  have h := essentialInf_neg (-T)
  rw [neg_neg] at h
  linarith

omit [CompleteSpace H] in
private lemma realSpectrum_neg (T : H →L[ℂ] H) :
    realSpectrum (-T) = Neg.neg '' realSpectrum T := by
  ext x; simp only [mem_realSpectrum_iff, mem_image]
  refine ⟨fun hx ↦ ⟨-x, ?_, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · have h : -((-x : ℝ) : ℂ) ∈ spectrum ℂ (-T) := by
      simpa [Complex.ofReal_neg, neg_neg] using hx
    exact neg_mem_spectrum_neg_iff.mp h
  · rw [← hyx, Complex.ofReal_neg]; exact neg_mem_spectrum_neg_iff.mpr hy

/-- On a nontrivial complex Hilbert space, `rayleighSup T` is the greatest element of
`realSpectrum T` for self-adjoint `T`. -/
theorem isGreatest_realSpectrum_rayleighSup [Nontrivial H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : IsGreatest (realSpectrum T) (rayleighSup T) := by
  have hleast := isLeast_realSpectrum_rayleighInf (T := -T) hT.neg
  rw [rayleighInf_neg, realSpectrum_neg] at hleast
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, hy, hy_eq⟩ := hleast.1
    rwa [← neg_inj.mp hy_eq]
  · exact neg_le_neg_iff.mp (hleast.2 ⟨x, hx, rfl⟩)

/-- For self-adjoint `T` on an infinite-dimensional complex Hilbert space,
`essentialSup T ≤ rayleighSup T`. -/
theorem essentialSup_le_rayleighSup (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : essentialSup T ≤ rayleighSup T := by
  have h := rayleighInf_le_essentialInf hH hT.neg
  rw [rayleighInf_neg, essentialInf_neg] at h; linarith

/-- Unitary conjugation preserves `courantMax`. -/
theorem courantMax_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) (n : ℕ) :
    courantMax (e.conjStarAlgEquiv T) n = courantMax T n := by
  rw [courantMax_def, courantMax_def, show -(e.conjStarAlgEquiv T) = e.conjStarAlgEquiv (-T) from
    (map_neg e.conjStarAlgEquiv T).symm, courantMinimax_conj]

/-- On an infinite-dimensional complex Hilbert space, `essentialSup T ≤ courantMax T n`. -/
theorem essentialSup_le_courantMax (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (n : ℕ) : essentialSup T ≤ courantMax T n := by
  rw [courantMax_def, ← neg_neg (essentialSup T), neg_le_neg_iff, ← essentialInf_neg]
  exact courantMinimax_le_essentialInf hH hT.neg n

/-- For every bounded self-adjoint `T` on an infinite-dimensional Hilbert space,
`courantMax T n → essentialSup T`. -/
theorem tendsto_courantMax_essentialSup (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : Tendsto (courantMax T) atTop (𝓝 (essentialSup T)) := by
  have h := (tendsto_courantMinimax_essentialInf hH hT.neg).neg
  rw [essentialInf_neg, neg_neg] at h
  exact h

/-- **Loewner monotonicity of `essentialSup`**: if `A ≤ B` in quadratic form order on an
infinite-dimensional complex Hilbert space, then `essentialSup A ≤ essentialSup B`. -/
theorem essentialSup_mono (hH : ¬ FiniteDimensional ℂ H) {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAB : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re) : essentialSup A ≤ essentialSup B :=
  le_of_tendsto_of_tendsto (tendsto_courantMax_essentialSup hH hA)
    (tendsto_courantMax_essentialSup hH hB)
    (Eventually.of_forall fun n ↦ courantMax_mono hH hAB n)

omit [CompleteSpace H] in
/-- **Operator-norm Lipschitz continuity of `courantMinimax`**:
`|courantMinimax A n - courantMinimax B n| ≤ ‖A - B‖`. -/
theorem abs_courantMinimax_sub_le (hH : ¬ FiniteDimensional ℂ H) (A B : H →L[ℂ] H) (n : ℕ) :
    |courantMinimax A n - courantMinimax B n| ≤ ‖A - B‖ := by
  have hform (X Y : H →L[ℂ] H) (x : H) :
      (⟪X x, x⟫_ℂ).re ≤ (⟪(Y + (‖X - Y‖ : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re := by
    have hd : |(⟪(X - Y) x, x⟫_ℂ).re| ≤ ‖X - Y‖ * ‖x‖ ^ 2 := by
      calc |(⟪(X - Y) x, x⟫_ℂ).re| ≤ ‖⟪(X - Y) x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(X - Y) x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖X - Y‖ * ‖x‖) * ‖x‖ := by gcongr; exact (X - Y).le_opNorm x
        _ = ‖X - Y‖ * ‖x‖ ^ 2 := by ring
    have hre : (⟪(Y + (‖X - Y‖ : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re =
        (⟪Y x, x⟫_ℂ).re + ‖X - Y‖ * ‖x‖ ^ 2 := by
      simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
        Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      simp [sq]
    have hsub : (⟪(X - Y) x, x⟫_ℂ).re = (⟪X x, x⟫_ℂ).re - (⟪Y x, x⟫_ℂ).re := by
      simp [sub_apply]
    linarith [(abs_le.mp hd).2]
  have h1 : courantMinimax A n ≤ courantMinimax B n + ‖A - B‖ := by
    rw [← courantMinimax_add_smul hH B ‖A - B‖ n]
    exact courantMinimax_mono hH (hform A B) n
  have h2 : courantMinimax B n ≤ courantMinimax A n + ‖A - B‖ := by
    have h := courantMinimax_mono hH (hform B A) n
    rw [courantMinimax_add_smul hH A ‖B - A‖ n, norm_sub_rev B A] at h
    exact h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [CompleteSpace H] in
/-- **Operator-norm Lipschitz continuity of `courantMax`**:
`|courantMax A n - courantMax B n| ≤ ‖A - B‖`. -/
theorem abs_courantMax_sub_le (hH : ¬ FiniteDimensional ℂ H) (A B : H →L[ℂ] H) (n : ℕ) :
    |courantMax A n - courantMax B n| ≤ ‖A - B‖ := by
  rw [courantMax_def, courantMax_def, show -courantMinimax (-A) n - -courantMinimax (-B) n =
    -(courantMinimax (-A) n - courantMinimax (-B) n) by ring, abs_neg]
  have h := abs_courantMinimax_sub_le hH (-A) (-B) n
  rwa [show -A - -B = -(A - B) by abel, norm_neg] at h

end CompleteUpperMinimax

/-! ### Discrete eigenvalues and total multiplicity above `essentialSup` -/

section DiscreteAbove

section Defs

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]

/-- The set of real discrete eigenvalues strictly above `essentialSup T`. -/
def discreteEigenvaluesAbove (T : E →L[ℂ] E) : Set ℝ :=
  {μ : ℝ | μ ∈ realDiscreteSpectrum T ∧ essentialSup T < μ}

/-- Definitional unfolding of `ContinuousLinearMap.discreteEigenvaluesAbove`. -/
theorem discreteEigenvaluesAbove_def (T : E →L[ℂ] E) :
    discreteEigenvaluesAbove T = {μ : ℝ | μ ∈ realDiscreteSpectrum T ∧ essentialSup T < μ} := (rfl)

/-- Membership characterization of `discreteEigenvaluesAbove`. -/
@[simp, grind =] theorem mem_discreteEigenvaluesAbove_iff {T : E →L[ℂ] E} {μ : ℝ} :
    μ ∈ discreteEigenvaluesAbove T ↔ μ ∈ realDiscreteSpectrum T ∧ essentialSup T < μ := Iff.rfl

end Defs

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private lemma neg_mem_spec_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {z : ℂ} : -z ∈ spectrum ℂ (-T) ↔ z ∈ spectrum ℂ T := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add]
  rw [show -(z • (1 : E →L[ℂ] E)) + T = -(z • 1 - T) by abel, IsUnit.neg_iff]

omit [CompleteSpace H] in
/-- `discreteEigenvaluesAbove (-T) = Neg.neg '' discreteEigenvaluesBelow T`. -/
theorem discreteEigenvaluesAbove_neg (T : H →L[ℂ] H) :
    discreteEigenvaluesAbove (-T) = Neg.neg '' discreteEigenvaluesBelow T := by
  ext μ; simp only [mem_discreteEigenvaluesAbove_iff, mem_image, mem_discreteEigenvaluesBelow_iff]
  refine ⟨fun ⟨hspec, hsup⟩ ↦ ⟨-μ, ⟨?_, ?_⟩, neg_neg μ⟩, fun ⟨ν, ⟨hspec, hinf⟩, hν⟩ ↦ ?_⟩
  · rw [mem_realDiscreteSpectrum_iff, mem_discreteSpectrum_iff] at hspec ⊢
    refine ⟨?_, fun hess ↦ hspec.2 ?_⟩
    · have h : -((-μ : ℝ) : ℂ) ∈ spectrum ℂ (-T) := by simpa [Complex.ofReal_neg] using hspec.1
      exact neg_mem_spec_iff.mp h
    · rw [essentialSpectrum_neg]; exact ⟨((-μ : ℝ) : ℂ), hess, by simp⟩
  · rw [essentialSup_neg] at hsup; linarith
  · rw [← hν]; refine ⟨?_, ?_⟩
    · rw [mem_realDiscreteSpectrum_iff, mem_discreteSpectrum_iff] at hspec ⊢
      refine ⟨?_, fun hess ↦ hspec.2 ?_⟩
      · rw [Complex.ofReal_neg]; exact neg_mem_spec_iff.mpr hspec.1
      · rw [essentialSpectrum_neg, mem_image] at hess
        obtain ⟨w, hw, hweq⟩ := hess
        rw [Complex.ofReal_neg] at hweq
        exact (neg_inj.mp hweq) ▸ hw
    · rw [essentialSup_neg]; linarith

omit [CompleteSpace H] in
/-- `discreteEigenvaluesBelow (-T) = Neg.neg '' discreteEigenvaluesAbove T`. -/
theorem discreteEigenvaluesBelow_neg (T : H →L[ℂ] H) :
    discreteEigenvaluesBelow (-T) = Neg.neg '' discreteEigenvaluesAbove T := by
  have h := discreteEigenvaluesAbove_neg (-T); rw [neg_neg] at h
  ext μ; constructor
  · intro hμ; refine ⟨-μ, ?_, neg_neg μ⟩
    rw [h]; exact ⟨μ, hμ, rfl⟩
  · rintro ⟨ν, hν, hνeq⟩
    rw [← hνeq]
    have h' : ν ∈ Neg.neg '' discreteEigenvaluesBelow (-T) := h ▸ hν
    obtain ⟨x, hx, hxeq⟩ := h'
    rwa [← hxeq, neg_neg]

/-- Unitary conjugation preserves `discreteEigenvaluesAbove`. -/
theorem discreteEigenvaluesAbove_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    discreteEigenvaluesAbove (e.conjStarAlgEquiv T) = discreteEigenvaluesAbove T := by
  ext μ; simp only [mem_discreteEigenvaluesAbove_iff, realDiscreteSpectrum_conj, essentialSup_conj]

/-- Spectral subspace of self-adjoint `T` strictly above `a`: range of `E((a, ∞))`. -/
def spectralSubspaceAbove (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) : Submodule ℂ H :=
  ((T.realSpectralPVM hT).proj (Set.Ioi a) measurableSet_Ioi).range

/-- Definitional unfolding of `ContinuousLinearMap.spectralSubspaceAbove`. -/
theorem spectralSubspaceAbove_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    spectralSubspaceAbove T hT a =
      ((T.realSpectralPVM hT).proj (Set.Ioi a) measurableSet_Ioi).range := (rfl)

@[simp] theorem mem_spectralSubspaceAbove_iff (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ)
    (x : H) : x ∈ spectralSubspaceAbove T hT a ↔
      (T.realSpectralPVM hT).proj (Set.Ioi a) measurableSet_Ioi x = x :=
  (T.realSpectralPVM hT).mem_range_proj_iff measurableSet_Ioi x

/-- `spectralSubspaceAbove T hT a = (spectralSubspaceLE T hT a)ᗮ`. -/
theorem spectralSubspaceAbove_eq_orthogonal_spectralSubspaceLE (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (a : ℝ) :
    spectralSubspaceAbove T hT a = (spectralSubspaceLE T hT a)ᗮ :=
  (orthogonal_spectralSubspaceLE T hT a).symm

/-- Total geometric multiplicity (in `ℕ∞`) of discrete eigenvalues strictly above
`essentialSup T`. -/
def eigenvalueCountAbove (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : ℕ∞ :=
  eigenvalueCountBelow (-T) hT.neg

/-- Definitional unfolding of `ContinuousLinearMap.eigenvalueCountAbove`. -/
theorem eigenvalueCountAbove_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    eigenvalueCountAbove T hT = eigenvalueCountBelow (-T) hT.neg := (rfl)

/-- `n < eigenvalueCountBelow T hT` if and only if `courantMinimax T n < essentialInf T`. -/
theorem lt_eigenvalueCountBelow_iff_courantMinimax_lt (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n : ℕ) :
    (n : ℕ∞) < eigenvalueCountBelow T hT ↔ courantMinimax T n < essentialInf T := by
  constructor
  · intro hlt
    rcases (courantMinimax_le_essentialInf hH hT n).lt_or_eq with h | heq
    · exact h
    · exfalso; exact not_lt_of_ge (eigenvalueCountBelow_le_of_courantMinimax_eq hH hT heq) hlt
  · intro hlt
    let a := (courantMinimax T n + essentialInf T) / 2
    have ha : a < essentialInf T := by dsimp [a]; linarith
    have hn : n < Module.finrank ℂ (spectralSubspaceBelow T hT a) :=
      (courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow hH hT ha n).mp
        (by dsimp [a]; linarith)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hn)
      (finrank_spectralSubspaceBelow_le_eigenvalueCountBelow T hT ha)

/-- `eigenvalueCountBelow T hT = n` if and only if the first `n` minimax values lie below
`essentialInf T` and `courantMinimax T n = essentialInf T`. -/
theorem eigenvalueCountBelow_eq_nat_iff (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n : ℕ) :
    eigenvalueCountBelow T hT = (n : ℕ∞) ↔
      (∀ i < n, courantMinimax T i < essentialInf T) ∧ courantMinimax T n = essentialInf T := by
  constructor
  · intro heq
    refine ⟨fun i hi ↦ (lt_eigenvalueCountBelow_iff_courantMinimax_lt hH hT i).mp
      (heq ▸ Nat.cast_lt.mpr hi), ?_⟩
    by_contra hne
    have hlt := (courantMinimax_le_essentialInf hH hT n).lt_of_ne hne
    have hlt' := (lt_eigenvalueCountBelow_iff_courantMinimax_lt hH hT n).mpr hlt
    rw [heq] at hlt'; exact (lt_irrefl _ hlt')
  · rintro ⟨hlt, heq⟩
    refine le_antisymm (eigenvalueCountBelow_le_of_courantMinimax_eq hH hT heq) ?_
    rcases n with _ | m
    · exact bot_le
    · have hsucc := (lt_eigenvalueCountBelow_iff_courantMinimax_lt hH hT m).mpr
        (hlt m (Nat.lt_succ_self m))
      simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hsucc

/-- `n < eigenvalueCountAbove T hT` if and only if `essentialSup T < courantMax T n`. -/
theorem lt_eigenvalueCountAbove_iff_lt_courantMax (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n : ℕ) :
    (n : ℕ∞) < eigenvalueCountAbove T hT ↔ essentialSup T < courantMax T n := by
  rw [eigenvalueCountAbove_def, lt_eigenvalueCountBelow_iff_courantMinimax_lt hH hT.neg n,
    courantMax_def, essentialInf_neg]; constructor <;> intro h <;> linarith

/-- `eigenvalueCountAbove T hT = n` if and only if the first `n` upper minimax values lie above
`essentialSup T` and `courantMax T n = essentialSup T`. -/
theorem eigenvalueCountAbove_eq_nat_iff (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (n : ℕ) :
    eigenvalueCountAbove T hT = (n : ℕ∞) ↔
      (∀ i < n, essentialSup T < courantMax T i) ∧ courantMax T n = essentialSup T := by
  rw [eigenvalueCountAbove_def, eigenvalueCountBelow_eq_nat_iff hH hT.neg n, essentialInf_neg]
  simp only [courantMax_def]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i hi ↦ by linarith [h1 i hi], by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i hi ↦ by linarith [h1 i hi], by linarith⟩

omit [CompleteSpace H] in
private lemma ker_neg_sub_neg_eq (T : H →L[ℂ] H) (μ : ℝ) :
    (-T - ((-μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).ker =
      (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have heq : (-T - ((-μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) =
      -(T - (μ : ℂ) • (1 : H →L[ℂ] H)) := by
    ext x; simp [Complex.ofReal_neg, neg_smul]; abel
  rw [heq]; ext x; simp only [LinearMap.mem_ker]
  change -((T - (μ : ℂ) • (1 : H →L[ℂ] H)) x) = 0 ↔ _
  exact neg_eq_zero

/-- `eigenvalueCountAbove T hT` equals the `ℕ∞`-sum of geometric multiplicities over
`discreteEigenvaluesAbove T`. -/
theorem eigenvalueCountAbove_eq_tsum_finrank_ker (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    eigenvalueCountAbove T hT = ∑' μ : discreteEigenvaluesAbove T,
      (Module.finrank ℂ (T - (μ.1 : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞) := by
  rw [eigenvalueCountAbove_def, eigenvalueCountBelow_eq_tsum_finrank_ker hH hT.neg]
  let e : discreteEigenvaluesAbove T ≃ discreteEigenvaluesBelow (-T) :=
    ⟨fun μ ↦ ⟨-μ.1, (discreteEigenvaluesBelow_neg T).symm ▸ ⟨μ.1, μ.2, rfl⟩⟩,
     fun ν ↦ ⟨-ν.1, by
       have hmem : (ν : ℝ) ∈ Neg.neg '' discreteEigenvaluesAbove T := by
         rw [← discreteEigenvaluesBelow_neg T]; exact ν.2
       obtain ⟨μ, hμ, hmeq⟩ := hmem
       rw [← hmeq, neg_neg]; exact hμ⟩,
     fun μ ↦ Subtype.ext (neg_neg μ.1),
     fun ν ↦ Subtype.ext (neg_neg ν.1)⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun μ ↦ ?_
  have hker : ((-T - ((e μ).1 : ℂ) • (1 : H →L[ℂ] H)) : H →L[ℂ] H).ker =
      (T - (μ.1 : ℂ) • (1 : H →L[ℂ] H)).ker := by
    change (-T - ((-μ.1 : ℝ) : ℂ) • (1 : H →L[ℂ] H)).ker = _
    exact ker_neg_sub_neg_eq T μ.1
  rw [hker]

/-- `T` leaves `spectralSubspaceAbove T hT a` invariant. -/
theorem mapsTo_spectralSubspaceAbove (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    MapsTo T (spectralSubspaceAbove T hT a) (spectralSubspaceAbove T hT a) := by
  rw [spectralSubspaceAbove_eq_orthogonal_spectralSubspaceLE]
  have hred : (spectralSubspaceLE T hT a).IsReducing (T : Module.End ℂ H) :=
    ((isSelfAdjoint_iff_isSymmetric.mp hT).isReducing_iff_mem_invtSubmodule _).mpr
      (mapsTo_spectralSubspaceLE T hT a)
  exact hred.orthogonal_mem_invtSubmodule

/-- `spectralSubspaceAbove T hT a` is closed in `H`. -/
theorem isClosed_spectralSubspaceAbove (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    IsClosed (spectralSubspaceAbove T hT a : Set H) := by
  rw [spectralSubspaceAbove_eq_orthogonal_spectralSubspaceLE]
  exact (spectralSubspaceLE T hT a).isClosed_orthogonal

/-- Quadratic-form lower bound on `spectralSubspaceAbove T hT a`. -/
theorem le_re_inner_of_mem_spectralSubspaceAbove (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) {x : H} (hx : x ∈ spectralSubspaceAbove T hT a) :
    a * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  rw [spectralSubspaceAbove_eq_orthogonal_spectralSubspaceLE] at hx
  exact le_re_inner_of_mem_orthogonal_spectralSubspaceLE T hT a hx

/-- Strict quadratic-form lower bound on `spectralSubspaceAbove T hT a` for nonzero vectors. -/
theorem lt_re_inner_of_mem_spectralSubspaceAbove (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (a : ℝ) {x : H} (hx : x ∈ spectralSubspaceAbove T hT a) (hx0 : x ≠ 0) :
    a * ‖x‖ ^ 2 < (⟪T x, x⟫_ℂ).re := by
  have hle := le_re_inner_of_mem_spectralSubspaceAbove T hT a hx
  by_contra hge
  have heq : (⟪T x, x⟫_ℂ).re = a * ‖x‖ ^ 2 := by linarith
  have hA_sym (u v : H) : ⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) u, v⟫_ℂ =
      ⟪u, (T - (a : ℂ) • (1 : H →L[ℂ] H)) v⟫_ℂ := by
    have hsym : ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hT) u v
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [hsym]
  have hre_sub (z : H) : (⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) z, z⟫_ℂ).re =
      (⟪T z, z⟫_ℂ).re - a * ‖z‖ ^ 2 := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hnonneg : ∀ y ∈ spectralSubspaceAbove T hT a,
      0 ≤ (⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) y, y⟫_ℂ).re := fun y hy ↦ by
    rw [hre_sub]; linarith [le_re_inner_of_mem_spectralSubspaceAbove T hT a hy]
  have hzero : (⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re = 0 := by
    rw [hre_sub, heq, sub_self]
  have hTxa : (T - (a : ℂ) • (1 : H →L[ℂ] H)) x = 0 := by
    by_contra hne
    let y := (T - (a : ℂ) • (1 : H →L[ℂ] H)) x
    have hy_mem : y ∈ spectralSubspaceAbove T hT a :=
      (spectralSubspaceAbove T hT a).sub_mem (mapsTo_spectralSubspaceAbove T hT a hx)
        ((spectralSubspaceAbove T hT a).smul_mem _ hx)
    let b := ‖y‖ ^ 2
    let c := (⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) y, y⟫_ℂ).re
    let t : ℝ := -b / (c + 1)
    have hb : 0 < b := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hc : 0 ≤ c := hnonneg y hy_mem
    have hquad := hnonneg (x + (t : ℂ) • y) ((spectralSubspaceAbove T hT a).add_mem hx
      ((spectralSubspaceAbove T hT a).smul_mem _ hy_mem))
    have hcross1 : (⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) x, y⟫_ℂ).re = b := by
      change (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2; rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    have hcross2 : (⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) y, x⟫_ℂ).re = b := by
      rw [hA_sym y x, ← inner_conj_symm, Complex.conj_re]; exact hcross1
    have hexp : (⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) (x + (t : ℂ) • y),
        x + (t : ℂ) • y⟫_ℂ).re = 2 * t * b + t ^ 2 * c := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
      rw [hzero, hcross1, hcross2]
      change 0 + t * b + t * (b + t * c) = 2 * t * b + t ^ 2 * c; ring
    rw [hexp] at hquad
    have hden : 0 < c + 1 := by linarith
    have hval : 2 * t * b + t ^ 2 * c = -b ^ 2 * (c + 2) / (c + 1) ^ 2 := by
      dsimp only [t]; field_simp [hden.ne']; ring
    linarith [div_neg_of_neg_of_pos (by nlinarith : -b ^ 2 * (c + 2) < 0) (sq_pos_of_pos hden)]
  have ha_ker : x ∈ ((T.realSpectralPVM hT).proj {a} (measurableSet_singleton a)).range := by
    have hk := ker_sub_smul_eq_range_realSpectralPVM_singleton T hT a
    simpa only [ContinuousLinearMap.one_def] using hk ▸ LinearMap.mem_ker.mpr hTxa
  have hdisj := (T.realSpectralPVM hT).proj_mul_eq_zero_of_disjoint (measurableSet_singleton a)
    measurableSet_Ioi (Set.disjoint_singleton_left.mpr (lt_irrefl a))
  have h1 := ((T.realSpectralPVM hT).mem_range_proj_iff (measurableSet_singleton a) x).mp ha_ker
  have h2 := (mem_spectralSubspaceAbove_iff T hT a x).mp hx
  have hprod := DFunLike.congr_fun hdisj x
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h2, h1, zero_apply] at hprod
  exact hx0 hprod

private lemma proj_finset_eq_sum_above {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (F : Finset ℝ) :
    (T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet =
      ∑ μ ∈ F, (T.realSpectralPVM hT).proj {μ} (measurableSet_singleton μ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (T.realSpectralPVM hT).proj_congr Finset.coe_empty _
      MeasurableSet.empty, TauCeti.ProjValMeasure.proj_empty]
  | @insert b s hbs ih =>
    rw [Finset.sum_insert hbs,
      (T.realSpectralPVM hT).proj_congr (by rw [Finset.coe_insert, Set.insert_eq]) _
        ((measurableSet_singleton b).union s.measurableSet),
      (T.realSpectralPVM hT).proj_union (measurableSet_singleton b) s.measurableSet
        (Set.disjoint_singleton_left.mpr (by simpa using hbs)), ih]

private lemma range_proj_finset_eq_iSup_ker_above {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (F : Finset ℝ) :
    ((T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet).range =
      ⨆ μ ∈ F, (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have hker (μ : ℝ) : (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker =
      ((T.realSpectralPVM hT).proj {μ} (measurableSet_singleton μ)).range := by
    simpa only [ContinuousLinearMap.one_def] using
      ker_sub_smul_eq_range_realSpectralPVM_singleton T hT μ
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun μ hμ ↦ by
    rw [hker μ]
    exact (T.realSpectralPVM hT).range_proj_mono
      (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hμ))
      (measurableSet_singleton μ) F.measurableSet)
  have hfix := ((T.realSpectralPVM hT).mem_range_proj_iff F.measurableSet x).mp hx
  rw [proj_finset_eq_sum_above] at hfix; rw [← hfix, sum_apply]
  exact Submodule.sum_mem _ fun μ hμ ↦ Submodule.mem_iSup_of_mem μ
    (Submodule.mem_iSup_of_mem hμ (by rw [hker μ]; exact ⟨x, rfl⟩))

private lemma finrank_proj_finset_eq_sum_above {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (F : Finset ℝ) (hfin : ∀ μ ∈ F, FiniteDimensional ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker) :
    FiniteDimensional ℂ ((T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet).range ∧
      Module.finrank ℂ ((T.realSpectralPVM hT).proj (F : Set ℝ) F.measurableSet).range =
        ∑ μ ∈ F, Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hbot : ((T.realSpectralPVM hT).proj ((∅ : Finset ℝ) : Set ℝ)
        (∅ : Finset ℝ).measurableSet).range = ⊥ := by
      rw [(T.realSpectralPVM hT).proj_congr Finset.coe_empty _ MeasurableSet.empty,
        TauCeti.ProjValMeasure.proj_empty]; exact LinearMap.range_zero
    exact ⟨hbot ▸ inferInstance, by rw [hbot, finrank_bot, Finset.sum_empty]⟩
  | @insert b s hbs ih =>
    have hih := ih fun μ hμ ↦ hfin μ (Finset.mem_insert_of_mem hμ)
    have hfd_b : FiniteDimensional ℂ (T - (b : ℂ) • (1 : H →L[ℂ] H)).ker :=
      hfin b (Finset.mem_insert_self b s)
    have hfd_s : FiniteDimensional ℂ
        ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range :=
      hih.1
    have hsup : ((T.realSpectralPVM hT).proj ((insert b s : Finset ℝ) : Set ℝ)
        (insert b s).measurableSet).range = (T - (b : ℂ) • (1 : H →L[ℂ] H)).ker ⊔
          ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range := by
      rw [range_proj_finset_eq_iSup_ker_above hT (insert b s),
        range_proj_finset_eq_iSup_ker_above hT s, Finset.iSup_insert]
    have hinf : (T - (b : ℂ) • (1 : H →L[ℂ] H)).ker ⊓
        ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxb, hxs⟩
      have hker_b : x ∈ ((T.realSpectralPVM hT).proj {b} (measurableSet_singleton b)).range := by
        simpa only [ContinuousLinearMap.one_def] using
          (ker_sub_smul_eq_range_realSpectralPVM_singleton T hT b) ▸ hxb
      have hpb :=
        ((T.realSpectralPVM hT).mem_range_proj_iff (measurableSet_singleton b) x).mp hker_b
      have hps := ((T.realSpectralPVM hT).mem_range_proj_iff s.measurableSet x).mp hxs
      rw [Submodule.mem_bot, ← hpb, ← hps, ← mul_apply_eq_comp,
        (T.realSpectralPVM hT).proj_mul_eq_zero_of_disjoint (measurableSet_singleton b)
          s.measurableSet (Set.disjoint_singleton_left.mpr (by simpa using hbs)), zero_apply]
    refine ⟨hsup ▸ inferInstance, ?_⟩
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (T - (b : ℂ) • (1 : H →L[ℂ] H)).ker
      ((T.realSpectralPVM hT).proj (s : Set ℝ) s.measurableSet).range
    rw [hinf, finrank_bot, add_zero] at hadd; rw [hsup, hadd, hih.2, Finset.sum_insert hbs]

private lemma finite_realSpectrum_inter_Ioi_of_essentialSup_lt (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : essentialSup T < a) :
    (realSpectrum T ∩ Set.Ioi a).Finite := by
  have hgap : ∀ μ ∈ realEssentialSpectrum (-T), -a < μ := fun μ hμ ↦ by
    rw [realEssentialSpectrum_neg] at hμ
    obtain ⟨ν, hν, rfl⟩ := hμ
    have hle := (isGreatest_realEssentialSpectrum_essentialSup hH hT).2 hν
    linarith
  have hfinNeg := finite_realSpectrum_inter_Iic_of_forall_lt hT.neg hgap
  refine Set.Finite.of_finite_image (f := Neg.neg) ?_ neg_injective.injOn
  refine hfinNeg.subset fun μ ⟨x, ⟨hx1, hx2⟩, hx3⟩ ↦ ?_
  rw [← hx3]
  exact ⟨mem_realSpectrum_iff.mpr (by
    rw [Complex.ofReal_neg]; exact neg_mem_spec_iff.mpr (mem_realSpectrum_iff.mp hx1)),
    Set.mem_Iic.mpr (by linarith [Set.mem_Ioi.mp hx2])⟩

/-- Threshold `a > essentialSup T` gives a finite-dimensional `spectralSubspaceAbove T hT a`. -/
theorem finiteDimensional_spectralSubspaceAbove_of_essentialSup_lt
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ}
    (ha : essentialSup T < a) : FiniteDimensional ℂ (spectralSubspaceAbove T hT a) := by
  have hfin := finite_realSpectrum_inter_Ioi_of_essentialSup_lt hH hT ha
  have hproj_eq : (T.realSpectralPVM hT).proj (Set.Ioi a) measurableSet_Ioi =
      (T.realSpectralPVM hT).proj (hfin.toFinset : Set ℝ) hfin.toFinset.measurableSet := by
    have := hT.isStarNormal
    rw [realSpectralPVM_proj T hT _ measurableSet_Ioi,
      realSpectralPVM_proj T hT _ hfin.toFinset.measurableSet]
    refine T.spectralPVM.proj_congr ?_ _ _
    ext z; simp only [Set.mem_preimage]
    have hz : (z : ℂ).re ∈ realSpectrum T := by
      rw [mem_realSpectrum_iff, ← hT.mem_spectrum_eq_re z.2]; exact z.2
    simp [hz]
  rw [spectralSubspaceAbove_def, hproj_eq]
  refine (finrank_proj_finset_eq_sum_above hT hfin.toFinset fun μ hμ ↦ ?_).1
  rw [Set.Finite.mem_toFinset] at hμ
  exact finiteDimensional_ker_of_mem_realDiscreteSpectrum hT (by
    rw [mem_realDiscreteSpectrum_iff, mem_discreteSpectrum_iff]
    exact ⟨mem_realSpectrum_iff.mp hμ.1, fun hess ↦ not_lt.mpr
      ((isGreatest_realEssentialSpectrum_essentialSup hH hT).2
        (mem_realEssentialSpectrum_iff.mpr hess)) (ha.trans hμ.2)⟩)

/-- Above the essential spectrum, `Module.finrank ℂ (spectralSubspaceAbove T hT a)` equals the sum
of geometric multiplicities of eigenvalues `> a`. -/
theorem finrank_spectralSubspaceAbove_eq_sum_finrank_ker (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : essentialSup T < a)
    (hfin : (realSpectrum T ∩ Set.Ioi a).Finite) :
    Module.finrank ℂ (spectralSubspaceAbove T hT a) =
      ∑ μ ∈ hfin.toFinset, Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have hproj_eq : (T.realSpectralPVM hT).proj (Set.Ioi a) measurableSet_Ioi =
      (T.realSpectralPVM hT).proj (hfin.toFinset : Set ℝ) hfin.toFinset.measurableSet := by
    have := hT.isStarNormal
    rw [realSpectralPVM_proj T hT _ measurableSet_Ioi,
      realSpectralPVM_proj T hT _ hfin.toFinset.measurableSet]
    refine T.spectralPVM.proj_congr ?_ _ _
    ext z; simp only [Set.mem_preimage]
    have hz : (z : ℂ).re ∈ realSpectrum T := by
      rw [mem_realSpectrum_iff, ← hT.mem_spectrum_eq_re z.2]; exact z.2
    simp [hz]
  rw [spectralSubspaceAbove_def, hproj_eq]
  refine (finrank_proj_finset_eq_sum_above hT hfin.toFinset fun μ hμ ↦ ?_).2
  rw [Set.Finite.mem_toFinset] at hμ
  exact finiteDimensional_ker_of_mem_realDiscreteSpectrum hT (by
    rw [mem_realDiscreteSpectrum_iff, mem_discreteSpectrum_iff]
    exact ⟨mem_realSpectrum_iff.mp hμ.1, fun hess ↦ not_lt.mpr
      ((isGreatest_realEssentialSpectrum_essentialSup hH hT).2
        (mem_realEssentialSpectrum_iff.mpr hess)) (ha.trans hμ.2)⟩)

/-- Orthogonal complement of `spectralSubspaceAbove T hT a` is `spectralSubspaceLE T hT a`. -/
theorem orthogonal_spectralSubspaceAbove (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    (spectralSubspaceAbove T hT a)ᗮ = spectralSubspaceLE T hT a := by
  have : CompleteSpace (spectralSubspaceLE T hT a) :=
    (isClosed_spectralSubspaceLE T hT a).completeSpace_coe
  rw [spectralSubspaceAbove_eq_orthogonal_spectralSubspaceLE, Submodule.orthogonal_orthogonal]

/-- **Spectral-subspace upper strict bridge**: for `essentialSup T < a`,
`a < courantMax T n ↔ n < Module.finrank ℂ (spectralSubspaceAbove T hT a)`. -/
theorem courantMax_gt_iff_lt_finrank_spectralSubspaceAbove (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : essentialSup T < a) (n : ℕ) :
    a < courantMax T n ↔ n < Module.finrank ℂ (spectralSubspaceAbove T hT a) := by
  have hfd := finiteDimensional_spectralSubspaceAbove_of_essentialSup_lt hH hT ha
  refine ⟨fun hgt ↦ by_contra fun hle ↦ ?_, fun hdim ↦ lt_courantMax_of_finrank_le T hfd hdim
    fun x hx hx0 ↦ lt_re_inner_of_mem_spectralSubspaceAbove T hT a hx hx0⟩
  push Not at hle
  have hne_perp : (spectralSubspaceAbove T hT a)ᗮ ≠ ⊥ := by
    have : CompleteSpace (spectralSubspaceAbove T hT a) := FiniteDimensional.completeSpace ℂ _
    intro hbot
    have hc := Submodule.isCompl_orthogonal (K := spectralSubspaceAbove T hT a)
    have htop : spectralSubspaceAbove T hT a = ⊤ := by
      rw [hbot] at hc; simpa using hc.codisjoint.eq_top
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hfd
    exact hH (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H)))
  have hle_sup : subspaceRayleighSup T (spectralSubspaceAbove T hT a)ᗮ ≤ a :=
    subspaceRayleighSup_le hne_perp fun x hx hx1 ↦ by
      rw [orthogonal_spectralSubspaceAbove] at hx
      simpa [hx1] using re_inner_le_of_mem_spectralSubspaceLE T hT a hx
  have hcm := (courantMax_le_of_subspace T hfd hle).trans hle_sup
  linarith

/-- For `essentialSup T < a`,
`finrank (spectralSubspaceAbove T hT a) ≤ eigenvalueCountAbove T hT`. -/
theorem finrank_spectralSubspaceAbove_le_eigenvalueCountAbove (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : essentialSup T < a) :
    (Module.finrank ℂ (spectralSubspaceAbove T hT a) : ℕ∞) ≤ eigenvalueCountAbove T hT := by
  by_contra hlt; push Not at hlt
  set n := Module.finrank ℂ (spectralSubspaceAbove T hT a)
  rcases eq_or_ne (eigenvalueCountAbove T hT) ⊤ with htop | hntop
  · rw [htop] at hlt; exact not_lt_of_ge le_top hlt
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
    rw [← hk] at hlt
    have hk_lt : k < n := Nat.cast_lt.mp hlt
    have hgt : a < courantMax T k :=
      (courantMax_gt_iff_lt_finrank_spectralSubspaceAbove hH hT ha k).mpr hk_lt
    have heq := ((eigenvalueCountAbove_eq_nat_iff hH hT k).mp hk.symm).2
    linarith

end DiscreteAbove

/-! ### Non-vacuity witness on `ℓ²(ℕ, ℂ)` -/

section UpperWitness

private lemma not_finiteDimensional_l2_upper : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

/-- `harmonicDiagOp` has infinitely many discrete eigenvalues strictly above
`essentialSup harmonicDiagOp = 0`. -/
theorem eigenvalueCountAbove_harmonicDiagOp :
    eigenvalueCountAbove harmonicDiagOp isSelfAdjoint_harmonicDiagOp = ⊤ := by
  rw [eigenvalueCountAbove_def, eigenvalueCountBelow_eq_top_iff_infinite
    not_finiteDimensional_l2_upper isSelfAdjoint_neg_harmonicDiagOp]
  exact infinite_discreteEigenvaluesBelow_neg_harmonicDiagOp

end UpperWitness

end ContinuousLinearMap

