/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.TimeScales.ComplexExponential

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Regressive Linear Systems, Variation of Parameters, and Liouville's Formula on Time Scales

This module develops regressive first-order linear dynamic systems, fundamental matrix solutions,
uniqueness, invertibility, variation of parameters, and the $2 \times 2$ Liouville determinant
formula on an arbitrary time scale `𝕋` under standard Lean axioms:

1. **Regressive linear systems and fundamental matrices**:
   `TimeScale.IsMatrixRegressive`, `TimeScale.IsLinearSysSolFrom`, `TimeScale.IsFundMatrixFrom`,
   matrix-product vector $\Delta$-differentiation rules `TimeScale.HasVecDeltaDerivAt.mul_matrix`,
   `TimeScale.HasVecDeltaDerivAt.mul_const`, and `TimeScale.HasVecDeltaDerivAt.mulVec_const`, and
   trajectory construction `TimeScale.IsFundMatrixFrom.mulVec_const`.
2. **Uniqueness, invertibility, variation of parameters, and $2 \times 2$ Liouville formula**:
   `TimeScale.IsLinearSysSolFrom.eq_mulVec_of_isFundMatrixFrom`,
   `TimeScale.IsFundMatrixFrom.unique`, `TimeScale.IsFundMatrixFrom.isUnit`,
   `TimeScale.variation_of_parameters`, `TimeScale.IsFundMatrixFrom.det_two_eq_timeScaleExp`,
   `TimeScale.IsFundMatrixFrom.det_two_eq_exp_of_isPosRegressive`, and
   `TimeScale.IsFundMatrixFrom.det_two_eq_timeScaleExp_of_pos`.
-/

public section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace TimeScale

/-! ### 1. Regressive Linear Systems and Fundamental Matrices -/

section LinearSystems

/-- A matrix-valued coefficient `A : ℝ → Matrix n n ℝ` is regressive on a time scale `𝕋` if
`1 + μ(t) • A(t)` is a unit in `Matrix n n ℝ` for every `t ∈ 𝕋.kappaTop`. -/
@[expose] def IsMatrixRegressive {n : Type*} [Fintype n] [DecidableEq n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) : Prop :=
  ∀ t ∈ 𝕋.kappaTop, IsUnit (1 + 𝕋.mu t • A t)

/-- Unfolding lemma for `TimeScale.IsMatrixRegressive`. -/
theorem isMatrixRegressive_def {n : Type*} [Fintype n] [DecidableEq n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) :
    𝕋.IsMatrixRegressive A ↔ ∀ t ∈ 𝕋.kappaTop, IsUnit (1 + 𝕋.mu t • A t) := by rfl

/-- Characterization of `TimeScale.IsMatrixRegressive`. -/
@[simp, grind =]
theorem isMatrixRegressive_iff {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} :
    𝕋.IsMatrixRegressive A ↔ ∀ t ∈ 𝕋.kappaTop, IsUnit (1 + 𝕋.mu t • A t) := by rfl

/-- A trajectory `x : ℝ → n → ℝ` solves the linear dynamic system `x^Δ(t) = A(t) *ᵥ x(t)` from
`t₀` on `𝕋` if `x` is continuous on `𝕋` and satisfies `𝕋.HasVecDeltaDerivAt x (A t *ᵥ x t) t`
at every non-maximal `t ∈ 𝕋.kappaTop` with `t₀ ≤ t`. -/
@[expose] def IsLinearSysSolFrom {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) (x : ℝ → n → ℝ) : Prop :=
  ContinuousOn x (𝕋 : Set ℝ) ∧
    ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
      PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 x (A t *ᵥ x t) t

/-- Unfolding lemma for `TimeScale.IsLinearSysSolFrom`. -/
theorem isLinearSysSolFrom_def {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) (x : ℝ → n → ℝ) :
    𝕋.IsLinearSysSolFrom A t₀ x ↔
      ContinuousOn x (𝕋 : Set ℝ) ∧
        ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
          PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 x (A t *ᵥ x t) t := by rfl

/-- Characterization of `TimeScale.IsLinearSysSolFrom`. -/
@[simp, grind =]
theorem isLinearSysSolFrom_iff {n : Type*} [Fintype n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} {x : ℝ → n → ℝ} :
    𝕋.IsLinearSysSolFrom A t₀ x ↔
      ContinuousOn x (𝕋 : Set ℝ) ∧
        ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
          PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 x (A t *ᵥ x t) t := by rfl

/-- A matrix-valued function `Φ : ℝ → Matrix n n ℝ` is a normalized fundamental matrix for
`A` from `t₀` on `𝕋` if `Φ` is continuous on `𝕋`, `Φ t₀ = 1`, and `Φ^Δ(t) = A(t) * Φ(t)` at
every non-maximal `t ∈ 𝕋.kappaTop` with `t₀ ≤ t`. -/
@[expose] def IsFundMatrixFrom {n : Type*} [Fintype n] [DecidableEq n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) (Φ : ℝ → Matrix n n ℝ) : Prop :=
  ContinuousOn Φ (𝕋 : Set ℝ) ∧ Φ t₀ = 1 ∧
    ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
      PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 Φ (A t * Φ t) t

/-- Unfolding lemma for `TimeScale.IsFundMatrixFrom`. -/
theorem isFundMatrixFrom_def {n : Type*} [Fintype n] [DecidableEq n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) (Φ : ℝ → Matrix n n ℝ) :
    𝕋.IsFundMatrixFrom A t₀ Φ ↔
      ContinuousOn Φ (𝕋 : Set ℝ) ∧ Φ t₀ = 1 ∧
        ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
          PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 Φ (A t * Φ t) t := by rfl

/-- Characterization of `TimeScale.IsFundMatrixFrom`. -/
@[simp, grind =]
theorem isFundMatrixFrom_iff {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ} :
    𝕋.IsFundMatrixFrom A t₀ Φ ↔
      ContinuousOn Φ (𝕋 : Set ℝ) ∧ Φ t₀ = 1 ∧
        ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
          PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 Φ (A t * Φ t) t := by rfl

/-- Rectangular matrix-matrix product rule for `HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.mul_matrix {m n p 𝕂 : Type*} [Fintype m] [Fintype n] [Fintype p]
    [NormedCommRing 𝕂] [NormedAlgebra ℝ 𝕂] {𝕋 : TimeScale}
    {A : ℝ → Matrix m n 𝕂} {B : ℝ → Matrix n p 𝕂} {A' : Matrix m n 𝕂} {B' : Matrix n p 𝕂}
    {t : ℝ} (hA : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 A A' t)
    (hB : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 B B' t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ A s * B s)
      (A' * B t + A (𝕋.sigma t) * B') t := by
  have ht : t ∈ 𝕋.kappaTop := hA.mem_kappaTop
  rw [PaperLib.TimeScale.hasVecDeltaDerivAt_matrix_iff ht] at hA hB ⊢
  intro i k
  have hsum := PaperLib.TimeScale.HasVecDeltaDerivAt.finset_sum (I := Finset.univ) ht
    fun j _ ↦ (hA i j).mul (hB j k)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-- Right multiplication by a constant in any normed `ℝ`-algebra preserves
`HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.mul_const {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {𝕋 : TimeScale} {f : ℝ → A} {f' : A} {t : ℝ}
    (hf : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 f f' t) (C : A) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ f s * C) (f' * C) t := by
  simpa using hf.mul (PaperLib.TimeScale.hasVecDeltaDerivAt_const hf.mem_kappaTop C)

/-- Right multiplication of a matrix-valued function by a constant vector preserves
`HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.mulVec_const {m n 𝕂 : Type*} [Fintype m] [Fintype n]
    [NormedCommRing 𝕂] [NormedAlgebra ℝ 𝕂] {𝕋 : TimeScale}
    {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂} {t : ℝ}
    (hA : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 A A' t) (v₀ : n → 𝕂) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ A s *ᵥ v₀) (A' *ᵥ v₀) t := by
  simpa using hA.mulVec (PaperLib.TimeScale.hasVecDeltaDerivAt_const hA.mem_kappaTop v₀)

/-- Multiplying a fundamental matrix on the right by a constant vector `x₀ : n → ℝ` yields a
solution to `x^Δ(t) = A(t) *ᵥ x(t)` from `t₀`. -/
theorem IsFundMatrixFrom.mulVec_const {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) (x₀ : n → ℝ) :
    𝕋.IsLinearSysSolFrom A t₀ (fun t ↦ Φ t *ᵥ x₀) := by
  refine ⟨?_, fun t ht ht₀ hmax ↦ ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.induction_on Finset.univ continuousOn_const fun j s hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    have hij : ContinuousOn (fun s ↦ Φ s i j) (𝕋 : Set ℝ) :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hΦ.1)
    exact (hij.mul continuousOn_const).add ih
  · simpa [Matrix.mulVec_mulVec] using
      HasVecDeltaDerivAt.mulVec_const (hΦ.2.2 t ht ht₀ hmax) x₀

end LinearSystems

/-! ### 2. Uniqueness, Invertibility, Variation of Parameters, and Liouville's Formula -/

section UniquenessAndLiouville

private lemma not_isGreatest_of_mem_Ico {𝕋 : TimeScale} {a b t : ℝ}
    (hb : b ∈ 𝕋) (ht : t ∈ 𝕋.Ico a b) : ¬ IsGreatest (𝕋 : Set ℝ) t := by
  rcases mem_Ico.mp ht with ⟨_, htb, _⟩
  intro hmax
  exact not_le_of_gt htb (hmax.2 hb)

private lemma mem_kappaTop_of_mem_Ico {𝕋 : TimeScale} {a b t : ℝ}
    (hb : b ∈ 𝕋) (ht : t ∈ 𝕋.Ico a b) : t ∈ 𝕋.kappaTop := by
  rw [mem_kappaTop_iff]
  exact ⟨(mem_Ico.mp ht).2.2, Or.inl ⟨b, hb, (mem_Ico.mp ht).2.1⟩⟩

/-- **Uniqueness and representation of solutions via fundamental matrices.** If `A` is
$\mathrm{rd}$-continuous and regressive on `𝕋`, `t₀ ∈ 𝕋`, `Φ` is a fundamental matrix from `t₀`,
and `x` solves `x^Δ(t) = A(t) *ᵥ x(t)` from `t₀`, then `x t = Φ t *ᵥ x t₀` for all `t ∈ 𝕋`
with `t₀ ≤ t`. -/
theorem IsLinearSysSolFrom.eq_mulVec_of_isFundMatrixFrom {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ} {x : ℝ → n → ℝ}
    (hA : 𝕋.IsRdContinuous A) (_hreg : 𝕋.IsMatrixRegressive A) (ht₀ : t₀ ∈ 𝕋)
    (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) (hx : 𝕋.IsLinearSysSolFrom A t₀ x) :
    ∀ t ∈ 𝕋, t₀ ≤ t → x t = Φ t *ᵥ x t₀ := by
  intro t₁ ht₁ ht₀t₁
  let y : ℝ → n → ℝ := fun t ↦ x t - Φ t *ᵥ x t₀
  have hy_sol : 𝕋.IsLinearSysSolFrom A t₀ y := by
    refine ⟨hx.1.sub (hΦ.mulVec_const (x t₀)).1, fun t ht ht₀t hmax ↦ ?_⟩
    have hd1 := hx.2 t ht ht₀t hmax
    have hd2 := (hΦ.mulVec_const (x t₀)).2 t ht ht₀t hmax
    simpa [y, Matrix.mulVec_sub] using hd1.sub hd2
  have hy₀ : y t₀ = 0 := by simp [y, hΦ.2.1]
  obtain ⟨M, _, hM⟩ :=
    (PaperLib.TimeScale.isRdContinuousOn_of_isRdContinuous hA (𝕋.Icc t₀ t₁)).exists_norm_le_Icc
  set L : ℝ := M + 1
  have hL_pos : 0 < L := by positivity
  have hA_bound : ∀ t ∈ 𝕋.Icc t₀ t₁, ‖A t‖ ≤ L :=
    fun t ht ↦ (hM t ht).trans (by dsimp [L]; linarith)
  have hy_zero : ∀ t ∈ 𝕋.Icc t₀ t₁, y t = 0 := by
    refine 𝕋.induction_Icc ht₀ ht₁ ht₀t₁ (P := fun t ↦ y t = 0) hy₀ ?_ ?_ ?_
    · intro t ht _ hyt
      rcases mem_Ico.mp ht with ⟨ht₀t, _, _⟩
      have hdt := hy_sol.2 t (mem_kappaTop_of_mem_Ico ht₁ ht) ht₀t
        (not_isGreatest_of_mem_Ico ht₁ ht)
      rw [hdt.sigma_apply, hyt, Matrix.mulVec_zero, smul_zero, add_zero]
    · intro t ht _ hyt
      rcases mem_Ico.mp ht with ⟨ht₀t, _, htT⟩
      set δ : ℝ := 1 / (2 * L)
      refine ⟨δ, by positivity, fun τ hτ htτ hτδ ↦ ?_⟩
      rcases mem_Icc.mp hτ with ⟨_, hτt₁, hτT⟩
      have hsub_Icc : 𝕋.Icc t τ ⊆ 𝕋.Icc t₀ t₁ := by
        intro u hu
        rcases mem_Icc.mp hu with ⟨htu, huτ, huT⟩
        exact mem_Icc.mpr ⟨ht₀t.trans htu, huτ.trans hτt₁, huT⟩
      have hne_Icc : (𝕋.Icc t τ).Nonempty := ⟨t, mem_Icc.mpr ⟨le_rfl, le_of_lt htτ, htT⟩⟩
      obtain ⟨s, hs_mem, hs_max⟩ :=
        (𝕋.isCompact_Icc t τ).exists_isMaxOn hne_Icc
          (continuous_norm.comp_continuousOn (hy_sol.1.mono fun u hu ↦ (mem_Icc.mp hu).2.2))
      rcases mem_Icc.mp hs_mem with ⟨hts, hsτ, hsT⟩
      set S : ℝ := ‖y s‖
      have hS_nonneg : 0 ≤ S := norm_nonneg _
      have hS_le : ‖y s - y t‖ ≤ (L * S) * (s - t) := by
        refine norm_sub_le_of_norm_vecDeltaDeriv_le_const (g' := fun u ↦ A u *ᵥ y u) htT hsT hts
          (hy_sol.1.mono fun u hu ↦ (mem_Icc.mp hu).2.2) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rcases mem_Ico.mp hu with ⟨htu, hus, huT⟩
          have hu_Ico : u ∈ 𝕋.Ico t₀ t₁ :=
            mem_Ico.mpr ⟨ht₀t.trans htu, (hus.trans_le hsτ).trans_le hτt₁, huT⟩
          exact hy_sol.2 u (mem_kappaTop_of_mem_Ico ht₁ hu_Ico) (ht₀t.trans htu)
            (not_isGreatest_of_mem_Ico ht₁ hu_Ico)
        · have hu_tτ : u ∈ 𝕋.Icc t τ := by
            rcases mem_Ico.mp hu with ⟨htu, hus, huT⟩
            exact mem_Icc.mpr ⟨htu, hus.le.trans hsτ, huT⟩
          have hu_Icc : u ∈ 𝕋.Icc t₀ t₁ := hsub_Icc hu_tτ
          calc ‖A u *ᵥ y u‖ ≤ ‖A u‖ * ‖y u‖ := Matrix.linfty_opNorm_mulVec _ _
            _ ≤ L * S := mul_le_mul (hA_bound u hu_Icc)
                (hs_max hu_tτ) (norm_nonneg _) (le_of_lt hL_pos)
      rw [hyt, sub_zero] at hS_le
      have hst_le : s - t ≤ δ := by linarith
      have hS_half : S ≤ S / 2 :=
        calc S ≤ (L * S) * (s - t) := hS_le
          _ ≤ (L * S) * δ := mul_le_mul_of_nonneg_left hst_le (by positivity)
          _ = S / 2 := by dsimp [δ]; field_simp
      have hS_zero : S = 0 := by linarith
      have hτ_le : ‖y τ‖ ≤ S := hs_max (mem_Icc.mpr ⟨le_of_lt htτ, le_rfl, hτT⟩)
      exact norm_le_zero_iff.mp (hτ_le.trans_eq hS_zero)
    · intro t ht hld hbefore
      rcases mem_Ioc.mp ht with ⟨ht₀t, _, htT⟩
      refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
      rcases Metric.continuousWithinAt_iff.mp (hy_sol.1 t htT) ε hε with ⟨δ₁, hδ₁, hcont⟩
      obtain ⟨τ, hτT, hτ_gt, hτt⟩ :=
        (isLeftDense_iff_forall_exists.mp hld).2 (min δ₁ (t - t₀))
          (lt_min hδ₁ (sub_pos.mpr ht₀t))
      have hτ_Ico : τ ∈ 𝕋.Ico t₀ t :=
        mem_Ico.mpr ⟨by linarith [min_le_right δ₁ (t - t₀)], hτt, hτT⟩
      have hdist : dist τ t < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτt), neg_sub]
        linarith [min_le_left δ₁ (t - t₀)]
      have h1 := hcont hτT hdist
      rw [dist_eq_norm, hbefore τ hτ_Ico, zero_sub, norm_neg] at h1
      linarith
  exact sub_eq_zero.mp (hy_zero t₁ (mem_Icc.mpr ⟨ht₀t₁, le_rfl, ht₁⟩))

/-- **Uniqueness of normalized fundamental matrices.** Any two fundamental matrices for `A` from
`t₀` coincide on `[t₀, ∞) ∩ 𝕋`. -/
theorem IsFundMatrixFrom.unique {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} {Φ Ψ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A) (ht₀ : t₀ ∈ 𝕋)
    (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) (hΨ : 𝕋.IsFundMatrixFrom A t₀ Ψ) :
    ∀ t ∈ 𝕋, t₀ ≤ t → Φ t = Ψ t := by
  intro t ht ht₀t
  ext i j
  have hcol :=
    (hΨ.mulVec_const (Pi.single j 1)).eq_mulVec_of_isFundMatrixFrom hA hreg ht₀ hΦ t ht ht₀t
  have h0 : Ψ t₀ *ᵥ Pi.single j (1 : ℝ) = Pi.single j 1 := by
    rw [hΨ.2.1, Matrix.one_mulVec]
  rw [h0] at hcol
  simpa using (congrFun hcol i).symm

/-- **Invertibility of fundamental matrices.** If `A` is $\mathrm{rd}$-continuous and regressive
on `𝕋`, `t₀ ∈ 𝕋`, and `Φ` is a fundamental matrix from `t₀`, then `IsUnit (Φ t)` for all `t ∈ 𝕋`
with `t₀ ≤ t`. -/
theorem IsFundMatrixFrom.isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A) (ht₀ : t₀ ∈ 𝕋)
    (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) :
    ∀ t ∈ 𝕋, t₀ ≤ t → IsUnit (Φ t) := by
  intro t₁ ht₁ ht₀t₁
  obtain ⟨M, _, hM⟩ :=
    (PaperLib.TimeScale.isRdContinuousOn_of_isRdContinuous hA (𝕋.Icc t₀ t₁)).exists_norm_le_Icc
  set L : ℝ := M + 1
  have hL_pos : 0 < L := by positivity
  have hA_bound : ∀ t ∈ 𝕋.Icc t₀ t₁, ‖A t‖ ≤ L :=
    fun t ht ↦ (hM t ht).trans (by dsimp [L]; linarith)
  have hdet_cont : ContinuousOn (fun s ↦ (Φ s).det) (𝕋 : Set ℝ) :=
    continuous_id.matrix_det.comp_continuousOn hΦ.1
  have hunit_Icc : ∀ t ∈ 𝕋.Icc t₀ t₁, IsUnit (Φ t) := by
    refine 𝕋.induction_Icc ht₀ ht₁ ht₀t₁ (P := fun t ↦ IsUnit (Φ t)) ?_ ?_ ?_ ?_
    · rw [hΦ.2.1]; exact isUnit_one
    · intro t ht _ hunit
      rcases mem_Ico.mp ht with ⟨ht₀t, _, _⟩
      have hkt := mem_kappaTop_of_mem_Ico ht₁ ht
      have hdt := hΦ.2.2 t hkt ht₀t (not_isGreatest_of_mem_Ico ht₁ ht)
      rw [hdt.sigma_apply]
      have hfac : Φ t + 𝕋.mu t • (A t * Φ t) = (1 + 𝕋.mu t • A t) * Φ t := by
        rw [add_mul, one_mul, smul_mul_assoc]
      rw [hfac]
      exact (hreg t hkt).mul hunit
    · intro t ht _ hunit
      have htT : t ∈ 𝕋 := (mem_Ico.mp ht).2.2
      have hdet_ne : (Φ t).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Φ t).isUnit_iff_isUnit_det.mp hunit)
      rcases Metric.continuousWithinAt_iff.mp (hdet_cont t htT) |(Φ t).det| (abs_pos.mpr hdet_ne)
        with ⟨δ, hδ, hcont⟩
      refine ⟨δ, hδ, fun τ hτ htτ hτδ ↦ ?_⟩
      have hτT : τ ∈ 𝕋 := (mem_Icc.mp hτ).2.2
      have h1 := hcont hτT (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htτ)]; linarith)
      rw [Real.dist_eq] at h1
      have hdet_τ : (Φ τ).det ≠ 0 := by
        intro h0; rw [h0, zero_sub, abs_neg] at h1; exact lt_irrefl _ h1
      exact (Φ τ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet_τ)
    · intro t ht hld hbefore
      rcases mem_Ioc.mp ht with ⟨ht₀t, htb, htT⟩
      by_contra hnot
      have hdet0 : (Φ t).det = 0 := by
        by_contra hne
        exact hnot ((Φ t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne))
      obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let y : ℝ → n → ℝ := fun s ↦ Φ s *ᵥ v
      have hy_sol : 𝕋.IsLinearSysSolFrom A t₀ y := hΦ.mulVec_const v
      set δ : ℝ := 1 / (3 * L)
      obtain ⟨a, haT, ha_gt, hat⟩ :=
        (isLeftDense_iff_forall_exists.mp hld).2 (min δ (t - t₀))
          (lt_min (by positivity) (sub_pos.mpr ht₀t))
      have ha_ge : t₀ ≤ a := by linarith [min_le_right δ (t - t₀)]
      have ha_Ico : a ∈ 𝕋.Ico t₀ t := mem_Ico.mpr ⟨ha_ge, hat, haT⟩
      have hta_lt : t - a < δ := by linarith [min_le_left δ (t - t₀)]
      have hya_ne : y a ≠ 0 := by
        intro h0
        obtain ⟨u, hu⟩ := hbefore a ha_Ico
        have hv0 : v = 0 := by
          calc v = (1 : Matrix n n ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
            _ = (↑u⁻¹ * ↑u) *ᵥ v := by rw [Units.inv_mul]
            _ = ↑u⁻¹ *ᵥ (Φ a *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hu]
            _ = 0 := by simp [y, h0]
        exact hv_ne hv0
      have hya_pos : 0 < ‖y a‖ := norm_pos_iff.mpr hya_ne
      have hsub_Icc : 𝕋.Icc a t ⊆ 𝕋.Icc t₀ t₁ := by
        intro u hu
        rcases mem_Icc.mp hu with ⟨hau, hut, huT⟩
        exact mem_Icc.mpr ⟨ha_ge.trans hau, hut.trans htb, huT⟩
      have hne_Icc : (𝕋.Icc a t).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, le_of_lt hat, haT⟩⟩
      obtain ⟨s, hs_mem, hs_max⟩ :=
        (𝕋.isCompact_Icc a t).exists_isMaxOn hne_Icc
          (continuous_norm.comp_continuousOn (hy_sol.1.mono fun u hu ↦ (mem_Icc.mp hu).2.2))
      have hbound_tau : ∀ τ ∈ 𝕋.Icc a t, ‖y τ - y a‖ ≤ ‖y s‖ / 3 := by
        intro τ hτ
        rcases mem_Icc.mp hτ with ⟨haτ, hτt, hτT⟩
        have hstep : ‖y τ - y a‖ ≤ (L * ‖y s‖) * (τ - a) := by
          refine norm_sub_le_of_norm_vecDeltaDeriv_le_const (g' := fun u ↦ A u *ᵥ y u) haT hτT haτ
            (hy_sol.1.mono fun u hu ↦ (mem_Icc.mp hu).2.2) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
          · rcases mem_Ico.mp hu with ⟨hau, huτ, huT⟩
            have hu_Ico : u ∈ 𝕋.Ico t₀ t₁ :=
              mem_Ico.mpr ⟨ha_ge.trans hau, (huτ.trans_le hτt).trans_le htb, huT⟩
            exact hy_sol.2 u (mem_kappaTop_of_mem_Ico ht₁ hu_Ico) (ha_ge.trans hau)
              (not_isGreatest_of_mem_Ico ht₁ hu_Ico)
          · have hu_at : u ∈ 𝕋.Icc a t := by
              rcases mem_Ico.mp hu with ⟨hau, huτ, huT⟩
              exact mem_Icc.mpr ⟨hau, huτ.le.trans hτt, huT⟩
            have hu_Icc : u ∈ 𝕋.Icc t₀ t₁ := hsub_Icc hu_at
            calc ‖A u *ᵥ y u‖ ≤ ‖A u‖ * ‖y u‖ := Matrix.linfty_opNorm_mulVec _ _
              _ ≤ L * ‖y s‖ := mul_le_mul (hA_bound u hu_Icc)
                  (hs_max hu_at) (norm_nonneg _) (le_of_lt hL_pos)
        calc ‖y τ - y a‖ ≤ (L * ‖y s‖) * (τ - a) := hstep
          _ ≤ (L * ‖y s‖) * δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ‖y s‖ / 3 := by dsimp [δ]; field_simp
      have hS_le : ‖y s‖ ≤ (3 / 2) * ‖y a‖ := by
        have h1 : ‖y s‖ ≤ ‖y a‖ + ‖y s - y a‖ := by
          calc ‖y s‖ = ‖y a + (y s - y a)‖ := by congr 1; abel
            _ ≤ ‖y a‖ + ‖y s - y a‖ := norm_add_le _ _
        have h2 := hbound_tau s hs_mem
        linarith
      have hyt_bound := hbound_tau t (mem_Icc.mpr ⟨le_of_lt hat, le_rfl, htT⟩)
      have hyt0 : y t = 0 := hv_ker
      rw [hyt0, zero_sub, norm_neg] at hyt_bound
      linarith
  exact hunit_Icc t₁ (mem_Icc.mpr ⟨ht₀t₁, le_rfl, ht₁⟩)

private lemma norm_entry_le_linfty_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i j : n) : ‖M i j‖ ≤ ‖M‖ := by
  have h1 : ‖M i j‖ ≤ ‖M *ᵥ Pi.single j (1 : ℝ)‖ := by
    rw [Matrix.mulVec_single, op_smul_eq_smul, one_smul]
    exact norm_le_pi_norm (M.col j) i
  have h2 : ‖M *ᵥ Pi.single j (1 : ℝ)‖ ≤ ‖M‖ := by
    simpa [Pi.norm_single] using Matrix.linfty_opNorm_mulVec M (Pi.single j (1 : ℝ))
  exact h1.trans h2

private lemma tendsto_one_add_mu_smul_of_tendsto_mu {n : Type*} [Finite n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {a b : ℝ} {F : Filter ℝ}
    (hA : 𝕋.IsRdContinuous A) (hF : 𝕋.Icc a b ∈ F) (hmu : Tendsto 𝕋.mu F (𝓝 0)) :
    Tendsto (fun τ ↦ (1 : Matrix n n ℝ) + 𝕋.mu τ • A τ) F (𝓝 1) := by
  have : Fintype n := Fintype.ofFinite n
  obtain ⟨M, _, hM⟩ :=
    (PaperLib.TimeScale.isRdContinuousOn_of_isRdContinuous hA (𝕋.Icc a b)).exists_norm_le_Icc
  have hsmul : Tendsto (fun τ ↦ 𝕋.mu τ • A τ) F (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using hmu.norm.mul_const M)
    filter_upwards [hF] with τ hτ
    rw [norm_norm, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_entry_le_linfty_opNorm (A τ) i j).trans (hM τ hτ))
      (norm_nonneg (𝕋.mu τ))).trans_eq (by rw [mu_def, Real.norm_eq_abs])
  simpa using (tendsto_const_nhds (x := (1 : Matrix n n ℝ))).add hsmul

private lemma tendsto_one_add_mu_smul_of_isRightDense {n : Type*} [Finite n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {a b t : ℝ}
    (hA : 𝕋.IsRdContinuous A) (hrd : 𝕋.IsRightDense t) :
    Tendsto (fun τ ↦ (1 : Matrix n n ℝ) + 𝕋.mu τ • A τ)
      (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t) (𝓝 1) := by
  have hmu_tend : Tendsto 𝕋.mu (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t) (𝓝 0) :=
    (mu_tendsto_zero_of_isRightDense hrd).mono_left
      (nhdsWithin_mono t (inter_subset_left.trans inter_subset_right))
  exact tendsto_one_add_mu_smul_of_tendsto_mu hA
    (Filter.mem_of_superset self_mem_nhdsWithin (inter_subset_left.trans inter_subset_left))
    hmu_tend

private lemma tendsto_one_add_mu_smul_left {n : Type*} [Finite n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {a b t : ℝ}
    (hA : 𝕋.IsRdContinuous A) (htT : t ∈ 𝕋) :
    Tendsto (fun τ ↦ (1 : Matrix n n ℝ) + 𝕋.mu τ • A τ)
      (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 1) := by
  have hmu_tend : Tendsto 𝕋.mu (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun τ : ℝ ↦ ‖τ - t‖)
        (𝓝[𝕋.Icc a b ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 0) := by
      have h0 : Tendsto (fun τ : ℝ ↦ ‖τ - t‖) (𝓝 t) (𝓝 ‖t - t‖) :=
        (continuous_id.sub continuous_const).norm.continuousAt
      rw [sub_self, norm_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτt : τ < t := Set.mem_Iio.mp hτ.2
    have hsig_le : 𝕋.sigma τ ≤ t := sigma_le_of_mem_of_lt htT hτt
    have hmu_nonneg : 0 ≤ 𝕋.mu τ := 𝕋.mu_nonneg τ
    rw [norm_norm, Real.norm_of_nonneg hmu_nonneg,
      Real.norm_of_nonpos (sub_nonpos.mpr (le_of_lt hτt)), neg_sub]
    have hmu_eq : 𝕋.mu τ = 𝕋.sigma τ - τ := by rw [mu_def]
    linarith
  exact tendsto_one_add_mu_smul_of_tendsto_mu hA
    (Filter.mem_of_superset self_mem_nhdsWithin (inter_subset_left.trans inter_subset_left))
    hmu_tend

private lemma continuousAt_matrix_inv_one {n : Type*} [Fintype n] [DecidableEq n] :
    ContinuousAt (fun M : Matrix n n ℝ ↦ M⁻¹) 1 := by
  have heq : (fun M : Matrix n n ℝ ↦ M⁻¹) =ᶠ[𝓝 1] fun M ↦ M.det⁻¹ • M.adjugate := by
    have hopen : IsOpen {M : Matrix n n ℝ | M.det ≠ 0} :=
      isOpen_ne.preimage continuous_id.matrix_det
    filter_upwards [hopen.mem_nhds (by simp : (1 : Matrix n n ℝ).det ≠ 0)] with M _
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ContinuousAt.congr ?_ heq.symm
  exact ((continuousAt_inv₀ (by simp : (1 : Matrix n n ℝ).det ≠ 0)).comp
    continuous_id.matrix_det.continuousAt).smul continuous_id.matrix_adjugate.continuousAt

private lemma B_tilde_isRdContinuousOn {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {B_inv B_tilde : ℝ → Matrix n n ℝ}
    {t₀ b : ℝ} (hb : b ∈ 𝕋) (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (hB_inv : ∀ s ∈ 𝕋.kappaTop, B_inv s * (1 + 𝕋.mu s • A s) = 1)
    (hB_def : ∀ s : ℝ, B_tilde s = if s < b then B_inv s else 1) :
    PaperLib.TimeScale.IsRdContinuousOn 𝕋 B_tilde (𝕋.Icc t₀ b) := by
  have hB_tilde_eq : ∀ s ∈ 𝕋.Ico t₀ b, B_tilde s = (1 + 𝕋.mu s • A s)⁻¹ := by
    intro s hs
    rcases mem_Ico.mp hs with ⟨_, hsb, _⟩
    rw [hB_def s, ite_eq_left_iff.mpr fun h ↦ absurd hsb h]
    have hks := mem_kappaTop_of_mem_Ico hb hs
    have hdet : (1 + 𝕋.mu s • A s).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((1 + 𝕋.mu s • A s).isUnit_iff_isUnit_det.mp (hreg s hks))
    calc B_inv s = B_inv s * 1 := (mul_one _).symm
      _ = B_inv s * ((1 + 𝕋.mu s • A s) * (1 + 𝕋.mu s • A s)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
      _ = (B_inv s * (1 + 𝕋.mu s • A s)) * (1 + 𝕋.mu s • A s)⁻¹ := (mul_assoc _ _ _).symm
      _ = (1 + 𝕋.mu s • A s)⁻¹ := by rw [hB_inv s hks, one_mul]
  have hB_left : ∀ {t : ℝ}, t ∈ 𝕋.Icc t₀ b → t ∈ 𝕋 →
      Tendsto B_tilde (𝓝[𝕋.Icc t₀ b ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 1) := by
    intro t ht_Icc htT
    have h0 := continuousAt_matrix_inv_one.tendsto.comp
      (tendsto_one_add_mu_smul_left (a := t₀) (b := b) hA htT)
    rw [inv_one] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτb : τ < b := lt_of_lt_of_le hτ.2 (mem_Icc.mp ht_Icc).2.1
    exact (hB_tilde_eq τ (mem_Ico.mpr ⟨(mem_Icc.mp hτ.1.1).1, hτb, hτ.1.2⟩)).symm
  rw [PaperLib.TimeScale.isRdContinuousOn_iff]
  refine ⟨?_, ?_⟩
  · rintro t ⟨ht_Icc, htT⟩ hne
    have hrd : 𝕋.IsRightDense t := PaperLib.TimeScale.isRightDense_of_neBot_nhdsWithin_Ioi hne
    have hmu0 : 𝕋.mu t = 0 := hrd.mu_eq_zero
    have hBt : B_tilde t = 1 := by
      by_cases htb : t < b
      · rw [hB_tilde_eq t (mem_Ico.mpr ⟨(mem_Icc.mp ht_Icc).1, htb, htT⟩),
          hmu0, zero_smul, add_zero, inv_one]
      · rw [hB_def t, ite_eq_right_iff.mpr fun h ↦ absurd h htb]
    have htend1 := tendsto_one_add_mu_smul_of_isRightDense (a := t₀) (b := b) hA hrd
    have hcomp_gt : Tendsto B_tilde
        (𝓝[𝕋.Icc t₀ b ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t) (𝓝 1) := by
      have h0 := continuousAt_matrix_inv_one.tendsto.comp htend1
      rw [inv_one] at h0
      refine h0.congr' ?_
      have htb : t < b := lt_of_le_of_ne (mem_Icc.mp ht_Icc).2.1 fun h ↦ by
        subst h
        obtain ⟨w, hw⟩ := hne.nonempty_of_mem self_mem_nhdsWithin
        exact not_lt_of_ge (mem_Icc.mp hw.1.1).2.1 (Set.mem_Ioi.mp hw.2)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htb)] with τ hτ hτb
      exact (hB_tilde_eq τ (mem_Ico.mpr ⟨(mem_Icc.mp hτ.1.1).1, hτb, hτ.1.2⟩)).symm
    have hcomp_pt : Tendsto B_tilde (𝓝[{t}] t) (𝓝 1) := by
      rw [nhdsWithin_singleton, ← hBt]
      exact tendsto_pure_nhds B_tilde t
    have hunion := (hcomp_gt.sup (hB_left ht_Icc htT)).sup hcomp_pt
    rw [← nhdsWithin_union, ← nhdsWithin_union] at hunion
    rw [ContinuousWithinAt, hBt]
    refine hunion.mono_left (nhdsWithin_mono t fun τ hτ ↦ ?_)
    rcases lt_trichotomy τ t with hlt | rfl | hgt
    · exact Or.inl (Or.inr ⟨hτ, hlt⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨hτ, hgt⟩)
  · rintro t ⟨ht_Icc, htT⟩ _
    exact ⟨1, hB_left ht_Icc htT⟩

private lemma hw_deriv_of_sigma_eq {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {s : ℝ}
    {Φ Φ_can : ℝ → Matrix n n ℝ} {f u w : ℝ → n → ℝ} {V : Set ℝ}
    (hΦ_cont : ContinuousOn Φ (𝕋 : Set ℝ)) (hΦ_can_cont : ContinuousOn Φ_can V)
    (hV_nhds : V ∈ 𝓝[(𝕋 : Set ℝ)] s) (hsV : s ∈ V)
    (hΦ_can_mul : ∀ τ ∈ V, Φ_can τ * Φ τ = 1 ∧ Φ τ * Φ_can τ = 1)
    (hw_def : ∀ τ : ℝ, w τ = Φ_can τ *ᵥ u τ)
    (hs_kap : s ∈ 𝕋.kappaTop) (hsig : 𝕋.sigma s = s)
    (hdu : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 u (A s *ᵥ u s + f s) s)
    (hdΦ : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 Φ (A s * Φ s) s) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 w (Φ_can s *ᵥ f s) s := by
  have hsT : s ∈ 𝕋 := hs_kap.1
  rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_sigma_eq hs_kap hsig] at hdu hdΦ ⊢
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hdu hdΦ ⊢
  intro c hc
  have hΦ_cwa : ContinuousWithinAt Φ (𝕋 : Set ℝ) s := hΦ_cont s hsT
  have hΦ_can_cwa : ContinuousWithinAt Φ_can (𝕋 : Set ℝ) s :=
    (hΦ_can_cont s hsV).mono_of_mem_nhdsWithin hV_nhds
  obtain ⟨M_can, hM_can_pos, hM_can⟩ : ∃ M > 0, ∀ᶠ τ in 𝓝[(𝕋 : Set ℝ)] s, ‖Φ_can τ‖ ≤ M := by
    refine ⟨‖Φ_can s‖ + 1, by positivity, ?_⟩
    filter_upwards [hΦ_can_cwa.eventually (Metric.ball_mem_nhds (Φ_can s) zero_lt_one)] with
      τ hτ
    rw [dist_eq_norm] at hτ
    calc ‖Φ_can τ‖ ≤ ‖Φ_can s‖ + ‖Φ_can τ - Φ_can s‖ := by
          calc ‖Φ_can τ‖ = ‖Φ_can s + (Φ_can τ - Φ_can s)‖ := by congr 1; abel
            _ ≤ ‖Φ_can s‖ + ‖Φ_can τ - Φ_can s‖ := norm_add_le _ _
      _ ≤ ‖Φ_can s‖ + 1 := by linarith
  set ε₁ : ℝ := c / (3 * M_can)
  have hε₁ : 0 < ε₁ := by positivity
  have hev_u := hdu hε₁
  have hev_Φ : ∀ᶠ τ in 𝓝[(𝕋 : Set ℝ)] s,
      ‖Φ τ - Φ s - (τ - s) • (A s * Φ s)‖ ≤ (ε₁ / (‖w s‖ + 1)) * ‖τ - s‖ :=
    hdΦ (by positivity)
  have hev_Φ_close : ∀ᶠ τ in 𝓝[(𝕋 : Set ℝ)] s,
      ‖Φ s - Φ τ‖ ≤ ε₁ / (‖Φ_can s *ᵥ f s‖ + 1) := by
    filter_upwards [hΦ_cwa.eventually
      (Metric.ball_mem_nhds (Φ s)
        (div_pos hε₁
          (add_pos_of_nonneg_of_pos (norm_nonneg (Φ_can s *ᵥ f s)) zero_lt_one)))] with τ hτ
    rw [dist_eq_norm, norm_sub_rev] at hτ
    exact le_of_lt hτ
  filter_upwards [hV_nhds, hM_can, hev_u, hev_Φ, hev_Φ_close] with
    τ hτV hτM hτu hτΦ hτΦc
  have hτ_inv := hΦ_can_mul τ hτV
  have hs_inv := hΦ_can_mul s hsV
  have hΦw_s : Φ s *ᵥ w s = u s := by
    rw [hw_def s, Matrix.mulVec_mulVec (u s) (Φ s) (Φ_can s), hs_inv.2, Matrix.one_mulVec]
  have hdiff : w τ - w s - (τ - s) • (Φ_can s *ᵥ f s) =
      Φ_can τ *ᵥ ((u τ - u s - (τ - s) • (A s *ᵥ u s + f s)) -
        (Φ τ - Φ s - (τ - s) • (A s * Φ s)) *ᵥ w s +
        (τ - s) • ((Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s))) := by
    have h1 : Φ_can τ *ᵥ u τ = w τ := (hw_def τ).symm
    have h2 : Φ_can τ *ᵥ (Φ τ *ᵥ w s) = w s := by
      rw [Matrix.mulVec_mulVec (w s) (Φ_can τ) (Φ τ), hτ_inv.1, Matrix.one_mulVec]
    have h3 : Φ_can τ *ᵥ (Φ τ *ᵥ (Φ_can s *ᵥ f s)) = Φ_can s *ᵥ f s := by
      rw [Matrix.mulVec_mulVec (Φ_can s *ᵥ f s) (Φ_can τ) (Φ τ), hτ_inv.1, Matrix.one_mulVec]
    have hmul_assoc : ((τ - s) • (A s * Φ s)) *ᵥ w s =
        (τ - s) • (A s *ᵥ (Φ s *ᵥ w s)) := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hs_f : Φ s *ᵥ (Φ_can s *ᵥ f s) = f s := by
      rw [Matrix.mulVec_mulVec, hs_inv.2, Matrix.one_mulVec]
    calc w τ - w s - (τ - s) • (Φ_can s *ᵥ f s)
        = Φ_can τ *ᵥ u τ - Φ_can τ *ᵥ (Φ τ *ᵥ w s) -
            (τ - s) • (Φ_can τ *ᵥ (Φ τ *ᵥ (Φ_can s *ᵥ f s))) := by rw [h1, h2, h3]
      _ = Φ_can τ *ᵥ (u τ - Φ τ *ᵥ w s - (τ - s) • (Φ τ *ᵥ (Φ_can s *ᵥ f s))) := by
            rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
      _ = Φ_can τ *ᵥ ((u τ - u s - (τ - s) • (A s *ᵥ u s + f s)) -
            (Φ τ - Φ s - (τ - s) • (A s * Φ s)) *ᵥ w s +
            (τ - s) • ((Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s))) := by
            congr 1
            rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hmul_assoc, hΦw_s,
              Matrix.sub_mulVec, hs_f, smul_add, smul_sub]
            abel
  rw [hdiff]
  have ht1 : ‖u τ - u s - (τ - s) • (A s *ᵥ u s + f s)‖ ≤ ε₁ * ‖τ - s‖ := hτu
  have ht2 : ‖(Φ τ - Φ s - (τ - s) • (A s * Φ s)) *ᵥ w s‖ ≤ ε₁ * ‖τ - s‖ :=
    calc ‖(Φ τ - Φ s - (τ - s) • (A s * Φ s)) *ᵥ w s‖
        ≤ ‖Φ τ - Φ s - (τ - s) • (A s * Φ s)‖ * ‖w s‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ((ε₁ / (‖w s‖ + 1)) * ‖τ - s‖) * ‖w s‖ :=
          mul_le_mul_of_nonneg_right hτΦ (norm_nonneg _)
      _ = (ε₁ * (‖w s‖ / (‖w s‖ + 1))) * ‖τ - s‖ := by ring
      _ ≤ (ε₁ * 1) * ‖τ - s‖ := by
          gcongr; exact (div_le_one (by positivity)).mpr (by linarith [norm_nonneg (w s)])
      _ = ε₁ * ‖τ - s‖ := by rw [mul_one]
  have ht3 : ‖(τ - s) • ((Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s))‖ ≤ ε₁ * ‖τ - s‖ :=
    calc ‖(τ - s) • ((Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s))‖
        = ‖τ - s‖ * ‖(Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s)‖ := norm_smul _ _
      _ ≤ ‖τ - s‖ * (‖Φ s - Φ τ‖ * ‖Φ_can s *ᵥ f s‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _)
      _ ≤ ‖τ - s‖ * ((ε₁ / (‖Φ_can s *ᵥ f s‖ + 1)) * ‖Φ_can s *ᵥ f s‖) := by gcongr
      _ = (ε₁ * (‖Φ_can s *ᵥ f s‖ / (‖Φ_can s *ᵥ f s‖ + 1))) * ‖τ - s‖ := by ring
      _ ≤ (ε₁ * 1) * ‖τ - s‖ := by
          gcongr
          exact (div_le_one (by positivity)).mpr (by linarith [norm_nonneg (Φ_can s *ᵥ f s)])
      _ = ε₁ * ‖τ - s‖ := by rw [mul_one]
  calc ‖Φ_can τ *ᵥ ((u τ - u s - (τ - s) • (A s *ᵥ u s + f s)) -
          (Φ τ - Φ s - (τ - s) • (A s * Φ s)) *ᵥ w s +
          (τ - s) • ((Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s)))‖
      ≤ ‖Φ_can τ‖ * ‖(u τ - u s - (τ - s) • (A s *ᵥ u s + f s)) -
          (Φ τ - Φ s - (τ - s) • (A s * Φ s)) *ᵥ w s +
          (τ - s) • ((Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s))‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ M_can * (‖u τ - u s - (τ - s) • (A s *ᵥ u s + f s)‖ +
          ‖(Φ τ - Φ s - (τ - s) • (A s * Φ s)) *ᵥ w s‖ +
          ‖(τ - s) • ((Φ s - Φ τ) *ᵥ (Φ_can s *ᵥ f s))‖) := by
          refine mul_le_mul hτM ?_ (norm_nonneg _) (le_of_lt hM_can_pos)
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M_can * (ε₁ * ‖τ - s‖ + ε₁ * ‖τ - s‖ + ε₁ * ‖τ - s‖) := by gcongr
    _ = c * ‖τ - s‖ := by dsimp [ε₁]; field_simp; ring

private lemma hw_deriv_of_lt_sigma {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {s : ℝ}
    {Φ Φ_can B_tilde : ℝ → Matrix n n ℝ} {f u w : ℝ → n → ℝ} {V : Set ℝ}
    (hreg : 𝕋.IsMatrixRegressive A)
    (hΦ_can_cont : ContinuousOn Φ_can V) (hu_cont : ContinuousOn u (𝕋 : Set ℝ))
    (hV_nhds : V ∈ 𝓝[(𝕋 : Set ℝ)] s) (hsV : s ∈ V) (hsigV : 𝕋.sigma s ∈ V)
    (hΦ_can_mul : ∀ τ ∈ V, Φ_can τ * Φ τ = 1 ∧ Φ τ * Φ_can τ = 1)
    (hw_def : ∀ τ : ℝ, w τ = Φ_can τ *ᵥ u τ)
    (hB_eq : B_tilde s = (1 + 𝕋.mu s • A s)⁻¹)
    (hs_kap : s ∈ 𝕋.kappaTop) (hrs : s < 𝕋.sigma s)
    (hdu : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 u (A s *ᵥ u s + f s) s)
    (hdΦ : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 Φ (A s * Φ s) s) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 w (Φ_can s *ᵥ (B_tilde s *ᵥ f s)) s := by
  have hsT : s ∈ 𝕋 := hs_kap.1
  rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_lt_sigma hs_kap hrs]
  refine ⟨?_, ?_⟩
  · have hΦ_can_cwa : ContinuousWithinAt Φ_can (𝕋 : Set ℝ) s :=
      (hΦ_can_cont s hsV).mono_of_mem_nhdsWithin hV_nhds
    refine continuousWithinAt_pi.mpr fun i ↦ ?_
    simp only [hw_def, Matrix.mulVec, dotProduct]
    have hsum_cwa : ∀ I : Finset n,
        ContinuousWithinAt (fun τ ↦ ∑ j ∈ I, Φ_can τ i j * u τ j) (𝕋 : Set ℝ) s := by
      intro I
      induction I using Finset.induction_on with
      | empty => simpa using continuousWithinAt_const
      | @insert j I hj ih =>
        simp only [Finset.sum_insert hj]
        have hterm : ContinuousWithinAt (fun τ ↦ Φ_can τ i j * u τ j) (𝕋 : Set ℝ) s :=
          ((continuous_apply j).continuousAt.comp_continuousWithinAt
            ((continuous_apply i).continuousAt.comp_continuousWithinAt hΦ_can_cwa)).mul
            ((continuous_apply j).continuousAt.comp_continuousWithinAt (hu_cont s hsT))
        exact hterm.add ih
    exact hsum_cwa Finset.univ
  · have hmu_pos : 0 < 𝕋.mu s := by rw [mu_def]; linarith
    have hmu_ne : 𝕋.mu s ≠ 0 := ne_of_gt hmu_pos
    have hsig_inv := hΦ_can_mul (𝕋.sigma s) hsigV
    have hs_inv := hΦ_can_mul s hsV
    have hΦ_sig : Φ (𝕋.sigma s) = (1 + 𝕋.mu s • A s) * Φ s := by
      rw [hdΦ.sigma_apply, add_mul, one_mul, smul_mul_assoc]
    have hu_sig : u (𝕋.sigma s) = (1 + 𝕋.mu s • A s) *ᵥ u s + 𝕋.mu s • f s := by
      rw [hdu.sigma_apply, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, smul_add, add_assoc]
    have hΦ_can_step1 : Φ_can (𝕋.sigma s) * (1 + 𝕋.mu s • A s) = Φ_can s := by
      calc Φ_can (𝕋.sigma s) * (1 + 𝕋.mu s • A s)
          = (Φ_can (𝕋.sigma s) * (1 + 𝕋.mu s • A s)) * 1 := (mul_one _).symm
        _ = (Φ_can (𝕋.sigma s) * (1 + 𝕋.mu s • A s)) * (Φ s * Φ_can s) := by rw [hs_inv.2]
        _ = (Φ_can (𝕋.sigma s) * ((1 + 𝕋.mu s • A s) * Φ s)) * Φ_can s := by
            simp only [mul_assoc]
        _ = (Φ_can (𝕋.sigma s) * Φ (𝕋.sigma s)) * Φ_can s := by rw [← hΦ_sig]
        _ = Φ_can s := by rw [hsig_inv.1, one_mul]
    have hdet_reg : (1 + 𝕋.mu s • A s).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((1 + 𝕋.mu s • A s).isUnit_iff_isUnit_det.mp (hreg s hs_kap))
    have hB_right : (1 + 𝕋.mu s • A s) * B_tilde s = 1 := by
      rw [hB_eq, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_reg)]
    have hΦ_can_step2 : Φ_can (𝕋.sigma s) = Φ_can s * B_tilde s := by
      calc Φ_can (𝕋.sigma s) = Φ_can (𝕋.sigma s) * 1 := (mul_one _).symm
        _ = Φ_can (𝕋.sigma s) * ((1 + 𝕋.mu s • A s) * B_tilde s) := by rw [hB_right]
        _ = (Φ_can (𝕋.sigma s) * (1 + 𝕋.mu s • A s)) * B_tilde s := (mul_assoc _ _ _).symm
        _ = Φ_can s * B_tilde s := by rw [hΦ_can_step1]
    have hw_sig : w (𝕋.sigma s) - w s = 𝕋.mu s • (Φ_can s *ᵥ (B_tilde s *ᵥ f s)) := by
      calc w (𝕋.sigma s) - w s
          = Φ_can (𝕋.sigma s) *ᵥ ((1 + 𝕋.mu s • A s) *ᵥ u s + 𝕋.mu s • f s) - w s := by
              rw [hw_def (𝕋.sigma s), hu_sig]
        _ = (Φ_can (𝕋.sigma s) * (1 + 𝕋.mu s • A s)) *ᵥ u s +
              𝕋.mu s • (Φ_can (𝕋.sigma s) *ᵥ f s) - w s := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
        _ = w s + 𝕋.mu s • ((Φ_can s * B_tilde s) *ᵥ f s) - w s := by
              rw [hΦ_can_step1, hΦ_can_step2, hw_def s]
        _ = 𝕋.mu s • (Φ_can s *ᵥ (B_tilde s *ᵥ f s)) := by
              rw [add_sub_cancel_left, ← Matrix.mulVec_mulVec]
    rw [hw_sig, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]

/-- **Variation of parameters (Duhamel's formula) on time scales.** If `A` is
$\mathrm{rd}$-continuous and regressive on `𝕋`, `t₀ ∈ 𝕋`, `Φ` is a fundamental matrix from `t₀`
with two-sided inverse `Φ_inv` on `[t₀, ∞) ∩ 𝕋`, `B_inv s` is a left inverse of `1 + μ(s) • A(s)`
on `𝕋.kappaTop`, `f` is $\mathrm{rd}$-continuous on `𝕋`, and `x` solves
`x^Δ(t) = A(t) *ᵥ x(t) + f(t)` from `t₀`, then for every `t ∈ 𝕋` with `t₀ ≤ t`,
`x t = Φ t *ᵥ x t₀ + Φ t *ᵥ 𝕋.signedDeltaIntegral t₀ t (fun s ↦ Φ_inv s *ᵥ (B_inv s *ᵥ f s))`. -/
theorem variation_of_parameters {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    {Φ Φ_inv B_inv : ℝ → Matrix n n ℝ} {f : ℝ → n → ℝ} {x : ℝ → n → ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A) (ht₀ : t₀ ∈ 𝕋)
    (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    (hΦ_inv : ∀ t ∈ 𝕋, t₀ ≤ t → Φ_inv t * Φ t = 1 ∧ Φ t * Φ_inv t = 1)
    (hB_inv : ∀ s ∈ 𝕋.kappaTop, B_inv s * (1 + 𝕋.mu s • A s) = 1)
    (hf : 𝕋.IsRdContinuous f)
    (hx : ContinuousOn x (𝕋 : Set ℝ) ∧
      ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
        PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 x (A t *ᵥ x t + f t) t) :
    ∀ t ∈ 𝕋, t₀ ≤ t →
      x t = Φ t *ᵥ x t₀ +
        Φ t *ᵥ 𝕋.signedDeltaIntegral t₀ t (fun s ↦ Φ_inv s *ᵥ (B_inv s *ᵥ f s)) := by
  intro b hb ht₀b
  let u : ℝ → n → ℝ := fun s ↦ x s - Φ s *ᵥ x t₀
  let Φ_can : ℝ → Matrix n n ℝ := fun s ↦ ((Φ s).det)⁻¹ • (Φ s).adjugate
  let w : ℝ → n → ℝ := fun s ↦ Φ_can s *ᵥ u s
  let B_tilde : ℝ → Matrix n n ℝ := fun s ↦ if s < b then B_inv s else 1
  let g_tilde : ℝ → n → ℝ := fun s ↦ Φ_can s *ᵥ (B_tilde s *ᵥ f s)
  have hΦ_can_mul_det : ∀ s : ℝ, (Φ s).det ≠ 0 → Φ_can s * Φ s = 1 ∧ Φ s * Φ_can s = 1 := by
    intro s hdet
    refine ⟨?_, ?_⟩
    · dsimp [Φ_can]
      rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    · dsimp [Φ_can]
      rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hΦ_can_eq : ∀ s ∈ 𝕋, t₀ ≤ s → Φ_can s = Φ_inv s := by
    intro s hs ht₀s
    have hdet : (Φ s).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Φ s).isUnit_iff_isUnit_det.mp (hΦ.isUnit hA hreg ht₀ s hs ht₀s))
    calc Φ_can s = Φ_can s * 1 := (mul_one _).symm
      _ = Φ_can s * (Φ s * Φ_inv s) := by rw [(hΦ_inv s hs ht₀s).2]
      _ = (Φ_can s * Φ s) * Φ_inv s := (mul_assoc _ _ _).symm
      _ = Φ_inv s := by rw [(hΦ_can_mul_det s hdet).1, one_mul]
  have hB_tilde_eq : ∀ s ∈ 𝕋.Ico t₀ b, B_tilde s = (1 + 𝕋.mu s • A s)⁻¹ := by
    intro s hs
    rcases mem_Ico.mp hs with ⟨_, hsb, _⟩
    dsimp [B_tilde]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsb h]
    have hks := mem_kappaTop_of_mem_Ico hb hs
    have hdet : (1 + 𝕋.mu s • A s).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((1 + 𝕋.mu s • A s).isUnit_iff_isUnit_det.mp (hreg s hks))
    calc B_inv s = B_inv s * 1 := (mul_one _).symm
      _ = B_inv s * ((1 + 𝕋.mu s • A s) * (1 + 𝕋.mu s • A s)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
      _ = (B_inv s * (1 + 𝕋.mu s • A s)) * (1 + 𝕋.mu s • A s)⁻¹ := (mul_assoc _ _ _).symm
      _ = (1 + 𝕋.mu s • A s)⁻¹ := by rw [hB_inv s hks, one_mul]
  have hB_rd : PaperLib.TimeScale.IsRdContinuousOn 𝕋 B_tilde (𝕋.Icc t₀ b) :=
    B_tilde_isRdContinuousOn hb hA hreg hB_inv (fun _ ↦ rfl)
  have hdet_cont : ContinuousOn (fun s ↦ (Φ s).det) (𝕋 : Set ℝ) :=
    continuous_id.matrix_det.comp_continuousOn hΦ.1
  have hdet_t₀ : (Φ t₀).det ≠ 0 := by simp [hΦ.2.1]
  rcases Metric.continuousWithinAt_iff.mp (hdet_cont t₀ ht₀) |(Φ t₀).det| (abs_pos.mpr hdet_t₀)
    with ⟨r, hr_pos, hr_bound⟩
  let V : Set ℝ := (𝕋 : Set ℝ) ∩ Set.Ioi (t₀ - r)
  have hdet_V : ∀ s ∈ V, (Φ s).det ≠ 0 := by
    rintro s ⟨hsT, hsr⟩
    have hsr' : t₀ - r < s := Set.mem_Ioi.mp hsr
    by_cases ht₀s : t₀ ≤ s
    · exact isUnit_iff_ne_zero.mp
        ((Φ s).isUnit_iff_isUnit_det.mp (hΦ.isUnit hA hreg ht₀ s hsT ht₀s))
    · push Not at ht₀s
      have h1 := hr_bound hsT (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀s)]; linarith)
      rw [Real.dist_eq] at h1
      intro h0
      rw [h0, zero_sub, abs_neg] at h1
      exact lt_irrefl _ h1
  have hΦ_can_cont_V : ContinuousOn Φ_can V := by
    intro s hs
    have hdet_at : ContinuousWithinAt (fun τ ↦ (Φ τ).det) V s :=
      (hdet_cont s hs.1).mono inter_subset_left
    have hadj_at : ContinuousWithinAt (fun τ ↦ (Φ τ).adjugate) V s :=
      (continuous_id.matrix_adjugate.comp_continuousOn hΦ.1 s hs.1).mono inter_subset_left
    exact (hdet_at.inv₀ (hdet_V s hs)).smul hadj_at
  have hV_nhds : ∀ s ∈ 𝕋, t₀ ≤ s → V ∈ 𝓝[(𝕋 : Set ℝ)] s := by
    intro s _ ht₀s
    exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds (by simp only [Set.mem_Ioi]; linarith))
  have hΦ_can_cont_Icc : ContinuousOn Φ_can (𝕋.Icc t₀ b) := by
    refine hΦ_can_cont_V.mono fun s hs ↦ ?_
    rcases mem_Icc.mp hs with ⟨ht₀s, _, hsT⟩
    exact ⟨hsT, by simp only [Set.mem_Ioi]; linarith⟩
  have hu_sol : ContinuousOn u (𝕋 : Set ℝ) ∧
      ∀ s ∈ 𝕋.kappaTop, t₀ ≤ s → ¬ IsGreatest (𝕋 : Set ℝ) s →
        PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 u (A s *ᵥ u s + f s) s := by
    refine ⟨hx.1.sub (hΦ.mulVec_const (x t₀)).1, fun s hs ht₀s hmax ↦ ?_⟩
    have hd1 := hx.2 s hs ht₀s hmax
    have hd2 :
        PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun t ↦ Φ t *ᵥ x t₀)
          (A s *ᵥ (Φ s *ᵥ x t₀)) s :=
      (hΦ.mulVec_const (x t₀)).2 s hs ht₀s hmax
    have heq : (A s *ᵥ x s + f s) - A s *ᵥ (Φ s *ᵥ x t₀) = A s *ᵥ u s + f s := by
      dsimp [u]; rw [Matrix.mulVec_sub]; abel
    simpa [u, ← Matrix.mulVec_mulVec, heq] using hd1.sub hd2
  have hw_cont : ContinuousOn w (𝕋.Icc t₀ b) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp only [w, Matrix.mulVec, dotProduct]
    refine Finset.induction_on Finset.univ continuousOn_const fun j s hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    have h1 : ContinuousOn (fun s ↦ Φ_can s i j) (𝕋.Icc t₀ b) :=
      (continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hΦ_can_cont_Icc)
    have h2 : ContinuousOn (fun s ↦ u s j) (𝕋.Icc t₀ b) :=
      (continuous_apply j).comp_continuousOn (hu_sol.1.mono fun s hs ↦ (mem_Icc.mp hs).2.2)
    exact (h1.mul h2).add ih
  have hg_rd : PaperLib.TimeScale.IsRdContinuousOn 𝕋 g_tilde (𝕋.Icc t₀ b) := by
    rw [PaperLib.TimeScale.isRdContinuousOn_pi_iff]
    intro i
    simp only [g_tilde, Matrix.mulVec, dotProduct]
    refine PaperLib.TimeScale.IsRdContinuousOn.finset_sum fun j _ ↦ ?_
    have h1 : PaperLib.TimeScale.IsRdContinuousOn 𝕋 (fun s ↦ Φ_can s i j) (𝕋.Icc t₀ b) :=
      PaperLib.TimeScale.continuousOn_isRdContinuousOn <|
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hΦ_can_cont_Icc)).mono inter_subset_left
    have h2 :
        PaperLib.TimeScale.IsRdContinuousOn 𝕋 (fun s ↦ (B_tilde s *ᵥ f s) j)
          (𝕋.Icc t₀ b) := by
      simp only [Matrix.mulVec, dotProduct]
      refine PaperLib.TimeScale.IsRdContinuousOn.finset_sum fun k _ ↦ ?_
      have hb_jk :
          PaperLib.TimeScale.IsRdContinuousOn 𝕋 (fun s ↦ B_tilde s j k) (𝕋.Icc t₀ b) :=
        (PaperLib.TimeScale.isRdContinuousOn_matrix_iff.mp hB_rd) j k
      have hf_k : PaperLib.TimeScale.IsRdContinuousOn 𝕋 (fun s ↦ f s k) (𝕋.Icc t₀ b) :=
        (PaperLib.TimeScale.isRdContinuousOn_pi_iff.mp
          (PaperLib.TimeScale.isRdContinuousOn_of_isRdContinuous hf (𝕋.Icc t₀ b))) k
      exact hb_jk.mul hf_k
    exact h1.mul h2
  have hw_deriv :
      ∀ s ∈ 𝕋.Ico t₀ b, PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 w (g_tilde s) s := by
    intro s hs
    rcases mem_Ico.mp hs with ⟨ht₀s, _, hsT⟩
    have hks := mem_kappaTop_of_mem_Ico hb hs
    have hmax := not_isGreatest_of_mem_Ico hb hs
    have hdu := hu_sol.2 s hks ht₀s hmax
    have hdΦ := hΦ.2.2 s hks ht₀s hmax
    have hsV : s ∈ V := ⟨hsT, (sub_lt_self t₀ hr_pos).trans_le ht₀s⟩
    rcases eq_or_lt_of_le (𝕋.le_sigma s) with hsig | hrs
    · have hmu0 : 𝕋.mu s = 0 := by rw [mu_def, hsig.symm, sub_self]
      have hBt1 : B_tilde s = 1 := by
        rw [hB_tilde_eq s hs, hmu0, zero_smul, add_zero, inv_one]
      have hgs : g_tilde s = Φ_can s *ᵥ f s := by simp [g_tilde, hBt1]
      rw [hgs]
      exact hw_deriv_of_sigma_eq hΦ.1 hΦ_can_cont_V (hV_nhds s hsT ht₀s) hsV
        (fun τ hτV ↦ hΦ_can_mul_det τ (hdet_V τ hτV)) (fun _ ↦ rfl) hks hsig.symm hdu hdΦ
    · have hsigV : 𝕋.sigma s ∈ V :=
        ⟨sigma_mem hsT, Set.mem_Ioi.mpr (by linarith [𝕋.le_sigma s, sub_lt_self t₀ hr_pos])⟩
      exact hw_deriv_of_lt_sigma hreg hΦ_can_cont_V hu_sol.1 (hV_nhds s hsT ht₀s) hsV hsigV
        (fun τ hτV ↦ hΦ_can_mul_det τ (hdet_V τ hτV)) (fun _ ↦ rfl)
        (hB_tilde_eq s hs) hks hrs hdu hdΦ
  have hw_eq_int : w b = 𝕋.signedDeltaIntegral t₀ b g_tilde := by
    rcases eq_or_lt_of_le ht₀b with rfl | hlt_b
    · simp [w, u, hΦ.2.1]
    · have heq_Ico : ∀ s ∈ 𝕋.Ico t₀ b, PaperLib.TimeScale.vecDeltaDeriv 𝕋 w s = g_tilde s :=
        fun s hs ↦ (hw_deriv s hs).vecDeltaDeriv_eq
      have hderiv_rd :
          PaperLib.TimeScale.IsRdContinuousOn 𝕋 (PaperLib.TimeScale.vecDeltaDeriv 𝕋 w)
            (𝕋.Icc t₀ b) := by
        rw [PaperLib.TimeScale.isRdContinuousOn_iff]
        refine ⟨?_, ?_⟩
        · rintro t ⟨ht_Icc, htT⟩ hne
          obtain ⟨v, hv⟩ := hne.nonempty_of_mem self_mem_nhdsWithin
          have htb : t < b := lt_of_lt_of_le hv.2 (mem_Icc.mp hv.1.1).2.1
          have ht_Ico : t ∈ 𝕋.Ico t₀ b := mem_Ico.mpr ⟨(mem_Icc.mp ht_Icc).1, htb, htT⟩
          have hev :
              PaperLib.TimeScale.vecDeltaDeriv 𝕋 w =ᶠ[𝓝[𝕋.Icc t₀ b ∩ (𝕋 : Set ℝ)] t]
                g_tilde := by
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htb)] with τ hτ hτb
            exact heq_Ico τ (mem_Ico.mpr ⟨(mem_Icc.mp hτ.1).1, hτb, hτ.2⟩)
          exact ((PaperLib.TimeScale.isRdContinuousOn_iff.mp hg_rd).1 t
            ⟨ht_Icc, htT⟩ hne).congr_of_eventuallyEq hev (heq_Ico t ht_Ico)
        · rintro t ⟨ht_Icc, htT⟩ hne
          obtain ⟨L, hL⟩ :=
            (PaperLib.TimeScale.isRdContinuousOn_iff.mp hg_rd).2 t ⟨ht_Icc, htT⟩ hne
          refine ⟨L, hL.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin] with τ hτ
          have hτb : τ < b := lt_of_lt_of_le hτ.2 (mem_Icc.mp ht_Icc).2.1
          exact (heq_Ico τ (mem_Ico.mpr ⟨(mem_Icc.mp hτ.1.1).1, hτb, hτ.1.2⟩)).symm
      have hftc := signedDeltaIntegral_vecDeltaDeriv_eq_sub ht₀ hb hlt_b.le hw_cont
        (fun s hs ↦ (hw_deriv s hs).vecDeltaDifferentiableAt) hderiv_rd
      have hwt₀ : w t₀ = 0 := by simp [w, u, hΦ.2.1]
      rw [hwt₀, sub_zero] at hftc
      rw [← hftc]
      exact signedDeltaIntegral_congr_Ico hlt_b.le heq_Ico
  have hint_congr : 𝕋.signedDeltaIntegral t₀ b g_tilde =
      𝕋.signedDeltaIntegral t₀ b (fun s ↦ Φ_inv s *ᵥ (B_inv s *ᵥ f s)) := by
    refine signedDeltaIntegral_congr_Ico ht₀b fun s hs ↦ ?_
    rcases mem_Ico.mp hs with ⟨ht₀s, hsb, hsT⟩
    dsimp [g_tilde, B_tilde]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsb h, hΦ_can_eq s hsT ht₀s]
  have hdet_b : (Φ b).det ≠ 0 := hdet_V b ⟨hb, Set.mem_Ioi.mpr (by linarith)⟩
  have hb_mul : Φ b * Φ_can b = 1 := (hΦ_can_mul_det b hdet_b).2
  have hub : u b = Φ b *ᵥ w b := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec (u b) (Φ b) (Φ_can b), hb_mul, Matrix.one_mulVec]
  calc x b = Φ b *ᵥ x t₀ + u b := by dsimp [u]; abel
    _ = Φ b *ᵥ x t₀ +
          Φ b *ᵥ 𝕋.signedDeltaIntegral t₀ b (fun s ↦ Φ_inv s *ᵥ (B_inv s *ᵥ f s)) := by
        rw [hub, hw_eq_int, hint_congr]

private lemma liouville_det_eq_trace_plus_mu_det {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {𝕋 : TimeScale} (τ : ℝ) :
    (1 + 𝕋.mu τ • S τ).det =
      1 + 𝕋.mu τ * (S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
  ring

private lemma isRdContinuous_liouville_coeff {𝕋 : TimeScale}
    {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hS : 𝕋.IsRdContinuous S) :
    𝕋.IsRdContinuous
      (fun τ ↦ S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)) := by
  have hSij :
      ∀ i j : Fin 2, PaperLib.TimeScale.IsRdContinuousOn 𝕋 (fun τ ↦ S τ i j) Set.univ :=
    fun i j ↦
      (PaperLib.TimeScale.isRdContinuousOn_matrix_iff.mp
        (PaperLib.TimeScale.isRdContinuousOn_of_isRdContinuous hS Set.univ)) i j
  exact PaperLib.TimeScale.isRdContinuousOn_univ_iff.mp <|
    ((hSij 0 0).add (hSij 1 1)).add
      ((PaperLib.TimeScale.isRdContinuousOn_mu 𝕋 Set.univ).mul
        (((hSij 0 0).mul (hSij 1 1)).sub ((hSij 0 1).mul (hSij 1 0))))

/-- **$2 \times 2$ Liouville determinant formula on time scales.** For a $2 \times 2$
$\mathrm{rd}$-continuous regressive matrix function `S` on `𝕋` and a normalized fundamental matrix
`Y` from `t₀ ∈ 𝕋`, `(Y t).det = 𝕋.timeScaleExp p t t₀` with
`p(τ) = S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)`
for all `t ∈ 𝕋` with `t₀ ≤ t`, without requiring `0 < det(I + μ(τ) • S(τ))`. -/
theorem IsFundMatrixFrom.det_two_eq_timeScaleExp
    {𝕋 : TimeScale} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t₀ : ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : 𝕋.IsRdContinuous S) (hreg : 𝕋.IsMatrixRegressive S)
    (ht₀ : t₀ ∈ 𝕋) (hY : 𝕋.IsFundMatrixFrom S t₀ Y) :
    ∀ t ∈ 𝕋, t₀ ≤ t →
      (Y t).det = 𝕋.timeScaleExp
        (fun τ ↦ S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)) t t₀ := by
  let p : ℝ → ℝ := fun τ ↦ S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)
  have hp_rd : 𝕋.IsRdContinuous p := isRdContinuous_liouville_coeff hS
  have hreg_p : 𝕋.IsRegressive p := by
    rw [isRegressive_iff]
    refine ⟨hp_rd, fun τ hτ ↦ ?_⟩
    rw [← liouville_det_eq_trace_plus_mu_det τ]
    exact isUnit_iff_ne_zero.mp ((1 + 𝕋.mu τ • S τ).isUnit_iff_isUnit_det.mp (hreg τ hτ))
  let D : ℝ → ℝ := fun τ ↦ (Y τ).det
  let E : ℝ → ℝ := fun τ ↦ 𝕋.timeScaleExp p τ t₀
  have hD_cont : ContinuousOn D (𝕋 : Set ℝ) := continuous_id.matrix_det.comp_continuousOn hY.1
  have hE_cont : ContinuousOn E (𝕋 : Set ℝ) := continuousOn_timeScaleExp_left hp_rd ht₀
  have hE_ne : ∀ τ ∈ 𝕋, E τ ≠ 0 := fun _ hτ ↦ timeScaleExp_ne_zero hreg_p hτ ht₀
  intro t ht ht₀t
  have hq_cont : ContinuousOn (fun τ ↦ D τ / E τ) (𝕋.Icc t₀ t) :=
    (hD_cont.mono (𝕋.Icc_subset_carrier t₀ t)).div
      (hE_cont.mono (𝕋.Icc_subset_carrier t₀ t)) fun τ hτ ↦ hE_ne τ (mem_Icc.mp hτ).2.2
  have hq_deriv :
      ∀ τ ∈ 𝕋.Ico t₀ t, PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ D s / E s) 0 τ := by
    intro τ hτ
    have hτ_kap : τ ∈ 𝕋.kappaTop := mem_kappaTop_of_mem_Ico ht hτ
    have hτ_notmax : ¬ IsGreatest (𝕋 : Set ℝ) τ := not_isGreatest_of_mem_Ico ht hτ
    rcases mem_Ico.mp hτ with ⟨ht₀τ, hτt, hτT⟩
    have hY_ij :
        ∀ i j : Fin 2,
          PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ Y s i j) ((S τ * Y τ) i j) τ :=
      (PaperLib.TimeScale.hasVecDeltaDerivAt_matrix_iff hτ_kap).mp
        (hY.2.2 τ hτ_kap ht₀τ hτ_notmax)
    have hsig : ∀ i j : Fin 2, Y (𝕋.sigma τ) i j = Y τ i j + 𝕋.mu τ * (S τ * Y τ) i j :=
      fun i j ↦ by simpa using (hY_ij i j).sigma_apply
    have h_alg :
        ((S τ * Y τ) 0 0 * Y τ 1 1 + Y (𝕋.sigma τ) 0 0 * (S τ * Y τ) 1 1) -
          ((S τ * Y τ) 0 1 * Y τ 1 0 + Y (𝕋.sigma τ) 0 1 * (S τ * Y τ) 1 0) = p τ * D τ := by
      simp only [hsig, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Fin.isValue, p]
      ring
    have hD_d : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 D (p τ * D τ) τ := by
      simpa [D, Matrix.det_fin_two, h_alg] using
        ((hY_ij 0 0).mul (hY_ij 1 1)).sub ((hY_ij 0 1).mul (hY_ij 1 0))
    have hE_d : PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 E (p τ * E τ) τ :=
      hasVecDeltaDerivAt_timeScaleExp hreg_p ht₀ hτT ⟨t, ht, hτt⟩
    have hdiv := hD_d.div hE_d (hE_ne τ hτT) (hE_ne (𝕋.sigma τ) (sigma_mem hτT))
    have hnum : (p τ * D τ * E τ - D τ * (p τ * E τ)) / (E τ * E (𝕋.sigma τ)) = 0 := by ring
    rwa [hnum] at hdiv
  have hconst := eq_of_hasVecDeltaDerivAt_zero ht₀ ht ht₀t hq_cont hq_deriv
  have hDt₀ : D t₀ = 1 := by simp [D, hY.2.1]
  have hEt₀ : E t₀ = 1 := timeScaleExp_self 𝕋 p t₀
  rw [hDt₀, hEt₀, div_one] at hconst
  exact (div_eq_one_iff_eq (hE_ne t ht)).mp hconst

/-- **$2 \times 2$ positive exponential Liouville determinant formula on time scales.** For a
$2 \times 2$ $\mathrm{rd}$-continuous matrix function `S` satisfying `0 < det(I + μ(τ) • S(τ))`
on `𝕋.kappaTop` and a normalized fundamental matrix `Y` from `t₀ ∈ 𝕋`,
`(Y t).det = Real.exp (𝕋.signedDeltaIntegral t₀ t fun τ ↦ cylinderTransform (𝕋.mu τ) (p τ))`
with `p(τ) = S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)`
for all `t ∈ 𝕋` with `t₀ ≤ t`. -/
theorem IsFundMatrixFrom.det_two_eq_exp_of_isPosRegressive
    {𝕋 : TimeScale} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t₀ : ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : 𝕋.IsRdContinuous S) (hpos : ∀ τ ∈ 𝕋.kappaTop, 0 < (1 + 𝕋.mu τ • S τ).det)
    (ht₀ : t₀ ∈ 𝕋) (hY : 𝕋.IsFundMatrixFrom S t₀ Y) :
    ∀ t ∈ 𝕋, t₀ ≤ t →
      (Y t).det = Real.exp (𝕋.signedDeltaIntegral t₀ t
        (fun τ ↦ cylinderTransform (𝕋.mu τ)
          (S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)))) := by
  have hreg : 𝕋.IsMatrixRegressive S := fun τ hτ ↦
    (1 + 𝕋.mu τ • S τ).isUnit_iff_isUnit_det.mpr (ne_of_gt (hpos τ hτ)).isUnit
  have hpos_p : 𝕋.IsPosRegressive
      (fun τ ↦ S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)) := by
    refine ⟨isRdContinuous_liouville_coeff hS, fun τ hτ ↦ ?_⟩
    rw [← liouville_det_eq_trace_plus_mu_det τ]
    exact hpos τ hτ
  intro t ht ht₀t
  rw [hY.det_two_eq_timeScaleExp hS hreg ht₀ t ht ht₀t,
    timeScaleExp_eq_exp_of_isPosRegressive hpos_p ht ht₀]

/-- **$2 \times 2$ positive Liouville determinant formula with positivity on time scales.** Under
`0 < det(I + μ(τ) • S(τ))` on `𝕋.kappaTop`, `(Y t).det = 𝕋.timeScaleExp p t t₀` and
`0 < (Y t).det` for all `t ∈ 𝕋` with `t₀ ≤ t`. -/
theorem IsFundMatrixFrom.det_two_eq_timeScaleExp_of_pos
    {𝕋 : TimeScale} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t₀ : ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : 𝕋.IsRdContinuous S) (hpos : ∀ τ ∈ 𝕋.kappaTop, 0 < (1 + 𝕋.mu τ • S τ).det)
    (ht₀ : t₀ ∈ 𝕋) (hY : 𝕋.IsFundMatrixFrom S t₀ Y) :
    ∀ t ∈ 𝕋, t₀ ≤ t →
      (Y t).det = 𝕋.timeScaleExp
        (fun τ ↦ S τ 0 0 + S τ 1 1 + 𝕋.mu τ * (S τ 0 0 * S τ 1 1 - S τ 0 1 * S τ 1 0)) t t₀ ∧
      0 < (Y t).det := by
  have hreg : 𝕋.IsMatrixRegressive S := fun τ hτ ↦
    (1 + 𝕋.mu τ • S τ).isUnit_iff_isUnit_det.mpr (ne_of_gt (hpos τ hτ)).isUnit
  intro t ht ht₀t
  refine ⟨hY.det_two_eq_timeScaleExp hS hreg ht₀ t ht ht₀t, ?_⟩
  rw [hY.det_two_eq_exp_of_isPosRegressive hS hpos ht₀ t ht ht₀t]
  exact Real.exp_pos _

end UniquenessAndLiouville

end TimeScale
