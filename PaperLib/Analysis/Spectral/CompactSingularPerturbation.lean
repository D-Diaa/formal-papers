/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Singular-Value Uniqueness and Eigenvector Perturbation for Schmidt Expansions

Singular-value uniqueness and Weyl perturbation for Schmidt expansions of bounded operators between
Hilbert spaces (Gohberg, Goldberg, and Kaashoek 1990), Bosq's self-adjoint eigenvector perturbation
inequality (Bosq 2000), and Horváth–Kokoszka right-singular-vector perturbation against a positive
self-adjoint target (Horváth and Kokoszka 2012), together with infinite-dimensional `ℓ²(ℕ, ℝ)` and
two-dimensional sharpness witnesses, all proved under standard Lean axioms.

## Main declarations

- **Spectral gap functional** (`ContinuousLinearMap`): `spectralGapAt`, `spectralGapAt_def`,
  `spectralGapAt_zero`, `spectralGapAt_succ`, `spectralGapAt_le_sub_succ`,
  `spectralGapAt_pos_of_strictAntiOn`, `spectralGapAt_le_abs_sub`.
- **Schmidt singular-value uniqueness and Weyl perturbation** (`ContinuousLinearMap`):
  `svd_singularValue_eq_of_hasSum_apply`, `svd_singularValue_eq`, `abs_svd_singularValue_sub_le`.
- **Sign alignment and Bosq self-adjoint eigenvector perturbation** (`ContinuousLinearMap`):
  `norm_sub_sign_inner_smul_sq_le_abs`, `norm_sign_inner_smul_sub_sq_le_abs`,
  `norm_sub_sign_inner_smul_sq_le`, `norm_sign_inner_smul_sub_sq_le`,
  `gap_sq_mul_one_sub_inner_sq_le_of_eigenbasis`,
  `norm_eigenvector_sub_sign_smul_le_of_eigenbasis`,
  `norm_sign_smul_eigenvector_sub_le_of_eigenbasis`.
- **Horváth–Kokoszka right-singular-vector perturbation** (`ContinuousLinearMap`):
  `norm_svdRightVector_sub_sign_smul_le`, `norm_sign_smul_svdRightVector_sub_le`.
- **Concrete non-vacuity and sharpness witnesses** (`ContinuousLinearMap`):
  `svd_perturbation_l2_witness`, `exists_zero_gap_eigenvector_sharpness_fin2`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped NNReal InnerProductSpace RealInnerProductSpace lp

namespace ContinuousLinearMap

/-! ### 1. Spectral Gap Functional -/

section SpectralGap

/-- Bilateral spectral gap of a sequence `lam : ℕ → ℝ` at index `j`:
`lam 0 - lam 1` at `j = 0`, and `min (lam (j - 1) - lam j) (lam j - lam (j + 1))` for `j ≥ 1`. -/
def spectralGapAt (lam : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then lam 0 - lam 1 else min (lam (j - 1) - lam j) (lam j - lam (j + 1))

/-- Explicit formula for `spectralGapAt`. -/
theorem spectralGapAt_def (lam : ℕ → ℝ) (j : ℕ) :
    spectralGapAt lam j =
      if j = 0 then lam 0 - lam 1 else min (lam (j - 1) - lam j) (lam j - lam (j + 1)) := by
  rfl

@[simp, grind =]
theorem spectralGapAt_zero (lam : ℕ → ℝ) :
    spectralGapAt lam 0 = lam 0 - lam 1 := by
  rfl

@[simp, grind =]
theorem spectralGapAt_succ (lam : ℕ → ℝ) (j : ℕ) :
    spectralGapAt lam (j + 1) = min (lam j - lam (j + 1)) (lam (j + 1) - lam (j + 2)) := by
  rfl

/-- `spectralGapAt lam j` never exceeds the forward gap `lam j - lam (j + 1)`. -/
theorem spectralGapAt_le_sub_succ (lam : ℕ → ℝ) (j : ℕ) :
    spectralGapAt lam j ≤ lam j - lam (j + 1) := by
  cases j with
  | zero => exact le_rfl
  | succ m => exact min_le_right _ _

/-- Strict antitonicity up to index `q` ensures a strictly positive spectral gap for `j ≤ q`. -/
theorem spectralGapAt_pos_of_strictAntiOn {lam : ℕ → ℝ} {q : ℕ}
    (h : ∀ k ≤ q, lam (k + 1) < lam k) {j : ℕ} (hj : j ≤ q) :
    0 < spectralGapAt lam j := by
  cases j with
  | zero =>
    rw [spectralGapAt_zero]
    exact sub_pos.2 (h 0 (Nat.zero_le q))
  | succ m =>
    rw [spectralGapAt_succ]
    exact lt_min (sub_pos.2 (h m (Nat.le_of_succ_le hj))) (sub_pos.2 (h (m + 1) hj))

/-- For any antitone sequence `lam` and `k ≠ j`, `spectralGapAt lam j ≤ |lam k - lam j|`. -/
theorem spectralGapAt_le_abs_sub {lam : ℕ → ℝ} (h : Antitone lam) {j k : ℕ} (hkj : k ≠ j) :
    spectralGapAt lam j ≤ |lam k - lam j| := by
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · cases j with
    | zero => exact (Nat.not_lt_zero k hlt).elim
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_lt_succ hlt
      have hmk : lam m ≤ lam k := h hkm
      calc spectralGapAt lam (m + 1)
          ≤ lam m - lam (m + 1) := min_le_left _ _
        _ ≤ lam k - lam (m + 1) := sub_le_sub_right hmk _
        _ ≤ |lam k - lam (m + 1)| := le_abs_self _
  · exact (hkj rfl).elim
  · have hjk : lam k ≤ lam (j + 1) := h (Nat.succ_le_of_lt hgt)
    calc spectralGapAt lam j
        ≤ lam j - lam (j + 1) := spectralGapAt_le_sub_succ lam j
      _ ≤ lam j - lam k := sub_le_sub_left hjk _
      _ ≤ |lam j - lam k| := le_abs_self _
      _ = |lam k - lam j| := abs_sub_comm _ _

end SpectralGap

/-! ### 2. Schmidt Singular-Value Uniqueness and Weyl Perturbation -/

section SchmidtSingularValues

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem apply_orthonormal_of_hasSum_apply {T : E →L[𝕜] F} {v : ℕ → E} {f : ℕ → F}
    {σ : ℕ → ℝ} (hv : Orthonormal 𝕜 v)
    (hT : ∀ x, HasSum (fun n ↦ ((σ n : 𝕜) * ⟪v n, x⟫_𝕜) • f n) (T x)) (i : ℕ) :
    T (v i) = (σ i : 𝕜) • f i := by
  have hterm : (fun n ↦ ((σ n : 𝕜) * ⟪v n, v i⟫_𝕜) • f n) =
      fun n ↦ if n = i then (σ i : 𝕜) • f i else 0 := by
    ext n
    by_cases hni : n = i
    · subst hni; simp [hv.1 n]
    · simp [hv.2 hni, hni]
  have hite : HasSum (fun n ↦ if n = i then (σ i : 𝕜) • f i else 0) ((σ i : 𝕜) • f i) :=
    hasSum_ite_eq i ((σ i : 𝕜) • f i)
  exact (hT (v i)).unique (hterm ▸ hite)

variable [CompleteSpace E]

/-- **Uniqueness of singular values in a pointwise Schmidt expansion**: if `(v_n)` and `(f_n)`
are orthonormal sequences, `(σ_n)` is antitone and nonnegative, and
`T x = ∑' n, (σ_n ⟪v_n, x⟫) • f_n` for all `x`, then `(T.singularValue j : ℝ) = σ j`. -/
theorem svd_singularValue_eq_of_hasSum_apply {T : E →L[𝕜] F} {v : ℕ → E} {f : ℕ → F}
    {σ : ℕ → ℝ} (hv : Orthonormal 𝕜 v) (hf : Orthonormal 𝕜 f) (hσ_anti : Antitone σ)
    (hσ_nn : ∀ n, 0 ≤ σ n)
    (hT : ∀ x, HasSum (fun n ↦ ((σ n : 𝕜) * ⟪v n, x⟫_𝕜) • f n) (T x)) (j : ℕ) :
    (T.singularValue j : ℝ) = σ j := by
  classical
  have hs_ortho : Orthonormal 𝕜 ((↑) : Set.range v → E) := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rcases x.2 with ⟨n, hn⟩
      rw [← hn]
      exact hv.1 n
    · rcases x.2 with ⟨m, hm⟩; rcases y.2 with ⟨n, hn⟩
      rw [← hm, ← hn]
      exact hv.2 fun hmn ↦ hxy (Subtype.ext (hm.symm.trans ((congrArg v hmn).trans hn)))
  obtain ⟨w, b, hvw, hb_coe⟩ := hs_ortho.exists_hilbertBasis_extension
  let emb : ℕ ↪ w :=
    ⟨fun n ↦ ⟨v n, hvw ⟨n, rfl⟩⟩, fun m n hmn ↦
      hv.linearIndependent.injective (congrArg Subtype.val hmn)⟩
  have hb_emb : ∀ n, b (emb n) = v n := fun n ↦ by rw [hb_coe]; rfl
  have hTv : ∀ n, T (v n) = (σ n : 𝕜) • f n := apply_orthonormal_of_hasSum_apply hv hT
  have hTb_out : ∀ z : w, z ∉ Set.range emb → T (b z) = 0 := fun z hz ↦ by
    have horth : ∀ n, ⟪v n, b z⟫_𝕜 = 0 := fun n ↦ by
      rw [← hb_emb n]
      exact b.orthonormal.2 fun heq ↦ hz ⟨n, heq⟩
    have hzero : HasSum (fun n ↦ ((σ n : 𝕜) * ⟪v n, b z⟫_𝕜) • f n) 0 := by
      simp only [horth, mul_zero, zero_smul]; exact hasSum_zero
    exact (hT (b z)).unique hzero
  have hpair : Pairwise fun z₁ z₂ : w ↦ ⟪T (b z₁), T (b z₂)⟫_𝕜 = 0 := fun z₁ z₂ hz ↦ by
    dsimp only
    by_cases h₁ : z₁ ∈ Set.range emb
    · obtain ⟨n₁, rfl⟩ := h₁
      by_cases h₂ : z₂ ∈ Set.range emb
      · obtain ⟨n₂, rfl⟩ := h₂
        have hne : n₁ ≠ n₂ := fun h ↦ hz (congrArg emb h)
        rw [hb_emb, hb_emb, hTv, hTv, inner_smul_left, inner_smul_right, hf.2 hne,
          mul_zero, mul_zero]
      · rw [hTb_out z₂ h₂, inner_zero_right]
    · rw [hTb_out z₁ h₁, inner_zero_left]
  have hnorm_emb : ∀ n, ‖T (b (emb n))‖ = σ n := fun n ↦ by
    rw [hb_emb, hTv, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hσ_nn n), hf.1 n, mul_one]
  refine le_antisymm ?_ ?_
  · let s₁ : Finset w := (Finset.range j).map emb
    have hcard₁ : s₁.card ≤ j := by simp [s₁]
    have hle : T.singularValue j ≤ (⟨σ j, hσ_nn j⟩ : ℝ≥0) :=
      b.singularValue_le_of_pairwise_inner_eq_zero hpair hcard₁ fun z hz ↦ by
        by_cases hzr : z ∈ Set.range emb
        · obtain ⟨n, rfl⟩ := hzr
          have hnj : j ≤ n := by
            simpa [s₁, Finset.mem_map, Finset.mem_range] using hz
          rw [hnorm_emb]; exact hσ_anti hnj
        · rw [hTb_out z hzr, norm_zero]; exact hσ_nn j
    exact_mod_cast hle
  · let s₂ : Finset w := (Finset.range (j + 1)).map emb
    have hcard₂ : j < s₂.card := by simp [s₂]
    exact b.le_singularValue_of_pairwise_inner_eq_zero hpair hcard₂ fun z hz ↦ by
      rcases Finset.mem_map.1 hz with ⟨n, hn, rfl⟩
      rw [hnorm_emb]
      exact hσ_anti (Nat.le_of_lt_succ (Finset.mem_range.1 hn))

/-- **Uniqueness of singular values in an operator-norm Schmidt expansion**: if
`T = ∑' n, σ_n • rankOne 𝕜 (f n) (v n)` with orthonormal `(v_n)` and `(f_n)` and antitone
nonnegative `(σ_n)`, then `(T.singularValue j : ℝ) = σ j`. -/
theorem svd_singularValue_eq {T : E →L[𝕜] F} {v : ℕ → E} {f : ℕ → F} {σ : ℕ → ℝ}
    (hv : Orthonormal 𝕜 v) (hf : Orthonormal 𝕜 f) (hσ_anti : Antitone σ)
    (hσ_nn : ∀ n, 0 ≤ σ n)
    (hT : HasSum (fun n ↦ (σ n : 𝕜) • rankOne 𝕜 (f n) (v n)) T) (j : ℕ) :
    (T.singularValue j : ℝ) = σ j := by
  refine svd_singularValue_eq_of_hasSum_apply hv hf hσ_anti hσ_nn (fun x ↦ ?_) j
  have hx := hT.mapL (ContinuousLinearMap.apply 𝕜 F x)
  simpa only [apply_apply, smul_apply, rankOne_apply, smul_smul] using hx

/-- **Weyl singular-value perturbation for Schmidt expansions**: for any two bounded linear
operators `C₁, C₂ : E →L[𝕜] F` admitting Schmidt expansions with singular-value sequences
`σ₁` and `σ₂`, `|σ₁ j - σ₂ j| ≤ ‖C₁ - C₂‖` for every `j : ℕ`. -/
theorem abs_svd_singularValue_sub_le {C₁ C₂ : E →L[𝕜] F} {v₁ v₂ : ℕ → E} {f₁ f₂ : ℕ → F}
    {σ₁ σ₂ : ℕ → ℝ} (hv₁ : Orthonormal 𝕜 v₁) (hf₁ : Orthonormal 𝕜 f₁)
    (hσ₁_anti : Antitone σ₁) (hσ₁_nn : ∀ n, 0 ≤ σ₁ n)
    (hC₁ : HasSum (fun n ↦ (σ₁ n : 𝕜) • rankOne 𝕜 (f₁ n) (v₁ n)) C₁)
    (hv₂ : Orthonormal 𝕜 v₂) (hf₂ : Orthonormal 𝕜 f₂)
    (hσ₂_anti : Antitone σ₂) (hσ₂_nn : ∀ n, 0 ≤ σ₂ n)
    (hC₂ : HasSum (fun n ↦ (σ₂ n : 𝕜) • rankOne 𝕜 (f₂ n) (v₂ n)) C₂) (j : ℕ) :
    |σ₁ j - σ₂ j| ≤ ‖C₁ - C₂‖ := by
  rw [← svd_singularValue_eq hv₁ hf₁ hσ₁_anti hσ₁_nn hC₁ j,
    ← svd_singularValue_eq hv₂ hf₂ hσ₂_anti hσ₂_nn hC₂ j]
  exact C₁.abs_singularValue_sub_singularValue_le C₂ j

end SchmidtSingularValues

/-! ### 3. Self-Adjoint Eigenbasis Perturbation (Bosq) -/

section EigenbasisPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sharp unit-vector sign alignment bound in terms of `1 - |⟪u, w⟫|`: for unit vectors
`u, w : H`, `‖u - sign ⟪u, w⟫ • w‖ ^ 2 ≤ 2 * (1 - |⟪u, w⟫|)`. -/
theorem norm_sub_sign_inner_smul_sq_le_abs {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖u - Real.sign ⟪u, w⟫_ℝ • w‖ ^ 2 ≤ 2 * (1 - |⟪u, w⟫_ℝ|) := by
  rcases lt_trichotomy ⟪u, w⟫_ℝ 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg, neg_one_smul, sub_neg_eq_add,
      norm_add_sq_real, hu, hw]
    linarith
  · rw [hzero, Real.sign_zero, abs_zero, zero_smul, sub_zero, hu]
    norm_num
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_smul, norm_sub_sq_real, hu, hw]
    linarith

/-- Symmetric unit-vector sign alignment bound in terms of `1 - |⟪u, w⟫|`: for unit vectors
`u, w : H`, `‖sign ⟪u, w⟫ • u - w‖ ^ 2 ≤ 2 * (1 - |⟪u, w⟫|)`. -/
theorem norm_sign_inner_smul_sub_sq_le_abs {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖Real.sign ⟪u, w⟫_ℝ • u - w‖ ^ 2 ≤ 2 * (1 - |⟪u, w⟫_ℝ|) := by
  rw [norm_sub_rev, real_inner_comm]
  exact norm_sub_sign_inner_smul_sq_le_abs hw hu

/-- Unit-vector sign alignment bound in terms of `1 - ⟪u, w⟫ ^ 2`: for unit vectors
`u, w : H`, `‖u - sign ⟪u, w⟫ • w‖ ^ 2 ≤ 2 * (1 - ⟪u, w⟫ ^ 2)`. -/
theorem norm_sub_sign_inner_smul_sq_le {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖u - Real.sign ⟪u, w⟫_ℝ • w‖ ^ 2 ≤ 2 * (1 - ⟪u, w⟫_ℝ ^ 2) := by
  have hcs : |⟪u, w⟫_ℝ| ≤ 1 := by
    simpa [hu, hw] using abs_real_inner_le_norm u w
  have hsq : ⟪u, w⟫_ℝ ^ 2 ≤ |⟪u, w⟫_ℝ| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪u, w⟫_ℝ]
  exact (norm_sub_sign_inner_smul_sq_le_abs hu hw).trans (by linarith)

/-- Symmetric unit-vector sign alignment bound in terms of `1 - ⟪u, w⟫ ^ 2`: for unit vectors
`u, w : H`, `‖sign ⟪u, w⟫ • u - w‖ ^ 2 ≤ 2 * (1 - ⟪u, w⟫ ^ 2)`. -/
theorem norm_sign_inner_smul_sub_sq_le {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖Real.sign ⟪u, w⟫_ℝ • u - w‖ ^ 2 ≤ 2 * (1 - ⟪u, w⟫_ℝ ^ 2) := by
  rw [norm_sub_rev, real_inner_comm]
  exact norm_sub_sign_inner_smul_sq_le hw hu

private theorem inner_eigenbasis_apply {ι : Type*} (b : HilbertBasis ι ℝ H) {C : H →L[ℝ] H}
    {lam : ι → ℝ} (hb : ∀ k, C (b k) = lam k • b k) (k : ι) (x : H) :
    ⟪b k, C x⟫_ℝ = lam k * ⟪b k, x⟫_ℝ := by
  classical
  have hexp := (b.hasSum_inner_smul_apply C x).mapL (innerSL ℝ (b k))
  have hterm : (fun i ↦ (innerSL ℝ (b k)) (⟪b i, x⟫_ℝ • C (b i))) =
      fun i ↦ if i = k then lam k * ⟪b k, x⟫_ℝ else 0 := by
    ext i
    simp only [innerSL_apply_apply, hb i, inner_smul_right]
    by_cases hik : i = k
    · subst hik; simp [b.orthonormal.1 i, mul_comm]
    · simp [b.orthonormal.2 (Ne.symm hik), hik]
  exact hexp.unique (hterm ▸ hasSum_ite_eq k (lam k * ⟪b k, x⟫_ℝ))

private theorem sq_le_eight_div_sq {α d δ : ℝ} (hα : 0 < α) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (h : α ^ 2 * d ^ 2 ≤ 8 * δ ^ 2) :
    d ≤ (2 * √2 / α) * δ := by
  have hrhs_nn : 0 ≤ (2 * √2 / α) * δ := by positivity
  have hsq : d ^ 2 ≤ ((2 * √2 / α) * δ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (sq_pos_of_pos hα)]
    have h8 : (2 * √2 * δ) ^ 2 = 8 * δ ^ 2 := by
      calc (2 * √2 * δ) ^ 2 = 4 * (√2 ^ 2) * δ ^ 2 := by ring
        _ = 8 * δ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [h8]; linarith
  exact (sq_le_sq₀ hd hrhs_nn).1 hsq

/-- **Parseval spectral-gap bound for an eigenbasis**: if `C₂` diagonalizes in a Hilbert basis `b`
with eigenvalues `lam : ι → ℝ`, `u` is a unit `μ`-eigenvector of `C₁` with
`|μ - lam i₀| ≤ ‖C₁ - C₂‖`, and `0 ≤ α ≤ |lam k - lam i₀|` for all `k ≠ i₀`, then
`α ^ 2 * (1 - ⟪u, b i₀⟫ ^ 2) ≤ 4 * ‖C₁ - C₂‖ ^ 2`. -/
theorem gap_sq_mul_one_sub_inner_sq_le_of_eigenbasis {ι : Type*} {C₁ C₂ : H →L[ℝ] H}
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hb : ∀ k, C₂ (b k) = lam k • b k)
    {u : H} {μ α : ℝ} {i₀ : ι} (hu : ‖u‖ = 1) (hC₁u : C₁ u = μ • u)
    (hμ : |μ - lam i₀| ≤ ‖C₁ - C₂‖) (hα : 0 ≤ α)
    (hsep : ∀ k, k ≠ i₀ → α ≤ |lam k - lam i₀|) :
    α ^ 2 * (1 - ⟪u, b i₀⟫_ℝ ^ 2) ≤ 4 * ‖C₁ - C₂‖ ^ 2 := by
  classical
  set w := C₂ u - lam i₀ • u
  have hw_eq : w = (C₂ - C₁) u + (μ - lam i₀) • u := by
    simp only [w, sub_apply, hC₁u, sub_smul]; abel
  have hw_norm : ‖w‖ ≤ 2 * ‖C₁ - C₂‖ := by
    calc ‖w‖ ≤ ‖(C₂ - C₁) u‖ + ‖(μ - lam i₀) • u‖ := by rw [hw_eq]; exact norm_add_le _ _
      _ ≤ ‖C₂ - C₁‖ * ‖u‖ + |μ - lam i₀| * ‖u‖ := by
          gcongr
          · exact (C₂ - C₁).le_opNorm u
          · rw [norm_smul, Real.norm_eq_abs]
      _ = ‖C₁ - C₂‖ + |μ - lam i₀| := by rw [hu, mul_one, mul_one, norm_sub_rev]
      _ ≤ 2 * ‖C₁ - C₂‖ := by linarith
  have hw_coord : ∀ k, ⟪b k, w⟫_ℝ = (lam k - lam i₀) * ⟪b k, u⟫_ℝ := fun k ↦ by
    simp only [w, inner_sub_right, inner_eigenbasis_apply b hb k u, inner_smul_right]; ring
  have hparse_w : HasSum (fun k ↦ ((lam k - lam i₀) * ⟪b k, u⟫_ℝ) ^ 2) (‖w‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs, hw_coord] using b.hasSum_norm_sq_inner w
  have hparse_u : HasSum (fun k ↦ ⟪b k, u⟫_ℝ ^ 2) 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, hu, one_pow] using b.hasSum_norm_sq_inner u
  have hrem : HasSum (fun k ↦ if k = i₀ then 0 else α ^ 2 * ⟪b k, u⟫_ℝ ^ 2)
      (α ^ 2 * (1 - ⟪b i₀, u⟫_ℝ ^ 2)) := by
    have hsub := (hparse_u.sub (hasSum_ite_eq i₀ (⟪b i₀, u⟫_ℝ ^ 2))).mul_left (α ^ 2)
    refine hsub.congr_fun fun k ↦ ?_
    by_cases hki : k = i₀ <;> simp [hki]
  have hle : α ^ 2 * (1 - ⟪b i₀, u⟫_ℝ ^ 2) ≤ ‖w‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      by_cases hki : k = i₀
      · subst hki; simp
      · simp only [hki, ↓reduceIte, mul_pow]
        have hsq : α ^ 2 ≤ (lam k - lam i₀) ^ 2 := by
          rw [← sq_abs (lam k - lam i₀)]
          exact pow_le_pow_left₀ hα (hsep k hki) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) hrem hparse_w
  have hwn : ‖w‖ ^ 2 ≤ 4 * ‖C₁ - C₂‖ ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg (C₁ - C₂)]
  rw [real_inner_comm] at hle
  exact hle.trans hwn

/-- **Bosq's eigenvector perturbation bound (`u - sign ⟪u, v₂ j⟫ • v₂ j` form)**: if `C₂`
diagonalizes in a Hilbert basis `v₂` with antitone eigenvalues `lam₂`, `u` is a unit
`μ`-eigenvector of `C₁` with `|μ - lam₂ j| ≤ ‖C₁ - C₂‖`, and `0 < spectralGapAt lam₂ j`, then
`‖u - sign ⟪u, v₂ j⟫ • v₂ j‖ ≤ (2 * √2 / spectralGapAt lam₂ j) * ‖C₁ - C₂‖`. -/
theorem norm_eigenvector_sub_sign_smul_le_of_eigenbasis {C₁ C₂ : H →L[ℝ] H}
    (v₂ : HilbertBasis ℕ ℝ H) {lam₂ : ℕ → ℝ} (hlam : Antitone lam₂)
    (hv₂ : ∀ k, C₂ (v₂ k) = lam₂ k • v₂ k) {u : H} {μ : ℝ} {j : ℕ}
    (hu : ‖u‖ = 1) (hC₁u : C₁ u = μ • u) (hμ : |μ - lam₂ j| ≤ ‖C₁ - C₂‖)
    (hgap : 0 < spectralGapAt lam₂ j) :
    ‖u - Real.sign ⟪u, v₂ j⟫_ℝ • v₂ j‖ ≤
      (2 * √2 / spectralGapAt lam₂ j) * ‖C₁ - C₂‖ := by
  refine sq_le_eight_div_sq hgap (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := gap_sq_mul_one_sub_inner_sq_le_of_eigenbasis v₂ hv₂ hu hC₁u hμ hgap.le
    fun k hkj ↦ spectralGapAt_le_abs_sub hlam hkj
  have h2 := norm_sub_sign_inner_smul_sq_le hu (v₂.orthonormal.1 j)
  nlinarith [sq_nonneg (spectralGapAt lam₂ j)]

/-- **Bosq's eigenvector perturbation bound (`sign ⟪u, v₂ j⟫ • u - v₂ j` form)**: under the same
hypotheses as `norm_eigenvector_sub_sign_smul_le_of_eigenbasis`,
`‖sign ⟪u, v₂ j⟫ • u - v₂ j‖ ≤ (2 * √2 / spectralGapAt lam₂ j) * ‖C₁ - C₂‖`. -/
theorem norm_sign_smul_eigenvector_sub_le_of_eigenbasis {C₁ C₂ : H →L[ℝ] H}
    (v₂ : HilbertBasis ℕ ℝ H) {lam₂ : ℕ → ℝ} (hlam : Antitone lam₂)
    (hv₂ : ∀ k, C₂ (v₂ k) = lam₂ k • v₂ k) {u : H} {μ : ℝ} {j : ℕ}
    (hu : ‖u‖ = 1) (hC₁u : C₁ u = μ • u) (hμ : |μ - lam₂ j| ≤ ‖C₁ - C₂‖)
    (hgap : 0 < spectralGapAt lam₂ j) :
    ‖Real.sign ⟪u, v₂ j⟫_ℝ • u - v₂ j‖ ≤
      (2 * √2 / spectralGapAt lam₂ j) * ‖C₁ - C₂‖ := by
  refine sq_le_eight_div_sq hgap (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := gap_sq_mul_one_sub_inner_sq_le_of_eigenbasis v₂ hv₂ hu hC₁u hμ hgap.le
    fun k hkj ↦ spectralGapAt_le_abs_sub hlam hkj
  have h2 := norm_sign_inner_smul_sub_sq_le hu (v₂.orthonormal.1 j)
  nlinarith [sq_nonneg (spectralGapAt lam₂ j)]

end EigenbasisPerturbation

/-! ### 4. Right-Singular-Vector Perturbation Against a Positive Self-Adjoint Target -/

section SVDPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem one_sub_abs_le_sos {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    1 - |a| ≤ 1 - ((a + b) / 2) ^ 2 + 3 * ((a - b) / 2) ^ 2 := by
  have aux : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      1 - x ≤ 1 - ((x + y) / 2) ^ 2 + 3 * ((x - y) / 2) ^ 2 := fun x y hx0 hx1 hy0 hy1 ↦ by
    by_cases hxhalf : x ≤ 1 / 2
    · nlinarith [sq_nonneg (y - 2 * x)]
    · nlinarith [sq_nonneg (1 - x),
        mul_nonneg (sub_nonneg.2 hy1) (by linarith : 0 ≤ 4 * x - 1 - y)]
  rcases le_or_gt 0 a with ha0 | ha0
  · rw [abs_of_nonneg ha0]
    exact aux a b ha0 (abs_le.1 ha).2 (abs_le.1 hb).1 (abs_le.1 hb).2
  · rw [abs_of_neg ha0]
    have h := aux (-a) (-b) (by linarith) (by linarith [(abs_le.1 ha).1])
      (by linarith [(abs_le.1 hb).2]) (by linarith [(abs_le.1 hb).1])
    linarith [show ((-a + -b) / 2) ^ 2 = ((a + b) / 2) ^ 2 by ring,
      show ((-a - -b) / 2) ^ 2 = ((a - b) / 2) ^ 2 by ring]

private theorem apply_orthonormal_of_hasSum_rankOne_real {T : H →L[ℝ] H} {v f : ℕ → H}
    {σ : ℕ → ℝ} (hv : Orthonormal ℝ v)
    (hT : HasSum (fun k ↦ σ k • rankOne ℝ (f k) (v k)) T) (j : ℕ) :
    T (v j) = σ j • f j := by
  have h := apply_orthonormal_of_hasSum_apply (𝕜 := ℝ) (T := T) (f := f) (σ := σ) hv (fun x ↦ ?_) j
  · simpa only [RCLike.ofReal_real_eq_id, id_eq] using h
  · simpa only [apply_apply, smul_apply, rankOne_apply, smul_smul,
      RCLike.ofReal_real_eq_id, id_eq] using hT.mapL (ContinuousLinearMap.apply ℝ H x)

variable [CompleteSpace H]

private theorem one_sub_abs_inner_svdRightVector_le {C₁ C₂ : H →L[ℝ] H} {v₁ f₁ : ℕ → H}
    {σ₁ lam₂ : ℕ → ℝ} (hv₁ : Orthonormal ℝ v₁) (hf₁ : Orthonormal ℝ f₁)
    (hσ₁_anti : Antitone σ₁) (hσ₁_nn : ∀ k, 0 ≤ σ₁ k)
    (hC₁ : HasSum (fun k ↦ σ₁ k • rankOne ℝ (f₁ k) (v₁ k)) C₁)
    (v₂ : HilbertBasis ℕ ℝ H) (hlam₂_anti : Antitone lam₂) (hlam₂_nn : ∀ k, 0 ≤ lam₂ k)
    (hC₂ : HasSum (fun k ↦ lam₂ k • rankOne ℝ (v₂ k) (v₂ k)) C₂)
    {j : ℕ} (hgap : 0 < spectralGapAt lam₂ j) :
    (spectralGapAt lam₂ j) ^ 2 * (1 - |⟪v₁ j, v₂ j⟫_ℝ|) ≤ 4 * ‖C₁ - C₂‖ ^ 2 := by
  set α := spectralGapAt lam₂ j
  have hα_le_lam : α ≤ lam₂ j := by
    linarith [spectralGapAt_le_sub_succ lam₂ j, hlam₂_nn (j + 1)]
  have hC₁_apply : C₁ (v₁ j) = σ₁ j • f₁ j :=
    apply_orthonormal_of_hasSum_rankOne_real hv₁ hC₁ j
  have hadjC₁ : HasSum (fun k ↦ σ₁ k • rankOne ℝ (v₁ k) (f₁ k)) (adjoint C₁) := by
    have h := hC₁.mapL adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      map_smul, adjoint_rankOne, RCLike.conj_to_real] using h
  have hadjC₁_apply : adjoint C₁ (f₁ j) = σ₁ j • v₁ j :=
    apply_orthonormal_of_hasSum_rankOne_real hf₁ hadjC₁ j
  have hadjC₂ : adjoint C₂ = C₂ := by
    have h := hC₂.mapL adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    have h' : HasSum (fun k ↦ lam₂ k • rankOne ℝ (v₂ k) (v₂ k)) (adjoint C₂) := by
      simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        map_smul, adjoint_rankOne, RCLike.conj_to_real] using h
    exact h'.unique hC₂
  have hC₂_eig : ∀ k, C₂ (v₂ k) = lam₂ k • v₂ k := fun k ↦
    apply_orthonormal_of_hasSum_rankOne_real v₂.orthonormal hC₂ k
  have hweyl : |σ₁ j - lam₂ j| ≤ ‖C₁ - C₂‖ :=
    abs_svd_singularValue_sub_le hv₁ hf₁ hσ₁_anti hσ₁_nn hC₁
      v₂.orthonormal v₂.orthonormal hlam₂_anti hlam₂_nn hC₂ j
  set u₁ := C₂ (v₁ j) - lam₂ j • f₁ j
  set u₂ := C₂ (f₁ j) - lam₂ j • v₁ j
  have hu₁_norm : ‖u₁‖ ≤ 2 * ‖C₁ - C₂‖ := by
    have heq : u₁ = (C₂ - C₁) (v₁ j) + (σ₁ j - lam₂ j) • f₁ j := by
      simp only [u₁, sub_apply, hC₁_apply, sub_smul]; abel
    calc ‖u₁‖ ≤ ‖(C₂ - C₁) (v₁ j)‖ + ‖(σ₁ j - lam₂ j) • f₁ j‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ ‖C₂ - C₁‖ * ‖v₁ j‖ + |σ₁ j - lam₂ j| * ‖f₁ j‖ := by
          gcongr
          · exact (C₂ - C₁).le_opNorm _
          · rw [norm_smul, Real.norm_eq_abs]
      _ = ‖C₁ - C₂‖ + |σ₁ j - lam₂ j| := by
          rw [hv₁.1 j, hf₁.1 j, mul_one, mul_one, norm_sub_rev]
      _ ≤ 2 * ‖C₁ - C₂‖ := by linarith
  have hu₂_norm : ‖u₂‖ ≤ 2 * ‖C₁ - C₂‖ := by
    have heq : u₂ = adjoint (C₂ - C₁) (f₁ j) + (σ₁ j - lam₂ j) • v₁ j := by
      simp only [u₂, map_sub, sub_apply, hadjC₂, hadjC₁_apply, sub_smul]; abel
    calc ‖u₂‖ ≤ ‖adjoint (C₂ - C₁) (f₁ j)‖ + ‖(σ₁ j - lam₂ j) • v₁ j‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ ‖adjoint (C₂ - C₁)‖ * ‖f₁ j‖ + |σ₁ j - lam₂ j| * ‖v₁ j‖ := by
          gcongr
          · exact (adjoint (C₂ - C₁)).le_opNorm _
          · rw [norm_smul, Real.norm_eq_abs]
      _ = ‖C₁ - C₂‖ + |σ₁ j - lam₂ j| := by
          rw [adjoint.norm_map, hf₁.1 j, hv₁.1 j, mul_one, mul_one, norm_sub_rev]
      _ ≤ 2 * ‖C₁ - C₂‖ := by linarith
  set uPlus := (1 / 2 : ℝ) • (u₁ + u₂)
  set uMinus := (1 / 2 : ℝ) • (u₁ - u₂)
  have hpar : ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 ≤ 4 * ‖C₁ - C₂‖ ^ 2 := by
    have hp : ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 = (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) / 2 := by
      simp only [uPlus, uMinus, norm_smul, Real.norm_eq_abs]
      have hpara := parallelogram_law_with_norm ℝ u₁ u₂
      norm_num; linarith
    rw [hp]
    have h₁ : ‖u₁‖ ^ 2 ≤ 4 * ‖C₁ - C₂‖ ^ 2 := by
      nlinarith [norm_nonneg u₁, norm_nonneg (C₁ - C₂)]
    have h₂ : ‖u₂‖ ^ 2 ≤ 4 * ‖C₁ - C₂‖ ^ 2 := by
      nlinarith [norm_nonneg u₂, norm_nonneg (C₁ - C₂)]
    linarith
  let a : ℕ → ℝ := fun k ↦ ⟪v₂ k, v₁ j⟫_ℝ
  let b : ℕ → ℝ := fun k ↦ ⟪v₂ k, f₁ j⟫_ℝ
  let pPlus : ℕ → ℝ := fun k ↦ (a k + b k) / 2
  let pMinus : ℕ → ℝ := fun k ↦ (a k - b k) / 2
  have ha_sum : HasSum (fun k ↦ (a k) ^ 2) 1 := by
    simpa only [a, Real.norm_eq_abs, sq_abs, hv₁.1 j, one_pow] using
      v₂.hasSum_norm_sq_inner (v₁ j)
  have hb_sum : HasSum (fun k ↦ (b k) ^ 2) 1 := by
    simpa only [b, Real.norm_eq_abs, sq_abs, hf₁.1 j, one_pow] using
      v₂.hasSum_norm_sq_inner (f₁ j)
  have hp_sum : HasSum (fun k ↦ (pPlus k) ^ 2 + (pMinus k) ^ 2) 1 := by
    have hhalf := (ha_sum.add hb_sum).mul_left (1 / 2 : ℝ)
    convert hhalf using 1
    · ext k; simp only [pPlus, pMinus]; ring
    · norm_num
  have hcoord_plus : ∀ k, ⟪v₂ k, uPlus⟫_ℝ = (lam₂ k - lam₂ j) * pPlus k := fun k ↦ by
    simp only [uPlus, u₁, u₂, a, b, pPlus, inner_smul_right, inner_add_right, inner_sub_right,
      inner_eigenbasis_apply v₂ hC₂_eig]
    ring
  have hcoord_minus : ∀ k, ⟪v₂ k, uMinus⟫_ℝ = (lam₂ k + lam₂ j) * pMinus k := fun k ↦ by
    simp only [uMinus, u₁, u₂, a, b, pMinus, inner_smul_right, inner_sub_right,
      inner_eigenbasis_apply v₂ hC₂_eig]
    ring
  have hparse_pm : HasSum (fun k ↦ ((lam₂ k - lam₂ j) * pPlus k) ^ 2 +
      ((lam₂ k + lam₂ j) * pMinus k) ^ 2) (‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2) := by
    have hp₁ : HasSum (fun k ↦ ((lam₂ k - lam₂ j) * pPlus k) ^ 2) (‖uPlus‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs, hcoord_plus] using v₂.hasSum_norm_sq_inner uPlus
    have hp₂ : HasSum (fun k ↦ ((lam₂ k + lam₂ j) * pMinus k) ^ 2) (‖uMinus‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs, hcoord_minus] using v₂.hasSum_norm_sq_inner uMinus
    exact hp₁.add hp₂
  let L : ℕ → ℝ := fun k ↦
    if k = j then 4 * α ^ 2 * (pMinus j) ^ 2 else α ^ 2 * ((pPlus k) ^ 2 + (pMinus k) ^ 2)
  have hL_sum : HasSum L (α ^ 2 * (1 - (pPlus j) ^ 2 + 3 * (pMinus j) ^ 2)) := by
    have hbase := (hp_sum.mul_left (α ^ 2)).add
      (hasSum_ite_eq j (α ^ 2 * (3 * (pMinus j) ^ 2 - (pPlus j) ^ 2)))
    convert hbase using 1
    · ext k
      by_cases hkj : k = j
      · simp [L, hkj]; ring
      · simp [L, hkj]
    · ring
  have hL_le : α ^ 2 * (1 - (pPlus j) ^ 2 + 3 * (pMinus j) ^ 2) ≤ ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      by_cases hkj : k = j
      · subst hkj
        simp only [L, ↓reduceIte, sub_self, zero_mul, sq, zero_add]
        have h2 : 0 ≤ α := hgap.le
        nlinarith [sq_nonneg (pMinus k), mul_le_mul hα_le_lam hα_le_lam h2 (hlam₂_nn k)]
      · simp only [L, hkj, ↓reduceIte, mul_pow]
        have h₁ : α ^ 2 ≤ (lam₂ k - lam₂ j) ^ 2 := by
          rw [← sq_abs (lam₂ k - lam₂ j)]
          exact pow_le_pow_left₀ hgap.le (spectralGapAt_le_abs_sub hlam₂_anti hkj) 2
        have h₂ : α ^ 2 ≤ (lam₂ k + lam₂ j) ^ 2 :=
          pow_le_pow_left₀ hgap.le (by linarith [hlam₂_nn k]) 2
        nlinarith [sq_nonneg (pPlus k), sq_nonneg (pMinus k)]) hL_sum hparse_pm
  have ha_abs : |a j| ≤ 1 := by
    simpa [a, v₂.orthonormal.1 j, hv₁.1 j] using abs_real_inner_le_norm (v₂ j) (v₁ j)
  have hb_abs : |b j| ≤ 1 := by
    simpa [b, v₂.orthonormal.1 j, hf₁.1 j] using abs_real_inner_le_norm (v₂ j) (f₁ j)
  have hsos := one_sub_abs_le_sos ha_abs hb_abs
  have hcomm : |⟪v₁ j, v₂ j⟫_ℝ| = |a j| := by simp [a, real_inner_comm]
  rw [hcomm]
  calc α ^ 2 * (1 - |a j|)
      ≤ α ^ 2 * (1 - (pPlus j) ^ 2 + 3 * (pMinus j) ^ 2) :=
        mul_le_mul_of_nonneg_left hsos (sq_nonneg α)
    _ ≤ ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 := hL_le
    _ ≤ 4 * ‖C₁ - C₂‖ ^ 2 := hpar

/-- **Horváth–Kokoszka right-singular-vector perturbation (`v₁ j - sign ⟪v₁ j, v₂ j⟫ • v₂ j`)**:
if `C₁` has Schmidt expansion `∑' k, σ₁ k • rankOne ℝ (f₁ k) (v₁ k)` and `C₂` has symmetric
nonnegative expansion `∑' k, lam₂ k • rankOne ℝ (v₂ k) (v₂ k)` in a Hilbert basis `v₂` with
`0 < spectralGapAt lam₂ j`, then
`‖v₁ j - sign ⟪v₁ j, v₂ j⟫ • v₂ j‖ ≤ (2 * √2 / spectralGapAt lam₂ j) * ‖C₁ - C₂‖`. -/
theorem norm_svdRightVector_sub_sign_smul_le {C₁ C₂ : H →L[ℝ] H} {v₁ f₁ : ℕ → H}
    {σ₁ lam₂ : ℕ → ℝ} (hv₁ : Orthonormal ℝ v₁) (hf₁ : Orthonormal ℝ f₁)
    (hσ₁_anti : Antitone σ₁) (hσ₁_nn : ∀ k, 0 ≤ σ₁ k)
    (hC₁ : HasSum (fun k ↦ σ₁ k • rankOne ℝ (f₁ k) (v₁ k)) C₁)
    (v₂ : HilbertBasis ℕ ℝ H) (hlam₂_anti : Antitone lam₂) (hlam₂_nn : ∀ k, 0 ≤ lam₂ k)
    (hC₂ : HasSum (fun k ↦ lam₂ k • rankOne ℝ (v₂ k) (v₂ k)) C₂)
    {j : ℕ} (hgap : 0 < spectralGapAt lam₂ j) :
    ‖v₁ j - Real.sign ⟪v₁ j, v₂ j⟫_ℝ • v₂ j‖ ≤
      (2 * √2 / spectralGapAt lam₂ j) * ‖C₁ - C₂‖ := by
  refine sq_le_eight_div_sq hgap (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := one_sub_abs_inner_svdRightVector_le hv₁ hf₁ hσ₁_anti hσ₁_nn hC₁
    v₂ hlam₂_anti hlam₂_nn hC₂ hgap
  have h2 := norm_sub_sign_inner_smul_sq_le_abs (hv₁.1 j) (v₂.orthonormal.1 j)
  nlinarith [sq_nonneg (spectralGapAt lam₂ j)]

/-- **Horváth–Kokoszka right-singular-vector perturbation (`sign ⟪v₁ j, v₂ j⟫ • v₁ j - v₂ j`)**:
symmetric sign placement of `norm_svdRightVector_sub_sign_smul_le`. -/
theorem norm_sign_smul_svdRightVector_sub_le {C₁ C₂ : H →L[ℝ] H} {v₁ f₁ : ℕ → H}
    {σ₁ lam₂ : ℕ → ℝ} (hv₁ : Orthonormal ℝ v₁) (hf₁ : Orthonormal ℝ f₁)
    (hσ₁_anti : Antitone σ₁) (hσ₁_nn : ∀ k, 0 ≤ σ₁ k)
    (hC₁ : HasSum (fun k ↦ σ₁ k • rankOne ℝ (f₁ k) (v₁ k)) C₁)
    (v₂ : HilbertBasis ℕ ℝ H) (hlam₂_anti : Antitone lam₂) (hlam₂_nn : ∀ k, 0 ≤ lam₂ k)
    (hC₂ : HasSum (fun k ↦ lam₂ k • rankOne ℝ (v₂ k) (v₂ k)) C₂)
    {j : ℕ} (hgap : 0 < spectralGapAt lam₂ j) :
    ‖Real.sign ⟪v₁ j, v₂ j⟫_ℝ • v₁ j - v₂ j‖ ≤
      (2 * √2 / spectralGapAt lam₂ j) * ‖C₁ - C₂‖ := by
  refine sq_le_eight_div_sq hgap (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := one_sub_abs_inner_svdRightVector_le hv₁ hf₁ hσ₁_anti hσ₁_nn hC₁
    v₂ hlam₂_anti hlam₂_nn hC₂ hgap
  have h2 := norm_sign_inner_smul_sub_sq_le_abs (hv₁.1 j) (v₂.orthonormal.1 j)
  nlinarith [sq_nonneg (spectralGapAt lam₂ j)]

end SVDPerturbation

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete infinite-dimensional witness on `ℓ²(ℕ, ℝ)`**: constructs an asymmetric operator
`C₁` and a positive self-adjoint operator `C₂` with explicit Schmidt expansions in the canonical
Hilbert basis of `ℓ²(ℕ, ℝ)`, verifying exact singular values `4, 1, 0` and `3, 1, 0`, positive
spectral gaps `2` and `1`, and the Horváth–Kokoszka right-singular-vector perturbation bound. -/
theorem svd_perturbation_l2_witness :
    ∃ (v₂ : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) (f₁ : ℕ → ℓ²(ℕ, ℝ))
      (C₁ C₂ : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)) (σ₁ lam₂ : ℕ → ℝ),
      Orthonormal ℝ f₁ ∧ Antitone σ₁ ∧ (∀ k, 0 ≤ σ₁ k) ∧
      Antitone lam₂ ∧ (∀ k, 0 ≤ lam₂ k) ∧
      HasSum (fun k ↦ σ₁ k • rankOne ℝ (f₁ k) (v₂ k)) C₁ ∧
      HasSum (fun k ↦ lam₂ k • rankOne ℝ (v₂ k) (v₂ k)) C₂ ∧
      (C₁.singularValue 0 : ℝ) = 4 ∧ (C₁.singularValue 1 : ℝ) = 1 ∧
      (C₂.singularValue 0 : ℝ) = 3 ∧ (C₂.singularValue 1 : ℝ) = 1 ∧
      spectralGapAt lam₂ 0 = 2 ∧ spectralGapAt lam₂ 1 = 1 ∧
      ‖(v₂ 0 : ℓ²(ℕ, ℝ)) - Real.sign ⟪(v₂ 0 : ℓ²(ℕ, ℝ)), v₂ 0⟫_ℝ • v₂ 0‖ ≤
        (2 * √2 / spectralGapAt lam₂ 0) * ‖C₁ - C₂‖ := by
  let v₂ : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ))
  let f₁ : ℕ → ℓ²(ℕ, ℝ) := fun k ↦ v₂ (Equiv.swap 0 1 k)
  let σ₁ : ℕ → ℝ := fun k ↦ if k = 0 then 4 else if k = 1 then 1 else 0
  let lam₂ : ℕ → ℝ := fun k ↦ if k = 0 then 3 else if k = 1 then 1 else 0
  let C₁ : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
    (4 : ℝ) • rankOne ℝ (f₁ 0) (v₂ 0) + (1 : ℝ) • rankOne ℝ (f₁ 1) (v₂ 1)
  let C₂ : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
    (3 : ℝ) • rankOne ℝ (v₂ 0) (v₂ 0) + (1 : ℝ) • rankOne ℝ (v₂ 1) (v₂ 1)
  have hf₁ : Orthonormal ℝ f₁ := v₂.orthonormal.comp _ (Equiv.swap 0 1).injective
  have hσ₁_anti : Antitone σ₁ := fun a b hab ↦ by
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; simp [σ₁]
      · by_cases hb1 : b = 1 <;> simp [σ₁, hb0, hb1]
    · by_cases ha1 : a = 1
      · subst ha1
        have hb0 : b ≠ 0 := by omega
        by_cases hb1 : b = 1 <;> simp [σ₁, hb0, hb1]
      · have hb0 : b ≠ 0 := by omega
        have hb1 : b ≠ 1 := by omega
        simp [σ₁, ha0, ha1, hb0, hb1]
  have hσ₁_nn : ∀ k, 0 ≤ σ₁ k := fun k ↦ by
    by_cases hk0 : k = 0
    · simp [σ₁, hk0]
    · by_cases hk1 : k = 1 <;> simp [σ₁, hk0, hk1]
  have hlam₂_anti : Antitone lam₂ := fun a b hab ↦ by
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; simp [lam₂]
      · by_cases hb1 : b = 1 <;> simp [lam₂, hb0, hb1]
    · by_cases ha1 : a = 1
      · subst ha1
        have hb0 : b ≠ 0 := by omega
        by_cases hb1 : b = 1 <;> simp [lam₂, hb0, hb1]
      · have hb0 : b ≠ 0 := by omega
        have hb1 : b ≠ 1 := by omega
        simp [lam₂, ha0, ha1, hb0, hb1]
  have hlam₂_nn : ∀ k, 0 ≤ lam₂ k := fun k ↦ by
    by_cases hk0 : k = 0
    · simp [lam₂, hk0]
    · by_cases hk1 : k = 1 <;> simp [lam₂, hk0, hk1]
  have hC₁ : HasSum (fun k ↦ σ₁ k • rankOne ℝ (f₁ k) (v₂ k)) C₁ := by
    have hs : C₁ = ∑ k ∈ ({0, 1} : Finset ℕ), σ₁ k • rankOne ℝ (f₁ k) (v₂ k) := by
      simp [C₁, σ₁]
    rw [hs]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
      have hk1 : k ≠ 1 := fun h ↦ hk (by simp [h])
      simp [σ₁, hk0, hk1]
  have hC₂ : HasSum (fun k ↦ lam₂ k • rankOne ℝ (v₂ k) (v₂ k)) C₂ := by
    have hs : C₂ = ∑ k ∈ ({0, 1} : Finset ℕ), lam₂ k • rankOne ℝ (v₂ k) (v₂ k) := by
      simp [C₂, lam₂]
    rw [hs]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
      have hk1 : k ≠ 1 := fun h ↦ hk (by simp [h])
      simp [lam₂, hk0, hk1]
  have hgap0 : spectralGapAt lam₂ 0 = 2 := by simp [lam₂]; norm_num
  have hgap1 : spectralGapAt lam₂ 1 = 1 := by simp [lam₂]; norm_num
  refine ⟨v₂, f₁, C₁, C₂, σ₁, lam₂, hf₁, hσ₁_anti, hσ₁_nn, hlam₂_anti, hlam₂_nn, hC₁, hC₂,
    svd_singularValue_eq v₂.orthonormal hf₁ hσ₁_anti hσ₁_nn hC₁ 0,
    svd_singularValue_eq v₂.orthonormal hf₁ hσ₁_anti hσ₁_nn hC₁ 1,
    svd_singularValue_eq v₂.orthonormal v₂.orthonormal hlam₂_anti hlam₂_nn hC₂ 0,
    svd_singularValue_eq v₂.orthonormal v₂.orthonormal hlam₂_anti hlam₂_nn hC₂ 1,
    hgap0, hgap1, ?_⟩
  exact norm_svdRightVector_sub_sign_smul_le v₂.orthonormal hf₁ hσ₁_anti hσ₁_nn hC₁
    v₂ hlam₂_anti hlam₂_nn hC₂ (by rw [hgap0]; norm_num)

/-- **Two-dimensional sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: when `C₂ = id` has
repeated eigenvalue `1 = 1` in the standard Hilbert basis `(b 0, b 1)` (zero spectral gap), for
every `ε > 0` the perturbation `C₁ = id + ε • rankOne ℝ (b 1) (b 1)` satisfies `‖C₁ - C₂‖ = ε`
while its unique unit `(1 + ε)`-eigenvector `b 1` has distance `√2` from `± b 0`, demonstrating
that strict positivity of the spectral gap is indispensable for eigenvector stability. -/
theorem exists_zero_gap_eigenvector_sharpness_fin2 {ε : ℝ} (hε : 0 < ε) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    let C₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ C₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 2, C₂ (b i) = (1 : ℝ) • b i) ∧
      ‖C₁ - C₂‖ = ε ∧
      ‖b 1‖ = 1 ∧ C₁ (b 1) = (1 + ε) • b 1 ∧
      ⟪b 1, b 0⟫_ℝ = 0 ∧
      ∀ s : ℝ, |s| = 1 → ‖b 1 - s • b 0‖ = √2 := by
  intro b C₂
  let C₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    C₂ + ε • rankOne ℝ (b 1) (b 1)
  have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hb1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have horth : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have hnorm : ‖C₁ - C₂‖ = ε := by
    have hdiff : C₁ - C₂ = ε • rankOne ℝ (b 1) (b 1) := by ext x; simp [C₁]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hr1 : ‖rankOne ℝ (b 1) (b 1)‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [rankOne_apply, norm_smul, Real.norm_eq_abs, hb1, mul_one, one_mul]
        simpa [hb1] using abs_real_inner_le_norm (b 1) x
      · have h1 := (rankOne ℝ (b 1) (b 1)).le_opNorm (b 1)
        rw [rankOne_apply, real_inner_self_eq_norm_sq, hb1, one_pow, one_smul, hb1, mul_one] at h1
        exact h1
    rw [hr1, mul_one]
  have hC₁_eig : C₁ (b 1) = (1 + ε) • b 1 := by
    simp only [C₁, C₂, add_apply, id_apply, smul_apply, rankOne_apply,
      real_inner_self_eq_norm_sq, hb1, one_pow, one_smul, add_smul]
  refine ⟨C₁, fun i ↦ by simp [C₂], hnorm, hb1, hC₁_eig, horth, fun s hs ↦ ?_⟩
  have hsq : ‖b 1 - s • b 0‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hb1, norm_smul, Real.norm_eq_abs, hs, hb0, inner_smul_right, horth]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (b 1 - s • b 0)), hsq]

end Witnesses

end ContinuousLinearMap
