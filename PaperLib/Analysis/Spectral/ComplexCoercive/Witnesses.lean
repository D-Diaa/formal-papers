/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.ComplexCoercive.Spectral
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Non-Vacuity, Complex Sectorial, and Hypothesis-Sharpness Witnesses for Complex Coercive Forms

Domain-authentic `[RCLike 𝕜]` `ℓ²(ℕ, 𝕜)` and finite-dimensional `ℂ` witnesses demonstrating:
1. Positive dense-range `ℕ`-indexed spectral sequence on `ℓ²(ℕ, 𝕜)` via `harmonicDiagLp 𝕜`;
2. Sharpness of the dense-range hypothesis via `shiftedHarmonicLp 𝕜`;
3. Non-real complex variational eigenvalues inside the sectorial cone for a non-Hermitian coercive
   form on `ℓ²(ℕ, ℂ)` (`complexRotInnerSL_eigenvalue_witness`);
4. Positive real variational eigenvalues for a Hermitian coercive form on
   `EuclideanSpace ℂ (Fin 2)` that fails bilinear transpose symmetry
   (`complexHermitianFin2_witness`).

## Main declarations

* `ContinuousLinearMap.IsSesqCoercive.harmonicDiagLp`,
  `ContinuousLinearMap.IsSesqCoercive.not_finiteDimensional_lp_nat`,
  `ContinuousLinearMap.IsSesqCoercive.exists_hilbertBasis_nat_harmonicDiagLp`: harmonic diagonal
  operator and positive `ℕ`-indexed spectral sequence witness on `ℓ²(ℕ, 𝕜)`.
* `ContinuousLinearMap.IsSesqCoercive.unilateralRightShiftLp`,
  `ContinuousLinearMap.IsSesqCoercive.shiftedHarmonicLp`,
  `ContinuousLinearMap.IsSesqCoercive.not_exists_hilbertBasis_range_shiftedHarmonicLp`,
  `ContinuousLinearMap.IsSesqCoercive.shiftedHarmonicLp_sharpness_witness`: dense-range sharpness
  witness on `ℓ²(ℕ, 𝕜)`.
* `ContinuousLinearMap.IsSesqCoercive.complexRotInnerSL_eigenvalue_witness`: non-Hermitian coercive
  sectorial eigenvalue witness on `ℓ²(ℕ, ℂ)`.
* `ContinuousLinearMap.IsSesqCoercive.complexHermitianFin2_witness`: Hermitian
  non-bilinearly-symmetric coercive witness on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

open Filter Module.End Topology
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap.IsSesqCoercive

section Witnesses

/-- The harmonic diagonal operator `x ↦ (n ↦ x n / (n + 1))` on `ℓ²(ℕ, 𝕜)`. -/
def harmonicDiagLp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.diagonalCLM (p := 2)
    ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜), memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

/-- Definitional unfolding of `ContinuousLinearMap.IsSesqCoercive.harmonicDiagLp`. -/
theorem harmonicDiagLp_def (𝕜 : Type*) [RCLike 𝕜] :
    harmonicDiagLp 𝕜 =
      lp.diagonalCLM (p := 2)
        ⟨fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜), memℓp_infty ⟨1, by
          rintro _ ⟨n, rfl⟩
          dsimp only
          rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
          exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩ := by rfl

@[simp, grind =]
theorem harmonicDiagLp_apply (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    harmonicDiagLp 𝕜 x n = x n / (((n : ℝ) + 1 : ℝ) : 𝕜) := by
  rw [harmonicDiagLp, lp.diagonalCLM_apply]
  change ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) * x n = x n / (((n : ℝ) + 1 : ℝ) : 𝕜)
  rw [RCLike.ofReal_inv, div_eq_inv_mul]

/-- `harmonicDiagLp 𝕜` is a compact operator on `ℓ²(ℕ, 𝕜)`. -/
theorem isCompactOperator_harmonicDiagLp (𝕜 : Type*) [RCLike 𝕜] :
    IsCompactOperator (harmonicDiagLp 𝕜) := by
  rw [harmonicDiagLp]
  refine lp.isCompactOperator_diagonalCLM (p := 2) _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜)‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n; rw [RCLike.norm_ofReal, abs_of_pos (by positivity), one_div]
  change Tendsto (fun n : ℕ ↦ ‖((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜)‖) atTop (𝓝 0)
  rw [hnorm]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- `harmonicDiagLp 𝕜` is injective on `ℓ²(ℕ, 𝕜)`. -/
theorem injective_harmonicDiagLp (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (harmonicDiagLp 𝕜) := by
  intro x y hxy
  ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ f n) hxy
  simp only [harmonicDiagLp_apply] at hn
  exact (div_left_inj₀ (RCLike.ofReal_ne_zero.mpr (by positivity))).mp hn

/-- `harmonicDiagLp 𝕜` is a contraction on `ℓ²(ℕ, 𝕜)`. -/
theorem norm_harmonicDiagLp_le (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖harmonicDiagLp 𝕜 x‖ ≤ ‖x‖ := by
  have hop : ‖harmonicDiagLp 𝕜‖ ≤ 1 := by
    rw [harmonicDiagLp, lp.norm_diagonalCLM]
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ((harmonicDiagLp 𝕜).le_opNorm x).trans (by nlinarith [norm_nonneg x])

/-- `harmonicDiagLp 𝕜` has dense range in `ℓ²(ℕ, 𝕜)`. -/
theorem denseRange_harmonicDiagLp (𝕜 : Type*) [RCLike 𝕜] :
    DenseRange (harmonicDiagLp 𝕜) := by
  intro x
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, lp.single 2 n (x n)) atTop (𝓝 x) :=
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x).tendsto_sum_nat
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun N ↦ ?_)
  refine ⟨∑ n ∈ Finset.range N, lp.single 2 n ((((n : ℝ) + 1 : ℝ) : 𝕜) * x n), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ext k
  rw [harmonicDiagLp_apply, lp.single_apply, lp.single_apply]
  by_cases hk : k = n
  · subst hk; simp only [Pi.single_eq_same]
    have hpos : (((k : ℝ) + 1 : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (by positivity)
    field_simp [hpos]
  · simp [hk]

/-- For every `[RCLike 𝕜]`, the Hilbert space `ℓ²(ℕ, 𝕜)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_nat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro hfin
  have horth : Orthonormal 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) := by
    refine ⟨fun n ↦ by rw [lp.norm_single (by norm_num), norm_one], fun m n hmn ↦ ?_⟩
    dsimp only
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]
  exact (not_lt_of_ge horth.linearIndependent.aleph0_le_rank)
    (Module.rank_lt_aleph0 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))

private lemma isSesqCoercive_innerSL_lp (𝕜 : Type*) [RCLike 𝕜] :
    (innerSL 𝕜 (E := lp (fun _ : ℕ ↦ 𝕜) 2)).IsSesqCoercive :=
  ⟨1, zero_lt_one, fun u ↦ by rw [one_mul, innerSL_apply_apply, inner_self_eq_norm_sq]⟩

/-- **Positive non-vacuity witness on `ℓ²(ℕ, 𝕜)`**: for any `[RCLike 𝕜]`, the canonical inner
product and `harmonicDiagLp 𝕜` satisfy every hypothesis of
`exists_hilbertBasis_nat_forall_apply_eq_smul_inner`. -/
theorem exists_hilbertBasis_nat_harmonicDiagLp (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (basis : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) (eigval : ℕ → ℝ)
      (eigvec : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, harmonicDiagLp 𝕜 (eigvec n) = basis n) ∧
      ∀ (n : ℕ) (v : lp (fun _ : ℕ ↦ 𝕜) 2),
        ⟪eigvec n, v⟫_𝕜 =
          (eigval n : 𝕜) * ⟪harmonicDiagLp 𝕜 (eigvec n), harmonicDiagLp 𝕜 v⟫_𝕜 := by
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, -⟩ :=
    (isSesqCoercive_innerSL_lp 𝕜).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      (isCompactOperator_harmonicDiagLp 𝕜) (denseRange_harmonicDiagLp 𝕜)
      (fun u v ↦ by simp only [innerSL_apply_apply]; exact (inner_conj_symm (𝕜 := 𝕜) u v).symm)
      (not_finiteDimensional_lp_nat 𝕜)
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig⟩

/-- The unilateral right shift `(y₀, y₁, …) ↦ (0, y₀, y₁, …)` on `ℓ²(ℕ, 𝕜)`. -/
def unilateralRightShiftLp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨{k : ℕ | 1 ≤ k}.indicator (x ∘ fun k ↦ k - 1),
          Memℓp.indicator_comp (lp.memℓp x) fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab⟩
      map_add' := fun x y ↦ by
        ext n
        change {k : ℕ | 1 ≤ k}.indicator ((x + y : lp (fun _ : ℕ ↦ 𝕜) 2) ∘ (· - 1)) n =
          {k : ℕ | 1 ≤ k}.indicator (x ∘ (· - 1)) n +
          {k : ℕ | 1 ≤ k}.indicator (y ∘ (· - 1)) n
        cases n with
        | zero => simp
        | succ k =>
          have hmem : k + 1 ∈ {m : ℕ | 1 ≤ m} := Nat.succ_pos k
          simp only [Set.indicator_of_mem hmem, Function.comp_apply, Nat.add_sub_cancel]; rfl
      map_smul' := fun c x ↦ by
        ext n
        cases n with
        | zero => simp [Pi.smul_apply]
        | succ k => simp [Pi.smul_apply] }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl)

@[simp, grind =]
theorem unilateralRightShiftLp_apply_zero (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    unilateralRightShiftLp 𝕜 x 0 = 0 := by simp [unilateralRightShiftLp]

@[simp, grind =]
theorem unilateralRightShiftLp_apply_succ (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2)
    (n : ℕ) : unilateralRightShiftLp 𝕜 x (n + 1) = x n := by simp [unilateralRightShiftLp]

/-- `unilateralRightShiftLp 𝕜` is a contraction on `ℓ²(ℕ, 𝕜)`. -/
theorem norm_unilateralRightShiftLp_le (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖unilateralRightShiftLp 𝕜 x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_eq_indicator_comp
    (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl

/-- The shifted harmonic operator `(x₀, x₁, …) ↦ (0, x₀ / 1, x₁ / 2, …)` on `ℓ²(ℕ, 𝕜)`. -/
def shiftedHarmonicLp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  (unilateralRightShiftLp 𝕜).comp (harmonicDiagLp 𝕜)

/-- Definitional unfolding of `ContinuousLinearMap.IsSesqCoercive.shiftedHarmonicLp`. -/
theorem shiftedHarmonicLp_def (𝕜 : Type*) [RCLike 𝕜] :
    shiftedHarmonicLp 𝕜 = (unilateralRightShiftLp 𝕜).comp (harmonicDiagLp 𝕜) := by rfl

@[simp, grind =]
theorem shiftedHarmonicLp_apply_zero (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    shiftedHarmonicLp 𝕜 x 0 = 0 := by simp [shiftedHarmonicLp]

@[simp, grind =]
theorem shiftedHarmonicLp_apply_succ (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    shiftedHarmonicLp 𝕜 x (n + 1) = x n / (((n : ℝ) + 1 : ℝ) : 𝕜) := by simp [shiftedHarmonicLp]

/-- `shiftedHarmonicLp 𝕜` is compact on `ℓ²(ℕ, 𝕜)`. -/
theorem isCompactOperator_shiftedHarmonicLp (𝕜 : Type*) [RCLike 𝕜] :
    IsCompactOperator (shiftedHarmonicLp 𝕜) :=
  (isCompactOperator_harmonicDiagLp 𝕜).clm_comp (unilateralRightShiftLp 𝕜)

/-- `shiftedHarmonicLp 𝕜` is injective on `ℓ²(ℕ, 𝕜)`. -/
theorem injective_shiftedHarmonicLp (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (shiftedHarmonicLp 𝕜) := by
  intro x y hxy; ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ f (n + 1)) hxy
  simp only [shiftedHarmonicLp_apply_succ] at hn
  exact (div_left_inj₀ (RCLike.ofReal_ne_zero.mpr (by positivity))).mp hn

/-- `shiftedHarmonicLp 𝕜` is a contraction on `ℓ²(ℕ, 𝕜)`. -/
theorem norm_shiftedHarmonicLp_le (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖shiftedHarmonicLp 𝕜 x‖ ≤ ‖x‖ :=
  (norm_unilateralRightShiftLp_le 𝕜 (harmonicDiagLp 𝕜 x)).trans (norm_harmonicDiagLp_le 𝕜 x)

/-- `shiftedHarmonicLp 𝕜` fails to have dense range in `ℓ²(ℕ, 𝕜)`. -/
theorem not_denseRange_shiftedHarmonicLp (𝕜 : Type*) [RCLike 𝕜] :
    ¬ DenseRange (shiftedHarmonicLp 𝕜) := by
  intro hdense
  let e0 : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
  have he0 : e0 = 0 := hdense.eq_zero_of_inner_left 𝕜 fun x ↦ by
    rw [lp.inner_single_left, shiftedHarmonicLp_apply_zero, inner_zero_right]
  have h0 : e0 0 = 0 := by rw [he0]; rfl
  simp [e0] at h0

/-- No `ℕ`-indexed Hilbert basis of `ℓ²(ℕ, 𝕜)` can lie in the range of `shiftedHarmonicLp 𝕜`. -/
theorem not_exists_hilbertBasis_range_shiftedHarmonicLp (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ (basis : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      ∀ n, basis n ∈ Set.range (shiftedHarmonicLp 𝕜) := by
  rintro ⟨basis, hmem⟩
  let e0 : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
  have hrepr : basis.repr e0 = 0 := by
    ext n; obtain ⟨x, hx⟩ := hmem n
    rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← hx,
      lp.inner_single_right, shiftedHarmonicLp_apply_zero, inner_zero_left]
  have h0 : e0 0 = 0 := by rw [basis.repr.map_eq_zero_iff.mp hrepr]; rfl
  simp [e0] at h0

/-- **Dense-range sharpness witness on `ℓ²(ℕ, 𝕜)`**: `shiftedHarmonicLp 𝕜` is compact, injective,
and contractive into infinite-dimensional `ℓ²(ℕ, 𝕜)`, yet no `ℕ`-indexed Hilbert basis can lie in
its range. -/
theorem shiftedHarmonicLp_sharpness_witness (𝕜 : Type*) [RCLike 𝕜] :
    (innerSL 𝕜 (E := lp (fun _ : ℕ ↦ 𝕜) 2)).IsSesqCoercive ∧
      (∀ u v : lp (fun _ : ℕ ↦ 𝕜) 2, innerSL 𝕜 u v = starRingEnd 𝕜 (innerSL 𝕜 v u)) ∧
      IsCompactOperator (shiftedHarmonicLp 𝕜) ∧
      Function.Injective (shiftedHarmonicLp 𝕜) ∧
      (∀ x : lp (fun _ : ℕ ↦ 𝕜) 2, ‖shiftedHarmonicLp 𝕜 x‖ ≤ ‖x‖) ∧
      ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) ∧
      ¬ ∃ (basis : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) (eigval : ℕ → ℝ)
        (eigvec : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2),
        (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
        (∀ n, shiftedHarmonicLp 𝕜 (eigvec n) = basis n) ∧
        ∀ (n : ℕ) (v : lp (fun _ : ℕ ↦ 𝕜) 2),
          innerSL 𝕜 (eigvec n) v =
            (eigval n : 𝕜) * ⟪shiftedHarmonicLp 𝕜 (eigvec n), shiftedHarmonicLp 𝕜 v⟫_𝕜 := by
  refine ⟨isSesqCoercive_innerSL_lp 𝕜,
    fun u v ↦ by simp only [innerSL_apply_apply]; exact (inner_conj_symm (𝕜 := 𝕜) u v).symm,
    isCompactOperator_shiftedHarmonicLp 𝕜, injective_shiftedHarmonicLp 𝕜,
    norm_shiftedHarmonicLp_le 𝕜, not_finiteDimensional_lp_nat 𝕜, ?_⟩
  rintro ⟨basis, _, eigvec, -, -, -, hJeq, -⟩
  exact not_exists_hilbertBasis_range_shiftedHarmonicLp 𝕜 ⟨basis, fun n ↦ ⟨eigvec n, hJeq n⟩⟩

/-- **Complex non-Hermitian coercive sectorial witness on `ℓ²(ℕ, ℂ)`**: `B := (1 + I) • innerSL ℂ`
is coercive (`c = 1`) and non-Hermitian; its solution operator with `harmonicDiagLp ℂ` fails to be
symmetric, and `(1 + I) * (n + 1) ^ 2` are genuine non-real complex variational eigenvalues lying
inside the sectorial cone `0 < κ.re ∧ |κ.im| ≤ ‖B‖ * κ.re`. -/
theorem complexRotInnerSL_eigenvalue_witness :
    ∃ (B : lp (fun _ : ℕ ↦ ℂ) 2 →L⋆[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ)
      (hB : B.IsSesqCoercive),
      (¬ ∀ u v, B u v = starRingEnd ℂ (B v u)) ∧
      (¬ LinearMap.IsSymmetric
        (hB.formSolutionOperator (harmonicDiagLp ℂ) :
          lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ∀ n : ℕ, ∃ (κ : ℂ) (u : lp (fun _ : ℕ ↦ ℂ) 2),
        κ = (1 + Complex.I) * ((n : ℂ) + 1) ^ 2 ∧
        u ≠ 0 ∧ κ.im ≠ 0 ∧ 0 < κ.re ∧ |κ.im| ≤ ‖B‖ * κ.re ∧
          ∀ v, B u v = κ * ⟪harmonicDiagLp ℂ u, harmonicDiagLp ℂ v⟫_ℂ := by
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  let B : E →L⋆[ℂ] E →L[ℂ] ℂ := (1 + Complex.I) • innerSL ℂ
  have hcoer : ∀ w : E, (1 : ℝ) * ‖w‖ ^ 2 ≤ RCLike.re (B w w) := fun w ↦ by
    have h1 : B w w = (1 + Complex.I) * ⟪w, w⟫_ℂ := rfl
    rw [one_mul, h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, mul_comm,
      RCLike.re_ofReal_mul]
    simp [Complex.add_re]
  have hB : B.IsSesqCoercive := ⟨1, one_pos, hcoer⟩
  refine ⟨B, hB, ?_, ?_, fun n ↦ ?_⟩
  · intro hsymm
    let e₀ : E := lp.single 2 0 (1 : ℂ)
    have h1 := hsymm e₀ e₀
    have hL : B e₀ e₀ = 1 + Complex.I := by
      change (1 + Complex.I) * ⟪e₀, e₀⟫_ℂ = 1 + Complex.I
      rw [lp.inner_single_left]; simp [e₀]
    have him := congrArg Complex.im h1
    rw [hL] at him; simp at him; linarith
  · intro hsym
    let e₀ : E := lp.single 2 0 (1 : ℂ)
    have he₀ : e₀ ≠ 0 := fun hz ↦ by
      have h0 : e₀ 0 = 0 := by rw [hz]; rfl
      simp [e₀] at h0
    have heig : ∀ v : E, B e₀ v = (1 + Complex.I) * ⟪harmonicDiagLp ℂ e₀, harmonicDiagLp ℂ v⟫_ℂ :=
      fun v ↦ by
      have h1 : B e₀ v = (1 + Complex.I) * ⟪e₀, v⟫_ℂ := rfl
      have hdiag0 : harmonicDiagLp ℂ e₀ = e₀ := by
        ext k; rw [harmonicDiagLp_apply]
        cases k with
        | zero => simp [e₀]
        | succ k => simp [e₀]
      rw [h1, hdiag0, lp.inner_single_left, lp.inner_single_left, harmonicDiagLp_apply]
      simp
    have hev := hasEigenvalue_of_hasEigenvector
      (hB.hasEigenvector_formSolutionOperator (harmonicDiagLp ℂ) he₀ heig)
    have hconj := hsym.conj_eigenvalue_eq_self hev
    rw [map_inv₀, starRingEnd_self_apply] at hconj
    have hconj' : (1 + Complex.I)⁻¹ = (1 - Complex.I)⁻¹ := by
      simpa [sub_eq_add_neg] using hconj
    have him := congrArg Complex.im hconj'
    rw [Complex.inv_def, Complex.inv_def, Complex.normSq_apply, Complex.normSq_apply] at him
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at him
  · let eₙ : E := lp.single 2 n (1 : ℂ)
    let κ : ℂ := (1 + Complex.I) * ((n : ℂ) + 1) ^ 2
    have heₙ : eₙ ≠ 0 := fun hz ↦ by
      have hn : eₙ n = 0 := by rw [hz]; rfl
      simp [eₙ] at hn
    have heq : ∀ v : E, B eₙ v = κ * ⟪harmonicDiagLp ℂ eₙ, harmonicDiagLp ℂ v⟫_ℂ := fun v ↦ by
      have h1 : B eₙ v = (1 + Complex.I) * ⟪eₙ, v⟫_ℂ := rfl
      have hdiag : harmonicDiagLp ℂ eₙ = (((n : ℂ) + 1)⁻¹) • eₙ := by
        ext k
        rw [harmonicDiagLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        dsimp only [eₙ]; rw [lp.single_apply]
        by_cases hk : k = n
        · subst hk; simp [div_eq_inv_mul]
        · simp [hk]
      have hnz : (n : ℂ) + 1 ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      have hconj : starRingEnd ℂ ((n : ℂ) + 1)⁻¹ = ((n : ℂ) + 1)⁻¹ := by
        rw [map_inv₀, map_add, map_natCast, map_one]
      rw [h1, hdiag, inner_smul_left, hconj, lp.inner_single_left, lp.inner_single_left,
        harmonicDiagLp_apply]
      simp only [RCLike.inner_apply, map_one, κ]
      push_cast; field_simp [hnz]
    have him : κ.im ≠ 0 := by
      have him_eq : κ.im = ((n : ℝ) + 1) ^ 2 := by
        simp [κ, Complex.mul_im]; norm_cast; ring
      rw [him_eq]; positivity
    exact ⟨κ, eₙ, rfl, heₙ, him,
      hB.re_pos_of_forall_apply_eq_smul_inner (harmonicDiagLp ℂ) heₙ heq,
      by change |RCLike.im κ| ≤ ‖B‖ * RCLike.re κ
         simpa only [div_one] using
           hB.abs_im_le_of_forall_apply_eq_smul_inner (harmonicDiagLp ℂ) one_pos hcoer heₙ heq,
      heq⟩

/-- **Complex Hermitian non-transpose-symmetric witness on `EuclideanSpace ℂ (Fin 2)`**:
the form `B u v = 2 ⟪u, v⟫_ℂ + I * conj (u 0) * v 1 - I * conj (u 1) * v 0` is coercive (`c = 1`)
and Hermitian (`B u v = starRingEnd ℂ (B v u)`), fails bilinear symmetry (`B e₀ e₁ ≠ B e₁ e₀`),
and realizes positive real variational eigenvalues `1` and `3`. -/
theorem complexHermitianFin2_witness :
    ∃ (B : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
      B.IsSesqCoercive ∧
      (∀ u v, B u v = starRingEnd ℂ (B v u)) ∧
      (∃ u v, B u v ≠ B v u) ∧
      (∃ u₁ ≠ 0, ∀ v, B u₁ v = (1 : ℂ) * ⟪u₁, v⟫_ℂ) ∧
      (∃ u₃ ≠ 0, ∀ v, B u₃ v = (3 : ℂ) * ⟪u₃, v⟫_ℂ) := by
  let p₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  let B : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    (2 : ℂ) • innerSL ℂ +
      Complex.I • ((ContinuousLinearMap.toSesqForm p₁).comp p₀) -
      Complex.I • ((ContinuousLinearMap.toSesqForm p₀).comp p₁)
  have hBapply (u v : EuclideanSpace ℂ (Fin 2)) :
      B u v = 2 * ⟪u, v⟫_ℂ + Complex.I * (starRingEnd ℂ (u.ofLp 0) * v.ofLp 1) -
        Complex.I * (starRingEnd ℂ (u.ofLp 1) * v.ofLp 0) := by
    simp only [B, sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe, RCLike.inner_apply,
      p₀, p₁, PiLp.proj_apply]
    ring
  have hnorm (w : EuclideanSpace ℂ (Fin 2)) : ‖w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  refine ⟨B, ⟨1, one_pos, fun w ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h2 : (2 * ⟪w, w⟫_ℂ).re = 2 * ‖w‖ ^ 2 := by
      rw [Complex.mul_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      exact congrArg (2 * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) w)
    have hre : RCLike.re (B w w) = 2 * ‖w‖ ^ 2 +
        (Complex.I * (starRingEnd ℂ (w.ofLp 0) * w.ofLp 1) -
          Complex.I * (starRingEnd ℂ (w.ofLp 1) * w.ofLp 0)).re := by
      rw [hBapply w w]
      change (2 * ⟪w, w⟫_ℂ + Complex.I * (starRingEnd ℂ (w.ofLp 0) * w.ofLp 1) -
        Complex.I * (starRingEnd ℂ (w.ofLp 1) * w.ofLp 0)).re = _
      rw [Complex.sub_re, Complex.add_re, h2, Complex.sub_re]
      ring
    have hcross : |(Complex.I * (starRingEnd ℂ (w.ofLp 0) * w.ofLp 1) -
        Complex.I * (starRingEnd ℂ (w.ofLp 1) * w.ofLp 0)).re| ≤
        ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 := by
      let z : ℂ := starRingEnd ℂ (w.ofLp 0) * w.ofLp 1
      have hconj : starRingEnd ℂ (w.ofLp 1) * w.ofLp 0 = starRingEnd ℂ z := by
        dsimp only [z]; simp [mul_comm]
      have hdiff : (Complex.I * z - Complex.I * starRingEnd ℂ z).re = -2 * z.im := by
        simp [Complex.sub_re, Complex.mul_re]; ring
      rw [show Complex.I * (starRingEnd ℂ (w.ofLp 0) * w.ofLp 1) -
          Complex.I * (starRingEnd ℂ (w.ofLp 1) * w.ofLp 0) =
          Complex.I * z - Complex.I * starRingEnd ℂ z by rw [hconj], hdiff, abs_mul, abs_neg,
        abs_of_pos two_pos]
      have him : |z.im| ≤ ‖w.ofLp 0‖ * ‖w.ofLp 1‖ := by
        calc |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
          _ = ‖w.ofLp 0‖ * ‖w.ofLp 1‖ := by dsimp only [z]; rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖w.ofLp 0‖ - ‖w.ofLp 1‖)]
    rw [hre, one_mul, hnorm]
    linarith [(abs_le.mp hcross).1]
  · intro u v
    rw [hBapply u v, hBapply v u]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofNat, inner_conj_symm, Complex.conj_I,
      starRingEnd_self_apply]
    ring
  · let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    refine ⟨e₀, e₁, ?_⟩
    rw [hBapply e₀ e₁, hBapply e₁ e₀]
    have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
    rw [h01, h10]
    intro h
    have him := congrArg Complex.im h
    simp [e₀, e₁] at him
    linarith
  · let u₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    refine ⟨u₁, fun hz ↦ by
        simpa [u₁] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) hz,
      fun v ↦ ?_⟩
    rw [hBapply u₁ v, one_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [u₁, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  · let u₃ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -Complex.I]
    refine ⟨u₃, fun hz ↦ by
        simpa [u₃] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) hz,
      fun v ↦ ?_⟩
    rw [hBapply u₃ v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [u₃, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring

end Witnesses

end ContinuousLinearMap.IsSesqCoercive
