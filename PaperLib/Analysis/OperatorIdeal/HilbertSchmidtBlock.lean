module

public import PaperLib.Analysis.OperatorIdeal.QuantumDirichletForm
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Hilbert–Schmidt Block Matrices and Matrix Amplifications

This module develops `n × n` Hilbert–Schmidt block-matrix decompositions on
`PiLp 2 (fun _ : Fin n ↦ H)`, `n`-fold matrix amplifications of trace-class reference operators
`τ_n ⊗ ω`, and the canonical unitary identification `H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 1 ↦ H)`
intertwining the functional-calculus positive part, truncation, and adjoint operations.

## Main declarations

* `PaperLib.OperatorIdeal.finOneEquiv`, `PaperLib.OperatorIdeal.finOneEquiv_apply`,
  `PaperLib.OperatorIdeal.finOneEquiv_symm_apply`: canonical isometric identification for `n = 1`.
* `PaperLib.OperatorIdeal.matrixAmplifyState`: `n`-fold amplified state `τ_n ⊗ ω` preserving
  positivity, trace, density-state normalization, and faithfulness.
* `PaperLib.OperatorIdeal.hsBlockEntry`, `PaperLib.OperatorIdeal.hsOfBlock`,
  `PaperLib.OperatorIdeal.norm_sq_eq_sum_hsBlockEntry`: block-entry extraction, block
  reconstruction, and the Pythagorean Hilbert–Schmidt norm identity.
* `PaperLib.OperatorIdeal.continuous_finOne_conjStarAlgEquiv`,
  `PaperLib.OperatorIdeal.finOne_hsOfBlock_toCLM`,
  `PaperLib.OperatorIdeal.finOne_matrixAmplifyState_toCLM`,
  `PaperLib.OperatorIdeal.finOne_stateSqrtHS`, `PaperLib.OperatorIdeal.finOne_hsPosPart`,
  `PaperLib.OperatorIdeal.finOne_hsTruncate`, `PaperLib.OperatorIdeal.finOne_star`:
  intertwining lemmas at `n = 1`.
-/

open scoped InnerProductSpace
open PaperLib.OperatorIdeal (HilbertSchmidtOp)
open TauCeti (traceClassTraceCLM OperatorGauge)
open TauCeti.OperatorIdealFamily (traceClass hilbertSchmidt comp_left_mem_finiteSubmodule
  comp_right_mem_finiteSubmodule)

namespace PaperLib.OperatorIdeal

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Block Projections, Inclusions, and the `n = 1` Equivalence -/

private def blockProj (n : ℕ) (i : Fin n) : PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] H :=
  PiLp.proj 2 (fun _ : Fin n ↦ H) i

private noncomputable def blockIncl (n : ℕ) (i : Fin n) : H →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  ContinuousLinearMap.adjoint (blockProj (H := H) n i)

omit [CompleteSpace H] in
private theorem blockProj_apply (n : ℕ) (i : Fin n) (v : PiLp 2 (fun _ : Fin n ↦ H)) :
    blockProj n i v = v i := rfl

private theorem blockIncl_apply (n : ℕ) (i : Fin n) (x : H) (j : Fin n) :
    (blockIncl n i x) j = if j = i then x else 0 := by
  classical
  refine ext_inner_left ℂ fun y ↦ ?_
  have h1 : ⟪PiLp.single 2 j y, blockIncl n i x⟫_ℂ = ⟪blockProj n i (PiLp.single 2 j y), x⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right (blockProj n i) (PiLp.single 2 j y) x
  rw [PiLp.inner_apply] at h1
  have hlhs : ∑ k : Fin n, ⟪(PiLp.single 2 j y : PiLp 2 (fun _ : Fin n ↦ H)) k,
      blockIncl n i x k⟫_ℂ = ⟪y, blockIncl n i x j⟫_ℂ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hlhs, blockProj_apply, PiLp.single_apply] at h1
  by_cases hji : j = i
  · subst hji; simpa using h1
  · have h0 : ⟪y, blockIncl n i x j⟫_ℂ = 0 := by simpa [Ne.symm hji] using h1
    simpa [hji] using h0

private theorem blockProj_comp_blockIncl (n : ℕ) (i j : Fin n) :
    blockProj (H := H) n i ∘L blockIncl n j = if i = j then 1 else 0 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, blockProj_apply, blockIncl_apply]
  split_ifs <;> simp

private theorem sum_blockIncl_comp_blockProj (n : ℕ) :
    ∑ i : Fin n, blockIncl (H := H) n i ∘L blockProj n i = 1 := by
  ext v j
  simp only [sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, WithLp.ofLp_sum,
    Finset.sum_apply, blockProj_apply]
  rw [Finset.sum_eq_single j]
  · simp [blockIncl_apply]
  · intro i _ hij; simp [blockIncl_apply, Ne.symm hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem norm_blockIncl_apply (n : ℕ) (i : Fin n) (x : H) :
    ‖blockIncl n i x‖ = ‖x‖ := by
  have hsq : ‖blockIncl n i x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp [blockIncl_apply]
    · intro j _ hji; simp [blockIncl_apply, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  nlinarith [norm_nonneg (blockIncl n i x), norm_nonneg x]

/-- Canonical isometric linear equivalence `H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 1 ↦ H)`. -/
noncomputable def finOneEquiv : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 1 ↦ H) where
  toFun := blockIncl 1 0
  invFun := blockProj 1 0
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    have := ContinuousLinearMap.ext_iff.1 (blockProj_comp_blockIncl (H := H) 1 0 0) x
    simpa using this
  right_inv v := by
    ext j
    fin_cases j
    simp [blockIncl_apply, blockProj_apply]
  norm_map' := norm_blockIncl_apply 1 0

/-- Coordinate evaluation of `finOneEquiv`. -/
@[simp, grind =]
theorem finOneEquiv_apply (x : H) (i : Fin 1) : finOneEquiv x i = x := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  change blockIncl 1 0 x 0 = x
  simp [blockIncl_apply]

/-- Inverse evaluation of `finOneEquiv`. -/
@[simp, grind =]
theorem finOneEquiv_symm_apply (v : PiLp 2 (fun _ : Fin 1 ↦ H)) :
    (finOneEquiv (H := H)).symm v = v 0 := by rfl

/-! ### 2. Matrix Amplification of Reference States -/

private theorem matrixAmplifyState_mem_traceClass (n : ℕ) (ω : TraceClassEnd H) :
    ∑ i : Fin n, ((n : ℂ)⁻¹ • (blockIncl n i ∘L ω.toContinuousLinearMap ∘L blockProj n i)) ∈
      ((traceClass ℂ).operatorGauge (PiLp 2 (fun _ : Fin n ↦ H))
        (PiLp 2 (fun _ : Fin n ↦ H))).finiteSubmodule := by
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact comp_left_mem_finiteSubmodule (blockIncl n i)
    (comp_right_mem_finiteSubmodule ω.mem_finiteSubmodule (blockProj n i))

/-- The `n`-fold matrix amplification `τ_n ⊗ ω` of a trace-class operator `ω` on
`PiLp 2 (fun _ : Fin n ↦ H)`, acting block-diagonally as `n⁻¹ • ω` on each coordinate. -/
noncomputable def matrixAmplifyState (n : ℕ) (_hn : 0 < n) (ω : TraceClassEnd H) :
    TraceClassEnd (PiLp 2 (fun _ : Fin n ↦ H)) :=
  ⟨∑ i : Fin n, ((n : ℂ)⁻¹ • (blockIncl n i ∘L ω.toContinuousLinearMap ∘L blockProj n i)),
    matrixAmplifyState_mem_traceClass n ω⟩

/-- Unfolding identity for `matrixAmplifyState`. -/
theorem matrixAmplifyState_def (n : ℕ) (hn : 0 < n) (ω : TraceClassEnd H) :
    (matrixAmplifyState n hn ω).toContinuousLinearMap =
      ∑ i : Fin n, (n : ℂ)⁻¹ •
        (ContinuousLinearMap.adjoint (PiLp.proj 2 (fun _ : Fin n ↦ H) i) ∘L
          ω.toContinuousLinearMap ∘L PiLp.proj 2 (fun _ : Fin n ↦ H) i) := by rfl

private theorem matrixAmplifyState_toCLM_eq (n : ℕ) (hn : 0 < n) (ω : TraceClassEnd H) :
    (matrixAmplifyState n hn ω).toContinuousLinearMap =
      ∑ i : Fin n, (n : ℂ)⁻¹ • (blockIncl n i ∘L ω.toContinuousLinearMap ∘L blockProj n i) := rfl

/-- The underlying bounded operator of `matrixAmplifyState n hn ω`. -/
@[simp, grind =]
theorem toContinuousLinearMap_matrixAmplifyState (n : ℕ) (hn : 0 < n) (ω : TraceClassEnd H)
    (v : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    (matrixAmplifyState n hn ω).toContinuousLinearMap v i =
      (n : ℂ)⁻¹ • ω.toContinuousLinearMap (v i) := by
  rw [matrixAmplifyState_toCLM_eq]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, blockProj_apply]
  rw [Finset.sum_eq_single i]
  · simp [blockIncl_apply]
  · intro j _ hji; simp [blockIncl_apply, Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The matrix amplification of a positive trace-class operator is positive trace-class. -/
theorem isTraceClassPositive_matrixAmplifyState (n : ℕ) (hn : 0 < n) {ω : TraceClassEnd H}
    (hω : IsTraceClassPositive ω) : IsTraceClassPositive (matrixAmplifyState n hn ω) := by
  rw [isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hpos := (ContinuousLinearMap.isPositive_iff_complex ω.toContinuousLinearMap).1
    (isTraceClassPositive_iff.1 hω)
  simp only [RCLike.re_to_complex] at hpos ⊢
  have hinner : ⟪(matrixAmplifyState n hn ω).toContinuousLinearMap v, v⟫_ℂ =
      ((n : ℝ)⁻¹ : ℂ) * ∑ i : Fin n, ⟪ω.toContinuousLinearMap (v i), v i⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toContinuousLinearMap_matrixAmplifyState, inner_smul_left]
    simp
  rw [hinner]
  have hsum_real : ((∑ i : Fin n, ⟪ω.toContinuousLinearMap (v i), v i⟫_ℂ).re : ℂ) =
      ∑ i : Fin n, ⟪ω.toContinuousLinearMap (v i), v i⟫_ℂ := by
    rw [Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hpos (v i)).1
  have hsum_re : 0 ≤ (∑ i : Fin n, ⟪ω.toContinuousLinearMap (v i), v i⟫_ℂ).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ (hpos (v i)).2
  have hmul_re : (((n : ℝ)⁻¹ : ℂ) * ∑ i : Fin n, ⟪ω.toContinuousLinearMap (v i), v i⟫_ℂ).re =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ⟪ω.toContinuousLinearMap (v i), v i⟫_ℂ).re := by
    simp
  refine ⟨?_, ?_⟩
  · rw [hmul_re, Complex.ofReal_mul, hsum_real]
    simp
  · rw [hmul_re]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hsum_re

private noncomputable def directSumHilbertBasis (n : ℕ) {ι : Type*} (b : HilbertBasis ι ℂ H) :
    HilbertBasis (Fin n × ι) ℂ (PiLp 2 (fun _ : Fin n ↦ H)) :=
  HilbertBasis.mk
    (v := fun p : Fin n × ι ↦ blockIncl n p.1 (b p.2))
    (by
      classical
      rw [orthonormal_iff_ite]
      intro p q
      rw [PiLp.inner_apply, Finset.sum_eq_single p.1]
      · simp only [blockIncl_apply, ↓reduceIte]
        by_cases h1 : p.1 = q.1
        · simp only [h1, ↓reduceIte, orthonormal_iff_ite.1 b.orthonormal p.2 q.2]
          by_cases h2 : p.2 = q.2
          · have hpq : p = q := Prod.ext h1 h2
            simp [hpq]
          · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
            simp [h2, hpq]
        · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
          simp [h1, hpq]
      · intro k _ hkp; simp [blockIncl_apply, hkp]
      · intro h; exact absurd (Finset.mem_univ p.1) h)
    (top_le_iff.mpr (by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro v hv
      ext i
      have hzero : ∀ k : ι, ⟪b k, v i⟫_ℂ = 0 := fun k ↦ by
        have h := hv (blockIncl n i (b k))
          (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self (i, k))))
        rw [PiLp.inner_apply, Finset.sum_eq_single i] at h
        · simpa [blockIncl_apply] using h
        · intro j _ hji; simp [blockIncl_apply, hji]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      apply b.repr.injective
      ext k
      simp [b.repr_apply_apply, hzero k]))

private theorem directSumHilbertBasis_apply (n : ℕ) {ι : Type*} (b : HilbertBasis ι ℂ H)
    (p : Fin n × ι) :
    directSumHilbertBasis n b p = blockIncl n p.1 (b p.2) := by
  simp [directSumHilbertBasis]

/-- The trace of `matrixAmplifyState n hn ω` equals the trace of `ω`. -/
theorem traceClassTraceCLM_matrixAmplifyState (n : ℕ) (hn : 0 < n) (ω : TraceClassEnd H) :
    traceClassTraceCLM ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (matrixAmplifyState n hn ω) =
      traceClassTraceCLM ℂ H ω := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let B := directSumHilbertBasis n b
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (matrixAmplifyState n hn ω).mem_finiteSubmodule B,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      ω.mem_finiteSubmodule b]
  have hterm (p : Fin n × ι) :
      ⟪B p, (matrixAmplifyState n hn ω).toContinuousLinearMap (B p)⟫_ℂ =
        (n : ℂ)⁻¹ * ⟪b p.2, ω.toContinuousLinearMap (b p.2)⟫_ℂ := by
    rw [directSumHilbertBasis_apply, PiLp.inner_apply, Finset.sum_eq_single p.1]
    · simp [toContinuousLinearMap_matrixAmplifyState, blockIncl_apply, inner_smul_right]
    · intro j _ hjp; simp [blockIncl_apply, hjp]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  simp_rw [hterm]
  have hsum_b : Summable fun k : ι ↦ ⟪b k, ω.toContinuousLinearMap (b k)⟫_ℂ :=
    ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass ω.mem_finiteSubmodule b
  have hsum_norm : Summable fun p : Fin n × ι ↦
      ‖(n : ℂ)⁻¹ * ⟪b p.2, ω.toContinuousLinearMap (b p.2)⟫_ℂ‖ :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun _ ↦ (hsum_b.mul_left _).norm, Summable.of_finite⟩
  have hsum_prod : Summable fun p : Fin n × ι ↦
      (n : ℂ)⁻¹ * ⟪b p.2, ω.toContinuousLinearMap (b p.2)⟫_ℂ := hsum_norm.of_norm
  rw [hsum_prod.tsum_prod, tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tsum_mul_left]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- The matrix amplification of a density state is a density state. -/
theorem isDensityState_matrixAmplifyState (n : ℕ) (hn : 0 < n) {ω : TraceClassEnd H}
    (hω : IsDensityState ω) : IsDensityState (matrixAmplifyState n hn ω) := by
  rw [isDensityState_iff] at hω ⊢
  exact ⟨isTraceClassPositive_matrixAmplifyState n hn hω.1,
    (traceClassTraceCLM_matrixAmplifyState n hn ω).trans hω.2⟩

/-- The matrix amplification of a faithful density state is a faithful density state. -/
theorem isFaithfulDensityState_matrixAmplifyState (n : ℕ) (hn : 0 < n) {ω : TraceClassEnd H}
    (hω : IsFaithfulDensityState ω) : IsFaithfulDensityState (matrixAmplifyState n hn ω) := by
  rw [isFaithfulDensityState_iff] at hω ⊢
  refine ⟨isDensityState_matrixAmplifyState n hn hω.1, fun v hv ↦ ?_⟩
  ext i
  have hi := congrArg (fun w : PiLp 2 (fun _ : Fin n ↦ H) ↦ w i) hv
  rw [toContinuousLinearMap_matrixAmplifyState, PiLp.zero_apply] at hi
  have hn0 : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  exact hω.2 (v i) ((smul_eq_zero.mp hi).resolve_left hn0)

/-! ### 3. Hilbert–Schmidt Block Matrix Extraction and Reconstruction -/

private theorem blockEntry_mem_hs (n : ℕ)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
    (i j : Fin n) :
    blockProj n i ∘L X.toContinuousLinearMap ∘L blockIncl n j ∈
      ((hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule :=
  comp_left_mem_finiteSubmodule (blockProj n i)
    (comp_right_mem_finiteSubmodule X.mem_finiteSubmodule (blockIncl n j))

/-- The `(i, j)` Hilbert–Schmidt block entry of an operator on `PiLp 2 (fun _ : Fin n ↦ H)`. -/
noncomputable def hsBlockEntry (n : ℕ)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
    (i j : Fin n) : HilbertSchmidtOp ℂ H H :=
  ⟨blockProj n i ∘L X.toContinuousLinearMap ∘L blockIncl n j, blockEntry_mem_hs n X i j⟩

/-- Unfolding identity for `hsBlockEntry`. -/
theorem hsBlockEntry_def (n : ℕ)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
    (i j : Fin n) :
    (hsBlockEntry n X i j).toContinuousLinearMap =
      PiLp.proj 2 (fun _ : Fin n ↦ H) i ∘L X.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (PiLp.proj 2 (fun _ : Fin n ↦ H) j) := by rfl

private theorem hsBlockEntry_toCLM_eq (n : ℕ)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
    (i j : Fin n) :
    (hsBlockEntry n X i j).toContinuousLinearMap =
      blockProj n i ∘L X.toContinuousLinearMap ∘L blockIncl n j := rfl

/-- Extracting the `(i, j)` block of `0` yields `0`. -/
@[simp]
theorem hsBlockEntry_zero (n : ℕ) (i j : Fin n) :
    hsBlockEntry n
      (0 : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
      i j = 0 := by
  apply OperatorGauge.Carrier.ext
  simp [hsBlockEntry_toCLM_eq]

/-- Block extraction distributes over addition. -/
@[simp]
theorem hsBlockEntry_add (n : ℕ)
    (X Y : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
    (i j : Fin n) :
    hsBlockEntry n (X + Y) i j = hsBlockEntry n X i j + hsBlockEntry n Y i j := by
  apply OperatorGauge.Carrier.ext
  simp [hsBlockEntry_toCLM_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]

/-- Block extraction distributes over subtraction. -/
@[simp]
theorem hsBlockEntry_sub (n : ℕ)
    (X Y : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
    (i j : Fin n) :
    hsBlockEntry n (X - Y) i j = hsBlockEntry n X i j - hsBlockEntry n Y i j := by
  apply OperatorGauge.Carrier.ext
  simp [hsBlockEntry_toCLM_eq, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

/-- Block extraction commutes with complex scalar multiplication. -/
@[simp]
theorem hsBlockEntry_smul (n : ℕ) (c : ℂ)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))
    (i j : Fin n) :
    hsBlockEntry n (c • X) i j = c • hsBlockEntry n X i j := by
  apply OperatorGauge.Carrier.ext
  simp [hsBlockEntry_toCLM_eq, ContinuousLinearMap.smul_comp]

private theorem ofBlock_mem_hs (n : ℕ) (M : Fin n → Fin n → HilbertSchmidtOp ℂ H H) :
    ∑ i : Fin n, ∑ j : Fin n,
      blockIncl n i ∘L (M i j).toContinuousLinearMap ∘L blockProj n j ∈
      ((hilbertSchmidt ℂ).operatorGauge (PiLp 2 (fun _ : Fin n ↦ H))
        (PiLp 2 (fun _ : Fin n ↦ H))).finiteSubmodule := by
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  exact comp_left_mem_finiteSubmodule (blockIncl n i)
    (comp_right_mem_finiteSubmodule (M i j).mem_finiteSubmodule (blockProj n j))

/-- Assembles an `n × n` matrix of Hilbert–Schmidt operators into a Hilbert–Schmidt operator on
`PiLp 2 (fun _ : Fin n ↦ H)`. -/
noncomputable def hsOfBlock (n : ℕ) (M : Fin n → Fin n → HilbertSchmidtOp ℂ H H) :
    HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)) :=
  ⟨∑ i : Fin n, ∑ j : Fin n, blockIncl n i ∘L (M i j).toContinuousLinearMap ∘L blockProj n j,
    ofBlock_mem_hs n M⟩

/-- Unfolding identity for `hsOfBlock`. -/
theorem hsOfBlock_def (n : ℕ) (M : Fin n → Fin n → HilbertSchmidtOp ℂ H H) :
    (hsOfBlock n M).toContinuousLinearMap =
      ∑ i : Fin n, ∑ j : Fin n,
        ContinuousLinearMap.adjoint (PiLp.proj 2 (fun _ : Fin n ↦ H) i) ∘L
          (M i j).toContinuousLinearMap ∘L PiLp.proj 2 (fun _ : Fin n ↦ H) j := by rfl

private theorem hsOfBlock_toCLM_eq (n : ℕ) (M : Fin n → Fin n → HilbertSchmidtOp ℂ H H) :
    (hsOfBlock n M).toContinuousLinearMap =
      ∑ i : Fin n, ∑ j : Fin n,
        blockIncl n i ∘L (M i j).toContinuousLinearMap ∘L blockProj n j := rfl

/-- Extracting the `(i, j)` block of `hsOfBlock n M` recovers `M i j`. -/
@[simp, grind =]
theorem hsBlockEntry_hsOfBlock (n : ℕ) (M : Fin n → Fin n → HilbertSchmidtOp ℂ H H)
    (i j : Fin n) : hsBlockEntry n (hsOfBlock n M) i j = M i j := by
  apply OperatorGauge.Carrier.ext
  ext x
  rw [hsBlockEntry_toCLM_eq, hsOfBlock_toCLM_eq]
  simp only [ContinuousLinearMap.comp_apply, sum_apply, blockProj_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [blockIncl_apply]
    · intro k _ hkj; simp [blockIncl_apply, hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro r _ hri; simp [blockIncl_apply, Ne.symm hri]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Reassembling all blocks of `X` recovers `X`. -/
@[simp, grind =]
theorem hsOfBlock_hsBlockEntry (n : ℕ)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))) :
    hsOfBlock n (hsBlockEntry n X) = X := by
  apply OperatorGauge.Carrier.ext
  rw [hsOfBlock_toCLM_eq]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      blockIncl n i ∘L (hsBlockEntry n X i j).toContinuousLinearMap ∘L blockProj n j) =
      (∑ i : Fin n, blockIncl n i ∘L blockProj n i) ∘L X.toContinuousLinearMap ∘L
        (∑ j : Fin n, blockIncl n j ∘L blockProj n j) := by
    simp only [hsBlockEntry_toCLM_eq]
    have hassoc : ∀ i j : Fin n,
        blockIncl n i ∘L (blockProj n i ∘L X.toContinuousLinearMap ∘L blockIncl n j) ∘L
          blockProj n j =
        (blockIncl n i ∘L blockProj n i) * X.toContinuousLinearMap *
          (blockIncl n j ∘L blockProj n j) := fun i j ↦ by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    simp_rw [hassoc, ← Finset.mul_sum, ← Finset.sum_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  rw [h1, sum_blockIncl_comp_blockProj]
  change (ContinuousLinearMap.id ℂ _) ∘L X.toContinuousLinearMap ∘L
    (ContinuousLinearMap.id ℂ _) = X.toContinuousLinearMap
  rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Pythagorean identity for the squared Hilbert–Schmidt norm in terms of block entries. -/
theorem norm_sq_eq_sum_hsBlockEntry (n : ℕ)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))) :
    ‖X‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖hsBlockEntry n X i j‖ ^ 2 := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let B := directSumHilbertBasis n b
  have hX : ‖X‖ ^ 2 = ∑' p : Fin n × ι, ‖X.toContinuousLinearMap (B p)‖ ^ 2 := by
    rw [HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      ← X.isHilbertSchmidt.tsum_norm_sq_apply B]
  rw [hX]
  have hterm (p : Fin n × ι) :
      ‖X.toContinuousLinearMap (B p)‖ ^ 2 =
        ∑ i : Fin n, ‖(hsBlockEntry n X i p.1).toContinuousLinearMap (b p.2)‖ ^ 2 := by
    rw [directSumHilbertBasis_apply, PiLp.norm_sq_eq_of_L2]
    rfl
  simp_rw [hterm]
  have hsumm (i j : Fin n) :
      Summable fun k : ι ↦ ‖(hsBlockEntry n X i j).toContinuousLinearMap (b k)‖ ^ 2 := by
    have h := (hsBlockEntry n X i j).isHilbertSchmidt.summable_norm_inner_apply
      (hsBlockEntry n X i j).isHilbertSchmidt b
    refine h.congr fun k ↦ ?_
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have hsumm_p : Summable fun p : Fin n × ι ↦
      ∑ i : Fin n, ‖(hsBlockEntry n X i p.1).toContinuousLinearMap (b p.2)‖ ^ 2 :=
    summable_sum fun i _ ↦
      (summable_prod_of_nonneg fun p ↦ sq_nonneg _).2
        ⟨fun j ↦ hsumm i j, Summable.of_finite⟩
  rw [hsumm_p.tsum_prod, tsum_fintype]
  calc ∑ j : Fin n, ∑' k : ι,
          ∑ i : Fin n, ‖(hsBlockEntry n X i j).toContinuousLinearMap (b k)‖ ^ 2
      = ∑ j : Fin n, ∑ i : Fin n,
          ∑' k : ι, ‖(hsBlockEntry n X i j).toContinuousLinearMap (b k)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Summable.tsum_finsetSum fun i _ ↦ hsumm i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ∑' k : ι, ‖(hsBlockEntry n X i j).toContinuousLinearMap (b k)‖ ^ 2 := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ‖hsBlockEntry n X i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
          ← (hsBlockEntry n X i j).isHilbertSchmidt.tsum_norm_sq_apply b]

/-! ### 4. Intertwining Under `finOneEquiv` -/

/-- Continuity of the `∗`-algebra conjugation isomorphism induced by `finOneEquiv`. -/
theorem continuous_finOne_conjStarAlgEquiv :
    Continuous (finOneEquiv (H := H)).conjStarAlgEquiv.toStarAlgHom := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖(finOneEquiv (H := H)).conjStarAlgEquiv (x - y)‖ ≤ ‖x - y‖
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (x - y)) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ‖finOneEquiv ((x - y) (finOneEquiv.symm v))‖ ≤ ‖x - y‖ * ‖v‖
  rw [finOneEquiv.norm_map]
  calc ‖(x - y) (finOneEquiv.symm v)‖
      ≤ ‖x - y‖ * ‖finOneEquiv.symm v‖ := (x - y).le_opNorm _
    _ = ‖x - y‖ * ‖v‖ := by rw [finOneEquiv.symm.norm_map]

/-- For `n = 1`, `hsOfBlock 1 (fun _ _ ↦ x)` corresponds to `finOneEquiv.conjStarAlgEquiv x`. -/
theorem finOne_hsOfBlock_toCLM (x : HilbertSchmidtOp ℂ H H) :
    (hsOfBlock 1 (fun _ _ ↦ x)).toContinuousLinearMap =
      (finOneEquiv (H := H)).conjStarAlgEquiv x.toContinuousLinearMap := by
  rw [hsOfBlock_toCLM_eq, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  simp only [Fin.sum_univ_one]
  rfl

/-- For `n = 1`, `matrixAmplifyState 1 _ ω` corresponds to `finOneEquiv.conjStarAlgEquiv ω`. -/
theorem finOne_matrixAmplifyState_toCLM (ω : TraceClassEnd H) :
    (matrixAmplifyState 1 Nat.one_pos ω).toContinuousLinearMap =
      (finOneEquiv (H := H)).conjStarAlgEquiv ω.toContinuousLinearMap := by
  rw [matrixAmplifyState_toCLM_eq, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
  rfl

/-- `stateSqrtHS` commutes with the `n = 1` block embedding. -/
theorem finOne_stateSqrtHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω) :
    stateSqrtHS (matrixAmplifyState 1 Nat.one_pos ω)
      (isTraceClassPositive_matrixAmplifyState 1 Nat.one_pos hω) =
      hsOfBlock 1 (fun _ _ ↦ stateSqrtHS ω hω) := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_stateSqrtHS, stateRpow_def, finOne_matrixAmplifyState_toCLM,
    finOne_hsOfBlock_toCLM, toContinuousLinearMap_stateSqrtHS, stateRpow_def]
  have hω_nonneg : 0 ≤ ω.toContinuousLinearMap := isTraceClassPositive_iff_nonneg.1 hω
  have heω_nonneg : 0 ≤ (finOneEquiv (H := H)).conjStarAlgEquiv ω.toContinuousLinearMap :=
    map_nonneg (finOneEquiv (H := H)).conjStarAlgEquiv hω_nonneg
  rw [CFC.rpow_eq_cfc_real (ha := heω_nonneg), CFC.rpow_eq_cfc_real (ha := hω_nonneg)]
  exact (StarAlgHom.map_cfc (finOneEquiv (H := H)).conjStarAlgEquiv.toStarAlgHom
    (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) ω.toContinuousLinearMap
    (Real.continuous_rpow_const (by norm_num)).continuousOn
    continuous_finOne_conjStarAlgEquiv hω_nonneg.isSelfAdjoint heω_nonneg.isSelfAdjoint).symm

/-- `hsPosPart` commutes with the `n = 1` block embedding. -/
theorem finOne_hsPosPart (x : HilbertSchmidtOp ℂ H H) :
    hsPosPart (hsOfBlock 1 (fun _ _ ↦ x)) = hsOfBlock 1 (fun _ _ ↦ hsPosPart x) := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_hsPosPart, finOne_hsOfBlock_toCLM, finOne_hsOfBlock_toCLM,
    toContinuousLinearMap_hsPosPart]
  by_cases hT : IsSelfAdjoint x.toContinuousLinearMap
  · exact (StarAlgHom.map_cfc (finOneEquiv (H := H)).conjStarAlgEquiv.toStarAlgHom
      (fun r : ℝ ↦ max r 0) x.toContinuousLinearMap
      (continuous_id.max continuous_const).continuousOn
      continuous_finOne_conjStarAlgEquiv hT (hT.map _)).symm
  · have hT' : ¬ IsSelfAdjoint ((finOneEquiv (H := H)).conjStarAlgEquiv x.toContinuousLinearMap) :=
      fun h ↦ hT (by
        rw [← StarAlgEquiv.symm_apply_apply (finOneEquiv (H := H)).conjStarAlgEquiv
          x.toContinuousLinearMap]
        exact h.map (finOneEquiv (H := H)).conjStarAlgEquiv.symm.toStarAlgHom)
    rw [cfc_apply_of_not_predicate _ hT', cfc_apply_of_not_predicate _ hT, map_zero]

/-- `hsTruncate` commutes with the `n = 1` block embedding. -/
theorem finOne_hsTruncate (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    hsTruncate (matrixAmplifyState 1 Nat.one_pos ω)
      (isTraceClassPositive_matrixAmplifyState 1 Nat.one_pos hω)
      (hsOfBlock 1 (fun _ _ ↦ x)) =
      hsOfBlock 1 (fun _ _ ↦ hsTruncate ω hω x) := by
  rw [hsTruncate_def, finOne_stateSqrtHS ω hω, hsTruncate_def]
  have hsub : hsOfBlock 1 (fun _ _ ↦ x) - hsOfBlock 1 (fun _ _ ↦ stateSqrtHS ω hω) =
      hsOfBlock 1 (fun _ _ ↦ x - stateSqrtHS ω hω) := by
    apply OperatorGauge.Carrier.ext
    simp [hsOfBlock_toCLM_eq, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  rw [hsub, finOne_hsPosPart]
  apply OperatorGauge.Carrier.ext
  simp [hsOfBlock_toCLM_eq, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

/-- Adjoint involution `star` commutes with the `n = 1` block embedding. -/
theorem finOne_star (x : HilbertSchmidtOp ℂ H H) :
    star (hsOfBlock 1 (fun _ _ ↦ x)) = hsOfBlock 1 (fun _ _ ↦ star x) := by
  apply OperatorGauge.Carrier.ext
  rw [HilbertSchmidtOp.toContinuousLinearMap_star, finOne_hsOfBlock_toCLM, finOne_hsOfBlock_toCLM,
    HilbertSchmidtOp.toContinuousLinearMap_star]
  exact (map_star (finOneEquiv (H := H)).conjStarAlgEquiv x.toContinuousLinearMap).symm

/-! ### 5. Non-Degenerate Witness on `EuclideanSpace ℂ (Fin 2)` -/

/-- Non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` inhabiting `matrixAmplifyState`
(faithful density state of trace `1` at `n = 2`), block extraction and reconstruction
(`hsBlockEntry`, `hsOfBlock`), and the non-zero Pythagorean norm identity
`‖X‖ ^ 2 = ∑ i, ∑ j, ‖hsBlockEntry 2 X i j‖ ^ 2 = 2`. -/
private theorem exists_hilbertSchmidtBlock_euclidFinTwo_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
    ∃ (ω : TraceClassEnd (EuclideanSpace ℂ (Fin 2)))
      (X : HilbertSchmidtOp ℂ
        (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)))
        (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))))
      (x : HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))),
      IsFaithfulDensityState (matrixAmplifyState 2 (by norm_num) ω) ∧
      traceClassTraceCLM ℂ (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)))
        (matrixAmplifyState 2 (by norm_num) ω) = 1 ∧
      hsBlockEntry 2 X 0 0 = x ∧
      hsBlockEntry 2 X 0 1 = 0 ∧
      ‖X‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖hsBlockEntry 2 X i j‖ ^ 2 ∧
      ‖X‖ ^ 2 = 2 := by
  obtain ⟨hnt, _, _, _, _, ω, hω, _⟩ :=
    exists_isGibbsTraceClass_and_isFaithfulDensityState
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  let x : HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
    HilbertSchmidtOp.rankOne (e 0) (e 0)
  let X := hsOfBlock 2 fun i j : Fin 2 ↦ if i = j then x else 0
  have hx_norm : ‖x‖ = 1 := by
    rw [HilbertSchmidtOp.norm_rankOne, e.orthonormal.1 0, mul_one]
  have hpyth : ‖X‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖hsBlockEntry 2 X i j‖ ^ 2 :=
    norm_sq_eq_sum_hsBlockEntry 2 X
  have hnorm_sq : ‖X‖ ^ 2 = 2 := by
    rw [hpyth]
    simp_rw [X, hsBlockEntry_hsOfBlock]
    simp only [Fin.sum_univ_two, Fin.isValue]
    simp [hx_norm]
    norm_num
  exact ⟨hnt, ω, X, x, isFaithfulDensityState_matrixAmplifyState 2 (by norm_num) hω,
    (traceClassTraceCLM_matrixAmplifyState 2 (by norm_num) ω).trans
      (isDensityState_iff.1 hω.isDensityState).2,
    by simp [X], by simp [X], hpyth, hnorm_sq⟩

end

end PaperLib.OperatorIdeal
