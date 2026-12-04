/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic

import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Ultrametric Continuous Linear Maps and Model-Space Operators

Foundational theory for continuous semilinear maps `E →SL[σ₁₂] F` and endomorphisms `E →L[𝕜] E`
over nontrivially normed fields when the codomain carries an ultrametric norm, together with
concrete diagonal and shift operators on the nonarchimedean model space `C₀(ℕ, 𝕜)`.

## Main definitions

- `PaperLib.ContinuousLinearMap.instIsUltrametricDist`: scoped ultrametric operator norm
  `IsUltrametricDist (E →SL[σ₁₂] F)` when `F` is ultrametric.
- `PaperLib.ContinuousLinearMap.diagModelOp`: bounded diagonal operator on `C₀(ℕ, 𝕜)`.
- `PaperLib.ContinuousLinearMap.shiftModelOp`: unilateral right-shift operator on `C₀(ℕ, 𝕜)`.

## Main results

- `PaperLib.ContinuousLinearMap.opNorm_add_le_max`: the operator norm on `E →SL[σ₁₂] F` satisfies
  the ultrametric triangle inequality when `F` is ultrametric.
- `PaperLib.ContinuousLinearMap.opNorm_natCast_le_one`,
  `PaperLib.ContinuousLinearMap.opNorm_intCast_le_one`: natural-number and integer multiples of the
  identity on any seminormed space over an ultrametric field have operator norm at most `1`,
  without assuming nontriviality of the space.
- `PaperLib.ContinuousLinearMap.one_sub_smul_pow_eq_sum`,
  `PaperLib.ContinuousLinearMap.opNorm_one_sub_smul_pow_le_of_forall`: binomial expansion of
  `(1 - μ • A) ^ n` and the nonarchimedean uniform bound `‖(1 - μ • A) ^ n‖ ≤ C` from
  `‖μ ^ j • A ^ j‖ ≤ C` (`1 ≤ j ≤ n`) and `1 ≤ C`.
- `PaperLib.ContinuousLinearMap.diagModelOp_def`,
  `PaperLib.ContinuousLinearMap.matrixCoeff_diagModelOp`,
  `PaperLib.ContinuousLinearMap.diagModelOp_single`,
  `PaperLib.ContinuousLinearMap.diagModelOp_apply`,
  `PaperLib.ContinuousLinearMap.diagModelOp_pow`,
  `PaperLib.ContinuousLinearMap.opNorm_diagModelOp_eq_iSup`,
  `PaperLib.ContinuousLinearMap.opNorm_diagModelOp_le`,
  `PaperLib.ContinuousLinearMap.opNorm_diagModelOp_pow_le`,
  `PaperLib.ContinuousLinearMap.opNorm_diagModelOp_le_of_forall`,
  `PaperLib.ContinuousLinearMap.opNorm_diagModelOp_pow_le_of_forall`: API and norm bounds for
  bounded diagonal operators on `C₀(ℕ, 𝕜)`.
- `PaperLib.ContinuousLinearMap.shiftModelOp_def`,
  `PaperLib.ContinuousLinearMap.matrixCoeff_shiftModelOp`,
  `PaperLib.ContinuousLinearMap.shiftModelOp_single`,
  `PaperLib.ContinuousLinearMap.shiftModelOp_pow_single`,
  `PaperLib.ContinuousLinearMap.shiftModelOp_apply_zero`,
  `PaperLib.ContinuousLinearMap.shiftModelOp_apply_succ`,
  `PaperLib.ContinuousLinearMap.matrixCoeff_shiftModelOp_pow`,
  `PaperLib.ContinuousLinearMap.opNorm_shiftModelOp_eq_one`,
  `PaperLib.ContinuousLinearMap.opNorm_shiftModelOp_pow_eq_one`: API and isometric power norms for
  the unilateral right-shift operator on `C₀(ℕ, 𝕜)`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS 12 (1962), 69–85. DOI: `10.1007/BF02684276`.
* A. W. Ingleton, *The Hahn-Banach theorem for non-Archimedean-valued fields*,
  Proc. Cambridge Philos. Soc. 48 (1952), 41–45. DOI: `10.1017/S0305004100027353`.
* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002.
  DOI: `10.1007/978-3-662-04728-6`.
* A. M. Robert, *A Course in p-adic Analysis*, Springer, 2000.
  DOI: `10.1007/978-1-4757-3254-2`.
-/

public section

open ContinuousLinearMap Filter Topology
open scoped ZeroAtInfty

namespace PaperLib.ContinuousLinearMap

/-! ### Ultrametric operator norm and integer cast bounds -/

section Semilinear

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [IsUltrametricDist F]

/-- When the codomain carries an ultrametric norm, the operator norm on continuous semilinear maps
satisfies the ultrametric triangle inequality `‖f + g‖ ≤ max ‖f‖ ‖g‖`. -/
theorem opNorm_add_le_max (f g : E →SL[σ₁₂] F) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  opNorm_le_bound _ (le_max_of_le_left f.opNorm_nonneg) fun x ↦ by
    rw [add_apply, max_mul_of_nonneg _ _ (norm_nonneg x)]
    exact (IsUltrametricDist.norm_add_le_max (f x) (g x)).trans
      (max_le_max (f.le_opNorm x) (g.le_opNorm x))

/-- The space of continuous semilinear maps into an ultrametric seminormed space carries a
scoped ultrametric operator norm (`open scoped PaperLib.ContinuousLinearMap`). -/
scoped instance instIsUltrametricDist : IsUltrametricDist (E →SL[σ₁₂] F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm opNorm_add_le_max

end Semilinear

section CastNorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over an ultrametric nontrivially normed field, every natural-number multiple of the identity
operator on a seminormed space has operator norm at most `1`, without assuming nontriviality of
the space. -/
theorem opNorm_natCast_le_one (n : ℕ) : ‖(n : E →L[𝕜] E)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [natCast_apply, ← Nat.cast_smul_eq_nsmul 𝕜, norm_smul]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one 𝕜 n) (norm_nonneg x)

/-- Over an ultrametric nontrivially normed field, every integer multiple of the identity
operator on a seminormed space has operator norm at most `1`, without assuming nontriviality of
the space. -/
theorem opNorm_intCast_le_one (z : ℤ) : ‖(z : E →L[𝕜] E)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [intCast_apply_eq_smul, ← Int.cast_smul_eq_zsmul 𝕜, norm_smul]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one 𝕜 z) (norm_nonneg x)

end CastNorm

/-! ### Nonarchimedean binomial expansion and uniform power bounds -/

section Binomial

/-- Binomial expansion of `(1 - μ • A) ^ n` in the endomorphism algebra `E →L[𝕜] E`. -/
theorem one_sub_smul_pow_eq_sum {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) (μ : 𝕜) (n : ℕ) :
    (1 - μ • A) ^ n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) • (-μ) ^ j • A ^ j := by
  have hpow := (Commute.one_left (-μ • A)).add_pow n
  rw [sub_eq_add_neg, ← neg_smul, hpow, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hjn, one_pow, one_mul, smul_pow, Nat.choose_symm hjn,
    ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul 𝕜]

/-- In an ultrametric operator space over an ultrametric nontrivially normed field,
`‖(1 - μ • A) ^ n‖ ≤ C` whenever `1 ≤ C` and `‖μ ^ j • A ^ j‖ ≤ C` for all `1 ≤ j ≤ n`. -/
theorem opNorm_one_sub_smul_pow_le_of_forall {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [IsUltrametricDist 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [IsUltrametricDist E]
    {A : E →L[𝕜] E} {μ : 𝕜} {n : ℕ} {C : ℝ} (hC1 : 1 ≤ C)
    (hCj : ∀ j ∈ Finset.Icc 1 n, ‖μ ^ j • A ^ j‖ ≤ C) :
    ‖(1 - μ • A) ^ n‖ ≤ C := by
  rw [one_sub_smul_pow_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zero_le_one.trans hC1) fun j hj ↦ ?_
  rw [norm_smul]
  have hcast : ‖(n.choose j : 𝕜)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one 𝕜 _
  have hterm : ‖(-μ) ^ j • A ^ j‖ ≤ C := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [pow_zero, pow_zero, one_smul]
      exact norm_id_le.trans hC1
    · have hjmem : j ∈ Finset.Icc 1 n :=
        Finset.mem_Icc.mpr ⟨hjpos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
      have hnorm : ‖(-μ) ^ j • A ^ j‖ = ‖μ ^ j • A ^ j‖ := by
        rw [norm_smul ((-μ) ^ j), norm_smul (μ ^ j), norm_pow (-μ) j, norm_pow μ j, norm_neg]
      exact hnorm ▸ hCj j hjmem
  calc ‖(n.choose j : 𝕜)‖ * ‖(-μ) ^ j • A ^ j‖
      ≤ 1 * C := mul_le_mul hcast hterm (norm_nonneg _) zero_le_one
    _ = C := one_mul C

end Binomial

/-! ### Concrete model-space operators on `C₀(ℕ, 𝕜)` -/

section ModelMatrixHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem diagMatrix_tendsto_cofinite (c : ℕ → 𝕜) (j : ℕ) :
    Tendsto (fun i ↦ Matrix.diagonal c i j) cofinite (𝓝 0) :=
  tendsto_const_nhds.congr' <| (eventually_cofinite_ne j).mono fun i hi ↦ by
    simp [hi]

private theorem diagMatrix_bdd (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) :
    ∃ C : ℝ, ∀ i j : ℕ, ‖Matrix.diagonal c i j‖ ≤ C := by
  obtain ⟨M, hM⟩ := hc
  refine ⟨max M 0, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa using (hM ⟨i, rfl⟩).trans (le_max_left M 0)
  · simp [hij]

private theorem shiftMatrix_tendsto_cofinite (j : ℕ) :
    Tendsto (fun i ↦ Matrix.of (fun i j : ℕ ↦ if i = j + 1 then (1 : 𝕜) else 0) i j)
      cofinite (𝓝 0) :=
  tendsto_const_nhds.congr' <| (eventually_cofinite_ne (j + 1)).mono fun i hi ↦ by
    simp [hi]

private theorem shiftMatrix_bdd :
    ∃ C : ℝ, ∀ i j : ℕ,
      ‖Matrix.of (fun i j : ℕ ↦ if i = j + 1 then (1 : 𝕜) else 0) i j‖ ≤ C :=
  ⟨1, fun i j ↦ by rw [Matrix.of_apply]; split_ifs <;> simp⟩

end ModelMatrixHelpers

section ModelOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜] [CompleteSpace 𝕜]

/-- The diagonal continuous linear operator on the model space `C₀(ℕ, 𝕜)` attached to a bounded
sequence `c : ℕ → 𝕜`. -/
noncomputable def diagModelOp (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) :
    C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  (Matrix.diagonal c).toZeroAtInftyCLM (diagMatrix_tendsto_cofinite c) (diagMatrix_bdd c hc)

/-- Definitional unfolding of `diagModelOp` via `Matrix.toZeroAtInftyCLM`. -/
theorem diagModelOp_def (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) :
    ∃ hcol hbdd, diagModelOp c hc = (Matrix.diagonal c).toZeroAtInftyCLM hcol hbdd :=
  ⟨_, _, rfl⟩

/-- The matrix of `diagModelOp c hc` is `Matrix.diagonal c`. -/
@[simp]
theorem matrixCoeff_diagModelOp (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) :
    (diagModelOp c hc).matrixCoeff = Matrix.diagonal c :=
  matrixCoeff_toZeroAtInftyCLM _ _ _

/-- `diagModelOp c hc` scales the `j`-th coordinate vector `single j r` by `c j` on the right. -/
@[simp]
theorem diagModelOp_single (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖))
    (j : ℕ) (r : 𝕜) :
    diagModelOp c hc (ZeroAtInftyContinuousMap.single j r) =
      ZeroAtInftyContinuousMap.single j (r * c j) := by
  ext i
  rw [diagModelOp, Matrix.toZeroAtInftyCLM_single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Pointwise action of `diagModelOp c hc` on `x ∈ C₀(ℕ, 𝕜)`. -/
@[simp]
theorem diagModelOp_apply (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖))
    (x : C₀(ℕ, 𝕜)) (i : ℕ) :
    diagModelOp c hc x i = c i * x i := by
  refine ((diagModelOp c hc).hasSum_matrixCoeff_mul x i).unique ?_
  rw [matrixCoeff_diagModelOp]
  simpa using hasSum_single (f := fun j ↦ Matrix.diagonal c i j * x j) i
    (fun j hj ↦ by simp [hj.symm])

/-- The `k`-th power of `diagModelOp c hc` is the diagonal operator of `i ↦ c i ^ k`. -/
@[simp]
theorem diagModelOp_pow (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) (k : ℕ) :
    (diagModelOp c hc) ^ k = diagModelOp (fun i ↦ c i ^ k) (by
      obtain ⟨M, hM⟩ := hc
      refine ⟨(max M 0) ^ k, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hM ⟨i, rfl⟩).trans (le_max_left M 0)) k) := by
  induction k with
  | zero =>
    apply matrixCoeff_injective
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  | succ k ih =>
    apply matrixCoeff_injective
    ext i j
    rw [pow_succ, matrixCoeff_mul, ih]
    simp only [matrixCoeff_diagModelOp, Matrix.diagonal_apply]
    rw [tsum_eq_single i (fun m hm ↦ by simp [hm.symm])]
    by_cases hij : i = j <;> simp [hij, pow_succ]

/-- The operator norm of `diagModelOp c hc` is bounded above by `⨆ i, ‖c i‖`. -/
theorem opNorm_diagModelOp_le (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) :
    ‖diagModelOp c hc‖ ≤ ⨆ i, ‖c i‖ := by
  rw [opNorm_eq_iSup_norm_matrixCoeff]
  refine Real.iSup_le (fun p ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  rw [matrixCoeff_diagModelOp]
  by_cases hij : p.1 = p.2
  · rw [hij, Matrix.diagonal_apply_eq]
    exact le_ciSup hc p.2
  · simp [hij, Real.iSup_nonneg fun _ ↦ norm_nonneg _]

/-- The operator norm of `diagModelOp c hc` equals the supremum `⨆ i, ‖c i‖` of its diagonal
entries. -/
@[simp]
theorem opNorm_diagModelOp_eq_iSup (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) :
    ‖diagModelOp c hc‖ = ⨆ i, ‖c i‖ := by
  refine le_antisymm (opNorm_diagModelOp_le c hc) <| ciSup_le fun i ↦ ?_
  have h := (diagModelOp c hc).le_opNorm (ZeroAtInftyContinuousMap.single i (1 : 𝕜))
  simpa using h

/-- The operator norm of `(diagModelOp c hc) ^ k` is bounded above by `⨆ i, ‖c i‖ ^ k`. -/
theorem opNorm_diagModelOp_pow_le (c : ℕ → 𝕜) (hc : BddAbove (Set.range fun i ↦ ‖c i‖))
    (k : ℕ) :
    ‖(diagModelOp c hc) ^ k‖ ≤ ⨆ i, ‖c i‖ ^ k := by
  rw [diagModelOp_pow]
  exact le_of_eq <| by simp [opNorm_diagModelOp_eq_iSup, norm_pow]

/-- If `‖c i‖ ≤ C` for every `i`, then `‖diagModelOp c hc‖ ≤ C`. -/
theorem opNorm_diagModelOp_le_of_forall (c : ℕ → 𝕜)
    (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) {C : ℝ} (hC : ∀ i, ‖c i‖ ≤ C) :
    ‖diagModelOp c hc‖ ≤ C :=
  (opNorm_diagModelOp_le c hc).trans (ciSup_le hC)

/-- If `‖c i‖ ≤ C` for every `i`, then `‖(diagModelOp c hc) ^ k‖ ≤ C ^ k`. -/
theorem opNorm_diagModelOp_pow_le_of_forall (c : ℕ → 𝕜)
    (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) {C : ℝ} (hC : ∀ i, ‖c i‖ ≤ C) (k : ℕ) :
    ‖(diagModelOp c hc) ^ k‖ ≤ C ^ k :=
  (opNorm_diagModelOp_pow_le c hc k).trans <| ciSup_le fun i ↦
    pow_le_pow_left₀ (norm_nonneg _) (hC i) k

variable (𝕜) in
/-- The unilateral right-shift operator on the model space `C₀(ℕ, 𝕜)`, sending each coordinate
vector `single j r` to `single (j + 1) r`. -/
noncomputable def shiftModelOp : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  (Matrix.of fun i j : ℕ ↦ if i = j + 1 then (1 : 𝕜) else 0).toZeroAtInftyCLM
    (shiftMatrix_tendsto_cofinite (𝕜 := 𝕜)) (shiftMatrix_bdd (𝕜 := 𝕜))

/-- Definitional unfolding of `shiftModelOp` via `Matrix.toZeroAtInftyCLM`. -/
theorem shiftModelOp_def :
    ∃ hcol hbdd,
      shiftModelOp 𝕜 =
        (Matrix.of fun i j : ℕ ↦ if i = j + 1 then (1 : 𝕜) else 0).toZeroAtInftyCLM hcol hbdd :=
  ⟨_, _, rfl⟩

/-- The matrix of `shiftModelOp 𝕜` has `1` on the first subdiagonal `i = j + 1` and `0`
elsewhere. -/
@[simp]
theorem matrixCoeff_shiftModelOp :
    (shiftModelOp 𝕜).matrixCoeff =
      Matrix.of (fun i j : ℕ ↦ if i = j + 1 then (1 : 𝕜) else 0) :=
  matrixCoeff_toZeroAtInftyCLM _ _ _

/-- `shiftModelOp 𝕜` sends the coordinate vector `single j r` to `single (j + 1) r`. -/
@[simp]
theorem shiftModelOp_single (j : ℕ) (r : 𝕜) :
    shiftModelOp 𝕜 (ZeroAtInftyContinuousMap.single j r) =
      ZeroAtInftyContinuousMap.single (j + 1) r := by
  ext i
  rw [shiftModelOp, Matrix.toZeroAtInftyCLM_single_apply, Matrix.of_apply]
  split_ifs with h <;> simp [h]

/-- The unilateral right-shift operator vanishes at coordinate `0`. -/
@[simp]
theorem shiftModelOp_apply_zero (x : C₀(ℕ, 𝕜)) : shiftModelOp 𝕜 x 0 = 0 := by
  refine ((shiftModelOp 𝕜).hasSum_matrixCoeff_mul x 0).unique ?_
  simp [matrixCoeff_shiftModelOp]

/-- At coordinate `n + 1`, the unilateral right-shift operator evaluates to `x n`. -/
@[simp]
theorem shiftModelOp_apply_succ (x : C₀(ℕ, 𝕜)) (n : ℕ) :
    shiftModelOp 𝕜 x (n + 1) = x n := by
  refine ((shiftModelOp 𝕜).hasSum_matrixCoeff_mul x (n + 1)).unique ?_
  rw [matrixCoeff_shiftModelOp]
  simpa [Matrix.of_apply] using
    hasSum_single (f := fun j ↦ (if n + 1 = j + 1 then (1 : 𝕜) else 0) * x j) n
      (fun j hj ↦ by simp [hj.symm])

/-- The `k`-th power of `shiftModelOp 𝕜` sends `single j r` to `single (j + k) r`. -/
@[simp]
theorem shiftModelOp_pow_single (k j : ℕ) (r : 𝕜) :
    ((shiftModelOp 𝕜) ^ k) (ZeroAtInftyContinuousMap.single j r) =
      ZeroAtInftyContinuousMap.single (j + k) r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, shiftModelOp_single, add_assoc]

/-- The matrix of `(shiftModelOp 𝕜) ^ k` has `1` along `i = j + k` and `0` elsewhere. -/
@[simp]
theorem matrixCoeff_shiftModelOp_pow (k : ℕ) :
    ((shiftModelOp 𝕜) ^ k).matrixCoeff =
      Matrix.of (fun i j : ℕ ↦ if i = j + k then (1 : 𝕜) else 0) := by
  ext i j
  rw [matrixCoeff_apply, shiftModelOp_pow_single, ZeroAtInftyContinuousMap.single_apply,
    Matrix.of_apply]

/-- Every power of the unilateral right-shift operator on `C₀(ℕ, 𝕜)` has operator norm `1`. -/
@[simp]
theorem opNorm_shiftModelOp_pow_eq_one (k : ℕ) : ‖(shiftModelOp 𝕜) ^ k‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [opNorm_eq_iSup_norm_matrixCoeff]
    refine Real.iSup_le (fun p ↦ ?_) zero_le_one
    rw [matrixCoeff_shiftModelOp_pow, Matrix.of_apply]
    split_ifs <;> simp
  · have h := ((shiftModelOp 𝕜) ^ k).le_opNorm (ZeroAtInftyContinuousMap.single 0 (1 : 𝕜))
    simpa using h

/-- The unilateral right-shift operator on `C₀(ℕ, 𝕜)` has operator norm `1`. -/
@[simp]
theorem opNorm_shiftModelOp_eq_one : ‖shiftModelOp 𝕜‖ = 1 := by
  simpa using opNorm_shiftModelOp_pow_eq_one (𝕜 := 𝕜) 1

end ModelOperators

end PaperLib.ContinuousLinearMap
