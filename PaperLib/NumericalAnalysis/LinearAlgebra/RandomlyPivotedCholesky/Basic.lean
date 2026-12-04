module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import PaperLib.Analysis.Matrix.EffectiveRank
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Randomly Pivoted Cholesky: Markov Kernel, Invariants, Rank Drop, and Loewner Concavity

Formalizes the foundational single-step and multi-step Randomly Pivoted Cholesky (RPC) process on
finite real matrices `A : Matrix ι ι ℝ` over a universe-polymorphic finite index type `ι`:

1. **Single RPC step** (`Matrix.rpcPivotCol`, `Matrix.rpcSchurStep`, `Matrix.rpcPivotPMF`,
   `Matrix.rpcStepPMF`): pivot sampling proportional to the positive part of the diagonal, rank-one
   Schur complement update, and PSD/Loewner/symmetry/support invariants.
2. **`k`-step RPC process** (`Matrix.rpcStepFactorUpdate`, `Matrix.rpcNStepsPMF`,
   `Matrix.rpcFactorPMF`, `Matrix.rpcResidualPMF`): residual invariant `R = A - F * Fᵀ`, Markov
   semigroup law, almost-sure Loewner bounds `0 ≤ F * Fᵀ ≤ A`, and diagonal `ℓ₁` invariant
   `Matrix.PosSemidef.sum_abs_diag_eq_trace`.
3. **Schur rank drop and exact low-rank recovery** (`Matrix.IsSymm.rank_rpcSchurStep`,
   `Matrix.PosSemidef.rpc_rank_eq`, `Matrix.PosSemidef.rpc_eq_self_of_rank_le`,
   `Matrix.PosSemidef.ae_mul_transpose_eq_of_rank_le`).
4. **Expected residual operator, variational identity, and Loewner concavity**
   (`Matrix.rpcExpectedResidualOp`, `Matrix.PosSemidef.integral_rpcStepPMF_eq`,
   `Matrix.PosSemidef.inner_rpcExpectedResidualOp_eq_iInf`,
   `Matrix.PosSemidef.rpcExpectedResidualOp_mono`,
   `Matrix.PosSemidef.integral_rpcExpectedResidualOp_le`,
   `Matrix.PosSemidef.integral_rpcNStepsPMF_le_iterate`,
   `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le_trace_iterate`).

## Main declarations

- `Matrix.rpcPivotCol`, `Matrix.rpcSchurStep`, `Matrix.rpcPivotPMF`, `Matrix.rpcStepPMF`.
- `Matrix.rpcStepFactorUpdate`, `Matrix.rpcNStepsPMF`, `Matrix.rpcFactorPMF`,
  `Matrix.rpcResidualPMF`, `Matrix.PosSemidef.sum_abs_diag_eq_trace`,
  `Matrix.PosSemidef.col_eq_zero_iff_diag_eq_zero`.
- `Matrix.IsSymm.rank_rpcSchurStep`, `Matrix.PosSemidef.rank_rpcSchurStep`,
  `Matrix.PosSemidef.rpc_rank_eq`, `Matrix.PosSemidef.rpc_rank_le`,
  `Matrix.PosSemidef.rpc_eq_self_of_rank_le`, `Matrix.PosSemidef.ae_mul_transpose_eq_of_rank_le`.
- `Matrix.rpcExpectedResidualOp`, `Matrix.PosSemidef.integral_rpcStepPMF_eq`,
  `Matrix.PosSemidef.integral_rpcResidualPMF_one_eq`,
  `Matrix.PosSemidef.inner_rpcExpectedResidualOp_eq_iInf`,
  `Matrix.PosSemidef.rpcExpectedResidualOp_mono`,
  `Matrix.PosSemidef.integral_rpcExpectedResidualOp_le`,
  `Matrix.PosSemidef.integral_rpcNStepsPMF_le_iterate`,
  `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le_trace_iterate`.
-/

public section

namespace Matrix

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### Private PMF expectation, linear-algebra, and trace helpers -/

private lemma integral_bind_of_support_finite
    {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : PMF α} (hp : p.support.Finite) {q : α → PMF β}
    (hq : ∀ a ∈ p.support, (q a).support.Finite) (f : β → E) :
    ∫ b, f b ∂(p.bind q).toMeasure = ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  classical
  have hpq : (p.bind q).support.Finite := PMF.support_bind p q ▸ hp.biUnion hq
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hpq,
    PMF.integral_toMeasure_eq_sum_of_support_finite hp]
  have hbind (b : β) :
      ((p.bind q) b).toReal = ∑ a ∈ hp.toFinset, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_eq_sum (s := hp.toFinset)]
    · rw [ENNReal.toReal_sum fun a _ ↦
        ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
      simp_rw [ENNReal.toReal_mul]
    · intro a ha; simp [(p.apply_eq_zero_iff a).mpr fun hm ↦ ha (hp.mem_toFinset.mpr hm)]
  simp_rw [hbind, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_s : a ∈ p.support := hp.mem_toFinset.mp ha
  rw [← Finset.smul_sum, PMF.integral_toMeasure_eq_sum_of_support_finite (hq a ha_s)]
  congr 1; refine (Finset.sum_subset (fun b hb ↦ ?_) fun b _ hb ↦ ?_).symm
  · rw [hpq.mem_toFinset, PMF.mem_support_bind_iff]
    exact ⟨a, ha_s, (hq a ha_s).mem_toFinset.mp hb⟩
  · simp [((q a).apply_eq_zero_iff b).mpr fun hm ↦ hb ((hq a ha_s).mem_toFinset.mpr hm)]

private lemma integral_map_of_support_finite
    {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : PMF α} (hp : p.support.Finite) (g : α → β) (f : β → E) :
    ∫ b, f b ∂(p.map g).toMeasure = ∫ a, f (g a) ∂p.toMeasure := by
  rw [PMF.map, integral_bind_of_support_finite hp
    (fun _ _ ↦ by rw [Function.comp_apply, PMF.support_pure]; exact Set.finite_singleton _)]
  congr 1 with a; simp [PMF.toMeasure_pure, integral_dirac]

private lemma integral_map_fintype
    {α β E : Type*} [Fintype α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (g : α → β) (f : β → E) :
    ∫ b, f b ∂(p.map g).toMeasure = ∑ a : α, (p a).toReal • f (g a) := by
  classical
  have hfin : (p.map g).support.Finite := PMF.support_map g p ▸ (Set.toFinite p.support).image g
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hfin]
  have hmap (b : β) :
      ((p.map g) b).toReal = ∑ a : α, (if b = g a then (p a).toReal else 0) := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hmem : g a ∈ hfin.toFinset := by
      rw [hfin.mem_toFinset, PMF.mem_support_map_iff]; exact ⟨a, (p.mem_support_iff a).mpr ha, rfl⟩
    rw [Finset.sum_eq_single (g a) (fun _ _ hne ↦ by simp [hne]) (fun hn ↦ absurd hmem hn)]; simp

private lemma ae_of_forall_mem_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : PMF α} {P : α → Prop} (h : ∀ a ∈ p.support, P a) : ∀ᵐ a ∂p.toMeasure, P a := by
  rw [← p.restrict_toMeasure_support]
  exact ae_restrict_of_forall_mem p.support_countable.measurableSet h

private lemma integral_sub_posSemidef_of_ae {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype ι] [DecidableEq ι] {p : PMF α} (hp : p.support.Finite)
    {X Y : α → Matrix ι ι ℝ} (hle : ∀ a ∈ p.support, X a ≤ Y a) :
    ∫ a, X a ∂p.toMeasure ≤ ∫ a, Y a ∂p.toMeasure := by
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hp,
    PMF.integral_toMeasure_eq_sum_of_support_finite hp, Matrix.le_iff, ← Finset.sum_sub_distrib]
  refine posSemidef_sum hp.toFinset fun a ha ↦ ?_
  rw [← smul_sub]
  exact (Matrix.le_iff.mp (hle a (hp.mem_toFinset.mp ha))).smul ENNReal.toReal_nonneg

private lemma integral_trace_id_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : PMF (Matrix ι ι ℝ)} (hp : p.support.Finite) :
    ∫ R, R.trace ∂p.toMeasure = (∫ R, R ∂p.toMeasure).trace := by
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hp,
    PMF.integral_toMeasure_eq_sum_of_support_finite hp, trace_sum]
  simp [trace_smul]

private lemma single_one_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι) (v : ι → ℝ) : Pi.single s (1 : ℝ) ⬝ᵥ v = v s := by simp [dotProduct, Pi.single_apply]

private lemma vecMulVec_mulVec' {ι : Type*} [Fintype ι] (u v x : ι → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; simp only [vecMulVec_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rank_eq_zero_iff_eq_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.rank = 0 ↔ A = 0 := by
  classical
  rw [A.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    LinearEquiv.map_eq_zero_iff]

private lemma inner_toEuclideanLin_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hXY : X ≤ Y) (x : EuclideanSpace ℝ ι) :
    ⟪x, X.toEuclideanLin x⟫_ℝ ≤ ⟪x, Y.toEuclideanLin x⟫_ℝ := by
  rw [← sub_nonneg, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub,
    ← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using (Matrix.le_iff.mp hXY).dotProduct_mulVec_nonneg x.ofLp

private lemma posSemidef_of_isHermitian_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (h : ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_
  rw [star_trivial]
  simpa only [← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] using h (WithLp.toLp 2 x)

/-! ### 1. Single RPC step and pivot distribution -/

section SingleStepBasic

variable {ι : Type*}

/-- Single-step Cholesky column for pivot `p : Option ι`. -/
noncomputable def rpcPivotCol (A : Matrix ι ι ℝ) : Option ι → (ι → ℝ)
  | none => 0
  | some s => (Real.sqrt (A s s))⁻¹ • A.col s

/-- Definitional formula for `Matrix.rpcPivotCol`. -/
theorem rpcPivotCol_def (A : Matrix ι ι ℝ) (p : Option ι) :
    A.rpcPivotCol p = match p with | none => 0 | some s => (Real.sqrt (A s s))⁻¹ • A.col s := by
  unfold rpcPivotCol; rfl

/-- `Matrix.rpcPivotCol` evaluates to `0` at `none`. -/
@[simp, grind =] theorem rpcPivotCol_none (A : Matrix ι ι ℝ) : A.rpcPivotCol none = 0 := by
  rw [rpcPivotCol_def]

/-- `Matrix.rpcPivotCol` at `some s` equals `(Real.sqrt (A s s))⁻¹ • A.col s`. -/
@[simp, grind =] theorem rpcPivotCol_some (A : Matrix ι ι ℝ) (s : ι) :
    A.rpcPivotCol (some s) = (Real.sqrt (A s s))⁻¹ • A.col s := by
  rw [rpcPivotCol_def]

/-- Every pivot column of the zero matrix is `0`. -/
@[simp, grind =] theorem rpcPivotCol_zero (p : Option ι) :
    (0 : Matrix ι ι ℝ).rpcPivotCol p = 0 := by cases p <;> simp

/-- Single-step Schur complement update `A - (A s s)⁻¹ • vecMulVec (A.col s) (A.row s)`. -/
noncomputable def rpcSchurStep (A : Matrix ι ι ℝ) (s : ι) : Matrix ι ι ℝ :=
  A - (A s s)⁻¹ • vecMulVec (A.col s) (A.row s)

/-- Definitional formula for `Matrix.rpcSchurStep`. -/
theorem rpcSchurStep_def (A : Matrix ι ι ℝ) (s : ι) :
    A.rpcSchurStep s = A - (A s s)⁻¹ • vecMulVec (A.col s) (A.row s) := by
  unfold rpcSchurStep; rfl

/-- Entrywise formula for `Matrix.rpcSchurStep`. -/
@[simp, grind =] theorem rpcSchurStep_apply (A : Matrix ι ι ℝ) (s i j : ι) :
    A.rpcSchurStep s i j = A i j - (A s s)⁻¹ * (A i s * A s j) := by
  rw [rpcSchurStep_def]; rfl

/-- The Schur step of the zero matrix is `0`. -/
@[simp, grind =] theorem rpcSchurStep_zero (s : ι) : (0 : Matrix ι ι ℝ).rpcSchurStep s = 0 := by
  simp [rpcSchurStep_def]

/-- For symmetric `A`, `A.rpcSchurStep s` is symmetric. -/
theorem IsSymm.isSymm_rpcSchurStep {A : Matrix ι ι ℝ} (hA : A.IsSymm) (s : ι) :
    (A.rpcSchurStep s).IsSymm := by
  ext i j; simp only [transpose_apply, rpcSchurStep_apply, hA.apply i j, hA.apply s i, hA.apply j s]
  ring

/-- For symmetric `A` with `0 ≤ A s s`, the outer product of `A.rpcPivotCol (some s)` equals
`(A s s)⁻¹ • vecMulVec (A.col s) (A.row s)`. -/
theorem IsSymm.vecMulVec_rpcPivotCol_some {A : Matrix ι ι ℝ} (hA : A.IsSymm) {s : ι}
    (hs : 0 ≤ A s s) :
    vecMulVec (A.rpcPivotCol (some s)) (A.rpcPivotCol (some s)) =
      (A s s)⁻¹ • vecMulVec (A.col s) (A.row s) := by
  ext i j
  simp only [rpcPivotCol_some, vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    col_apply, row_apply, hA.apply s j]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hs]

end SingleStepBasic

section SingleStepFinite

variable {ι : Type*} [Finite ι]

/-- For positive semidefinite `A`, `A.rpcSchurStep s` is positive semidefinite for every `s`. -/
theorem PosSemidef.posSemidef_rpcSchurStep {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ι) :
    (A.rpcSchurStep s).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hA.isHermitian.isSymm.isSymm_rpcSchurStep s)) fun x ↦ ?_
  rw [star_trivial]
  rcases eq_or_lt_of_le (hA.diag_nonneg (i := s)) with h0 | hpos
  · simp [rpcSchurStep_def, ← h0]; simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
  · let e : ι → ℝ := Pi.single s 1; let c : ℝ := -(A.row s ⬝ᵥ x) / A s s
    let y : ι → ℝ := x + c • e
    have hAe : A *ᵥ e = A.col s := Matrix.mulVec_single_one A s
    have heAx : e ⬝ᵥ (A *ᵥ x) = A.row s ⬝ᵥ x := by rw [single_one_dotProduct]; rfl
    have hcol_row : A.col s = A.row s := by ext i; exact hA.isHermitian.isSymm.apply s i
    have hxe : x ⬝ᵥ A.col s = A.row s ⬝ᵥ x := by rw [dotProduct_comm, hcol_row]
    have heAe : e ⬝ᵥ (A *ᵥ e) = A s s := by rw [single_one_dotProduct, hAe]; rfl
    have hy : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg y
    have hsub : x ⬝ᵥ ((A.rpcSchurStep s) *ᵥ x) =
        x ⬝ᵥ (A *ᵥ x) - (A s s)⁻¹ * (A.row s ⬝ᵥ x) ^ 2 := by
      rw [rpcSchurStep_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, vecMulVec_mulVec', dotProduct_smul, smul_eq_mul, hxe]; ring
    have hquad : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A *ᵥ x) + c * (x ⬝ᵥ (A *ᵥ e)) +
        c * (e ⬝ᵥ (A *ᵥ x)) + c * c * (e ⬝ᵥ (A *ᵥ e)) := by
      simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [heAe, hAe, hxe, heAx] at hquad
    have hcalc : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((A.rpcSchurStep s) *ᵥ x) := by
      rw [hquad, hsub]; dsimp [c]; field_simp [hpos.ne']; ring
    rwa [← hcalc]

/-- For positive semidefinite `A`, `A.rpcSchurStep s ≤ A` in the Loewner order. -/
theorem PosSemidef.rpcSchurStep_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ι) :
    A.rpcSchurStep s ≤ A := by
  have := Fintype.ofFinite ι; rw [Matrix.le_iff, rpcSchurStep_def, sub_sub_cancel]
  have hcol : A.col s = A.row s := by ext i; exact hA.isHermitian.isSymm.apply s i
  rw [← hcol]
  have hv : (vecMulVec (A.col s) (A.col s)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (A.col s)
  exact hv.smul (inv_nonneg.mpr hA.diag_nonneg)

/-- For positive semidefinite `A`, column `s` of `A.rpcSchurStep s` is zero. -/
theorem PosSemidef.rpcSchurStep_col_self {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ι) :
    (A.rpcSchurStep s).col s = 0 := by
  classical
  have := Fintype.ofFinite ι; ext i
  rcases eq_or_ne (A s s) 0 with h0 | hne
  · have he : star (Pi.single s (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single s (1 : ℝ)) = 0 := by
      rw [star_trivial, single_one_dotProduct, Matrix.mulVec_single_one]; exact h0
    have hmul0 := hA.dotProduct_mulVec_zero_iff.mp he; rw [Matrix.mulVec_single_one] at hmul0
    have his : A i s = 0 := congr_fun hmul0 i
    simp [h0, his]
  · simp [rpcSchurStep_apply, mul_comm (A i s), ← mul_assoc, inv_mul_cancel₀ hne]

end SingleStepFinite

section SingleStepPMF

variable {ι : Type*} [Fintype ι]

/-- The single-step pivot distribution `Matrix.rpcPivotPMF A` on `Option ι`. -/
noncomputable def rpcPivotPMF (A : Matrix ι ι ℝ) : PMF (Option ι) :=
  if htr : 0 < A.trace then
    PMF.ofFintype (fun p : Option ι ↦ match p with
      | none => 0
      | some s => ENNReal.ofReal (max (A s s) 0 / ∑ i : ι, max (A i i) 0)) (by
        have hZ : 0 < ∑ i : ι, max (A i i) 0 :=
          lt_of_lt_of_le htr (Finset.sum_le_sum fun i _ ↦ le_max_left (A i i) 0)
        rw [Fintype.sum_option, zero_add,
          ← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ div_nonneg (le_max_right _ _) hZ.le,
          ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])
  else PMF.pure none

/-- Definitional formula for `Matrix.rpcPivotPMF`. -/
theorem rpcPivotPMF_def (A : Matrix ι ι ℝ) :
    A.rpcPivotPMF = if htr : 0 < A.trace then
      PMF.ofFintype (fun p : Option ι ↦ match p with
        | none => 0
        | some s => ENNReal.ofReal (max (A s s) 0 / ∑ i : ι, max (A i i) 0)) (by
          have hZ : 0 < ∑ i : ι, max (A i i) 0 :=
            lt_of_lt_of_le htr (Finset.sum_le_sum fun i _ ↦ le_max_left (A i i) 0)
          rw [Fintype.sum_option, zero_add,
            ← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ div_nonneg (le_max_right _ _) hZ.le,
            ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])
      else PMF.pure none := by
  unfold rpcPivotPMF; rfl

/-- When `A.trace ≤ 0`, `Matrix.rpcPivotPMF A` equals `PMF.pure none`. -/
@[grind =] theorem rpcPivotPMF_of_trace_nonpos {A : Matrix ι ι ℝ} (htr : A.trace ≤ 0) :
    A.rpcPivotPMF = PMF.pure none := by
  rw [rpcPivotPMF_def, dite_eq_right_iff.mpr fun h ↦ absurd (lt_of_lt_of_le h htr) (lt_irrefl _)]

/-- The pivot PMF of the zero matrix is `PMF.pure none`. -/
@[simp, grind =] theorem rpcPivotPMF_zero : (0 : Matrix ι ι ℝ).rpcPivotPMF = PMF.pure none :=
  rpcPivotPMF_of_trace_nonpos (by simp)

/-- When `0 < A.trace`, `Matrix.rpcPivotPMF A` assigns zero probability to `none`. -/
theorem rpcPivotPMF_apply_none_of_trace_pos {A : Matrix ι ι ℝ} (htr : 0 < A.trace) :
    A.rpcPivotPMF none = 0 := by simp [rpcPivotPMF_def, htr]

/-- When `0 < A.trace`, `Matrix.rpcPivotPMF A (some s)` equals
`ENNReal.ofReal (max (A s s) 0 / ∑ i, max (A i i) 0)`. -/
theorem rpcPivotPMF_apply_some_of_trace_pos {A : Matrix ι ι ℝ} (htr : 0 < A.trace) (s : ι) :
    A.rpcPivotPMF (some s) = ENNReal.ofReal (max (A s s) 0 / ∑ i : ι, max (A i i) 0) := by
  simp [rpcPivotPMF_def, htr]

/-- For PSD `A` with `0 < A.trace`, `A.rpcPivotPMF (some s) = ENNReal.ofReal (A s s / A.trace)`. -/
theorem PosSemidef.rpcPivotPMF_apply_some {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (htr : 0 < A.trace) (s : ι) :
    A.rpcPivotPMF (some s) = ENNReal.ofReal (A s s / A.trace) := by
  rw [rpcPivotPMF_apply_some_of_trace_pos htr s]
  simp_rw [max_eq_left (hA.diag_nonneg (i := _))]; rfl

/-- Characterization of `(A.rpcPivotPMF).support` when `0 < A.trace`. -/
theorem mem_support_rpcPivotPMF_iff {A : Matrix ι ι ℝ} (htr : 0 < A.trace) (p : Option ι) :
    p ∈ A.rpcPivotPMF.support ↔ ∃ s : ι, p = some s ∧ 0 < A s s := by
  have hZ : 0 < ∑ i : ι, max (A i i) 0 :=
    lt_of_lt_of_le htr (Finset.sum_le_sum fun i _ ↦ le_max_left (A i i) 0)
  cases p with
  | none => simp [PMF.mem_support_iff, rpcPivotPMF_apply_none_of_trace_pos htr]
  | some s =>
    rw [PMF.mem_support_iff, rpcPivotPMF_apply_some_of_trace_pos htr s, ne_eq,
      ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hZ, lt_max_iff]; simp

/-- Support characterization of `Matrix.rpcPivotPMF` for positive semidefinite `A`. -/
theorem PosSemidef.mem_support_rpcPivotPMF_iff {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (p : Option ι) :
    p ∈ A.rpcPivotPMF.support ↔ (A = 0 ∧ p = none) ∨ (∃ s : ι, p = some s ∧ 0 < A s s) := by
  rcases le_or_gt A.trace 0 with htr | htr
  · have hA0 : A = 0 := hA.trace_eq_zero_iff.mp (le_antisymm htr hA.trace_nonneg)
    subst hA0; simp
  · rw [Matrix.mem_support_rpcPivotPMF_iff htr p]
    have hAne : A ≠ 0 := fun h0 ↦ by simp [h0] at htr
    simp [hAne]

/-- Trace drop of one RPC Schur step on positive semidefinite `A`. -/
theorem PosSemidef.trace_rpcSchurStep {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ι) :
    (A.rpcSchurStep s).trace = A.trace - (A s s)⁻¹ * (A.col s ⬝ᵥ A.col s) := by
  have hcol : A.col s = A.row s := by ext i; exact hA.isHermitian.isSymm.apply s i
  rw [rpcSchurStep_def, trace_sub, trace_smul, smul_eq_mul, ← hcol, trace_vecMulVec]

/-- Single-step RPC PMF `Matrix.rpcStepPMF A` on `(ι → ℝ) × Matrix ι ι ℝ`. -/
noncomputable def rpcStepPMF (A : Matrix ι ι ℝ) : PMF ((ι → ℝ) × Matrix ι ι ℝ) :=
  A.rpcPivotPMF.map fun p ↦ let f := A.rpcPivotCol p; (f, A - vecMulVec f f)

/-- Definitional formula for `Matrix.rpcStepPMF`. -/
theorem rpcStepPMF_def (A : Matrix ι ι ℝ) :
    A.rpcStepPMF =
      A.rpcPivotPMF.map fun p ↦ let f := A.rpcPivotCol p; (f, A - vecMulVec f f) := by
  unfold rpcStepPMF; rfl

/-- `Matrix.rpcStepPMF` has finite support for every `A`. -/
theorem rpcStepPMF_support_finite (A : Matrix ι ι ℝ) : A.rpcStepPMF.support.Finite := by
  rw [rpcStepPMF_def, PMF.support_map]; exact (Set.toFinite A.rpcPivotPMF.support).image _

/-- The single-step RPC distribution at the zero matrix is `PMF.pure (0, 0)`. -/
@[simp, grind =] theorem rpcStepPMF_zero :
    (0 : Matrix ι ι ℝ).rpcStepPMF = PMF.pure ((0 : ι → ℝ), (0 : Matrix ι ι ℝ)) := by
  simp [rpcStepPMF_def, PMF.pure_map]

/-- Support invariants for a single RPC step when `A.PosSemidef`. -/
theorem PosSemidef.mem_support_rpcStepPMF {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {f : ι → ℝ} {R : Matrix ι ι ℝ} (hmem : (f, R) ∈ A.rpcStepPMF.support) :
    R = A - vecMulVec f f ∧ (vecMulVec f f).PosSemidef ∧ R.PosSemidef ∧
      0 ≤ vecMulVec f f ∧ 0 ≤ R ∧ R ≤ A := by
  rw [rpcStepPMF_def, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨p, _, hpair⟩; injection hpair with hf hR; subst hf; subst hR
  have houter : (vecMulVec (A.rpcPivotCol p) (A.rpcPivotCol p)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (A.rpcPivotCol p)
  have hRpsd : (A - vecMulVec (A.rpcPivotCol p) (A.rpcPivotCol p)).PosSemidef := by
    cases p with
    | none => simpa using hA
    | some s =>
      rw [hA.isHermitian.isSymm.vecMulVec_rpcPivotCol_some hA.diag_nonneg]
      exact hA.posSemidef_rpcSchurStep s
  have hle : A - vecMulVec (A.rpcPivotCol p) (A.rpcPivotCol p) ≤ A := by
    rw [Matrix.le_iff, sub_sub_cancel]; exact houter
  exact ⟨rfl, houter, hRpsd, houter.nonneg, hRpsd.nonneg, hle⟩

end SingleStepPMF

/-! ### 2. Multi-step RPC process and residual / diagonal invariants -/

section MultiStepBasic

variable {ι : Type*}

/-- Appends column `f : ι → ℝ` to `F : Matrix ι (Fin k) ℝ`. -/
def rpcStepFactorUpdate {k : ℕ} (F : Matrix ι (Fin k) ℝ) (f : ι → ℝ) :
    Matrix ι (Fin (k + 1)) ℝ := Matrix.of fun i ↦ Fin.snoc (F i) (f i)

/-- Definitional formula for `Matrix.rpcStepFactorUpdate`. -/
theorem rpcStepFactorUpdate_def {k : ℕ} (F : Matrix ι (Fin k) ℝ) (f : ι → ℝ) :
    rpcStepFactorUpdate F f = Matrix.of fun i ↦ Fin.snoc (F i) (f i) := by
  unfold rpcStepFactorUpdate; rfl

/-- Entries of `rpcStepFactorUpdate F f` at earlier columns `j.castSucc`. -/
@[simp, grind =] theorem rpcStepFactorUpdate_apply_castSucc {k : ℕ} (F : Matrix ι (Fin k) ℝ)
    (f : ι → ℝ) (i : ι) (j : Fin k) : rpcStepFactorUpdate F f i j.castSucc = F i j := by
  simp [rpcStepFactorUpdate_def, Fin.snoc_castSucc]

/-- Entries of `rpcStepFactorUpdate F f` at the final column `Fin.last k`. -/
@[simp, grind =] theorem rpcStepFactorUpdate_apply_last {k : ℕ} (F : Matrix ι (Fin k) ℝ)
    (f : ι → ℝ) (i : ι) : rpcStepFactorUpdate F f i (Fin.last k) = f i := by
  simp [rpcStepFactorUpdate_def, Fin.snoc_last]

/-- Column `j.castSucc` of `rpcStepFactorUpdate F f` equals `F.col j`. -/
@[simp, grind =] theorem rpcStepFactorUpdate_col_castSucc {k : ℕ} (F : Matrix ι (Fin k) ℝ)
    (f : ι → ℝ) (j : Fin k) : (rpcStepFactorUpdate F f).col j.castSucc = F.col j := by ext i; simp

/-- The final column `Fin.last k` of `rpcStepFactorUpdate F f` equals `f`. -/
@[simp, grind =] theorem rpcStepFactorUpdate_col_last {k : ℕ} (F : Matrix ι (Fin k) ℝ)
    (f : ι → ℝ) : (rpcStepFactorUpdate F f).col (Fin.last k) = f := by ext i; simp

/-- Appending column `f` to `F` increments `F * Fᵀ` by `vecMulVec f f`. -/
theorem rpcStepFactorUpdate_mul_transpose {k : ℕ} (F : Matrix ι (Fin k) ℝ) (f : ι → ℝ) :
    rpcStepFactorUpdate F f * (rpcStepFactorUpdate F f)ᵀ = F * Fᵀ + vecMulVec f f := by
  ext a b; simp only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, vecMulVec_apply,
    Fin.sum_univ_castSucc, rpcStepFactorUpdate_apply_castSucc, rpcStepFactorUpdate_apply_last]

/-- Diagonal-column zero correspondence for PSD matrices: `R.col s = 0 ↔ R s s = 0`. -/
theorem PosSemidef.col_eq_zero_iff_diag_eq_zero [Finite ι] {R : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (s : ι) : R.col s = 0 ↔ R s s = 0 := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hcol ↦ by simpa [col_apply] using congr_fun hcol s, fun hdiag ↦ ?_⟩
  have he : star (Pi.single s (1 : ℝ)) ⬝ᵥ (R *ᵥ Pi.single s (1 : ℝ)) = 0 := by
    rw [star_trivial, single_one_dotProduct, Matrix.mulVec_single_one]; exact hdiag
  have hmul := hR.dotProduct_mulVec_zero_iff.mp he; rwa [Matrix.mulVec_single_one] at hmul

end MultiStepBasic

section MultiStepPMF

variable {ι : Type*} [Fintype ι]

/-- The `k`-step RPC joint distribution `Matrix.rpcNStepsPMF A k` on `(F, R)`. -/
noncomputable def rpcNStepsPMF (A : Matrix ι ι ℝ) :
    (k : ℕ) → PMF (Matrix ι (Fin k) ℝ × Matrix ι ι ℝ)
  | 0 => PMF.pure (0, A)
  | k + 1 => (rpcNStepsPMF A k).bind fun (F, R) ↦
      R.rpcStepPMF.map fun (f, R') ↦ (rpcStepFactorUpdate F f, R')

/-- At `k = 0`, `Matrix.rpcNStepsPMF A 0` is `PMF.pure (0, A)`. -/
@[simp, grind =] theorem rpcNStepsPMF_zero (A : Matrix ι ι ℝ) :
    A.rpcNStepsPMF 0 = PMF.pure ((0 : Matrix ι (Fin 0) ℝ), A) := by
  unfold rpcNStepsPMF; rfl

/-- Successor recurrence for `Matrix.rpcNStepsPMF`. -/
theorem rpcNStepsPMF_succ (A : Matrix ι ι ℝ) (k : ℕ) :
    A.rpcNStepsPMF (k + 1) = (A.rpcNStepsPMF k).bind fun (F, R) ↦
      R.rpcStepPMF.map fun (f, R') ↦ (rpcStepFactorUpdate F f, R') := by
  conv_lhs => unfold rpcNStepsPMF

/-- `Matrix.rpcNStepsPMF A k` has finite support for every `A` and `k`. -/
theorem rpcNStepsPMF_support_finite (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.rpcNStepsPMF k).support.Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rpcNStepsPMF_succ, PMF.support_bind]
    exact ih.biUnion fun p _ ↦ by
      rw [PMF.support_map]; exact (rpcStepPMF_support_finite p.2).image _

/-- The `k`-step RPC factor distribution `Matrix.rpcFactorPMF A k`. -/
noncomputable def rpcFactorPMF (A : Matrix ι ι ℝ) (k : ℕ) : PMF (Matrix ι (Fin k) ℝ) :=
  (A.rpcNStepsPMF k).map Prod.fst

/-- Definitional formula for `Matrix.rpcFactorPMF`. -/
theorem rpcFactorPMF_def (A : Matrix ι ι ℝ) (k : ℕ) :
    A.rpcFactorPMF k = (A.rpcNStepsPMF k).map Prod.fst := by
  unfold rpcFactorPMF; rfl

/-- `Matrix.rpcFactorPMF A k` has finite support. -/
theorem rpcFactorPMF_support_finite (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.rpcFactorPMF k).support.Finite := by
  rw [rpcFactorPMF_def, PMF.support_map]; exact (A.rpcNStepsPMF_support_finite k).image _

/-- The `k`-step RPC residual distribution `Matrix.rpcResidualPMF A k`. -/
noncomputable def rpcResidualPMF (A : Matrix ι ι ℝ) (k : ℕ) : PMF (Matrix ι ι ℝ) :=
  (A.rpcNStepsPMF k).map Prod.snd

/-- Definitional formula for `Matrix.rpcResidualPMF`. -/
theorem rpcResidualPMF_def (A : Matrix ι ι ℝ) (k : ℕ) :
    A.rpcResidualPMF k = (A.rpcNStepsPMF k).map Prod.snd := by
  unfold rpcResidualPMF; rfl

/-- At `k = 0`, `Matrix.rpcResidualPMF A 0 = PMF.pure A`. -/
@[simp, grind =] theorem rpcResidualPMF_zero (A : Matrix ι ι ℝ) :
    A.rpcResidualPMF 0 = PMF.pure A := by simp [rpcResidualPMF_def, PMF.pure_map]

/-- `Matrix.rpcResidualPMF A k` has finite support. -/
theorem rpcResidualPMF_support_finite (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.rpcResidualPMF k).support.Finite := by
  rw [rpcResidualPMF_def, PMF.support_map]; exact (A.rpcNStepsPMF_support_finite k).image _

/-- One-step transition identity for `Matrix.rpcResidualPMF`. -/
theorem rpcResidualPMF_succ (A : Matrix ι ι ℝ) (k : ℕ) :
    A.rpcResidualPMF (k + 1) = (A.rpcResidualPMF k).bind fun R ↦ R.rpcResidualPMF 1 := by
  rw [rpcResidualPMF_def, rpcNStepsPMF_succ, PMF.map_bind]
  have h1 (R : Matrix ι ι ℝ) : R.rpcResidualPMF 1 = R.rpcStepPMF.map Prod.snd := by
    rw [rpcResidualPMF_def, rpcNStepsPMF_succ, rpcNStepsPMF_zero, PMF.pure_bind, PMF.map_comp]; rfl
  simp_rw [h1, PMF.map_comp, rpcResidualPMF_def, PMF.bind_map]; rfl

/-- Semigroup (Markov) identity for `Matrix.rpcResidualPMF`. -/
theorem rpcResidualPMF_add (A : Matrix ι ι ℝ) (a b : ℕ) :
    A.rpcResidualPMF (a + b) = (A.rpcResidualPMF a).bind fun R ↦ R.rpcResidualPMF b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, rpcResidualPMF_succ, ih, PMF.bind_bind]
    exact congr_arg _ (funext fun R ↦ (rpcResidualPMF_succ R b).symm)

/-- Every `(F, R)` in `(A.rpcNStepsPMF k).support` satisfies `R = A - F * Fᵀ`. -/
theorem mem_support_rpcNStepsPMF_eq_sub {A : Matrix ι ι ℝ} {k : ℕ} {F : Matrix ι (Fin k) ℝ}
    {R : Matrix ι ι ℝ} (hmem : (F, R) ∈ (A.rpcNStepsPMF k).support) : R = A - F * Fᵀ := by
  induction k generalizing R with
  | zero =>
    rw [rpcNStepsPMF_zero, PMF.mem_support_pure_iff] at hmem
    injection hmem with hF hR; subst hF; subst hR; ext i j; simp
  | succ k ih =>
    rw [rpcNStepsPMF_succ, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨F₀, R₀⟩, hmem₀, hmap⟩; rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨⟨f, R'⟩, hstep, hpair⟩; injection hpair with hF hR; subst hF; subst hR
    rw [rpcStepPMF_def, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨p, _, hp⟩; injection hp with hf hR'; subst hf; subst hR'
    rw [rpcStepFactorUpdate_mul_transpose, ih hmem₀, sub_add_eq_sub_sub]

/-- For PSD `A`, every `(F, R) ∈ (A.rpcNStepsPMF k).support` satisfies
`(F * Fᵀ).PosSemidef`, `R.PosSemidef`, `0 ≤ F * Fᵀ`, and `F * Fᵀ ≤ A`. -/
theorem PosSemidef.posSemidef_of_mem_support_rpcNStepsPMF {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {k : ℕ} {F : Matrix ι (Fin k) ℝ} {R : Matrix ι ι ℝ}
    (hmem : (F, R) ∈ (A.rpcNStepsPMF k).support) :
    (F * Fᵀ).PosSemidef ∧ R.PosSemidef ∧ 0 ≤ F * Fᵀ ∧ F * Fᵀ ≤ A := by
  have hR : R.PosSemidef := by
    induction k generalizing R with
    | zero =>
      rw [rpcNStepsPMF_zero, PMF.mem_support_pure_iff] at hmem
      injection hmem with _ hR0; simpa [← hR0] using hA
    | succ k ih =>
      rw [rpcNStepsPMF_succ, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨F₀, R₀⟩, hmem₀, hmap⟩; rw [PMF.mem_support_map_iff] at hmap
      rcases hmap with ⟨⟨f, R'⟩, hstep, hpair⟩; injection hpair with _ hR'; subst hR'
      exact ((ih hmem₀).mem_support_rpcStepPMF hstep).2.2.1
  have hFF : (F * Fᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose F
  refine ⟨hFF, hR, hFF.nonneg, ?_⟩
  rw [Matrix.le_iff, ← mem_support_rpcNStepsPMF_eq_sub hmem]; exact hR

private lemma PosSemidef.mem_support_rpcResidualPMF {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {k : ℕ} {R : Matrix ι ι ℝ} (hR : R ∈ (A.rpcResidualPMF k).support) : R.PosSemidef ∧ R ≤ A := by
  rw [rpcResidualPMF_def, PMF.mem_support_map_iff] at hR; rcases hR with ⟨⟨F, R'⟩, hmem, rfl⟩
  have hinv := hA.posSemidef_of_mem_support_rpcNStepsPMF hmem
  refine ⟨hinv.2.1, ?_⟩
  rw [Matrix.le_iff, mem_support_rpcNStepsPMF_eq_sub hmem, sub_sub_cancel]; exact hinv.1

private lemma integral_trace_sub_rpcFactorPMF_eq_residual (A : Matrix ι ι ℝ) (k : ℕ) :
    ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure =
      ∫ R, R.trace ∂(A.rpcResidualPMF k).toMeasure := by
  classical
  rw [rpcFactorPMF_def, rpcResidualPMF_def,
    integral_map_of_support_finite (A.rpcNStepsPMF_support_finite k),
    integral_map_of_support_finite (A.rpcNStepsPMF_support_finite k)]
  refine integral_congr_ae (ae_of_forall_mem_support fun p hp ↦ ?_)
  dsimp only; rw [mem_support_rpcNStepsPMF_eq_sub hp]

/-- Almost surely under `(A.rpcFactorPMF k).toMeasure`, `A - F * Fᵀ` is PSD and `0 ≤ F * Fᵀ ≤ A`. -/
theorem PosSemidef.ae_posSemidef_rpcFactorPMF {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : ℕ) :
    ∀ᵐ F ∂(A.rpcFactorPMF k).toMeasure, (A - F * Fᵀ).PosSemidef ∧ 0 ≤ F * Fᵀ ∧ F * Fᵀ ≤ A := by
  refine ae_of_forall_mem_support fun F hF ↦ ?_
  rw [rpcFactorPMF_def, PMF.mem_support_map_iff] at hF; rcases hF with ⟨⟨F', R⟩, hmem, rfl⟩
  have hinv := hA.posSemidef_of_mem_support_rpcNStepsPMF hmem
  exact ⟨(mem_support_rpcNStepsPMF_eq_sub hmem) ▸ hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩

/-- For any PSD matrix `R`, `∑ i, |R i i| = R.trace`. -/
theorem PosSemidef.sum_abs_diag_eq_trace {R : Matrix ι ι ℝ} (hR : R.PosSemidef) :
    ∑ i : ι, |R i i| = R.trace := Finset.sum_congr rfl fun _ _ ↦ abs_of_nonneg hR.diag_nonneg

end MultiStepPMF

/-! ### 3. Rank drop and exact low-rank recovery -/

section RankDrop

variable {ι : Type*} [Fintype ι]

/-- For symmetric `A` with `A s s ≠ 0`, one Schur step drops rank by `1`. -/
theorem IsSymm.rank_rpcSchurStep {A : Matrix ι ι ℝ} (hA : A.IsSymm) {s : ι} (hs : A s s ≠ 0) :
    (A.rpcSchurStep s).rank = A.rank - 1 := by
  classical
  let R := A.rpcSchurStep s; have hRsymm : R.IsSymm := hA.isSymm_rpcSchurStep s
  let u : ι → ℝ := A.col s; let e : ι → ℝ := Pi.single s 1
  have hcol_row : A.row s = u := by ext i; exact (hA.apply s i).symm
  have hAe : A *ᵥ e = u := Matrix.mulVec_single_one A s
  have hRe : R *ᵥ e = 0 := by
    rw [Matrix.mulVec_single_one]; ext i
    simp [R, rpcSchurStep_apply, mul_comm (A i s), ← mul_assoc, inv_mul_cancel₀ hs]
  have hRmul (x : ι → ℝ) : R.mulVecLin x = A.mulVecLin (x - ((A s s)⁻¹ * (u ⬝ᵥ x)) • e) := by
    ext i; simp only [mulVecLin_apply, R, rpcSchurStep_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec', hcol_row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hAe, u]; ring
  have hAmul (x : ι → ℝ) : A.mulVecLin x = R.mulVecLin x + ((A s s)⁻¹ * (u ⬝ᵥ x)) • u := by
    ext i; have hi := congr_fun (hRmul x) i
    simp only [mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, hAe, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢; linarith
  have hu_not_mem : u ∉ LinearMap.range R.mulVecLin := by
    rintro ⟨w, hw⟩
    have hdot : e ⬝ᵥ R *ᵥ w = e ⬝ᵥ u := by change e ⬝ᵥ R.mulVecLin w = e ⬝ᵥ u; rw [hw]
    have hleft : e ⬝ᵥ R *ᵥ w = 0 := by
      rw [dotProduct_mulVec]; nth_rewrite 1 [← hRsymm.eq]
      rw [vecMul_transpose, hRe, zero_dotProduct]
    rw [hleft, single_one_dotProduct s u] at hdot; exact hs hdot.symm
  have hsup : LinearMap.range A.mulVecLin = LinearMap.range R.mulVecLin ⊔ Submodule.span ℝ {u} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩; rw [hAmul x]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · rintro _ ⟨x, rfl⟩; rw [hRmul x]; exact ⟨_, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨e, by simpa [mulVecLin_apply] using hAe⟩
  have hinf : LinearMap.range R.mulVecLin ⊓ Submodule.span ℝ {u} = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨hzR, hzU⟩
    rcases Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hzU) with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hu_not_mem
      have hz' := (LinearMap.range R.mulVecLin).smul_mem c⁻¹ hzR
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hz'
  have hu_ne : u ≠ 0 := fun h0 ↦ hs (by simpa [u, col_apply] using congr_fun h0 s)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range R.mulVecLin) (Submodule.span ℝ {u})
  rw [← hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hu_ne] at hdim
  change A.rank = (A.rpcSchurStep s).rank + 1 at hdim; omega

/-- For PSD `A` with `0 < A s s`, one RPC Schur step decreases rank by `1`. -/
theorem PosSemidef.rank_rpcSchurStep {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {s : ι}
    (hs : 0 < A s s) : (A.rpcSchurStep s).rank = A.rank - 1 :=
  hA.isHermitian.isSymm.rank_rpcSchurStep hs.ne'

/-- Exact rank evolution along any path in `(A.rpcNStepsPMF k).support`: `R.rank = A.rank - k`. -/
theorem PosSemidef.rpc_rank_eq {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    {F : Matrix ι (Fin k) ℝ} {R : Matrix ι ι ℝ} (hmem : (F, R) ∈ (A.rpcNStepsPMF k).support) :
    R.rank = A.rank - k := by
  induction k generalizing R with
  | zero =>
    rw [rpcNStepsPMF_zero, PMF.mem_support_pure_iff] at hmem; injection hmem with _ hR; simp [← hR]
  | succ k ih =>
    rw [rpcNStepsPMF_succ, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨F₀, R₀⟩, hmem₀, hmap⟩; rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨⟨f, R'⟩, hstep, hpair⟩; injection hpair with _ hR'; subst hR'
    have hR₀_psd := (hA.posSemidef_of_mem_support_rpcNStepsPMF hmem₀).2.1
    have hR₀_rank := ih hmem₀
    rw [rpcStepPMF_def, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨p, hp, hstep_pair⟩; injection hstep_pair with hf hR''; subst hf; subst hR''
    rw [hR₀_psd.mem_support_rpcPivotPMF_iff] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨s, rfl, hs⟩
    · simp at hR₀_rank ⊢; omega
    · rw [hR₀_psd.isHermitian.isSymm.vecMulVec_rpcPivotCol_some hR₀_psd.diag_nonneg,
        ← rpcSchurStep_def, hR₀_psd.rank_rpcSchurStep hs, hR₀_rank]; omega

/-- Rank drop upper bound along any path in `(A.rpcNStepsPMF k).support`. -/
theorem PosSemidef.rpc_rank_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    {F : Matrix ι (Fin k) ℝ} {R : Matrix ι ι ℝ} (hmem : (F, R) ∈ (A.rpcNStepsPMF k).support) :
    R.rank ≤ A.rank - k := (hA.rpc_rank_eq hmem).le

/-- Exact recovery (`cor:RPC_exact`): if `A.PosSemidef` and `A.rank ≤ k`, then every outcome
`(F, R) ∈ (A.rpcNStepsPMF k).support` satisfies `R = 0` and `F * Fᵀ = A`. -/
theorem PosSemidef.rpc_eq_self_of_rank_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    (hrk : A.rank ≤ k) {F : Matrix ι (Fin k) ℝ} {R : Matrix ι ι ℝ}
    (hmem : (F, R) ∈ (A.rpcNStepsPMF k).support) : R = 0 ∧ F * Fᵀ = A := by
  have hR0 : R = 0 := (rank_eq_zero_iff_eq_zero R).mp
    (Nat.eq_zero_of_le_zero ((hA.rpc_rank_le hmem).trans (Nat.sub_eq_zero_of_le hrk).le))
  have hReq := mem_support_rpcNStepsPMF_eq_sub hmem
  rw [hR0, eq_comm, sub_eq_zero] at hReq; exact ⟨hR0, hReq.symm⟩

/-- Almost-sure exact recovery under `(A.rpcFactorPMF k).toMeasure` when `A.rank ≤ k`. -/
theorem PosSemidef.ae_mul_transpose_eq_of_rank_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    (hrk : A.rank ≤ k) : ∀ᵐ F ∂(A.rpcFactorPMF k).toMeasure, F * Fᵀ = A := by
  refine ae_of_forall_mem_support fun F hF ↦ ?_
  rw [rpcFactorPMF_def, PMF.mem_support_map_iff] at hF
  rcases hF with ⟨⟨F', R⟩, hmem, rfl⟩; exact (hA.rpc_eq_self_of_rank_le hrk hmem).2

end RankDrop

/-! ### 4. Expected residual operator, variational identity, and Loewner concavity -/

section ExpectedOperator

variable {ι : Type*} [Fintype ι]

/-- The expected one-step RPC residual operator `A - (A.trace)⁻¹ • (A * A)`. -/
noncomputable def rpcExpectedResidualOp (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A - (A.trace)⁻¹ • (A * A)

/-- Definitional formula for `Matrix.rpcExpectedResidualOp`. -/
theorem rpcExpectedResidualOp_def (A : Matrix ι ι ℝ) :
    A.rpcExpectedResidualOp = A - (A.trace)⁻¹ • (A * A) := by
  unfold rpcExpectedResidualOp; rfl

/-- `Matrix.rpcExpectedResidualOp` of the zero matrix is `0`. -/
@[simp, grind =] theorem rpcExpectedResidualOp_zero :
    (0 : Matrix ι ι ℝ).rpcExpectedResidualOp = 0 := by simp [rpcExpectedResidualOp_def]

/-- For symmetric `A`, `A.rpcExpectedResidualOp` is symmetric. -/
theorem IsSymm.isSymm_rpcExpectedResidualOp {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.rpcExpectedResidualOp.IsSymm := by
  rw [rpcExpectedResidualOp_def, Matrix.IsSymm, transpose_sub, transpose_smul, transpose_mul, hA.eq]

/-- Exact single-step Bochner expectation identity for `Matrix.rpcStepPMF`. -/
theorem PosSemidef.integral_rpcStepPMF_eq [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∫ p, p.2 ∂A.rpcStepPMF.toMeasure = A.rpcExpectedResidualOp := by
  rw [rpcStepPMF_def, integral_map_fintype A.rpcPivotPMF]
  rcases le_or_gt A.trace 0 with htr | htr
  · have hA0 : A = 0 := hA.trace_eq_zero_iff.mp (le_antisymm htr hA.trace_nonneg)
    subst hA0; simp
  · rw [Fintype.sum_option, rpcPivotPMF_apply_none_of_trace_pos htr, ENNReal.toReal_zero,
      zero_smul, zero_add]
    have hterm (s : ι) :
        (A.rpcPivotPMF (some s)).toReal •
            (A - vecMulVec (A.rpcPivotCol (some s)) (A.rpcPivotCol (some s))) =
          (A s s / A.trace) • A - (A.trace)⁻¹ • vecMulVec (A.col s) (A.row s) := by
      rw [hA.rpcPivotPMF_apply_some htr s, ENNReal.toReal_ofReal (div_nonneg hA.diag_nonneg htr.le),
        hA.isHermitian.isSymm.vecMulVec_rpcPivotCol_some hA.diag_nonneg]
      rcases eq_or_lt_of_le (hA.diag_nonneg (i := s)) with h0 | hs
      · have hcol0 : A.col s = 0 := (hA.col_eq_zero_iff_diag_eq_zero s).mpr h0.symm
        have hrow0 : A.row s = 0 := by
          ext j; rw [row_apply, ← hA.isHermitian.isSymm.apply s j]; exact congr_fun hcol0 j
        simp [← h0, hcol0, hrow0]
      · have hc : (A s s / A.trace) * (A s s)⁻¹ = A.trace⁻¹ := by field_simp [hs.ne']
        rw [smul_sub, smul_smul, hc]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, ← Finset.sum_div]
    have hmul_eq : ∑ s : ι, vecMulVec (A.col s) (A.row s) = A * A := by
      ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]
    rw [show ∑ s : ι, A s s = A.trace from rfl, div_self htr.ne', one_smul, hmul_eq,
      rpcExpectedResidualOp_def]

/-- Expectation of `Matrix.rpcResidualPMF A 1` for PSD `A` equals `A.rpcExpectedResidualOp`. -/
theorem PosSemidef.integral_rpcResidualPMF_one_eq [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    ∫ R, R ∂(A.rpcResidualPMF 1).toMeasure = A.rpcExpectedResidualOp := by
  rw [rpcResidualPMF_def, integral_map_of_support_finite (A.rpcNStepsPMF_support_finite 1),
    rpcNStepsPMF_succ, rpcNStepsPMF_zero, PMF.pure_bind,
    integral_map_of_support_finite (A.rpcStepPMF_support_finite)]
  exact hA.integral_rpcStepPMF_eq

/-- For PSD `A`, `A.rpcExpectedResidualOp` is positive semidefinite. -/
theorem PosSemidef.posSemidef_rpcExpectedResidualOp {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.rpcExpectedResidualOp.PosSemidef := by
  classical
  rw [← hA.integral_rpcStepPMF_eq,
    PMF.integral_toMeasure_eq_sum_of_support_finite A.rpcStepPMF_support_finite]
  exact posSemidef_sum _ fun p hp ↦
    (hA.mem_support_rpcStepPMF (A.rpcStepPMF_support_finite.mem_toFinset.mp hp)).2.2.1.smul
      ENNReal.toReal_nonneg

/-- For PSD `A`, `A.rpcExpectedResidualOp ≤ A` in the Loewner order. -/
theorem PosSemidef.rpcExpectedResidualOp_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.rpcExpectedResidualOp ≤ A := by
  rw [Matrix.le_iff, rpcExpectedResidualOp_def, sub_sub_cancel]
  have hAA : (A * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hA.isHermitian.isSymm.eq] using
      posSemidef_conjTranspose_mul_self A
  exact hAA.smul (inv_nonneg.mpr hA.trace_nonneg)

private lemma PosSemidef.trace_smul_one_sub_posSemidef [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) : (X.trace • (1 : Matrix ι ι ℝ) - X).PosSemidef := by
  have h2 : ((X.trace - ‖X‖) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    (PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef).smul (sub_nonneg.mpr hX.l2_opNorm_le_trace)
  simpa [sub_smul, sub_add_sub_cancel] using h2.add hX.l2_opNorm_smul_one_sub_posSemidef

private lemma trace_smul_one_sub_mono [DecidableEq ι] {X Y : Matrix ι ι ℝ} (hXY : X ≤ Y) :
    X.trace • (1 : Matrix ι ι ℝ) - X ≤ Y.trace • (1 : Matrix ι ι ℝ) - Y := by
  rw [Matrix.le_iff, show (Y.trace • (1 : Matrix ι ι ℝ) - Y) - (X.trace • (1 : Matrix ι ι ℝ) - X) =
      (Y - X).trace • (1 : Matrix ι ι ℝ) - (Y - X) by rw [trace_sub, sub_smul]; abel]
  exact (Matrix.le_iff.mp hXY).trace_smul_one_sub_posSemidef

private lemma variational_bddBelow [DecidableEq ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    BddBelow (Set.range fun v : EuclideanSpace ℝ ι ↦
      ⟪u + v, X.toEuclideanLin (u + v)⟫_ℝ +
        ⟪v, (X.trace • (1 : Matrix ι ι ℝ) - X).toEuclideanLin v⟫_ℝ) := by
  refine ⟨0, ?_⟩; rintro _ ⟨w, rfl⟩
  have h1 : 0 ≤ ⟪u + w, X.toEuclideanLin (u + w)⟫_ℝ := by
    rw [← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ ⟪w, (X.trace • (1 : Matrix ι ι ℝ) - X).toEuclideanLin w⟫_ℝ := by
    rw [← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hX.trace_smul_one_sub_posSemidef.dotProduct_mulVec_nonneg _
  exact add_nonneg h1 h2

private lemma quadForm_variational_diff [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u + v, A.toEuclideanLin (u + v)⟫_ℝ +
        ⟪v, (A.trace • (1 : Matrix ι ι ℝ) - A).toEuclideanLin v⟫_ℝ =
      ⟪u, A.rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ +
        A.trace * ‖v + (A.trace)⁻¹ • A.toEuclideanLin u‖ ^ 2 := by
  have hsymm : ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪v, A.toEuclideanLin u⟫_ℝ := by
    rw [real_inner_comm, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA.isHermitian.eq]
  have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by simp [toEuclideanLin]
  have hobj : ⟪u + v, A.toEuclideanLin (u + v)⟫_ℝ +
      ⟪v, (A.trace • (1 : Matrix ι ι ℝ) - A).toEuclideanLin v⟫_ℝ =
      ⟪u, A.toEuclideanLin u⟫_ℝ + 2 * ⟪v, A.toEuclideanLin u⟫_ℝ + A.trace * ‖v‖ ^ 2 := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, map_add,
      inner_add_left, inner_add_right, inner_add_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hsymm]; ring
  have hAA : ⟪u, (A * A).toEuclideanLin u⟫_ℝ = ‖A.toEuclideanLin u‖ ^ 2 := by
    have h := A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℝ) u
    rw [conjTranspose_eq_transpose_of_trivial, hA.isHermitian.isSymm.eq] at h
    simpa [toEuclideanLin, toLpLin_one, real_inner_self_eq_norm_sq] using h.symm
  have hlhs : ⟪u, A.rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ =
      ⟪u, A.toEuclideanLin u⟫_ℝ - (A.trace)⁻¹ * ‖A.toEuclideanLin u‖ ^ 2 := by
    rw [rpcExpectedResidualOp_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right, hAA]
  rw [hobj, hlhs]
  rcases eq_or_lt_of_le hA.trace_nonneg with htr0 | htr_pos
  · have hA0 : A = 0 := hA.trace_eq_zero_iff.mp htr0.symm; subst hA0; simp
  · have hnorm_sq : ‖v + (A.trace)⁻¹ • A.toEuclideanLin u‖ ^ 2 =
        ‖v‖ ^ 2 + 2 * (A.trace)⁻¹ * ⟪v, A.toEuclideanLin u⟫_ℝ +
          ((A.trace)⁻¹) ^ 2 * ‖A.toEuclideanLin u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htr_pos.le),
        mul_pow, inner_smul_right]; ring
    rw [hnorm_sq]; field_simp [htr_pos.ne']; ring

/-- **Variational identity for `Matrix.rpcExpectedResidualOp`**: for PSD `A` and `u`,
`⟪u, A.rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ =
  ⨅ v, (⟪u + v, A.toEuclideanLin (u + v)⟫_ℝ + ⟪v, (A.trace • 1 - A).toEuclideanLin v⟫_ℝ)`. -/
theorem PosSemidef.inner_rpcExpectedResidualOp_eq_iInf [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    ⟪u, A.rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ =
      ⨅ v : EuclideanSpace ℝ ι,
        (⟪u + v, A.toEuclideanLin (u + v)⟫_ℝ +
          ⟪v, (A.trace • (1 : Matrix ι ι ℝ) - A).toEuclideanLin v⟫_ℝ) := by
  have hlow (v : EuclideanSpace ℝ ι) :
      ⟪u, A.rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ ≤
        ⟪u + v, A.toEuclideanLin (u + v)⟫_ℝ +
          ⟪v, (A.trace • (1 : Matrix ι ι ℝ) - A).toEuclideanLin v⟫_ℝ := by
    rw [quadForm_variational_diff hA u v]
    exact le_add_of_nonneg_right (mul_nonneg hA.trace_nonneg (sq_nonneg _))
  refine le_antisymm (le_ciInf hlow) ?_
  let v₀ : EuclideanSpace ℝ ι := -((A.trace)⁻¹ • A.toEuclideanLin u)
  refine (ciInf_le (variational_bddBelow hA u) v₀).trans_eq ?_
  rw [quadForm_variational_diff hA u v₀]; simp [v₀]

/-- **Loewner operator monotonicity of `Matrix.rpcExpectedResidualOp`**:
if `X.PosSemidef`, `Y.PosSemidef`, and `X ≤ Y`, then
`X.rpcExpectedResidualOp ≤ Y.rpcExpectedResidualOp`. -/
theorem PosSemidef.rpcExpectedResidualOp_mono {X Y : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (hXY : X ≤ Y) : X.rpcExpectedResidualOp ≤ Y.rpcExpectedResidualOp := by
  classical
  rw [Matrix.le_iff]
  refine posSemidef_of_isHermitian_inner_nonneg
    (hY.posSemidef_rpcExpectedResidualOp.isHermitian.sub
      hX.posSemidef_rpcExpectedResidualOp.isHermitian) fun u ↦ ?_
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, sub_nonneg,
    hX.inner_rpcExpectedResidualOp_eq_iInf u, hY.inner_rpcExpectedResidualOp_eq_iInf u]
  refine le_ciInf fun v ↦ (ciInf_le (variational_bddBelow hX u) v).trans ?_
  exact add_le_add (inner_toEuclideanLin_le_of_le hXY (u + v))
    (inner_toEuclideanLin_le_of_le (trace_smul_one_sub_mono hXY) v)

/-- **Loewner operator concavity of `Matrix.rpcExpectedResidualOp`** on any finitely supported
`PMF` taking positive semidefinite matrix values. -/
theorem PosSemidef.integral_rpcExpectedResidualOp_le [DecidableEq ι] {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {D : PMF α} (hfin : D.support.Finite)
    (f : α → Matrix ι ι ℝ) (hpsd : ∀ a ∈ D.support, (f a).PosSemidef) :
    ∫ a, (f a).rpcExpectedResidualOp ∂D.toMeasure ≤
      (∫ a, f a ∂D.toMeasure).rpcExpectedResidualOp := by
  set Xbar : Matrix ι ι ℝ := ∫ a, f a ∂D.toMeasure
  have hXbar_sum : Xbar = ∑ a ∈ hfin.toFinset, (D a).toReal • f a :=
    D.integral_toMeasure_eq_sum_of_support_finite hfin f
  have hXbar_psd : Xbar.PosSemidef := by
    rw [hXbar_sum]
    exact posSemidef_sum _ fun a ha ↦ (hpsd a (hfin.mem_toFinset.mp ha)).smul ENNReal.toReal_nonneg
  have hLHS_sum :
      ∫ a, (f a).rpcExpectedResidualOp ∂D.toMeasure =
        ∑ a ∈ hfin.toFinset, (D a).toReal • (f a).rpcExpectedResidualOp :=
    D.integral_toMeasure_eq_sum_of_support_finite hfin (fun a ↦ (f a).rpcExpectedResidualOp)
  have hLHS_psd : (∫ a, (f a).rpcExpectedResidualOp ∂D.toMeasure).PosSemidef := by
    rw [hLHS_sum]; exact posSemidef_sum _ fun a ha ↦
      (hpsd a (hfin.mem_toFinset.mp ha)).posSemidef_rpcExpectedResidualOp.smul ENNReal.toReal_nonneg
  rw [Matrix.le_iff]
  refine posSemidef_of_isHermitian_inner_nonneg
    (hXbar_psd.posSemidef_rpcExpectedResidualOp.isHermitian.sub hLHS_psd.isHermitian) fun u ↦ ?_
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, sub_nonneg, hLHS_sum]
  let v₀ : EuclideanSpace ℝ ι := -((Xbar.trace)⁻¹ • Xbar.toEuclideanLin u)
  have hXbar_val : ⟪u, Xbar.rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ =
      ⟪u + v₀, Xbar.toEuclideanLin (u + v₀)⟫_ℝ +
        ⟪v₀, (Xbar.trace • (1 : Matrix ι ι ℝ) - Xbar).toEuclideanLin v₀⟫_ℝ := by
    rw [quadForm_variational_diff hXbar_psd u v₀]
    have hv0 : v₀ + (Xbar.trace)⁻¹ • Xbar.toEuclideanLin u = 0 := by simp [v₀]
    rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  have hpt (a : α) (ha : a ∈ hfin.toFinset) :
      ⟪u, (f a).rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ ≤
        ⟪u + v₀, (f a).toEuclideanLin (u + v₀)⟫_ℝ +
          ⟪v₀, ((f a).trace • (1 : Matrix ι ι ℝ) - f a).toEuclideanLin v₀⟫_ℝ := by
    have ha_psd := hpsd a (hfin.mem_toFinset.mp ha)
    rw [ha_psd.inner_rpcExpectedResidualOp_eq_iInf u]
    exact ciInf_le (variational_bddBelow ha_psd u) v₀
  have hsum_ineq :
      ∑ a ∈ hfin.toFinset, (D a).toReal * ⟪u, (f a).rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ ≤
        ∑ a ∈ hfin.toFinset, (D a).toReal *
          (⟪u + v₀, (f a).toEuclideanLin (u + v₀)⟫_ℝ +
            ⟪v₀, ((f a).trace • (1 : Matrix ι ι ℝ) - f a).toEuclideanLin v₀⟫_ℝ) :=
    Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hpt a ha) ENNReal.toReal_nonneg
  have hL :
      ⟪u, (∑ a ∈ hfin.toFinset, (D a).toReal • (f a).rpcExpectedResidualOp).toEuclideanLin u⟫_ℝ =
        ∑ a ∈ hfin.toFinset,
          (D a).toReal * ⟪u, (f a).rpcExpectedResidualOp.toEuclideanLin u⟫_ℝ := by
    simp [map_sum, map_smul, inner_sum, inner_smul_right]
  have hR :
      ∑ a ∈ hfin.toFinset, (D a).toReal *
          (⟪u + v₀, (f a).toEuclideanLin (u + v₀)⟫_ℝ +
            ⟪v₀, ((f a).trace • (1 : Matrix ι ι ℝ) - f a).toEuclideanLin v₀⟫_ℝ) =
        ⟪u + v₀, Xbar.toEuclideanLin (u + v₀)⟫_ℝ +
          ⟪v₀, (Xbar.trace • (1 : Matrix ι ι ℝ) - Xbar).toEuclideanLin v₀⟫_ℝ := by
    rw [hXbar_sum]
    simp_rw [mul_add, Finset.sum_add_distrib, ← real_inner_smul_right, ← LinearMap.smul_apply,
      ← map_smul]
    simp only [← inner_sum, ← LinearMap.sum_apply, ← map_sum, trace_sum, trace_smul,
      Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, smul_assoc]
  rw [hL]; exact hsum_ineq.trans_eq (hR.trans hXbar_val.symm)

private lemma iterate_rpcExpectedResidualOp_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∀ m : ℕ, (rpcExpectedResidualOp^[m] A).PosSemidef
  | 0 => hA
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_rpcExpectedResidualOp_posSemidef hA m).posSemidef_rpcExpectedResidualOp

private lemma iterate_rpcExpectedResidualOp_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∀ m : ℕ, rpcExpectedResidualOp^[m] A ≤ A
  | 0 => le_rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_rpcExpectedResidualOp_posSemidef hA m).rpcExpectedResidualOp_le.trans
      (iterate_rpcExpectedResidualOp_le hA m)

/-- **Expected residual Loewner bound**: for PSD `A`,
`∫ p, p.2 ∂(A.rpcNStepsPMF k).toMeasure ≤ rpcExpectedResidualOp^[k] A`. -/
theorem PosSemidef.integral_rpcNStepsPMF_le_iterate [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (k : ℕ) :
    ∫ p, p.2 ∂(A.rpcNStepsPMF k).toMeasure ≤ rpcExpectedResidualOp^[k] A := by
  rw [show ∫ p, p.2 ∂(A.rpcNStepsPMF k).toMeasure = ∫ R, R ∂(A.rpcResidualPMF k).toMeasure by
    rw [rpcResidualPMF_def, integral_map_of_support_finite (A.rpcNStepsPMF_support_finite k)]]
  induction k with
  | zero =>
    rw [rpcResidualPMF_zero, Function.iterate_zero_apply, PMF.toMeasure_pure, integral_dirac]
  | succ k ih =>
    rw [rpcResidualPMF_succ, Function.iterate_succ_apply',
      integral_bind_of_support_finite (A.rpcResidualPMF_support_finite k)
        (fun R _ ↦ R.rpcResidualPMF_support_finite 1)]
    have hR_psd (R : Matrix ι ι ℝ) (hR : R ∈ (A.rpcResidualPMF k).support) : R.PosSemidef :=
      (hA.mem_support_rpcResidualPMF hR).1
    rw [integral_congr_ae (ae_of_forall_mem_support fun R hR ↦
      (hR_psd R hR).integral_rpcResidualPMF_one_eq)]
    have hE_psd : (∫ R, R ∂(A.rpcResidualPMF k).toMeasure).PosSemidef := by
      rw [PMF.integral_toMeasure_eq_sum_of_support_finite (A.rpcResidualPMF_support_finite k)]
      exact posSemidef_sum _ fun R hR ↦
        (hR_psd R ((A.rpcResidualPMF_support_finite k).mem_toFinset.mp hR)).smul
          ENNReal.toReal_nonneg
    exact (PosSemidef.integral_rpcExpectedResidualOp_le
      (A.rpcResidualPMF_support_finite k) id hR_psd).trans
      (hE_psd.rpcExpectedResidualOp_mono (iterate_rpcExpectedResidualOp_posSemidef hA k) ih)

/-- Trace corollary of the expected residual Loewner bound:
`∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤ (rpcExpectedResidualOp^[k] A).trace`. -/
theorem PosSemidef.integral_trace_sub_rpcFactorPMF_le_trace_iterate {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (k : ℕ) :
    ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤
      (rpcExpectedResidualOp^[k] A).trace := by
  classical
  rw [integral_trace_sub_rpcFactorPMF_eq_residual,
    integral_trace_id_eq (A.rpcResidualPMF_support_finite k), ← sub_nonneg, ← trace_sub,
    show ∫ R, R ∂(A.rpcResidualPMF k).toMeasure = ∫ p, p.2 ∂(A.rpcNStepsPMF k).toMeasure by
      rw [rpcResidualPMF_def, integral_map_of_support_finite (A.rpcNStepsPMF_support_finite k)]]
  exact (Matrix.le_iff.mp (hA.integral_rpcNStepsPMF_le_iterate k)).trace_nonneg

end ExpectedOperator

end Matrix
