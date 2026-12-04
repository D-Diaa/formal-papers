module

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Open Cones, Similarity Invariance, and Real PBH Detectability/Stabilizability

This module establishes topological openness of positive-definite symmetric cones and Hurwitz-stable
real matrices, reindexing and block upper-triangular Hurwitz invariance, and the real
Popov–Belevitch–Hautus (PBH) spectral criteria for continuous-time detectability and
stabilizability:

1. **Topological openness of positive definiteness and Hurwitz stability**:
   - `Matrix.eventually_posDef_of_isSymm` and `Matrix.isOpen_posDef_symm`: positive definiteness
     is an open condition on real symmetric matrices.
   - `Matrix.isOpen_isHurwitzStable`: Hurwitz stability is open on `Matrix n n ℝ` via continuous
     Lyapunov Gramians.
2. **Reindexing and block upper-triangular Hurwitz criteria**:
   - `Matrix.isHurwitzStable_submatrix_iff`, `Matrix.isHurwitzStable_fromBlocks_zero₂₁`,
     `Matrix.isContinuousStabilizable_reindex_iff`, and `Matrix.isContinuousDetectable_reindex_iff`.
3. **Real PBH detectability/stabilizability and output-Gramian invariance**:
   - `Matrix.isContinuousDetectable_real_iff_pbh` and
     `Matrix.isContinuousStabilizable_real_iff_pbh` proved via the Kalman observable canonical
     decomposition.
   - `Matrix.isObservable_of_transpose_mul_eq` and
     `Matrix.isContinuousDetectable_of_transpose_mul_eq`: observability and continuous detectability
     depend only on `Cᵀ * C`.

## Main declarations

- `Matrix.eventually_posDef_of_isSymm`, `Matrix.isOpen_posDef_symm`,
  `Matrix.isOpen_isHurwitzStable`.
- `Matrix.isHurwitzStable_submatrix_iff`, `Matrix.isHurwitzStable_fromBlocks_zero₂₁`,
  `Matrix.isContinuousStabilizable_reindex_iff`, `Matrix.isContinuousDetectable_reindex_iff`.
- `Matrix.isContinuousDetectable_real_iff_pbh`, `Matrix.isContinuousStabilizable_real_iff_pbh`,
  `Matrix.isObservable_of_transpose_mul_eq`, `Matrix.isContinuousDetectable_of_transpose_mul_eq`.
-/

public section

open Filter Metric Set Topology
open scoped Matrix

namespace Matrix

/-! ### 1. Open Cones and Similarity/Block Invariance -/

section PrivateConesAndPBH

private lemma exists_pos_quadratic_lower_local {m : Type*} [Fintype m]
    {R : Matrix m m ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v : m → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (R *ᵥ v) := by
  classical
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, fun v ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ m)‖ ^ 2 = v ⬝ᵥ v := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 v)).1

private lemma posDef_of_isSymm_quad_pos {m : Type*} [Fintype m]
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hquad : ∀ v : m → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (R *ᵥ v)) :
    R.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hR) fun v hv ↦ by
    simpa using hquad v hv

private lemma abs_dotProduct_mulVec_le_of_entry_bound {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) (v : m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hM : ∀ i j : m, |M i j| ≤ ε) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ (Fintype.card m : ℝ) ^ 2 * ε * (v ⬝ᵥ v) := by
  have hvi : ∀ i : m, v i ^ 2 ≤ v ⬝ᵥ v := fun i ↦ by
    simpa [dotProduct, sq] using
      Finset.single_le_sum (f := fun j ↦ v j ^ 2)
        (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  calc |v ⬝ᵥ (M *ᵥ v)| = |∑ i : m, v i * ∑ j : m, M i j * v j| := by
        simp [dotProduct, mulVec]
    _ ≤ ∑ i : m, |v i * ∑ j : m, M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : m, |v i| * |∑ j : m, M i j * v j| :=
        Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : m, |v i| * ∑ j : m, |M i j * v j| :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = ∑ i : m, ∑ j : m, |M i j| * (|v i| * |v j|) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul]; ring
    _ ≤ ∑ _i : m, ∑ _j : m, ε * (v ⬝ᵥ v) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul (hM i j) ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hε
        have h2 : 2 * (|v i| * |v j|) ≤ |v i| ^ 2 + |v j| ^ 2 := by
          simpa [mul_assoc] using two_mul_le_add_sq |v i| |v j|
        rw [sq_abs, sq_abs] at h2
        linarith [hvi i, hvi j]
    _ = (Fintype.card m : ℝ) ^ 2 * ε * (v ⬝ᵥ v) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end PrivateConesAndPBH

section OpenConesAndSimilarity

/-- **Openness of positive definiteness on symmetric matrices**: if `R : X → Matrix m m ℝ` is
continuous at `x₀`, `(R x₀).PosDef`, and `∀ x, (R x).IsSymm`, then `(R x).PosDef` holds on a
neighborhood of `x₀`. -/
theorem eventually_posDef_of_isSymm {m : Type*} [Finite m]
    {X : Type*} [TopologicalSpace X] {R : X → Matrix m m ℝ} {x₀ : X}
    (hcont : ContinuousAt R x₀) (hR₀ : (R x₀).PosDef) (hsymm : ∀ x, (R x).IsSymm) :
    ∀ᶠ x in 𝓝 x₀, (R x).PosDef := by
  cases nonempty_fintype m
  obtain ⟨μ, hμ, hquad⟩ := exists_pos_quadratic_lower_local hR₀
  let ε : ℝ := μ / ((Fintype.card m : ℝ) ^ 2 + 1)
  have hε : 0 < ε := by positivity
  have hentry : ∀ᶠ x in 𝓝 x₀, ∀ i j : m, |R x i j - R x₀ i j| < ε := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    have hij : ContinuousAt (fun x ↦ R x i j) x₀ :=
      (continuousAt_pi.mp (continuousAt_pi.mp hcont i) j)
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hij.tendsto ε hε
  filter_upwards [hentry] with x hx
  refine posDef_of_isSymm_quad_pos (hsymm x) fun v hv ↦ ?_
  have hvv : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) (Finset.single_le_sum
      (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))
  have herr : |v ⬝ᵥ ((R x - R x₀) *ᵥ v)| ≤ (Fintype.card m : ℝ) ^ 2 * ε * (v ⬝ᵥ v) :=
    abs_dotProduct_mulVec_le_of_entry_bound (R x - R x₀) v hε.le fun i j ↦ (hx i j).le
  have hsplit : v ⬝ᵥ (R x *ᵥ v) = v ⬝ᵥ (R x₀ *ᵥ v) + v ⬝ᵥ ((R x - R x₀) *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hstrict : (Fintype.card m : ℝ) ^ 2 * ε < μ := by
    dsimp [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have habs : -((Fintype.card m : ℝ) ^ 2 * ε * (v ⬝ᵥ v)) ≤ v ⬝ᵥ ((R x - R x₀) *ᵥ v) :=
    (neg_le_neg herr).trans (neg_abs_le _)
  linarith [hquad v, mul_lt_mul_of_pos_right hstrict hvv]

/-- **Openness of `PosDef` in the subtype of symmetric matrices** `{S : Matrix m m ℝ // S.IsSymm}`.
-/
theorem isOpen_posDef_symm {m : Type*} [Finite m] :
    IsOpen {S : {M : Matrix m m ℝ // M.IsSymm} | S.1.PosDef} :=
  isOpen_iff_mem_nhds.mpr fun _ hS ↦
    eventually_posDef_of_isSymm continuous_subtype_val.continuousAt hS fun T ↦ T.2

/-- **Topological openness of `Matrix.IsHurwitzStable`**: the set of Hurwitz-stable real
`n × n` matrices is open in `Matrix n n ℝ`. -/
theorem isOpen_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {M : Matrix n n ℝ | M.IsHurwitzStable} := by
  rw [isOpen_iff_mem_nhds]
  intro M₀ hM₀
  let P : Matrix n n ℝ := infiniteControllabilityGramian M₀ᵀ (1 : Matrix n n ℝ)
  have hobs : IsObservable M₀ (1 : Matrix n n ℝ) := by
    rw [isObservable_iff_forall_eq_zero]
    intro v hv
    simpa using hv 0
  have hctrl : IsControllable M₀ᵀ (1 : Matrix n n ℝ) := by
    rw [isControllable_iff_isObservable_transpose_field]
    simpa using hobs
  have hP_pos : P.PosDef := hM₀.transpose.posDef_infiniteControllabilityGramian hctrl
  have hP_symm : P.IsSymm := isSymm_infiniteControllabilityGramian M₀ᵀ 1
  have hlyap₀ : -(M₀ᵀ * P + P * M₀) = (1 : Matrix n n ℝ) := by
    have h := hM₀.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix n n ℝ)
    simp only [transpose_transpose, Matrix.mul_one, transpose_one] at h
    dsimp [P]
    rw [h, neg_neg]
  let Q : Matrix n n ℝ → Matrix n n ℝ := fun M ↦ -(Mᵀ * P + P * M)
  have hQ_cont : Continuous Q :=
    (continuous_id.matrix_transpose.mul continuous_const).add
      (continuous_const.mul continuous_id) |>.neg
  have hQ_symm : ∀ M, (Q M).IsSymm := fun M ↦ by
    rw [IsSymm, transpose_neg, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      hP_symm.eq, add_comm]
  have hQ₀_pos : (Q M₀).PosDef := by
    dsimp [Q]
    rw [hlyap₀]
    exact PosDef.one
  filter_upwards [eventually_posDef_of_isSymm hQ_cont.continuousAt hQ₀_pos hQ_symm] with M hQM
  exact isHurwitzStable_of_posDef_lyapunov hP_pos hQM

/-- **Reindexing invariance of `Matrix.IsHurwitzStable`**: conjugating `A` by a permutation/index
equivalence `e : α ≃ β` preserves Hurwitz stability. -/
theorem isHurwitzStable_submatrix_iff {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℝ) :
    (A.submatrix e.symm e.symm).IsHurwitzStable ↔ A.IsHurwitzStable := by
  simpa [Matrix.reindex_apply] using isHurwitzStable_reindex_iff e A

/-- **Block upper-triangular Hurwitz stability**: `Matrix.fromBlocks A₁ A₂ 0 A₃` is Hurwitz stable
if and only if both diagonal blocks `A₁` and `A₃` are Hurwitz stable. -/
theorem isHurwitzStable_fromBlocks_zero₂₁ {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A₁ : Matrix α α ℝ) (A₂ : Matrix α β ℝ) (A₃ : Matrix β β ℝ) :
    (Matrix.fromBlocks A₁ A₂ 0 A₃).IsHurwitzStable ↔
      A₁.IsHurwitzStable ∧ A₃.IsHurwitzStable := by
  have hmap : (Matrix.fromBlocks A₁ A₂ 0 A₃).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (A₁.map (algebraMap ℝ ℂ)) (A₂.map (algebraMap ℝ ℂ)) 0
        (A₃.map (algebraMap ℝ ℂ)) := by
    ext (i | j) (i' | j') <;> simp
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [isHurwitzStable_iff_forall_eigenvector] at h ⊢
      intro z u₁ hu₁ hAu₁
      have hne : Sum.elim u₁ (0 : β → ℂ) ≠ 0 := fun h0 ↦ hu₁ (funext fun i ↦ by
        simpa using congrFun h0 (Sum.inl i))
      have heig : ((Matrix.fromBlocks A₁ A₂ 0 A₃).map (algebraMap ℝ ℂ)) *ᵥ
          Sum.elim u₁ (0 : β → ℂ) = z • Sum.elim u₁ (0 : β → ℂ) := by
        rw [hmap, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero,
          Matrix.zero_mulVec, mulVec_zero, add_zero, hAu₁]
        ext (i | j) <;> simp
      exact h z _ hne heig
    · rw [← isHurwitzStable_transpose_iff, isHurwitzStable_iff_forall_eigenvector]
      have ht := h.transpose
      rw [fromBlocks_transpose, transpose_zero, isHurwitzStable_iff_forall_eigenvector] at ht
      have hmapT : (Matrix.fromBlocks A₁ᵀ 0 A₂ᵀ A₃ᵀ).map (algebraMap ℝ ℂ) =
          Matrix.fromBlocks (A₁ᵀ.map (algebraMap ℝ ℂ)) 0 (A₂ᵀ.map (algebraMap ℝ ℂ))
            (A₃ᵀ.map (algebraMap ℝ ℂ)) := by
        ext (i | j) (i' | j') <;> simp
      intro z u₃ hu₃ hAu₃
      have hne : Sum.elim (0 : α → ℂ) u₃ ≠ 0 := fun h0 ↦ hu₃ (funext fun j ↦ by
        simpa using congrFun h0 (Sum.inr j))
      have heig : ((Matrix.fromBlocks A₁ᵀ 0 A₂ᵀ A₃ᵀ).map (algebraMap ℝ ℂ)) *ᵥ
          Sum.elim (0 : α → ℂ) u₃ = z • Sum.elim (0 : α → ℂ) u₃ := by
        rw [hmapT, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero,
          Matrix.zero_mulVec, add_zero, mulVec_zero, zero_add, hAu₃]
        ext (i | j) <;> simp
      exact ht z _ hne heig
  · rintro ⟨hA₁, hA₃⟩
    rw [isHurwitzStable_iff_forall_eigenvector] at hA₁ hA₃ ⊢
    intro z w hw hmw
    let u₁ : α → ℂ := w ∘ Sum.inl
    let u₃ : β → ℂ := w ∘ Sum.inr
    have hw_eq : w = Sum.elim u₁ u₃ := funext fun x ↦ by rcases x with i | j <;> rfl
    rw [hw_eq, hmap, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, zero_add] at hmw
    by_cases hu₃ : u₃ = 0
    · have hu₁ : u₁ ≠ 0 := fun h0 ↦ hw (by rw [hw_eq, h0, hu₃]; ext (i | j) <;> simp)
      have h1 : (A₁.map (algebraMap ℝ ℂ)) *ᵥ u₁ = z • u₁ := funext fun i ↦ by
        have hi := congrFun hmw (Sum.inl i)
        simpa [hu₃] using hi
      exact hA₁ z u₁ hu₁ h1
    · have h3 : (A₃.map (algebraMap ℝ ℂ)) *ᵥ u₃ = z • u₃ := funext fun j ↦ by
        have hj := congrFun hmw (Sum.inr j)
        simpa using hj
      exact hA₃ z u₃ hu₃ h3

/-- **Reindexing invariance of `Matrix.IsContinuousStabilizable`**. -/
theorem isContinuousStabilizable_reindex_iff {α β m : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype m]
    (A : Matrix α α ℝ) (B : Matrix α m ℝ) (e : α ≃ β) :
    IsContinuousStabilizable (A.submatrix e.symm e.symm) (B.submatrix e.symm id) ↔
      IsContinuousStabilizable A B := by
  rw [isContinuousStabilizable_iff, isContinuousStabilizable_iff]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K.submatrix id e, ?_⟩
    have heq : A + B * (K.submatrix id e) =
        ((A.submatrix e.symm e.symm) + (B.submatrix e.symm id) * K).submatrix e e := by
      ext i j
      simp only [Matrix.add_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Equiv.symm_apply_apply]
    rw [heq]
    simpa [Equiv.symm_symm] using
      (isHurwitzStable_submatrix_iff e.symm
        ((A.submatrix e.symm e.symm) + (B.submatrix e.symm id) * K)).mpr hK
  · rintro ⟨K, hK⟩
    refine ⟨K.submatrix id e.symm, ?_⟩
    have heq : (A.submatrix e.symm e.symm) + (B.submatrix e.symm id) * (K.submatrix id e.symm) =
        (A + B * K).submatrix e.symm e.symm := by
      ext i j
      simp only [Matrix.add_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    rw [heq]
    exact (isHurwitzStable_submatrix_iff e (A + B * K)).mpr hK

/-- **Reindexing invariance of `Matrix.IsContinuousDetectable`**. -/
theorem isContinuousDetectable_reindex_iff {α β p : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype p]
    (A : Matrix α α ℝ) (C : Matrix p α ℝ) (e : α ≃ β) :
    IsContinuousDetectable (A.submatrix e.symm e.symm) (C.submatrix id e.symm) ↔
      IsContinuousDetectable A C := by
  rw [isContinuousDetectable_iff_isContinuousStabilizable_transpose,
    isContinuousDetectable_iff_isContinuousStabilizable_transpose]
  simpa only [transpose_submatrix, Equiv.symm_symm] using
    isContinuousStabilizable_reindex_iff Aᵀ Cᵀ e

end OpenConesAndSimilarity

/-! ### 2. Real PBH Detectability, Stabilizability, and Output-Gramian Invariance -/

section RealPBHCriteria

private lemma fromBlocks_zero₂₁_pow_inl {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A₁ : Matrix α α ℝ) (A₂ : Matrix α β ℝ) (A₃ : Matrix β β ℝ) (k : ℕ) (u₁ : α → ℝ) :
    ((Matrix.fromBlocks A₁ A₂ 0 A₃) ^ k) *ᵥ Sum.elim u₁ (0 : β → ℝ) =
      Sum.elim ((A₁ ^ k) *ᵥ u₁) (0 : β → ℝ) := by
  induction k generalizing u₁ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec]
    have h1 : Matrix.fromBlocks A₁ A₂ 0 A₃ *ᵥ Sum.elim u₁ (0 : β → ℝ) =
        Sum.elim (A₁ *ᵥ u₁) (0 : β → ℝ) := by
      rw [fromBlocks_mulVec]
      simp
    rw [h1, ih (A₁ *ᵥ u₁), mulVec_mulVec, ← pow_succ]

private lemma fromBlocks_zero₂₁_pow_inr_comp {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A₁ : Matrix α α ℝ) (A₂ : Matrix α β ℝ) (A₃ : Matrix β β ℝ)
    (k : ℕ) (u₁ : α → ℝ) (u₃ : β → ℝ) :
    (((Matrix.fromBlocks A₁ A₂ 0 A₃) ^ k) *ᵥ Sum.elim u₁ u₃) ∘ Sum.inr =
      (A₃ ^ k) *ᵥ u₃ := by
  induction k generalizing u₁ u₃ with
  | zero => ext j; simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec]
    have h1 : (Matrix.fromBlocks A₁ A₂ 0 A₃) *ᵥ Sum.elim u₁ u₃ =
        Sum.elim (A₁ *ᵥ u₁ + A₂ *ᵥ u₃) (A₃ *ᵥ u₃) := by
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add]
    rw [h1, ih (A₁ *ᵥ u₁ + A₂ *ᵥ u₃) (A₃ *ᵥ u₃), mulVec_mulVec, ← pow_succ]

private lemma isContinuousDetectable_real_iff_pbh_fin {m k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin k) (Fin m) ℝ) :
    IsContinuousDetectable A C ↔
      ∀ (lam : ℂ) (v : Fin m → ℂ),
        v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → 0 ≤ lam.re →
        (C.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  constructor
  · rintro ⟨L, hL⟩ lam v hv hAv hre hCv
    have hALCv : ((A + L * C).map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
      have hmap : (A + L * C).map (algebraMap ℝ ℂ) =
          A.map (algebraMap ℝ ℂ) + L.map (algebraMap ℝ ℂ) * C.map (algebraMap ℝ ℂ) := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmap, add_mulVec, ← mulVec_mulVec, hCv, mulVec_zero, add_zero, hAv]
    have hlt := (isHurwitzStable_iff_forall_eigenvector _).mp hL lam v hv hALCv
    linarith
  · intro hpbh
    let r : ℕ := observabilityRank A C
    let e : Fin (m - r) ⊕ Fin r ≃ Fin m :=
      kalmanBlockEquiv (by simpa [r] using observabilityRank_le A C)
    obtain ⟨P, A₁, A₂, A₃, C₁, hPdet, hA_eq, hC_eq⟩ := exists_kalman_observable_decomposition A C
    have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
    have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
    let M : Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) ℝ :=
      Matrix.fromBlocks A₁ A₂ 0 A₃
    let G : Matrix (Fin k) (Fin (m - r) ⊕ Fin r) ℝ := Matrix.fromCols 0 C₁
    have hA_eq' : (P * A * P⁻¹).submatrix e e = M := hA_eq
    have hC_eq' : (C * P⁻¹).submatrix id e = G := hC_eq
    have hA₁_hurw : A₁.IsHurwitzStable := by
      rw [isHurwitzStable_iff_forall_eigenvector]
      intro lam u₁ hu₁ hAu₁
      let uSum : Fin (m - r) ⊕ Fin r → ℂ := Sum.elim u₁ 0
      let w : Fin m → ℂ := uSum ∘ e.symm
      let v : Fin m → ℂ := (P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ w
      have hw : w ≠ 0 := fun h0 ↦ hu₁ (funext fun i ↦ by
        simpa [w, uSum] using congrFun h0 (e (Sum.inl i)))
      have hPPinvℂ : (P * P⁻¹).map (algebraMap ℝ ℂ) = 1 := by
        rw [hPPinv]
        ext i j
        simp [Matrix.one_apply, apply_ite]
      have hv : v ≠ 0 := fun h0 ↦ hw <| by
        calc w = (1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ w := (one_mulVec w).symm
          _ = ((P * P⁻¹).map (algebraMap ℝ ℂ)) *ᵥ w := by rw [hPPinvℂ]
          _ = (P.map (algebraMap ℝ ℂ)) *ᵥ v := by
              rw [Matrix.map_mul, ← mulVec_mulVec]
          _ = 0 := by rw [h0, mulVec_zero]
      have hM_eig : (M.map (algebraMap ℝ ℂ)) *ᵥ uSum = lam • uSum := by
        have hMmap : M.map (algebraMap ℝ ℂ) =
            Matrix.fromBlocks (A₁.map (algebraMap ℝ ℂ)) (A₂.map (algebraMap ℝ ℂ)) 0
              (A₃.map (algebraMap ℝ ℂ)) := by
          ext (i | j) (i' | j') <;> simp [M]
        rw [hMmap]
        dsimp [uSum]
        rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero,
          Matrix.zero_mulVec, mulVec_zero, add_zero]
        have hAu₁' : A₁.map Complex.ofReal *ᵥ u₁ = lam • u₁ := by simpa using hAu₁
        rw [hAu₁']
        ext (i | j) <;> simp
      have hG_zero : (G.map (algebraMap ℝ ℂ)) *ᵥ uSum = 0 := by
        have hGmap : G.map (algebraMap ℝ ℂ) = Matrix.fromCols 0 (C₁.map (algebraMap ℝ ℂ)) := by
          ext i (j | l) <;> simp [G]
        rw [hGmap]
        dsimp [uSum]
        rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, mulVec_zero,
          add_zero]
      have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
        have h1 : ((P * A * P⁻¹).map (algebraMap ℝ ℂ)) *ᵥ w = lam • w := by
          ext b
          have hb := congrFun hM_eig (e.symm b)
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← hA_eq',
            Matrix.submatrix_apply, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, w,
            Function.comp_apply] at hb ⊢
          calc ∑ a : Fin m, (algebraMap ℝ ℂ) ((P * A * P⁻¹) b a) * uSum (e.symm a)
              = ∑ x, (algebraMap ℝ ℂ) ((P * A * P⁻¹) b (e x)) * uSum (e.symm (e x)) :=
                  (Equiv.sum_comp e (fun a ↦
                    (algebraMap ℝ ℂ) ((P * A * P⁻¹) b a) * uSum (e.symm a))).symm
            _ = ∑ x, (algebraMap ℝ ℂ) ((P * A * P⁻¹) b (e x)) * uSum x := by
                  simp only [Equiv.symm_apply_apply]
            _ = lam * uSum (e.symm b) := hb
        have hPinvPℂ : (P⁻¹ * P).map (algebraMap ℝ ℂ) = 1 := by
          rw [hPinvP]
          ext i j
          simp [Matrix.one_apply, apply_ite]
        calc (A.map (algebraMap ℝ ℂ)) *ᵥ v
            = (1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) :=
                (one_mulVec _).symm
          _ = (P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ
                (((P * A * P⁻¹).map (algebraMap ℝ ℂ)) *ᵥ w) := by
                rw [← hPinvPℂ, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
                simp only [mulVec_mulVec, Matrix.mul_assoc, v]
          _ = (P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ (lam • w) := by rw [h1]
          _ = lam • v := by rw [mulVec_smul]
      have hCv : (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
        have h1 : ((C * P⁻¹).map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
          ext l
          have hl := congrFun hG_zero l
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← hC_eq',
            Matrix.submatrix_apply, id_eq, Pi.zero_apply, w, Function.comp_apply] at hl ⊢
          calc ∑ a : Fin m, (algebraMap ℝ ℂ) ((C * P⁻¹) l a) * uSum (e.symm a)
              = ∑ x, (algebraMap ℝ ℂ) ((C * P⁻¹) l (e x)) * uSum (e.symm (e x)) :=
                  (Equiv.sum_comp e (fun a ↦
                    (algebraMap ℝ ℂ) ((C * P⁻¹) l a) * uSum (e.symm a))).symm
            _ = ∑ x, (algebraMap ℝ ℂ) ((C * P⁻¹) l (e x)) * uSum x := by
                  simp only [Equiv.symm_apply_apply]
            _ = 0 := hl
        calc (C.map (algebraMap ℝ ℂ)) *ᵥ v
            = ((C * P⁻¹).map (algebraMap ℝ ℂ)) *ᵥ w := by
                rw [Matrix.map_mul, ← mulVec_mulVec]
          _ = 0 := h1
      by_contra! hnonneg
      exact hpbh lam v hv hAv hnonneg hCv
    have hA₃_obs : IsObservable A₃ C₁ := by
      have hpow_conj : ∀ t : ℕ, (P * A * P⁻¹) ^ t = P * A ^ t * P⁻¹ := fun t ↦ by
        induction t with
        | zero => simp [hPPinv]
        | succ t ih =>
          rw [pow_succ, ih, pow_succ]
          calc P * A ^ t * P⁻¹ * (P * A * P⁻¹)
              = P * A ^ t * (P⁻¹ * P) * A * P⁻¹ := by simp only [Matrix.mul_assoc]
            _ = P * (A ^ t * A) * P⁻¹ := by
                rw [hPinvP, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
      have hGM_eq : ∀ t : ℕ, ∀ u : Fin (m - r) ⊕ Fin r → ℝ,
          (G * M ^ t) *ᵥ u = (C * A ^ t) *ᵥ (P⁻¹ *ᵥ (u ∘ e.symm)) := fun t u ↦ by
        have hMpow : M ^ t = ((P * A * P⁻¹) ^ t).submatrix e e := by
          rw [← hA_eq']
          clear hA₁_hurw hA_eq hC_eq hA_eq' hC_eq'
          induction t with
          | zero =>
            ext i j
            simp [Matrix.one_apply]
          | succ t ih =>
            rw [pow_succ, pow_succ, ih]
            ext i j
            rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
            simp only [Matrix.submatrix_apply]
            exact Equiv.sum_comp e (fun x ↦ ((P * A * P⁻¹) ^ t) (e i) x *
              (P * A * P⁻¹) x (e j))
        have hGM : G * M ^ t = (C * A ^ t * P⁻¹).submatrix id e := by
          rw [← hC_eq', hMpow, hpow_conj]
          have hprod : (C * P⁻¹).submatrix id e * ((P * A ^ t * P⁻¹).submatrix e e) =
              ((C * P⁻¹) * (P * A ^ t * P⁻¹)).submatrix id e := by
            ext i j
            rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
            simp only [Matrix.submatrix_apply, id_eq]
            exact Equiv.sum_comp e (fun x ↦ (C * P⁻¹) i x * (P * A ^ t * P⁻¹) x (e j))
          rw [hprod]
          congr 1
          calc (C * P⁻¹) * (P * A ^ t * P⁻¹)
              = C * (P⁻¹ * P) * A ^ t * P⁻¹ := by simp only [Matrix.mul_assoc]
            _ = C * A ^ t * P⁻¹ := by rw [hPinvP, Matrix.mul_one]
        have hsub_mulVec : ((C * A ^ t * P⁻¹).submatrix id e) *ᵥ u =
            (C * A ^ t * P⁻¹) *ᵥ (u ∘ e.symm) := by
          ext l
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
          calc ∑ i : Fin (m - r) ⊕ Fin r, (C * A ^ t * P⁻¹) l (e i) * u i
              = ∑ i, (C * A ^ t * P⁻¹) l (e i) * u (e.symm (e i)) := by
                  simp only [Equiv.symm_apply_apply]
            _ = ∑ x, (C * A ^ t * P⁻¹) l x * u (e.symm x) :=
                  Equiv.sum_comp e (fun a ↦ (C * A ^ t * P⁻¹) l a * u (e.symm a))
        rw [hGM, hsub_mulVec, ← mulVec_mulVec]
      let φ : unobservableSubmodule M G →ₗ[ℝ] unobservableSubmodule A C :=
        { toFun := fun u ↦ ⟨P⁻¹ *ᵥ (u.1 ∘ e.symm), by
            rw [mem_unobservableSubmodule_iff]
            intro t
            rw [← hGM_eq t u.1]
            exact (mem_unobservableSubmodule_iff.mp u.2) t⟩
          map_add' := fun u₁ u₂ ↦ Subtype.ext <| by
            change P⁻¹ *ᵥ (u₁.1 ∘ e.symm + u₂.1 ∘ e.symm) =
              P⁻¹ *ᵥ (u₁.1 ∘ e.symm) + P⁻¹ *ᵥ (u₂.1 ∘ e.symm)
            exact mulVec_add P⁻¹ (u₁.1 ∘ e.symm) (u₂.1 ∘ e.symm)
          map_smul' := fun c u ↦ Subtype.ext <| by
            change P⁻¹ *ᵥ (c • (u.1 ∘ e.symm)) = c • (P⁻¹ *ᵥ (u.1 ∘ e.symm))
            exact mulVec_smul P⁻¹ c (u.1 ∘ e.symm) }
      have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ Subtype.ext <| by
        have hval : P⁻¹ *ᵥ (u₁.1 ∘ e.symm) = P⁻¹ *ᵥ (u₂.1 ∘ e.symm) := congrArg Subtype.val h
        have hPval : P *ᵥ (P⁻¹ *ᵥ (u₁.1 ∘ e.symm)) = P *ᵥ (P⁻¹ *ᵥ (u₂.1 ∘ e.symm)) :=
          congrArg (P *ᵥ ·) hval
        rw [mulVec_mulVec, mulVec_mulVec, hPPinv, one_mulVec, one_mulVec] at hPval
        ext x
        simpa using congrFun hPval (e x)
      have hfin_le : Module.finrank ℝ (unobservableSubmodule M G) ≤ m - r := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hφ_inj
        have h2 : Module.finrank ℝ (unobservableSubmodule A C) = m - r := by
          simpa [r] using finrank_unobservableSubmodule_eq_sub A C
        omega
      let inlLM : (Fin (m - r) → ℝ) →ₗ[ℝ] (Fin (m - r) ⊕ Fin r → ℝ) :=
        { toFun := fun u₁ ↦ Sum.elim u₁ 0
          map_add' := fun u v ↦ by ext (i | j) <;> simp
          map_smul' := fun c u ↦ by ext (i | j) <;> simp }
      have hinl_le : LinearMap.range inlLM ≤ unobservableSubmodule M G := by
        rintro _ ⟨u₁, rfl⟩
        rw [mem_unobservableSubmodule_iff]
        intro t
        rw [← mulVec_mulVec]
        change G *ᵥ ((M ^ t) *ᵥ Sum.elim u₁ (0 : Fin r → ℝ)) = 0
        rw [fromBlocks_zero₂₁_pow_inl A₁ A₂ A₃ t u₁,
          fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, mulVec_zero,
          add_zero]
      have hinl_inj : Function.Injective inlLM := fun u v h ↦ funext fun i ↦ by
        simpa [inlLM] using congrFun h (Sum.inl i)
      have hinl_fin : Module.finrank ℝ (LinearMap.range inlLM) = m - r := by
        rw [LinearMap.finrank_range_of_inj hinl_inj, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin]
      have hrange_eq : LinearMap.range inlLM = unobservableSubmodule M G :=
        Submodule.eq_of_le_of_finrank_le hinl_le (by omega)
      rw [isObservable_iff, eq_bot_iff]
      intro u₃ hu₃
      have hmem : Sum.elim (0 : Fin (m - r) → ℝ) u₃ ∈ unobservableSubmodule M G := by
        rw [mem_unobservableSubmodule_iff]
        intro t
        rw [← mulVec_mulVec]
        let z := (M ^ t) *ᵥ Sum.elim (0 : Fin (m - r) → ℝ) u₃
        have hz_eq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) :=
          funext fun x ↦ by rcases x with i | j <;> rfl
        have hzinr : z ∘ Sum.inr = (A₃ ^ t) *ᵥ u₃ :=
          fromBlocks_zero₂₁_pow_inr_comp A₁ A₂ A₃ t 0 u₃
        change G *ᵥ z = 0
        rw [hz_eq, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
          Matrix.zero_mulVec, zero_add, hzinr, mulVec_mulVec]
        exact (mem_unobservableSubmodule_iff.mp hu₃) t
      rw [← hrange_eq] at hmem
      obtain ⟨u₁, hu₁⟩ := hmem
      ext j
      simpa [inlLM] using (congrFun hu₁ (Sum.inr j)).symm
    obtain ⟨L₃, hL₃⟩ := isContinuousDetectable_iff.mp hA₃_obs.isContinuousDetectable
    let Lsum : Matrix (Fin (m - r) ⊕ Fin r) (Fin k) ℝ := Matrix.fromRows 0 L₃
    let L : Matrix (Fin m) (Fin k) ℝ := P⁻¹ * (Lsum.submatrix e.symm id)
    refine ⟨L, ?_⟩
    have hconj : P * (A + L * C) * P⁻¹ = (P * A * P⁻¹) + (P * L) * (C * P⁻¹) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    have hPL : P * L = Lsum.submatrix e.symm id := by
      dsimp [L]
      rw [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    have hsub : (P * (A + L * C) * P⁻¹).submatrix e e =
        Matrix.fromBlocks A₁ A₂ 0 (A₃ + L₃ * C₁) := by
      rw [hconj, hPL]
      have hadd : ((P * A * P⁻¹) + (Lsum.submatrix e.symm id) * (C * P⁻¹)).submatrix e e =
          (P * A * P⁻¹).submatrix e e +
            ((Lsum.submatrix e.symm id) * (C * P⁻¹)).submatrix e e := rfl
      rw [hadd, hA_eq']
      have hmul : ((Lsum.submatrix e.symm id) * (C * P⁻¹)).submatrix e e = Lsum * G := by
        rw [← hC_eq']
        ext i j
        rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
      rw [hmul]
      dsimp [M, Lsum, G]
      rw [fromRows_mul_fromCols]
      simp only [Matrix.zero_mul, Matrix.mul_zero, fromBlocks_add, add_zero]
    have hblock_hurw : (Matrix.fromBlocks A₁ A₂ 0 (A₃ + L₃ * C₁)).IsHurwitzStable :=
      (isHurwitzStable_fromBlocks_zero₂₁ A₁ A₂ (A₃ + L₃ * C₁)).mpr ⟨hA₁_hurw, hL₃⟩
    have hconj_hurw : (P * (A + L * C) * P⁻¹).IsHurwitzStable := by
      have h1 : ((P * (A + L * C) * P⁻¹).submatrix e.symm.symm e.symm.symm).IsHurwitzStable := by
        simpa [hsub] using hblock_hurw
      exact (isHurwitzStable_submatrix_iff e.symm (P * (A + L * C) * P⁻¹)).mp h1
    have hPinv_det : P⁻¹.det ≠ 0 := by
      have hdet_mul : P⁻¹.det * P.det = 1 := by
        rw [← Matrix.det_mul, hPinvP, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one hdet_mul
    have hPinv_inv : (P⁻¹)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hPdet
    have hrew : P * (A + L * C) * P⁻¹ = (P⁻¹)⁻¹ * (A + L * C) * P⁻¹ := by
      rw [hPinv_inv]
    rw [hrew] at hconj_hurw
    exact (Matrix.isHurwitzStable_conj_iff hPinv_det).mp hconj_hurw

/-- **Real Popov–Belevitch–Hautus (PBH) detectability criterion**: for real matrices `A` and `C`,
`(A, C)` is continuously detectable if and only if every complex right eigenvector `v ≠ 0` of
`A.map (algebraMap ℝ ℂ)` with eigenvalue `lam` satisfying `0 ≤ lam.re` obeys
`(C.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0`. -/
theorem isContinuousDetectable_real_iff_pbh {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsContinuousDetectable A C ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → 0 ≤ lam.re →
        (C.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let ep : Fin (Fintype.card p) ≃ p := (Fintype.equivFin p).symm
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := A.submatrix en en
  let C' : Matrix (Fin (Fintype.card p)) (Fin (Fintype.card n)) ℝ := C.submatrix ep en
  have hdet_iff : IsContinuousDetectable A C ↔ IsContinuousDetectable A' C' := by
    have h1 : IsContinuousDetectable A C ↔
        IsContinuousDetectable (A.submatrix en.symm.symm en.symm.symm)
          (C.submatrix id en.symm.symm) :=
      (isContinuousDetectable_reindex_iff A C en.symm).symm
    simp only [Equiv.symm_symm] at h1
    rw [h1, isContinuousDetectable_iff, isContinuousDetectable_iff]
    constructor
    · rintro ⟨L, hL⟩
      refine ⟨L.submatrix id ep, ?_⟩
      have heq : A' + L.submatrix id ep * C' = A' + L * C.submatrix id en := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, C']
        congr 1
        exact Equiv.sum_comp ep (fun b ↦ L i b * C b (en j))
      rwa [heq]
    · rintro ⟨L', hL'⟩
      refine ⟨L'.submatrix id ep.symm, ?_⟩
      have heq : A' + L'.submatrix id ep.symm * C.submatrix id en = A' + L' * C' := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, C']
        congr 1
        refine (Equiv.sum_comp ep (fun b ↦ L' i (ep.symm b) * C b (en j))).symm.trans ?_
        exact Finset.sum_congr rfl fun b _ ↦ by simp
      rwa [heq]
  rw [hdet_iff, isContinuousDetectable_real_iff_pbh_fin A' C']
  constructor
  · intro h lam v hv hAv hre hCv
    let w : Fin (Fintype.card n) → ℂ := v ∘ en
    have hw : w ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by simpa [w] using congrFun h0 (en.symm i))
    have hAw : (A'.map (algebraMap ℝ ℂ)) *ᵥ w = lam • w := by
      ext i
      have hi := congrFun hAv (en i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, A', w,
        Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [Equiv.sum_comp en (fun j ↦ (algebraMap ℝ ℂ) (A (en i) j) * v j)]
      exact hi
    have hCw : (C'.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
      ext i
      have hi := congrFun hCv (ep i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, C', w,
        Function.comp_apply, Pi.zero_apply] at hi ⊢
      rw [Equiv.sum_comp en (fun j ↦ (algebraMap ℝ ℂ) (C (ep i) j) * v j)]
      exact hi
    exact h lam w hw hAw hre hCw
  · intro h lam w hw hAw hre hCw
    let v : n → ℂ := w ∘ en.symm
    have hv : v ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by simpa [v] using congrFun h0 (en i))
    have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
      ext j
      have hj := congrFun hAw (en.symm j)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, A', Pi.smul_apply, smul_eq_mul] at hj ⊢
      change ∑ i, (algebraMap ℝ ℂ) (A j i) * v i = lam * v j
      rw [← Equiv.sum_comp en (fun i ↦ (algebraMap ℝ ℂ) (A j i) * v i)]
      simpa [v] using hj
    have hCv : (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
      ext l
      have hl := congrFun hCw (ep.symm l)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, C', Pi.zero_apply] at hl ⊢
      change ∑ i, (algebraMap ℝ ℂ) (C l i) * v i = 0
      rw [← Equiv.sum_comp en (fun i ↦ (algebraMap ℝ ℂ) (C l i) * v i)]
      simpa [v] using hl
    exact h lam v hv hAv hre hCv

/-- **Real Popov–Belevitch–Hautus (PBH) stabilizability criterion**: for real matrices `A` and
`B`, `(A, B)` is continuously stabilizable if and only if every complex left eigenvector `v ≠ 0`
(i.e. right eigenvector of `Aᵀ.map (algebraMap ℝ ℂ)`) with eigenvalue `lam` satisfying `0 ≤ lam.re`
obeys `(Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0`. -/
theorem isContinuousStabilizable_real_iff_pbh {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsContinuousStabilizable A B ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        v ≠ 0 → (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → 0 ≤ lam.re →
        (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  rw [isContinuousStabilizable_iff_isContinuousDetectable_transpose,
    isContinuousDetectable_real_iff_pbh]

private lemma re_star_dotProduct_transpose_mul_self_local {n p : Type*} [Fintype n] [Fintype p]
    (C : Matrix p n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ (((Cᵀ * C).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      ∑ a : p, Complex.normSq (((C.map (algebraMap ℝ ℂ)) *ᵥ z) a) := by
  let Cℂ : Matrix p n ℂ := C.map (algebraMap ℝ ℂ)
  have hmap : (Cᵀ * C).map (algebraMap ℝ ℂ) = Cℂᴴ * Cℂ := by
    ext i j
    simp [Cℂ, Matrix.mul_apply]
  rw [hmap, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma mulVec_eq_zero_iff_sum_normSq {q n : Type*} [Fintype q] [Fintype n]
    (M : Matrix q n ℂ) (v : n → ℂ) :
    M *ᵥ v = 0 ↔ ∑ a : q, Complex.normSq ((M *ᵥ v) a) = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Complex.normSq_nonneg ((M *ᵥ v) a))]
  simp only [Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero]
  exact ⟨fun h a ↦ congrFun h a, fun h ↦ funext h⟩

private lemma mulVec_map_eq_zero_iff_of_transpose_mul_eq {n p₁ p₂ : Type*}
    [Fintype n] [Fintype p₁] [Fintype p₂]
    {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ} (hC : C₁ᵀ * C₁ = C₂ᵀ * C₂) (v : n → ℂ) :
    (C₁.map (algebraMap ℝ ℂ)) *ᵥ v = 0 ↔ (C₂.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
  have hnorm : ∑ a : p₁, Complex.normSq (((C₁.map (algebraMap ℝ ℂ)) *ᵥ v) a) =
      ∑ a : p₂, Complex.normSq (((C₂.map (algebraMap ℝ ℂ)) *ᵥ v) a) := by
    rw [← re_star_dotProduct_transpose_mul_self_local C₁ v, hC,
      re_star_dotProduct_transpose_mul_self_local C₂ v]
  rw [mulVec_eq_zero_iff_sum_normSq (C₁.map (algebraMap ℝ ℂ)) v,
    mulVec_eq_zero_iff_sum_normSq (C₂.map (algebraMap ℝ ℂ)) v, hnorm]

/-- **Output-Gramian invariance of observability**: if `C₁ᵀ * C₁ = C₂ᵀ * C₂`, then
`IsObservable A C₁ ↔ IsObservable A C₂`. -/
theorem isObservable_of_transpose_mul_eq {n p₁ p₂ : Type*}
    [Fintype n] [DecidableEq n] [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ}
    (hC : C₁ᵀ * C₁ = C₂ᵀ * C₂) :
    IsObservable A C₁ ↔ IsObservable A C₂ := by
  rw [isObservable_real_iff_pbh, isObservable_real_iff_pbh]
  refine forall₄_congr fun lam v _ _ ↦ not_congr (mulVec_map_eq_zero_iff_of_transpose_mul_eq hC v)

/-- **Output-Gramian invariance of continuous detectability**: if `C₁ᵀ * C₁ = C₂ᵀ * C₂`, then
`IsContinuousDetectable A C₁ ↔ IsContinuousDetectable A C₂`. -/
theorem isContinuousDetectable_of_transpose_mul_eq {n p₁ p₂ : Type*}
    [Fintype n] [DecidableEq n] [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ}
    (hC : C₁ᵀ * C₁ = C₂ᵀ * C₂) :
    IsContinuousDetectable A C₁ ↔ IsContinuousDetectable A C₂ := by
  rw [isContinuousDetectable_real_iff_pbh, isContinuousDetectable_real_iff_pbh]
  refine forall₅_congr fun lam v _ _ _ ↦
    not_congr (mulVec_map_eq_zero_iff_of_transpose_mul_eq hC v)

end RealPBHCriteria

end Matrix
