module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic

/-!
# SPN-Decomposable Matrix Cones and Exact Conic Duality

Foundations of symmetric matrices decomposable as a sum of a positive semidefinite matrix and a
symmetric entrywise nonnegative matrix ($\mathcal{SPN}_\iota = \mathcal{PSD}_\iota +
\mathcal{NN}_\iota$, `Matrix.IsSPNDecomposable`), built on `Matrix.PosSemidef`,
`Matrix.IsEntrywiseNonneg`, and `Matrix.IsCopositive`:

1. **SPN-decomposable matrices**: `Matrix.IsSPNDecomposable`, closure under `0`, `+`, nonnegative
   scaling, entrywise nonnegative congruence, principal submatrices, and nonnegative diagonal
   scaling, together with inclusion in `Matrix.IsCopositive`.
2. **Closedness and Frobenius trace duality**: sequential closedness of
   `Matrix.IsSPNDecomposable` in `Matrix.SymmFrobenius`, trace pairing nonnegativity against
   positive semidefinite entrywise nonnegative matrices, exact conic bipolar characterization
   `Matrix.IsSymm.isSPNDecomposable_iff_forall_posSemidef_isEntrywiseNonneg_trace_nonneg`, and the
   conditional coincidence criterion
   `Matrix.isSPNDecomposable_of_isCopositive_of_forall_sum_vecMulVec`.
3. **Dimension-two witnesses**: concrete `Fin 2` witnesses separating `PosSemidef`,
   `IsEntrywiseNonneg`, `IsSPNDecomposable`, and `IsCopositive`.

## Main declarations

- `Matrix.IsSPNDecomposable`, `Matrix.isSPNDecomposable_def`, `Matrix.isSPNDecomposable_iff`.
- `Matrix.isSPNDecomposable_zero`, `Matrix.IsSPNDecomposable.add`, `Matrix.IsSPNDecomposable.smul`,
  `Matrix.PosSemidef.isSPNDecomposable`, `Matrix.IsSymm.isSPNDecomposable_of_isEntrywiseNonneg`,
  `Matrix.isSPNDecomposable_vecMulVec`, `Matrix.IsSPNDecomposable.isSymm`,
  `Matrix.IsSPNDecomposable.isCopositive`, `Matrix.IsSPNDecomposable.diag_nonneg`,
  `Matrix.IsSPNDecomposable.congr_nonneg`, `Matrix.IsSPNDecomposable.submatrix`,
  `Matrix.IsSPNDecomposable.congr_diagonal`.
- `Matrix.isClosed_setOf_isSPNDecomposable`, `Matrix.IsSPNDecomposable.trace_mul_nonneg`,
  `Matrix.IsSymm.isSPNDecomposable_iff_forall_posSemidef_isEntrywiseNonneg_trace_nonneg`,
  `Matrix.isSPNDecomposable_of_isCopositive_of_forall_sum_vecMulVec`.
- `Matrix.exists_isEntrywiseNonneg_not_posSemidef_fin_two`,
  `Matrix.exists_posSemidef_not_isEntrywiseNonneg_fin_two`,
  `Matrix.exists_isSymm_not_isCopositive_fin_two`.
-/

public section

open Filter Set Topology

namespace Matrix

/-! ### Core definition and closure API for SPN-decomposable matrices -/

section CoreAndClosure

/-- A real square matrix `C` is *SPN-decomposable* (`PSD + NN`) if `C = P + N` for a positive
semidefinite matrix `P` and a symmetric entrywise nonnegative matrix `N`. -/
@[expose] def IsSPNDecomposable {ι : Type*} (C : Matrix ι ι ℝ) : Prop :=
  ∃ P N : Matrix ι ι ℝ, P.PosSemidef ∧ N.IsSymm ∧ N.IsEntrywiseNonneg ∧ C = P + N

/-- Definitional equality for `Matrix.IsSPNDecomposable`. -/
lemma isSPNDecomposable_def {ι : Type*} (C : Matrix ι ι ℝ) :
    C.IsSPNDecomposable =
      (∃ P N : Matrix ι ι ℝ, P.PosSemidef ∧ N.IsSymm ∧ N.IsEntrywiseNonneg ∧ C = P + N) := rfl

/-- Characterization of `Matrix.IsSPNDecomposable` as a decomposition `P + N` with `P` positive
semidefinite and `N` symmetric and entrywise nonnegative. -/
@[simp, grind =] lemma isSPNDecomposable_iff {ι : Type*} {C : Matrix ι ι ℝ} :
    C.IsSPNDecomposable ↔
      ∃ P N : Matrix ι ι ℝ, P.PosSemidef ∧ N.IsSymm ∧ N.IsEntrywiseNonneg ∧ C = P + N := .rfl

private lemma posSemidef_vecMulVec_self_real {ι : Type*} (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec v v i j * xj) =
        (x.sum fun i xi ↦ xi * v i) ^ 2 := by
      rw [sq, Finsupp.sum_mul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp [Matrix.vecMulVec_apply]
      ring
    rw [hsum]
    exact sq_nonneg _

private lemma isEntrywiseNonneg_congr_nonneg {ι κ : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {M : Matrix ι κ ℝ} (hM : M.IsEntrywiseNonneg) :
    (Mᵀ * A * M).IsEntrywiseNonneg :=
  (hM.transpose.mul hA).mul hM

private lemma isEntrywiseNonneg_submatrix {m n m' n' : Type*} {A : Matrix m n ℝ}
    (hA : A.IsEntrywiseNonneg) (e : m' → m) (f : n' → n) :
    (A.submatrix e f).IsEntrywiseNonneg :=
  fun i j ↦ hA (e i) (f j)

/-- The zero matrix is SPN-decomposable. -/
theorem isSPNDecomposable_zero {ι : Type*} : (0 : Matrix ι ι ℝ).IsSPNDecomposable :=
  ⟨0, 0, Matrix.PosSemidef.zero, Matrix.isSymm_zero, isEntrywiseNonneg_zero, (add_zero 0).symm⟩

/-- Sum of two SPN-decomposable matrices is SPN-decomposable. -/
theorem IsSPNDecomposable.add {ι : Type*} {C₁ C₂ : Matrix ι ι ℝ}
    (h₁ : C₁.IsSPNDecomposable) (h₂ : C₂.IsSPNDecomposable) : (C₁ + C₂).IsSPNDecomposable := by
  obtain ⟨P₁, N₁, hP₁, hN₁s, hN₁n, rfl⟩ := h₁
  obtain ⟨P₂, N₂, hP₂, hN₂s, hN₂n, rfl⟩ := h₂
  refine ⟨P₁ + P₂, N₁ + N₂, hP₁.add hP₂, hN₁s.add hN₂s, hN₁n.add hN₂n, ?_⟩
  abel

/-- Nonnegative scalar multiple of an SPN-decomposable matrix is SPN-decomposable. -/
theorem IsSPNDecomposable.smul {ι : Type*} {C : Matrix ι ι ℝ}
    (hC : C.IsSPNDecomposable) {c : ℝ} (hc : 0 ≤ c) : (c • C).IsSPNDecomposable := by
  obtain ⟨P, N, hP, hNs, hNn, rfl⟩ := hC
  exact ⟨c • P, c • N, hP.smul hc, hNs.smul c, IsEntrywiseNonneg.smul hc hNn, smul_add c P N⟩

/-- Every positive semidefinite real matrix is SPN-decomposable. -/
theorem PosSemidef.isSPNDecomposable {ι : Type*} {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    P.IsSPNDecomposable :=
  ⟨P, 0, hP, Matrix.isSymm_zero, isEntrywiseNonneg_zero, (add_zero P).symm⟩

/-- Every symmetric entrywise nonnegative matrix is SPN-decomposable. -/
theorem IsSymm.isSPNDecomposable_of_isEntrywiseNonneg {ι : Type*} {N : Matrix ι ι ℝ}
    (hNs : N.IsSymm) (hNn : N.IsEntrywiseNonneg) : N.IsSPNDecomposable :=
  ⟨0, N, Matrix.PosSemidef.zero, hNs, hNn, (zero_add N).symm⟩

/-- Every rank-one outer product `v vᵀ` is SPN-decomposable. -/
theorem isSPNDecomposable_vecMulVec {ι : Type*} (v : ι → ℝ) :
    (Matrix.vecMulVec v v).IsSPNDecomposable :=
  PosSemidef.isSPNDecomposable (posSemidef_vecMulVec_self_real v)

/-- Every SPN-decomposable matrix is symmetric. -/
theorem IsSPNDecomposable.isSymm {ι : Type*} {C : Matrix ι ι ℝ}
    (hC : C.IsSPNDecomposable) : C.IsSymm := by
  obtain ⟨P, N, hP, hNs, -, rfl⟩ := hC
  exact (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian).add hNs

/-- Every SPN-decomposable matrix is copositive ($\mathcal{SPN} \subseteq \mathcal{COP}$). -/
theorem IsSPNDecomposable.isCopositive {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : C.IsSPNDecomposable) : C.IsCopositive := by
  obtain ⟨P, N, hP, -, hNn, rfl⟩ := hC
  intro x hx
  rw [Matrix.add_mulVec, dotProduct_add]
  have hP_nonneg : 0 ≤ dotProduct x (P *ᵥ x) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x
  have hN_nonneg : 0 ≤ dotProduct x (N *ᵥ x) :=
    PaperLib.Matrix.isCopositive_of_nonneg_entries (fun i j ↦ hNn i j) x hx
  exact add_nonneg hP_nonneg hN_nonneg

/-- Diagonal entries of an SPN-decomposable matrix are nonnegative. -/
theorem IsSPNDecomposable.diag_nonneg {ι : Type*} {C : Matrix ι ι ℝ}
    (hC : C.IsSPNDecomposable) (i : ι) : 0 ≤ C i i := by
  obtain ⟨P, N, hP, -, hNn, rfl⟩ := hC
  exact add_nonneg hP.diag_nonneg (hNn i i)

/-- Congruence by an entrywise nonnegative matrix preserves SPN-decomposability. -/
theorem IsSPNDecomposable.congr_nonneg {ι κ : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : C.IsSPNDecomposable) {M : Matrix ι κ ℝ} (hM : M.IsEntrywiseNonneg) :
    (Mᵀ * C * M).IsSPNDecomposable := by
  obtain ⟨P, N, hP, hNs, hNn, rfl⟩ := hC
  have hPM : (Mᵀ * P * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same M
  have hNMs : (Mᵀ * N * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hNs,
      Matrix.mul_assoc]
  refine ⟨Mᵀ * P * M, Mᵀ * N * M, hPM, hNMs, isEntrywiseNonneg_congr_nonneg hNn hM, ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul]

/-- Principal submatrix extraction preserves SPN-decomposability. -/
theorem IsSPNDecomposable.submatrix {ι κ : Type*} {C : Matrix ι ι ℝ}
    (hC : C.IsSPNDecomposable) (e : κ → ι) : (C.submatrix e e).IsSPNDecomposable := by
  obtain ⟨P, N, hP, hNs, hNn, rfl⟩ := hC
  exact ⟨P.submatrix e e, N.submatrix e e, hP.submatrix e, hNs.submatrix e,
    isEntrywiseNonneg_submatrix hNn e e, rfl⟩

/-- Diagonal congruence by a nonnegative vector preserves SPN-decomposability. -/
theorem IsSPNDecomposable.congr_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsSPNDecomposable) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d * C * Matrix.diagonal d).IsSPNDecomposable := by
  simpa only [Matrix.diagonal_transpose] using hC.congr_nonneg (IsEntrywiseNonneg.diagonal hd)

end CoreAndClosure

/-! ### Trace duality, closedness, and bipolar characterization -/

section ClosednessAndDuality

private lemma trace_mul_vecMulVec_aux {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) (v : ι → ℝ) :
    (C * Matrix.vecMulVec v v).trace = dotProduct v (C *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma trace_mul_nonneg_of_isEntrywiseNonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    0 ≤ (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k i)

/-- Trace pairing of an SPN-decomposable matrix with any positive semidefinite, entrywise
nonnegative matrix is nonnegative. -/
theorem IsSPNDecomposable.trace_mul_nonneg {ι : Type*} [Fintype ι] {C X : Matrix ι ι ℝ}
    (hC : C.IsSPNDecomposable) (hX : X.PosSemidef) (hXnn : X.IsEntrywiseNonneg) :
    0 ≤ (C * X).trace := by
  obtain ⟨P, N, hP, -, hNn, rfl⟩ := hC
  rw [Matrix.add_mul, Matrix.trace_add]
  exact add_nonneg (hP.trace_mul_nonneg hX) (trace_mul_nonneg_of_isEntrywiseNonneg hNn hXnn)

private lemma posSemidef_abs_apply_le_half_diag_aux {ι : Type*} {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (i j : ι) : |P i j| ≤ (P i i + P j j) / 2 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := P.submatrix ![i, j] ![i, j]
  have hQ : Q.PosSemidef := hP.submatrix ![i, j]
  have hsymm : P j i = P i j := by
    have h := congrFun (congrFun hP.isHermitian i) j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have hpos := hQ.dotProduct_mulVec_nonneg ![1, 1]
  have hneg := hQ.dotProduct_mulVec_nonneg ![1, -1]
  simp only [Q, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at hpos hneg
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The set of SPN-decomposable symmetric matrices in `Matrix.SymmFrobenius ι` is closed. -/
theorem isClosed_setOf_isSPNDecomposable {ι : Type*} [Fintype ι] :
    IsClosed {S : Matrix.SymmFrobenius ι | S.toMatrix.IsSPNDecomposable} := by
  refine IsSeqClosed.isClosed fun S L hS hSL ↦ ?_
  choose P N hP hNs hNn hSPN using hS
  let Ps : ℕ → SymmFrobenius ι := fun k ↦
    SymmFrobenius.ofIsSymm (P k) (Matrix.isHermitian_iff_isSymm.mp (hP k).isHermitian)
  have hnorm_tendsto : Tendsto (fun k ↦ ‖S k‖) atTop (𝓝 ‖L‖) := hSL.norm
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_range_of_tendsto _ hnorm_tendsto).subset_closedBall 0
  let R : ℝ := max (‖(0 : ℝ)‖ + R₀) 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hS_norm_le : ∀ k, ‖S k‖ ≤ R := fun k ↦ by
    have hk := hR₀ (Set.mem_range_self k)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hk
    exact (le_abs_self _).trans
      (hk.trans ((le_add_of_nonneg_left (norm_nonneg (0 : ℝ))).trans (le_max_left _ _)))
  have hS_entry_le : ∀ k (i j : ι), |(S k).toMatrix i j| ≤ R := fun k i j ↦ by
    have hsq_le : ((S k).toMatrix i j) ^ 2 ≤ ‖S k‖ ^ 2 := by
      rw [SymmFrobenius.norm_sq_eq_sum_sq]
      exact Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
        (Finset.mem_univ i) |>.trans' (Finset.single_le_sum (fun b _ ↦ sq_nonneg _)
          (Finset.mem_univ j))
    have hsqR : ((S k).toMatrix i j) ^ 2 ≤ R ^ 2 :=
      hsq_le.trans (pow_le_pow_left₀ (norm_nonneg _) (hS_norm_le k) 2)
    have habs : |(S k).toMatrix i j| ≤ |R| := sq_le_sq.mp hsqR
    rwa [abs_of_nonneg hR_nonneg] at habs
  have hP_entry_le : ∀ k (i j : ι), |P k i j| ≤ R := fun k i j ↦ by
    have hbd := posSemidef_abs_apply_le_half_diag_aux (hP k) i j
    have hii_le : P k i i ≤ (S k).toMatrix i i := by
      rw [hSPN k, Matrix.add_apply]
      exact le_add_of_nonneg_right (hNn k i i)
    have hjj_le : P k j j ≤ (S k).toMatrix j j := by
      rw [hSPN k, Matrix.add_apply]
      exact le_add_of_nonneg_right (hNn k j j)
    have hii : (S k).toMatrix i i ≤ R := (le_abs_self _).trans (hS_entry_le k i i)
    have hjj : (S k).toMatrix j j ≤ R := (le_abs_self _).trans (hS_entry_le k j j)
    linarith
  have hPs_ball : ∀ k, Ps k ∈ Metric.closedBall (0 : SymmFrobenius ι) ((Fintype.card ι : ℝ) * R) :=
    fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖Ps k‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * R) ^ 2 := by
      rw [SymmFrobenius.norm_sq_eq_sum_sq]
      calc
        ∑ i : ι, ∑ j : ι, (Ps k).toMatrix i j ^ 2
          ≤ ∑ _i : ι, ∑ _j : ι, R ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have habs : |(Ps k).toMatrix i j| ≤ R := by
              simpa only [Ps, SymmFrobenius.toMatrix_ofIsSymm] using hP_entry_le k i j
            exact (sq_abs ((Ps k).toMatrix i j)).symm.trans_le
              (pow_le_pow_left₀ (abs_nonneg _) habs 2)
        _ = ((Fintype.card ι : ℝ) * R) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hR_nonneg)).mp hsq
  have hcomp : IsCompact (Metric.closedBall (0 : SymmFrobenius ι) ((Fintype.card ι : ℝ) * R)) :=
    isCompact_closedBall _ _
  obtain ⟨P₀, -, φ, hφ_mono, hP₀_tendsto⟩ := hcomp.tendsto_subseq hPs_ball
  have hS_sub : Tendsto (S ∘ φ) atTop (𝓝 L) := hSL.comp hφ_mono.tendsto_atTop
  let Ns : ℕ → SymmFrobenius ι := fun k ↦ SymmFrobenius.ofIsSymm (N k) (hNs k)
  have hNs_eq : ∀ k, Ns k = S k - Ps k := fun k ↦ by
    apply SymmFrobenius.toMatrix_injective
    simp only [Ns, Ps, map_sub, SymmFrobenius.toMatrix_ofIsSymm, hSPN k]
    abel
  have hNs_sub : Tendsto (Ns ∘ φ) atTop (𝓝 (L - P₀)) := by
    have hsub : Ns ∘ φ = fun k ↦ S (φ k) - Ps (φ k) := funext fun k ↦ hNs_eq (φ k)
    rw [hsub]
    exact hS_sub.sub hP₀_tendsto
  have hP₀_psd : P₀.toMatrix.PosSemidef := by
    have hclosed_psd : IsClosed {X : SymmFrobenius ι | X.toMatrix.PosSemidef} :=
      isClosed_setOfPred_posSemidef.preimage Matrix.SymmFrobenius.continuous_toMatrix
    refine hclosed_psd.mem_of_tendsto hP₀_tendsto (Eventually.of_forall fun k ↦ ?_)
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Ps, SymmFrobenius.toMatrix_ofIsSymm]
    exact hP (φ k)
  have hN₀_nn : (L - P₀).toMatrix.IsEntrywiseNonneg := fun i j ↦ by
    have hentry : Tendsto (fun k ↦ (Ns (φ k)).toMatrix i j) atTop (𝓝 ((L - P₀).toMatrix i j)) :=
      (SymmFrobenius.continuous_toMatrix_apply i j).continuousAt.tendsto.comp hNs_sub
    exact ge_of_tendsto' hentry fun k ↦ by
      simpa only [Ns, SymmFrobenius.toMatrix_ofIsSymm] using hNn (φ k) i j
  refine ⟨P₀.toMatrix, (L - P₀).toMatrix, hP₀_psd, (L - P₀).isSymm_toMatrix, hN₀_nn, ?_⟩
  rw [← map_add, add_sub_cancel]

private noncomputable def spnProperConeAux (ι : Type*) [Fintype ι] :
    ProperCone ℝ (Matrix.SymmFrobenius ι) where
  carrier := {C | C.toMatrix.IsSPNDecomposable}
  add_mem' {C₁ C₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, map_add] at h₁ h₂ ⊢
    exact h₁.add h₂
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact isSPNDecomposable_zero
  smul_mem' c {C} hC := by
    simp only [Set.mem_ofPred_eq] at hC ⊢
    change ((c : ℝ) • C).toMatrix.IsSPNDecomposable
    rw [map_smul]
    exact hC.smul c.2
  isClosed' := isClosed_setOf_isSPNDecomposable

private noncomputable def dnnProperConeAux (ι : Type*) [Fintype ι] :
    ProperCone ℝ (Matrix.SymmFrobenius ι) where
  carrier := {X | X.toMatrix.PosSemidef ∧ X.toMatrix.IsEntrywiseNonneg}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢
    exact ⟨hX.1.add hY.1, hX.2.add hY.2⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact ⟨Matrix.PosSemidef.zero, isEntrywiseNonneg_zero⟩
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change ((c : ℝ) • X).toMatrix.PosSemidef ∧ ((c : ℝ) • X).toMatrix.IsEntrywiseNonneg
    rw [map_smul]
    exact ⟨hX.1.smul c.2, IsEntrywiseNonneg.smul c.2 hX.2⟩
  isClosed' := by
    have hEq : {S : Matrix.SymmFrobenius ι |
        S.toMatrix.PosSemidef ∧ S.toMatrix.IsEntrywiseNonneg} =
        {S : Matrix.SymmFrobenius ι | S.toMatrix.PosSemidef} ∩
          ⋂ (i : ι) (j : ι), {S : Matrix.SymmFrobenius ι | 0 ≤ S.toMatrix i j} := by
      ext S
      simp [isEntrywiseNonneg_iff]
    rw [hEq]
    exact (isClosed_setOfPred_posSemidef.preimage Matrix.SymmFrobenius.continuous_toMatrix).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_Ici.preimage (Matrix.SymmFrobenius.continuous_toMatrix_apply i j))

private lemma innerDual_spnProperConeAux (ι : Type*) [Fintype ι] :
    ProperCone.innerDual (spnProperConeAux ι : Set (Matrix.SymmFrobenius ι)) =
      dnnProperConeAux ι := by
  ext X
  rw [ProperCone.mem_innerDual]
  change (∀ ⦃C : Matrix.SymmFrobenius ι⦄, C ∈ spnProperConeAux ι → 0 ≤ inner ℝ C X) ↔
    X.toMatrix.PosSemidef ∧ X.toMatrix.IsEntrywiseNonneg
  refine ⟨fun h ↦ ⟨?_, fun i j ↦ ?_⟩, fun ⟨hXp, hXn⟩ C hC ↦ ?_⟩
  · rw [X.isSymm_toMatrix.posSemidef_iff_forall_trace_mul_nonneg]
    intro B hB
    let Bs : Matrix.SymmFrobenius ι :=
      Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian)
    have hBs : Bs ∈ spnProperConeAux ι := by
      change Bs.toMatrix.IsSPNDecomposable
      simpa only [Bs, SymmFrobenius.toMatrix_ofIsSymm] using hB.isSPNDecomposable
    have hinner := h hBs
    rwa [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.trace_mul_comm] at hinner
  · have hmem : SymmFrobenius.symmSingle i j ∈ spnProperConeAux ι := by
      change (SymmFrobenius.symmSingle i j).toMatrix.IsSPNDecomposable
      refine IsSymm.isSPNDecomposable_of_isEntrywiseNonneg
        (SymmFrobenius.symmSingle i j).isSymm_toMatrix fun k l ↦ ?_
      classical
      rw [SymmFrobenius.toMatrix_symmSingle_apply]
      split_ifs <;> norm_num
    have hinner := h hmem
    by_cases hij : i = j
    · subst hij
      simpa only [SymmFrobenius.inner_symmSingle_self_left] using hinner
    · rw [SymmFrobenius.inner_symmSingle_left_of_ne hij] at hinner
      linarith
  · rw [SymmFrobenius.inner_eq_trace_mul]
    exact IsSPNDecomposable.trace_mul_nonneg hC hXp hXn

/-- **Exact SPN--DNN bipolar duality** on `Matrix ι ι ℝ`: a symmetric matrix `C` is
SPN-decomposable (`C = P + N` with `P.PosSemidef`, `N.IsSymm`, `N.IsEntrywiseNonneg`) if and only
if `0 ≤ (C * X).trace` for every positive semidefinite, entrywise nonnegative matrix `X`. -/
theorem IsSymm.isSPNDecomposable_iff_forall_posSemidef_isEntrywiseNonneg_trace_nonneg {ι : Type*}
    [Fintype ι] {C : Matrix ι ι ℝ} (hC : C.IsSymm) :
    C.IsSPNDecomposable ↔
      ∀ X : Matrix ι ι ℝ, X.PosSemidef → X.IsEntrywiseNonneg → 0 ≤ (C * X).trace := by
  let Cs : SymmFrobenius ι := SymmFrobenius.ofIsSymm C hC
  have hdual : Cs ∈ ProperCone.innerDual (dnnProperConeAux ι : Set (SymmFrobenius ι)) ↔
      Cs ∈ spnProperConeAux ι := by
    rw [← innerDual_spnProperConeAux ι, ProperCone.innerDual_innerDual]
  have hCs_spn : C.IsSPNDecomposable ↔ Cs ∈ spnProperConeAux ι := by
    change C.IsSPNDecomposable ↔ Cs.toMatrix.IsSPNDecomposable
    rw [SymmFrobenius.toMatrix_ofIsSymm]
  rw [hCs_spn, ← hdual, ProperCone.mem_innerDual]
  refine ⟨fun h X hXp hXn ↦ ?_, fun h X hX ↦ ?_⟩
  · let Xs : SymmFrobenius ι :=
      SymmFrobenius.ofIsSymm X (Matrix.isHermitian_iff_isSymm.mp hXp.isHermitian)
    have hXs_mem : Xs ∈ dnnProperConeAux ι := by
      change Xs.toMatrix.PosSemidef ∧ Xs.toMatrix.IsEntrywiseNonneg
      simpa only [Xs, SymmFrobenius.toMatrix_ofIsSymm] using And.intro hXp hXn
    have hinner := h hXs_mem
    rwa [real_inner_comm, SymmFrobenius.inner_eq_trace_mul,
      SymmFrobenius.toMatrix_ofIsSymm, SymmFrobenius.toMatrix_ofIsSymm] at hinner
  · have htr := h X.toMatrix hX.1 hX.2
    rw [SymmFrobenius.inner_eq_trace_mul, Matrix.trace_mul_comm, SymmFrobenius.toMatrix_ofIsSymm]
    exact htr

/-- Conditional coincidence $\mathcal{COP}_\iota = \mathcal{SPN}_\iota$ from complete positivity
of doubly nonnegative matrices: if every positive semidefinite, entrywise nonnegative matrix `X` on
`ι` decomposes as a finite sum of nonnegative rank-one outer products, then every symmetric
copositive matrix on `ι` is SPN-decomposable. -/
theorem isSPNDecomposable_of_isCopositive_of_forall_sum_vecMulVec {ι : Type*} [Fintype ι]
    (h : ∀ X : Matrix ι ι ℝ, X.PosSemidef → X.IsEntrywiseNonneg →
      ∃ (m : ℕ) (V : Fin m → ι → ℝ), (∀ k i, 0 ≤ V k i) ∧ X = ∑ k, Matrix.vecMulVec (V k) (V k))
    {C : Matrix ι ι ℝ} (hCs : C.IsSymm) (hCop : C.IsCopositive) :
    C.IsSPNDecomposable := by
  rw [hCs.isSPNDecomposable_iff_forall_posSemidef_isEntrywiseNonneg_trace_nonneg]
  intro X hXp hXn
  obtain ⟨m, V, hV, rfl⟩ := h X hXp hXn
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [trace_mul_vecMulVec_aux]
  exact hCop (V k) (hV k)

end ClosednessAndDuality

/-! ### Dimension-two separation witnesses -/

section FinTwoWitnesses

/-- Separation witness on `Fin 2`: `[[1, 2], [2, 1]]` is symmetric and entrywise nonnegative
(hence SPN-decomposable and copositive), yet not positive semidefinite. -/
theorem exists_isEntrywiseNonneg_not_posSemidef_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A.IsEntrywiseNonneg ∧ A.IsSPNDecomposable ∧ A.IsCopositive ∧ ¬ A.PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hnn : A.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hspn : A.IsSPNDecomposable := hsymm.isSPNDecomposable_of_isEntrywiseNonneg hnn
  have hcop : A.IsCopositive := hspn.isCopositive
  have hnpsd : ¬ A.PosSemidef := fun hpsd ↦ by
    have hv := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    have hval : star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (A *ᵥ ![1, -1]) = -2 := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    linarith
  exact ⟨A, hsymm, hnn, hspn, hcop, hnpsd⟩

/-- Separation witness on `Fin 2`: `[1, -1] ⊗ [1, -1] = [[1, -1], [-1, 1]]` is positive
semidefinite (hence SPN-decomposable and copositive), yet not entrywise nonnegative. -/
theorem exists_posSemidef_not_isEntrywiseNonneg_fin_two :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.PosSemidef ∧ B.IsSPNDecomposable ∧ B.IsCopositive ∧ ¬ B.IsEntrywiseNonneg := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, -1] ![1, -1]
  have hpsd : B.PosSemidef := by
    simpa only [B, star_trivial] using Matrix.posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ)
  have hspn : B.IsSPNDecomposable := hpsd.isSPNDecomposable
  have hcop : B.IsCopositive := hspn.isCopositive
  have hnnn : ¬ B.IsEntrywiseNonneg := fun hnn ↦ by
    have h01 := hnn 0 1
    simp [B] at h01
    norm_num at h01
  exact ⟨B, hpsd, hspn, hcop, hnnn⟩

/-- Negative witness on `Fin 2`: `[[1, -2], [-2, 1]]` is symmetric yet not copositive (and hence
not SPN-decomposable). -/
theorem exists_isSymm_not_isCopositive_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsSymm ∧ ¬ M.IsCopositive ∧ ¬ M.IsSPNDecomposable := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -2
  have hsymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hncop : ¬ M.IsCopositive := fun hcop ↦ by
    have hx : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
    have hq := hcop (![1, 1] : Fin 2 → ℝ) hx
    have hval : dotProduct (![1, 1] : Fin 2 → ℝ) (M *ᵥ ![1, 1]) = -2 := by
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    linarith
  exact ⟨M, hsymm, hncop, fun hspn ↦ hncop hspn.isCopositive⟩

end FinTwoWitnesses

end Matrix
