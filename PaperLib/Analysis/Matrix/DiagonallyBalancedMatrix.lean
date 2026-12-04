module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Diagonally Balanced Positive-Entry Matrices and Yan–Xu Inverse Approximation

This module develops the theory of *diagonally balanced positive-entry matrices*
$\mathcal{L}_n(m, M)$: real square matrices $V$ whose off-diagonal entries lie in $[m, M]$
with $0 < m \le M$ and whose diagonal entries equal the off-diagonal row sums
$V_{ii} = \sum_{j \ne i} V_{ij}$.

Despite failing strict diagonal dominance (having row dominance margin $0$ at every row) and
being singular in dimension $n = 2$, every matrix in $\mathcal{L}_n(m, M)$ of order $n \ge 3$ is
invertible—without any symmetry assumption—via a Dobrushin-type coupling contraction on the
row-stochastic transition matrix $P_{ij} = \mathbf{1}_{i \ne j} V_{ij} / V_{ii}$. Moreover,
$V^{-1}$ is approximated entrywise to $O(n^{-2})$ accuracy by the diagonal matrix
$S = \mathrm{diag}(V_{ii}^{-1})$, yielding an $O(n^{-1})$ bound on $\|V^{-1}\|_\infty$ and sharp
residual bounds for quadratic covariance products $(V^{-1} - S) \Sigma (V^{-1} - S)^\top$.

## Main declarations

- `PaperLib.Matrix.IsDiagonallyBalanced`, `PaperLib.Matrix.isDiagonallyBalanced_def`,
  `PaperLib.Matrix.isDiagonallyBalanced_iff`, and basic entry/diagonal bounds
  (`pos_lower`, `lower_le_upper`, `pos_upper`, `diag_eq_sum_offDiag`, `offDiag_mem_Icc`,
  `diag_ge`, `diag_le`, `diag_pos`, `diag_ne_zero`).
- `PaperLib.Matrix.diagInvApprox`, `PaperLib.Matrix.diagInvApprox_def`,
  `PaperLib.Matrix.diagInvApprox_apply_self`, `PaperLib.Matrix.diagInvApprox_apply_ne`,
  `PaperLib.Matrix.diagInvApprox_apply`, `PaperLib.Matrix.diagInvApprox_transpose`.
- **Invertibility for `3 ≤ Fintype.card ι`**: `PaperLib.Matrix.IsDiagonallyBalanced.isUnit`,
  `PaperLib.Matrix.IsDiagonallyBalanced.det_ne_zero`,
  `PaperLib.Matrix.IsDiagonallyBalanced.mulVec_injective`,
  `PaperLib.Matrix.IsDiagonallyBalanced.mulVec_bijective`.
- **Yan–Xu entrywise inverse approximation**:
  `PaperLib.Matrix.IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_le_sharp` and
  `PaperLib.Matrix.IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_le`.
- **$\ell_\infty$ operator-norm inverse bounds**:
  `PaperLib.Matrix.IsDiagonallyBalanced.sum_abs_inv_le`,
  `PaperLib.Matrix.IsDiagonallyBalanced.linfty_opNorm_inv_le`,
  `PaperLib.Matrix.IsDiagonallyBalanced.linfty_opNorm_inv_mulVec_le`.
- **Quadratic covariance residual bounds**:
  `PaperLib.Matrix.IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_mul_mul_transpose_le`,
  `PaperLib.Matrix.IsDiagonallyBalanced.inv_sub_diagInvApprox_mul_self_mul_transpose_eq`,
  `PaperLib.Matrix.IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_mul_self_mul_transpose_le`.
- **Non-vacuity and sharpness witnesses**:
  `PaperLib.Matrix.exists_isDiagonallyBalanced_fin_three`,
  `PaperLib.Matrix.exists_isDiagonallyBalanced_not_isSymm_fin_three`,
  `PaperLib.Matrix.exists_isDiagonallyBalanced_not_isUnit_fin_two`,
  `PaperLib.Matrix.exists_isDiagonallyBalanced_sum_abs_inv_gt_div_mul`.
-/

public section

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Definitions and Basic Bounds -/

section BalancedDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `V : Matrix ι ι ℝ` is diagonally balanced with off-diagonal bounds
`0 < m ≤ M` (belonging to $\mathcal{L}_n(m, M)$) if every off-diagonal entry lies in `[m, M]`
and every diagonal entry equals the sum of the off-diagonal entries in its row. -/
@[expose] def IsDiagonallyBalanced (V : _root_.Matrix ι ι ℝ) (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ (∀ i, V i i = ∑ j ∈ Finset.univ.erase i, V i j) ∧
    (∀ i j, i ≠ j → m ≤ V i j ∧ V i j ≤ M)

/-- Definitional expansion of `PaperLib.Matrix.IsDiagonallyBalanced`. -/
theorem isDiagonallyBalanced_def (V : _root_.Matrix ι ι ℝ) (m M : ℝ) :
    IsDiagonallyBalanced V m M ↔
      0 < m ∧ m ≤ M ∧ (∀ i, V i i = ∑ j ∈ Finset.univ.erase i, V i j) ∧
        (∀ i j, i ≠ j → m ≤ V i j ∧ V i j ≤ M) :=
  Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsDiagonallyBalanced`. -/
@[grind =]
theorem isDiagonallyBalanced_iff (V : _root_.Matrix ι ι ℝ) (m M : ℝ) :
    IsDiagonallyBalanced V m M ↔
      0 < m ∧ m ≤ M ∧ (∀ i, V i i = ∑ j ∈ Finset.univ.erase i, V i j) ∧
        (∀ i j, i ≠ j → m ≤ V i j ∧ V i j ≤ M) :=
  Iff.rfl

end BalancedDefs

section DiagInvApproxDefs

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal inverse approximation `Matrix.diagonal (fun i ↦ (V i i)⁻¹)` of a square real
matrix `V`. -/
@[expose] noncomputable def diagInvApprox (V : _root_.Matrix ι ι ℝ) : _root_.Matrix ι ι ℝ :=
  _root_.Matrix.diagonal fun i ↦ (V i i)⁻¹

/-- Definitional expansion of `PaperLib.Matrix.diagInvApprox`. -/
theorem diagInvApprox_def (V : _root_.Matrix ι ι ℝ) :
    diagInvApprox V = _root_.Matrix.diagonal fun i ↦ (V i i)⁻¹ :=
  rfl

/-- Diagonal entries of `diagInvApprox V` equal `(V i i)⁻¹`. -/
@[simp, grind =]
theorem diagInvApprox_apply_self (V : _root_.Matrix ι ι ℝ) (i : ι) :
    diagInvApprox V i i = (V i i)⁻¹ :=
  _root_.Matrix.diagonal_apply_eq _ i

/-- Off-diagonal entries of `diagInvApprox V` vanish. -/
@[simp, grind =]
theorem diagInvApprox_apply_ne (V : _root_.Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    diagInvApprox V i j = 0 :=
  _root_.Matrix.diagonal_apply_ne _ h

/-- Entrywise formula for `PaperLib.Matrix.diagInvApprox`. -/
theorem diagInvApprox_apply (V : _root_.Matrix ι ι ℝ) (i j : ι) :
    diagInvApprox V i j = if i = j then (V i i)⁻¹ else 0 :=
  _root_.Matrix.diagonal_apply _ i j

/-- `PaperLib.Matrix.diagInvApprox` is symmetric under transpose. -/
@[simp, grind =]
theorem diagInvApprox_transpose (V : _root_.Matrix ι ι ℝ) :
    (diagInvApprox V)ᵀ = diagInvApprox V :=
  _root_.Matrix.diagonal_transpose _

end DiagInvApproxDefs

section Projections

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : _root_.Matrix ι ι ℝ} {m M : ℝ}

/-- The off-diagonal lower bound `m` of a diagonally balanced matrix is strictly positive. -/
theorem IsDiagonallyBalanced.pos_lower (hV : IsDiagonallyBalanced V m M) : 0 < m :=
  hV.1

/-- The off-diagonal lower bound `m` is at most the upper bound `M`. -/
theorem IsDiagonallyBalanced.lower_le_upper (hV : IsDiagonallyBalanced V m M) : m ≤ M :=
  hV.2.1

/-- The off-diagonal upper bound `M` of a diagonally balanced matrix is strictly positive. -/
theorem IsDiagonallyBalanced.pos_upper (hV : IsDiagonallyBalanced V m M) : 0 < M :=
  lt_of_lt_of_le hV.pos_lower hV.lower_le_upper

/-- Each diagonal entry of `V` equals the sum of the off-diagonal entries in its row. -/
theorem IsDiagonallyBalanced.diag_eq_sum_offDiag (hV : IsDiagonallyBalanced V m M) (i : ι) :
    V i i = ∑ j ∈ Finset.univ.erase i, V i j :=
  hV.2.2.1 i

/-- Every off-diagonal entry of `V` lies in the closed interval `Set.Icc m M`. -/
theorem IsDiagonallyBalanced.offDiag_mem_Icc (hV : IsDiagonallyBalanced V m M) {i j : ι}
    (hij : i ≠ j) : V i j ∈ Set.Icc m M :=
  hV.2.2.2 i j hij

/-- Every off-diagonal entry of `V` is strictly positive. -/
theorem IsDiagonallyBalanced.offDiag_pos (hV : IsDiagonallyBalanced V m M) {i j : ι}
    (hij : i ≠ j) : 0 < V i j :=
  lt_of_lt_of_le hV.pos_lower (hV.offDiag_mem_Icc hij).1

/-- Each diagonal entry of `V` satisfies `((Fintype.card ι : ℝ) - 1) * m ≤ V i i`. -/
theorem IsDiagonallyBalanced.diag_ge (hV : IsDiagonallyBalanced V m M) (i : ι) :
    ((Fintype.card ι : ℝ) - 1) * m ≤ V i i := by
  rw [hV.diag_eq_sum_offDiag i]
  have hle : ∑ _j ∈ Finset.univ.erase i, m ≤ ∑ j ∈ Finset.univ.erase i, V i j :=
    Finset.sum_le_sum fun j hj ↦ (hV.offDiag_mem_Icc (Finset.mem_erase.mp hj).1.symm).1
  have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hconst : ∑ _j ∈ Finset.univ.erase i, m = ((Fintype.card ι : ℝ) - 1) * m := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  exact hconst.symm.trans_le hle

/-- Each diagonal entry of `V` satisfies `V i i ≤ ((Fintype.card ι : ℝ) - 1) * M`. -/
theorem IsDiagonallyBalanced.diag_le (hV : IsDiagonallyBalanced V m M) (i : ι) :
    V i i ≤ ((Fintype.card ι : ℝ) - 1) * M := by
  rw [hV.diag_eq_sum_offDiag i]
  have hle : ∑ j ∈ Finset.univ.erase i, V i j ≤ ∑ _j ∈ Finset.univ.erase i, M :=
    Finset.sum_le_sum fun j hj ↦ (hV.offDiag_mem_Icc (Finset.mem_erase.mp hj).1.symm).2
  have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hconst : ∑ _j ∈ Finset.univ.erase i, M = ((Fintype.card ι : ℝ) - 1) * M := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  exact hle.trans hconst.le

/-- When `2 ≤ Fintype.card ι`, every diagonal entry of `V` is strictly positive. -/
theorem IsDiagonallyBalanced.diag_pos (hV : IsDiagonallyBalanced V m M)
    (hn : 2 ≤ Fintype.card ι) (i : ι) : 0 < V i i := by
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have hnR : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    linarith
  have hm : 0 < ((Fintype.card ι : ℝ) - 1) * m :=
    mul_pos (lt_of_lt_of_le zero_lt_one hcard_ge) hV.pos_lower
  exact lt_of_lt_of_le hm (hV.diag_ge i)

/-- When `2 ≤ Fintype.card ι`, every diagonal entry of `V` is nonzero. -/
theorem IsDiagonallyBalanced.diag_ne_zero (hV : IsDiagonallyBalanced V m M)
    (hn : 2 ≤ Fintype.card ι) (i : ι) : V i i ≠ 0 :=
  (hV.diag_pos hn i).ne'

/-- Monotonicity of `IsDiagonallyBalanced` under widening `[m, M] ⊆ [m', M']` with `0 < m'`. -/
theorem IsDiagonallyBalanced.mono (hV : IsDiagonallyBalanced V m M) {m' M' : ℝ}
    (hm' : 0 < m') (hm : m' ≤ m) (hM : M ≤ M') : IsDiagonallyBalanced V m' M' := by
  refine ⟨hm', hm.trans (hV.lower_le_upper.trans hM), hV.diag_eq_sum_offDiag, fun i j hij ↦ ?_⟩
  have hmem := hV.offDiag_mem_Icc hij
  exact ⟨hm.trans hmem.1, hmem.2.trans hM⟩

/-- Principal reindexing along an equivalence `e : κ ≃ ι` preserves `IsDiagonallyBalanced`. -/
theorem isDiagonallyBalanced_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : _root_.Matrix ι ι ℝ) (e : κ ≃ ι) (m M : ℝ) :
    IsDiagonallyBalanced (V.submatrix e e) m M ↔ IsDiagonallyBalanced V m M := by
  simp only [isDiagonallyBalanced_iff, submatrix_apply]
  have hsum_eq : ∀ i : κ,
      ∑ j ∈ Finset.univ.erase i, V (e i) (e j) =
      ∑ k ∈ Finset.univ.erase (e i), V (e i) k := fun i ↦ by
    refine Finset.sum_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h1 ↦ e.injective h1) ?_ fun _ _ ↦ rfl
    · exact fun j hj ↦ Finset.mem_erase.mpr
        ⟨e.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    · intro k hk
      refine ⟨e.symm k, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 ?_,
        Finset.mem_univ _⟩, e.apply_symm_apply k⟩
      simpa [h] using (e.apply_symm_apply k).symm
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h i
      have hi := h (e.symm i)
      rw [hsum_eq (e.symm i), e.apply_symm_apply] at hi
      exact hi
    · intro h i
      rw [hsum_eq i]
      exact h (e i)
  · constructor
    · intro h i j hij
      simpa using h (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    · intro h i j hij
      exact h (e i) (e j) (e.injective.ne hij)

end Projections

/-! ### 2. Normalized Transition Coupling Contraction and Invertibility -/

section OffDiagTransitionDefs

variable {ι : Type*} [DecidableEq ι]

private noncomputable def offDiagTransition (V : _root_.Matrix ι ι ℝ) : _root_.Matrix ι ι ℝ :=
  _root_.Matrix.of fun i j ↦ if i = j then 0 else V i j / V i i

private lemma offDiagTransition_apply_self (V : _root_.Matrix ι ι ℝ) (i : ι) :
    offDiagTransition V i i = 0 := by
  simp [offDiagTransition]

private lemma offDiagTransition_apply_ne (V : _root_.Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    offDiagTransition V i j = V i j / V i i := by
  simp [offDiagTransition, hij]

end OffDiagTransitionDefs

section CouplingContraction

variable {ι : Type*} [Fintype ι]

private lemma abs_mulVec_sub_le_of_stochastic_offDiag_ge
    {P : _root_.Matrix ι ι ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hoff : ∀ i j, i ≠ j → δ ≤ P i j)
    {y : ι → ℝ} {yMin yMax : ℝ} (hyMinMax : yMin ≤ yMax)
    (hy : ∀ j, yMin ≤ y j ∧ y j ≤ yMax) (i₁ i₂ : ι) :
    |(P *ᵥ y) i₁ - (P *ᵥ y) i₂| ≤ (1 - ((Fintype.card ι : ℝ) - 2) * δ) * (yMax - yMin) := by
  classical
  let c : ι → ℝ := fun j ↦ min (P i₁ j) (P i₂ j)
  let s : ℝ := ∑ j, c j
  have hcs_ge : ((Fintype.card ι : ℝ) - 2) * δ ≤ s := by
    let T : Finset ι := Finset.univ \ ({i₁, i₂} : Finset ι)
    have hcard_le : Fintype.card ι ≤ T.card + 2 := by
      have hunion : T ∪ ({i₁, i₂} : Finset ι) = Finset.univ :=
        Finset.sdiff_union_of_subset (Finset.subset_univ _)
      have h1 : Fintype.card ι ≤ T.card + ({i₁, i₂} : Finset ι).card := by
        rw [← Finset.card_univ, ← hunion]
        exact Finset.card_union_le T {i₁, i₂}
      have h2 : ({i₁, i₂} : Finset ι).card ≤ 2 :=
        (Finset.card_insert_le i₁ {i₂}).trans (by simp)
      omega
    have hcardR : (Fintype.card ι : ℝ) - 2 ≤ (T.card : ℝ) := by
      have hcard_cast : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) + 2 := by exact_mod_cast hcard_le
      linarith
    have hT_sub : T ⊆ Finset.univ := Finset.subset_univ T
    have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ le_min (hnonneg i₁ j) (hnonneg i₂ j)
    have hsumT : (T.card : ℝ) * δ ≤ ∑ j ∈ T, c j := by
      have hle : ∑ _j ∈ T, δ ≤ ∑ j ∈ T, c j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j ∉ ({i₁, i₂} : Finset ι) := (Finset.mem_sdiff.mp hj).2
        have hj1 : i₁ ≠ j := fun h ↦ hj' (by simp [h])
        have hj2 : i₂ ≠ j := fun h ↦ hj' (by simp [h])
        exact le_min (hoff i₁ j hj1) (hoff i₂ j hj2)
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hsum_mono : ∑ j ∈ T, c j ≤ s :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun j _ _ ↦ hc_nonneg j
    exact (mul_le_mul_of_nonneg_right hcardR hδ).trans (hsumT.trans hsum_mono)
  have hsub_le : ∀ a b : ι,
      (P *ᵥ y) a - (P *ᵥ y) b ≤ (1 - ∑ j, min (P a j) (P b j)) * (yMax - yMin) := by
    intro a b
    let ca : ι → ℝ := fun j ↦ min (P a j) (P b j)
    have ha_sum : ∑ j, (P a j - ca j) = 1 - ∑ j, ca j := by
      rw [Finset.sum_sub_distrib, hrow a]
    have hb_sum : ∑ j, (P b j - ca j) = 1 - ∑ j, ca j := by
      rw [Finset.sum_sub_distrib, hrow b]
    have hdiff : (P *ᵥ y) a - (P *ᵥ y) b =
        ∑ j, (P a j - ca j) * y j - ∑ j, (P b j - ca j) * y j := by
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hupper : ∑ j, (P a j - ca j) * y j ≤ (1 - ∑ j, ca j) * yMax := by
      calc ∑ j, (P a j - ca j) * y j
          ≤ ∑ j, (P a j - ca j) * yMax := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hy j).2 (sub_nonneg.mpr (min_le_left _ _))
        _ = (1 - ∑ j, ca j) * yMax := by rw [← Finset.sum_mul, ha_sum]
    have hlower : (1 - ∑ j, ca j) * yMin ≤ ∑ j, (P b j - ca j) * y j := by
      calc (1 - ∑ j, ca j) * yMin
          = ∑ j, (P b j - ca j) * yMin := by rw [← Finset.sum_mul, hb_sum]
        _ ≤ ∑ j, (P b j - ca j) * y j := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hy j).1 (sub_nonneg.mpr (min_le_right _ _))
    linarith
  have h1 : (P *ᵥ y) i₁ - (P *ᵥ y) i₂ ≤ (1 - s) * (yMax - yMin) := hsub_le i₁ i₂
  have h2 : (P *ᵥ y) i₂ - (P *ᵥ y) i₁ ≤ (1 - s) * (yMax - yMin) := by
    have hca : (fun j ↦ min (P i₂ j) (P i₁ j)) = c := by
      ext j; exact min_comm (P i₂ j) (P i₁ j)
    simpa [c, s, hca] using hsub_le i₂ i₁
  have habs : |(P *ᵥ y) i₁ - (P *ᵥ y) i₂| ≤ (1 - s) * (yMax - yMin) :=
    abs_sub_le_iff.mpr ⟨h1, h2⟩
  refine habs.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hyMinMax)

end CouplingContraction

section CouplingAndInvertibility

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma offDiagTransition_nonneg {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 2 ≤ Fintype.card ι) (i j : ι) :
    0 ≤ offDiagTransition V i j := by
  by_cases hij : i = j
  · subst hij; simp [offDiagTransition_apply_self]
  · rw [offDiagTransition_apply_ne V hij]
    exact div_nonneg (hV.offDiag_pos hij).le (hV.diag_pos hn i).le

private lemma offDiagTransition_row_sum {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 2 ≤ Fintype.card ι) (i : ι) :
    ∑ j, offDiagTransition V i j = 1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ offDiagTransition V i j) (Finset.mem_univ i),
    offDiagTransition_apply_self, zero_add]
  have hsum : ∑ j ∈ Finset.univ.erase i, offDiagTransition V i j =
      (∑ j ∈ Finset.univ.erase i, V i j) / V i i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦
      offDiagTransition_apply_ne V (Finset.mem_erase.mp hj).1.symm
  rw [hsum, ← hV.diag_eq_sum_offDiag i, div_self (hV.diag_ne_zero hn i)]

private lemma offDiagTransition_offDiag_ge {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 2 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    m / (((Fintype.card ι : ℝ) - 1) * M) ≤ offDiagTransition V i j := by
  rw [offDiagTransition_apply_ne V hij]
  have hdiag_pos : 0 < V i i := hV.diag_pos hn i
  have hnum : m ≤ V i j := (hV.offDiag_mem_Icc hij).1
  have hden : V i i ≤ ((Fintype.card ι : ℝ) - 1) * M := hV.diag_le i
  exact div_le_div₀ (hV.offDiag_pos hij).le hnum hdiag_pos hden

private lemma add_offDiagTransition_mulVec {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 2 ≤ Fintype.card ι) (x : ι → ℝ) (i : ι) :
    x i + (offDiagTransition V *ᵥ x) i = (V i i)⁻¹ * (V *ᵥ x) i := by
  have hmul : (offDiagTransition V *ᵥ x) i =
      (V i i)⁻¹ * ∑ j ∈ Finset.univ.erase i, V i j * x j := by
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ offDiagTransition V i j * x j)
      (Finset.mem_univ i), offDiagTransition_apply_self, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [offDiagTransition_apply_ne V (Finset.mem_erase.mp hj).1.symm]
    ring
  have hrow : (V *ᵥ x) i = V i i * x i + ∑ j ∈ Finset.univ.erase i, V i j * x j := by
    simp only [mulVec, dotProduct]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ V i j * x j) (Finset.mem_univ i)).symm
  rw [hmul, hrow, mul_add]
  have hne : V i i ≠ 0 := hV.diag_ne_zero hn i
  field_simp

/-- **Invertibility of diagonally balanced matrices (`n ≥ 3`)**: every matrix
`V : Matrix ι ι ℝ` satisfying `IsDiagonallyBalanced V m M` with `3 ≤ Fintype.card ι` is a unit
in `Matrix ι ι ℝ` (without requiring symmetry). -/
theorem IsDiagonallyBalanced.isUnit {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) : IsUnit V := by
  have hn2 : 2 ≤ Fintype.card ι := by omega
  rw [← _root_.Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  let x : ι → ℝ := u - w
  have hx0 : V *ᵥ x = 0 := by
    dsimp only [x]
    rw [_root_.Matrix.mulVec_sub, huw, sub_self]
  suffices hzero : x = 0 from sub_eq_zero.mp hzero
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨iMax, -, hiMax⟩ := Finset.univ.exists_max_image x hne
  obtain ⟨iMin, -, hiMin⟩ := Finset.univ.exists_min_image x hne
  let P := offDiagTransition V
  let δ : ℝ := m / (((Fintype.card ι : ℝ) - 1) * M)
  have hnR : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hδ : 0 < δ := div_pos hV.pos_lower (mul_pos (by linarith) hV.pos_upper)
  have hP_eq : ∀ i, x i + (P *ᵥ x) i = 0 := fun i ↦ by
    rw [add_offDiagTransition_mulVec hV hn2 x i, hx0, Pi.zero_apply, mul_zero]
  have hosc : x iMax - x iMin ≤ (1 - ((Fintype.card ι : ℝ) - 2) * δ) * (x iMax - x iMin) := by
    have hdiff : x iMax - x iMin = -((P *ᵥ x) iMax - (P *ᵥ x) iMin) := by
      linarith [hP_eq iMax, hP_eq iMin]
    calc x iMax - x iMin
        = -((P *ᵥ x) iMax - (P *ᵥ x) iMin) := hdiff
      _ ≤ |(P *ᵥ x) iMax - (P *ᵥ x) iMin| := neg_le_abs _
      _ ≤ (1 - ((Fintype.card ι : ℝ) - 2) * δ) * (x iMax - x iMin) :=
          abs_mulVec_sub_le_of_stochastic_offDiag_ge hδ.le
            (offDiagTransition_nonneg hV hn2) (offDiagTransition_row_sum hV hn2)
            (fun i j hij ↦ offDiagTransition_offDiag_ge hV hn2 hij)
            (hiMin iMax (Finset.mem_univ _))
            (fun j ↦ ⟨hiMin j (Finset.mem_univ _), hiMax j (Finset.mem_univ _)⟩) iMax iMin
  have hcoeff : 0 < ((Fintype.card ι : ℝ) - 2) * δ := mul_pos (by linarith) hδ
  have hosc_nonneg : 0 ≤ x iMax - x iMin := sub_nonneg.mpr (hiMin iMax (Finset.mem_univ _))
  have hosc_zero : x iMax - x iMin = 0 := by
    have hprod : ((Fintype.card ι : ℝ) - 2) * δ * (x iMax - x iMin) ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hprod hcoeff) hosc_nonneg
  have hconst : ∀ j, x j = x iMax := fun j ↦
    le_antisymm (hiMax j (Finset.mem_univ _)) (by linarith [hiMin j (Finset.mem_univ _)])
  have hP_const : (P *ᵥ x) iMax = x iMax := by
    simp only [mulVec, dotProduct]
    calc ∑ j, P iMax j * x j
        = ∑ j, P iMax j * x iMax := Finset.sum_congr rfl fun j _ ↦ by rw [hconst j]
      _ = (∑ j, P iMax j) * x iMax := by rw [← Finset.sum_mul]
      _ = x iMax := by rw [offDiagTransition_row_sum hV hn2 iMax, one_mul]
  have hxiMax : x iMax = 0 := by linarith [hP_eq iMax, hP_const]
  ext j
  rw [hconst j, hxiMax, Pi.zero_apply]

/-- Every diagonally balanced matrix of order `n ≥ 3` has nonzero determinant. -/
theorem IsDiagonallyBalanced.det_ne_zero {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) : V.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (V.isUnit_iff_isUnit_det.mp (hV.isUnit hn))

/-- Every diagonally balanced matrix of order `n ≥ 3` acts injectively on vectors. -/
theorem IsDiagonallyBalanced.mulVec_injective {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) :
    Function.Injective V.mulVec :=
  _root_.Matrix.mulVec_injective_iff_isUnit.mpr (hV.isUnit hn)

/-- Every diagonally balanced matrix of order `n ≥ 3` induces a bijection `V.mulVec`. -/
theorem IsDiagonallyBalanced.mulVec_bijective {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) :
    Function.Bijective V.mulVec :=
  ⟨hV.mulVec_injective hn, _root_.Matrix.mulVec_surjective_iff_isUnit.mpr (hV.isUnit hn)⟩

end CouplingAndInvertibility

/-! ### 3. Yan–Xu Entrywise Inverse Approximation -/

section YanXu

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma yanXu_residual_bound {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) (k j : ι) :
    |(fun i ↦ (V⁻¹ - diagInvApprox V) i k) j +
        (offDiagTransition V *ᵥ (fun i ↦ (V⁻¹ - diagInvApprox V) i k)) j| ≤
      M / (m ^ 2 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
  have hn2 : 2 ≤ Fintype.card ι := by omega
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp (hV.isUnit hn)
  have hnR : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hm : 0 < m := hV.pos_lower
  have hM : 0 < M := hV.pos_upper
  let S : _root_.Matrix ι ι ℝ := diagInvApprox V
  let y : ι → ℝ := fun i ↦ (V⁻¹ - S) i k
  have hVy : (V *ᵥ y) j = (1 : _root_.Matrix ι ι ℝ) j k - V j k * (V k k)⁻¹ := by
    have hmul : V * (V⁻¹ - S) = 1 - V * S := by
      rw [_root_.Matrix.mul_sub, _root_.Matrix.mul_nonsing_inv V hdet]
    have hjk := congr_fun (congr_fun hmul j) k
    have hVS : (V * S) j k = V j k * (V k k)⁻¹ := by
      simp [S, diagInvApprox_def, _root_.Matrix.mul_diagonal]
    simpa [y, mulVec, dotProduct, _root_.Matrix.mul_apply, hVS] using hjk
  rw [add_offDiagTransition_mulVec hV hn2 y j, hVy]
  by_cases hjk : j = k
  · subst hjk
    have hne : V j j ≠ 0 := hV.diag_ne_zero hn2 j
    rw [_root_.Matrix.one_apply_eq, mul_inv_cancel₀ hne, sub_self, mul_zero, abs_zero]
    positivity
  · have h1jk : (1 : _root_.Matrix ι ι ℝ) j k = 0 := _root_.Matrix.one_apply_ne hjk
    rw [h1jk, zero_sub, mul_neg, abs_neg]
    have hpos_num : 0 ≤ (V j j)⁻¹ * (V j k * (V k k)⁻¹) :=
      mul_nonneg (inv_nonneg.mpr (hV.diag_pos hn2 j).le)
        (mul_nonneg (hV.offDiag_pos hjk).le (inv_nonneg.mpr (hV.diag_pos hn2 k).le))
    rw [abs_of_nonneg hpos_num]
    have hden_pos : 0 < ((Fintype.card ι : ℝ) - 1) * m := mul_pos hn1 hm
    have hj_inv : (V j j)⁻¹ ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ :=
      inv_anti₀ hden_pos (hV.diag_ge j)
    have hk_inv : (V k k)⁻¹ ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ :=
      inv_anti₀ hden_pos (hV.diag_ge k)
    have hVjk_le : V j k ≤ M := (hV.offDiag_mem_Icc hjk).2
    calc (V j j)⁻¹ * (V j k * (V k k)⁻¹)
        ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ * (M * (((Fintype.card ι : ℝ) - 1) * m)⁻¹) :=
          mul_le_mul hj_inv
            (mul_le_mul hVjk_le hk_inv (inv_nonneg.mpr (hV.diag_pos hn2 k).le) hM.le)
            (mul_nonneg (hV.offDiag_pos hjk).le (inv_nonneg.mpr (hV.diag_pos hn2 k).le))
            (inv_nonneg.mpr hden_pos.le)
      _ = M / (m ^ 2 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
          field_simp

/-- **Yan–Xu entrywise inverse approximation (sharp `n`-dependent form)**: for `3 ≤ n`
(`n = Fintype.card ι`) and `IsDiagonallyBalanced V m M`,
`|(V⁻¹ - diagInvApprox V) i k| ≤ (1 / 2 + (n - 1) / (n - 2)) * M ^ 2 / (m ^ 3 * (n - 1) ^ 2)`. -/
theorem IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_le_sharp
    {V : _root_.Matrix ι ι ℝ} {m M : ℝ} (hV : IsDiagonallyBalanced V m M)
    (hn : 3 ≤ Fintype.card ι) (i k : ι) :
    |(V⁻¹ - diagInvApprox V) i k| ≤
      (1 / 2 + ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2)) *
        M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
  have hn2 : 2 ≤ Fintype.card ι := by omega
  let P : _root_.Matrix ι ι ℝ := offDiagTransition V
  let y : ι → ℝ := fun j ↦ (V⁻¹ - diagInvApprox V) j k
  let r : ι → ℝ := fun j ↦ y j + (P *ᵥ y) j
  have hnR : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hn2R : 0 < (Fintype.card ι : ℝ) - 2 := by linarith
  have hm : 0 < m := hV.pos_lower
  have hM : 0 < M := hV.pos_upper
  let ρ : ℝ := M / (m ^ 2 * ((Fintype.card ι : ℝ) - 1) ^ 2)
  have hr_bound : ∀ j, |r j| ≤ ρ := fun j ↦ yanXu_residual_bound hV hn k j
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨iMax, -, hiMax⟩ := Finset.univ.exists_max_image y hne
  obtain ⟨iMin, -, hiMin⟩ := Finset.univ.exists_min_image y hne
  let δ : ℝ := m / (((Fintype.card ι : ℝ) - 1) * M)
  have hδ : 0 < δ := div_pos hm (mul_pos hn1 hM)
  have hPy_osc :
      |(P *ᵥ y) iMax - (P *ᵥ y) iMin| ≤
        (1 - ((Fintype.card ι : ℝ) - 2) * δ) * (y iMax - y iMin) :=
    abs_mulVec_sub_le_of_stochastic_offDiag_ge hδ.le
      (offDiagTransition_nonneg hV hn2) (offDiagTransition_row_sum hV hn2)
      (fun a b hab ↦ offDiagTransition_offDiag_ge hV hn2 hab)
      (hiMin iMax (Finset.mem_univ _))
      (fun j ↦ ⟨hiMin j (Finset.mem_univ _), hiMax j (Finset.mem_univ _)⟩) iMax iMin
  have hy_osc_ineq :
      y iMax - y iMin ≤ 2 * ρ + (1 - ((Fintype.card ι : ℝ) - 2) * δ) * (y iMax - y iMin) := by
    have h1 : y iMax - y iMin = (r iMax - r iMin) - ((P *ᵥ y) iMax - (P *ᵥ y) iMin) := by
      simp only [r]; ring
    have hrMax : r iMax ≤ ρ := (abs_le.mp (hr_bound iMax)).2
    have hrMin : -ρ ≤ r iMin := (abs_le.mp (hr_bound iMin)).1
    have hPsub : -((P *ᵥ y) iMax - (P *ᵥ y) iMin) ≤
        (1 - ((Fintype.card ι : ℝ) - 2) * δ) * (y iMax - y iMin) :=
      (neg_le_abs _).trans hPy_osc
    linarith
  have hosc_bound :
      y iMax - y iMin ≤
        2 * (((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2)) *
          (M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)) := by
    have hcoeff : 0 < ((Fintype.card ι : ℝ) - 2) * δ := mul_pos hn2R hδ
    have hmul_le : ((Fintype.card ι : ℝ) - 2) * δ * (y iMax - y iMin) ≤ 2 * ρ := by linarith
    have hdiv_le := (le_div_iff₀' hcoeff).mpr hmul_le
    refine hdiv_le.trans_eq ?_
    simp only [δ, ρ]
    field_simp
  have hP_ge_min : y iMin ≤ (P *ᵥ y) iMax := by
    calc y iMin = (∑ j, P iMax j) * y iMin := by
          rw [offDiagTransition_row_sum hV hn2 iMax, one_mul]
      _ = ∑ j, P iMax j * y iMin := Finset.sum_mul _ _ _
      _ ≤ ∑ j, P iMax j * y j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hiMin j (Finset.mem_univ _))
            (offDiagTransition_nonneg hV hn2 iMax j)
      _ = (P *ᵥ y) iMax := rfl
  have hP_le_max : (P *ᵥ y) iMin ≤ y iMax := by
    calc (P *ᵥ y) iMin = ∑ j, P iMin j * y j := rfl
      _ ≤ ∑ j, P iMin j * y iMax := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hiMax j (Finset.mem_univ _))
            (offDiagTransition_nonneg hV hn2 iMin j)
      _ = (∑ j, P iMin j) * y iMax := (Finset.sum_mul _ _ _).symm
      _ = y iMax := by rw [offDiagTransition_row_sum hV hn2 iMin, one_mul]
  have hyMax_le : 2 * y iMax ≤ ρ + (y iMax - y iMin) := by
    have hrMax : y iMax + (P *ᵥ y) iMax ≤ ρ := (abs_le.mp (hr_bound iMax)).2
    linarith
  have hyMin_ge : -(ρ + (y iMax - y iMin)) ≤ 2 * y iMin := by
    have hrMin : -ρ ≤ y iMin + (P *ᵥ y) iMin := (abs_le.mp (hr_bound iMin)).1
    linarith
  have hy_abs : |y i| ≤ (1 / 2) * ρ + (1 / 2) * (y iMax - y iMin) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hi_ge : y iMin ≤ y i := hiMin i (Finset.mem_univ _)
      linarith
    · have hi_le : y i ≤ y iMax := hiMax i (Finset.mem_univ _)
      linarith
  have hρ_le : ρ ≤ M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
    have hmM : m ≤ M := hV.lower_le_upper
    calc ρ = M * m / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
          simp only [ρ]
          field_simp
      _ ≤ M * M / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by gcongr
      _ = M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by ring
  calc |(V⁻¹ - diagInvApprox V) i k|
      = |y i| := rfl
    _ ≤ (1 / 2) * ρ + (1 / 2) * (y iMax - y iMin) := hy_abs
    _ ≤ (1 / 2) * (M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)) +
          (1 / 2) * (2 * (((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2)) *
            (M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2))) := by
          gcongr
    _ = (1 / 2 + ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2)) *
          M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by ring

/-- **Yan–Xu entrywise inverse approximation**: for `3 ≤ n` (`n = Fintype.card ι`) and
`IsDiagonallyBalanced V m M`,
`|(V⁻¹ - diagInvApprox V) i k| ≤ (5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * (n - 1) ^ 2)`. -/
theorem IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_le
    {V : _root_.Matrix ι ι ℝ} {m M : ℝ} (hV : IsDiagonallyBalanced V m M)
    (hn : 3 ≤ Fintype.card ι) (i k : ι) :
    |(V⁻¹ - diagInvApprox V) i k| ≤
      (5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
  have hnR : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hn2R : 0 < (Fintype.card ι : ℝ) - 2 := by linarith
  have hfrac : ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2) ≤ 2 :=
    (div_le_iff₀ hn2R).mpr (by linarith)
  have hcoef : 1 / 2 + ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2) ≤ (5 / 2 : ℝ) := by
    linarith
  have hm : 0 < m := hV.pos_lower
  have hM : 0 < M := hV.pos_upper
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hbase_nonneg : 0 ≤ M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by positivity
  refine (hV.abs_inv_sub_diagInvApprox_le_sharp hn i k).trans ?_
  calc (1 / 2 + ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2)) *
          M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)
      = (1 / 2 + ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) - 2)) *
          (M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)) := by ring
    _ ≤ (5 / 2 : ℝ) * (M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcoef hbase_nonneg
    _ = (5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by ring

end YanXu

/-! ### 4. $\ell_\infty$ Operator-Norm Inverse Bounds -/

section LinftyBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Row `ℓ¹` inverse bound**: for `IsDiagonallyBalanced V m M` with `3 ≤ n`
(`n = Fintype.card ι`), every row of `V⁻¹` satisfies `∑ j, |V⁻¹ i j| ≤ 8 * M ^ 2 / (n * m ^ 3)`. -/
theorem IsDiagonallyBalanced.sum_abs_inv_le {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) (i : ι) :
    ∑ j, |V⁻¹ i j| ≤ 8 * M ^ 2 / ((Fintype.card ι : ℝ) * m ^ 3) := by
  have hn2 : 2 ≤ Fintype.card ι := by omega
  have hnR : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (Fintype.card ι : ℝ) := by linarith
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hm : 0 < m := hV.pos_lower
  have hmM : m ≤ M := hV.lower_le_upper
  have hM : 0 < M := hV.pos_upper
  have hsplit : ∀ j, |V⁻¹ i j| ≤ |(V⁻¹ - diagInvApprox V) i j| + |diagInvApprox V i j| := by
    intro j
    simpa [sub_add_cancel] using abs_add_le ((V⁻¹ - diagInvApprox V) i j) (diagInvApprox V i j)
  have hsum_le : ∑ j, |V⁻¹ i j| ≤
      ∑ j, |(V⁻¹ - diagInvApprox V) i j| + ∑ j, |diagInvApprox V i j| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hsplit j
  have hoff_sum : ∑ j, |(V⁻¹ - diagInvApprox V) i j| ≤
      (Fintype.card ι : ℝ) * ((5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)) := by
    have hle : ∑ j, |(V⁻¹ - diagInvApprox V) i j| ≤
        ∑ _j : ι, (5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ hV.abs_inv_sub_diagInvApprox_le hn i j
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hle
  have hdiag_sum : ∑ j, |diagInvApprox V i j| ≤
      (1 / ((Fintype.card ι : ℝ) - 1)) * (M ^ 2 / m ^ 3) := by
    have hsingle : ∑ j, |diagInvApprox V i j| = (V i i)⁻¹ := by
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [diagInvApprox_apply_ne V hji.symm, abs_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), diagInvApprox_apply_self,
        abs_of_pos (inv_pos.mpr (hV.diag_pos hn2 i))]
    rw [hsingle]
    have hVii_inv : (V i i)⁻¹ ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ :=
      inv_anti₀ (mul_pos hn1 hm) (hV.diag_ge i)
    have hm_inv : m⁻¹ ≤ M ^ 2 / m ^ 3 := by
      calc m⁻¹ = m ^ 2 / m ^ 3 := by field_simp
        _ ≤ M ^ 2 / m ^ 3 := by gcongr
    calc (V i i)⁻¹ ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ := hVii_inv
      _ = (1 / ((Fintype.card ι : ℝ) - 1)) * m⁻¹ := by
          field_simp
      _ ≤ (1 / ((Fintype.card ι : ℝ) - 1)) * (M ^ 2 / m ^ 3) := by gcongr
  have hnum_ineq :
      (5 / 2 : ℝ) * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) ^ 2 +
          1 / ((Fintype.card ι : ℝ) - 1) ≤
        8 / (Fintype.card ι : ℝ) := by
    have hden_pos : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2 := by positivity
    rw [div_add_div _ _ (pow_ne_zero 2 hn1.ne') hn1.ne', div_le_div_iff₀
      (mul_pos (pow_pos hn1 2) hn1) hn0]
    have ht : 0 ≤ (Fintype.card ι : ℝ) - 3 := by linarith
    nlinarith [sq_nonneg ((Fintype.card ι : ℝ) - 3)]
  calc ∑ j, |V⁻¹ i j|
      ≤ ∑ j, |(V⁻¹ - diagInvApprox V) i j| + ∑ j, |diagInvApprox V i j| := hsum_le
    _ ≤ (Fintype.card ι : ℝ) * ((5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)) +
          (1 / ((Fintype.card ι : ℝ) - 1)) * (M ^ 2 / m ^ 3) := add_le_add hoff_sum hdiag_sum
    _ = ((5 / 2 : ℝ) * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) ^ 2 +
          1 / ((Fintype.card ι : ℝ) - 1)) * (M ^ 2 / m ^ 3) := by
          field_simp
    _ ≤ (8 / (Fintype.card ι : ℝ)) * (M ^ 2 / m ^ 3) := by gcongr
    _ = 8 * M ^ 2 / ((Fintype.card ι : ℝ) * m ^ 3) := by ring

section OpNorm

open scoped _root_.Matrix.Norms.Operator NNReal

/-- **$\ell_\infty$ operator-norm inverse bound**: for `IsDiagonallyBalanced V m M` with
`3 ≤ n` (`n = Fintype.card ι`), `‖V⁻¹‖ ≤ 8 * M ^ 2 / (n * m ^ 3)` in `Matrix.Norms.Operator`. -/
theorem IsDiagonallyBalanced.linfty_opNorm_inv_le {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) :
    ‖V⁻¹‖ ≤ 8 * M ^ 2 / ((Fintype.card ι : ℝ) * m ^ 3) := by
  have hm : 0 < m := hV.pos_lower
  have hM : 0 < M := hV.pos_upper
  have hn0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hC : 0 ≤ 8 * M ^ 2 / ((Fintype.card ι : ℝ) * m ^ 3) := by positivity
  rw [_root_.Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖V⁻¹ i j‖₊) ≤
      ⟨8 * M ^ 2 / ((Fintype.card ι : ℝ) * m ^ 3), hC⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    change ((∑ j : ι, ‖V⁻¹ i j‖₊ : ℝ≥0) : ℝ) ≤ 8 * M ^ 2 / ((Fintype.card ι : ℝ) * m ^ 3)
    simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hV.sum_abs_inv_le hn i
  exact NNReal.coe_le_coe.mpr hsup

/-- **Vector $\ell_\infty$ inverse bound**: `‖V⁻¹ *ᵥ y‖ ≤ (8 * M ^ 2 / (n * m ^ 3)) * ‖y‖`
whenever `IsDiagonallyBalanced V m M` and `3 ≤ Fintype.card ι`. -/
theorem IsDiagonallyBalanced.linfty_opNorm_inv_mulVec_le {V : _root_.Matrix ι ι ℝ} {m M : ℝ}
    (hV : IsDiagonallyBalanced V m M) (hn : 3 ≤ Fintype.card ι) (y : ι → ℝ) :
    ‖V⁻¹ *ᵥ y‖ ≤ (8 * M ^ 2 / ((Fintype.card ι : ℝ) * m ^ 3)) * ‖y‖ :=
  (_root_.Matrix.linfty_opNorm_mulVec V⁻¹ y).trans
    (mul_le_mul_of_nonneg_right (hV.linfty_opNorm_inv_le hn) (norm_nonneg y))

end OpNorm

end LinftyBounds

/-! ### 5. Quadratic Covariance Residual Bounds -/

section QuadraticResiduals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General quadratic residual bound**: if `IsDiagonallyBalanced V m M` with `3 ≤ n`
(`n = Fintype.card ι`) and `C : Matrix ι ι ℝ` satisfies `|C k l| ≤ K` for all `k, l`, then
for `W = V⁻¹ - diagInvApprox V`,
`|(W * C * Wᵀ) i j| ≤ n ^ 2 * K * ((5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * (n - 1) ^ 2)) ^ 2`. -/
theorem IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_mul_mul_transpose_le
    {V : _root_.Matrix ι ι ℝ} {m M : ℝ} (hV : IsDiagonallyBalanced V m M)
    (hn : 3 ≤ Fintype.card ι) {C : _root_.Matrix ι ι ℝ} {K : ℝ} (hC : ∀ k l, |C k l| ≤ K)
    (i j : ι) :
    |((V⁻¹ - diagInvApprox V) * C * (V⁻¹ - diagInvApprox V)ᵀ) i j| ≤
      (Fintype.card ι : ℝ) ^ 2 * K *
        ((5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)) ^ 2 := by
  let W : _root_.Matrix ι ι ℝ := V⁻¹ - diagInvApprox V
  let B : ℝ := (5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2)
  have hm : 0 < m := hV.pos_lower
  have hM : 0 < M := hV.pos_upper
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have hnR : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    linarith
  have hB_nonneg : 0 ≤ B := by positivity
  have hK_nonneg : 0 ≤ K := (abs_nonneg (C i j)).trans (hC i j)
  have hexpand : (W * C * Wᵀ) i j = ∑ l, ∑ k, W i k * C k l * W j l := by
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, Finset.sum_mul]
  have hW_bound : ∀ a b, |W a b| ≤ B := fun a b ↦ hV.abs_inv_sub_diagInvApprox_le hn a b
  have hterm : ∀ l k, |W i k * C k l * W j l| ≤ K * B ^ 2 := fun l k ↦ by
    rw [abs_mul, abs_mul]
    calc |W i k| * |C k l| * |W j l|
        ≤ B * K * B := by gcongr; exacts [hW_bound i k, hC k l, hW_bound j l]
      _ = K * B ^ 2 := by ring
  calc |(W * C * Wᵀ) i j|
      = |∑ l, ∑ k, W i k * C k l * W j l| := by rw [hexpand]
    _ ≤ ∑ l, |∑ k, W i k * C k l * W j l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ∑ k, |W i k * C k l * W j l| :=
        Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : ι, ∑ _k : ι, K * B ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ hterm l k
    _ = (Fintype.card ι : ℝ) ^ 2 * K * B ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Exact quadratic residual cancellation identity** for symmetric diagonally balanced matrices:
when `IsDiagonallyBalanced V m M`, `3 ≤ Fintype.card ι`, and `V.IsSymm`, setting
`S = diagInvApprox V` and `W = V⁻¹ - S` gives `W * V * Wᵀ = W + (S * V * S - S)`. -/
theorem IsDiagonallyBalanced.inv_sub_diagInvApprox_mul_self_mul_transpose_eq
    {V : _root_.Matrix ι ι ℝ} {m M : ℝ} (hV : IsDiagonallyBalanced V m M)
    (hn : 3 ≤ Fintype.card ι) (hSymm : V.IsSymm) :
    (V⁻¹ - diagInvApprox V) * V * (V⁻¹ - diagInvApprox V)ᵀ =
      (V⁻¹ - diagInvApprox V) + (diagInvApprox V * V * diagInvApprox V - diagInvApprox V) := by
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp (hV.isUnit hn)
  let S : _root_.Matrix ι ι ℝ := diagInvApprox V
  have hWT : (V⁻¹ - S)ᵀ = V⁻¹ - S := by
    rw [_root_.Matrix.transpose_sub, diagInvApprox_transpose, hSymm.inv.eq]
  calc (V⁻¹ - S) * V * (V⁻¹ - S)ᵀ
      = (V⁻¹ * V - S * V) * (V⁻¹ - S) := by rw [hWT, _root_.Matrix.sub_mul]
    _ = (1 - S * V) * (V⁻¹ - S) := by rw [_root_.Matrix.nonsing_inv_mul V hdet]
    _ = (1 - S * V) * V⁻¹ - (1 - S * V) * S := _root_.Matrix.mul_sub _ _ _
    _ = (V⁻¹ - S * (V * V⁻¹)) - (S - S * V * S) := by
        rw [_root_.Matrix.sub_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc,
          _root_.Matrix.sub_mul, _root_.Matrix.one_mul]
    _ = (V⁻¹ - S) + (S * V * S - S) := by
        rw [_root_.Matrix.mul_nonsing_inv V hdet, _root_.Matrix.mul_one]
        abel

/-- **Symmetric quadratic residual bound**: when `IsDiagonallyBalanced V m M`, `3 ≤ n`
(`n = Fintype.card ι`), and `V.IsSymm`, for `W = V⁻¹ - diagInvApprox V`,
`|(W * V * Wᵀ) i j| ≤ (5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * (n - 1) ^ 2) + M / (m ^ 2 * (n - 1) ^ 2)`.
-/
theorem IsDiagonallyBalanced.abs_inv_sub_diagInvApprox_mul_self_mul_transpose_le
    {V : _root_.Matrix ι ι ℝ} {m M : ℝ} (hV : IsDiagonallyBalanced V m M)
    (hn : 3 ≤ Fintype.card ι) (hSymm : V.IsSymm) (i j : ι) :
    |((V⁻¹ - diagInvApprox V) * V * (V⁻¹ - diagInvApprox V)ᵀ) i j| ≤
      (5 / 2 : ℝ) * M ^ 2 / (m ^ 3 * ((Fintype.card ι : ℝ) - 1) ^ 2) +
        M / (m ^ 2 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
  have hn2 : 2 ≤ Fintype.card ι := by omega
  have hm : 0 < m := hV.pos_lower
  have hM : 0 < M := hV.pos_upper
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have hnR : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    linarith
  let S : _root_.Matrix ι ι ℝ := diagInvApprox V
  have hSVS : |(S * V * S - S) i j| ≤ M / (m ^ 2 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
    have hentry : (S * V * S - S) i j = (V i i)⁻¹ * V i j * (V j j)⁻¹ - S i j := by
      simp [S, diagInvApprox_def, _root_.Matrix.diagonal_mul, _root_.Matrix.mul_diagonal]
    rw [hentry]
    by_cases hij : i = j
    · subst hij
      have hne : V i i ≠ 0 := hV.diag_ne_zero hn2 i
      have hzero : (V i i)⁻¹ * V i i * (V i i)⁻¹ - S i i = 0 := by
        dsimp only [S]
        rw [diagInvApprox_apply_self, inv_mul_cancel₀ hne, one_mul, sub_self]
      rw [hzero, abs_zero]
      positivity
    · dsimp only [S]
      rw [diagInvApprox_apply_ne V hij, sub_zero]
      have hnonneg : 0 ≤ (V i i)⁻¹ * V i j * (V j j)⁻¹ :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (hV.diag_pos hn2 i).le) (hV.offDiag_pos hij).le)
          (inv_nonneg.mpr (hV.diag_pos hn2 j).le)
      rw [abs_of_nonneg hnonneg]
      have hden_pos : 0 < ((Fintype.card ι : ℝ) - 1) * m := mul_pos hn1 hm
      have hi_inv : (V i i)⁻¹ ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ :=
        inv_anti₀ hden_pos (hV.diag_ge i)
      have hj_inv : (V j j)⁻¹ ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ :=
        inv_anti₀ hden_pos (hV.diag_ge j)
      have hVij_le : V i j ≤ M := (hV.offDiag_mem_Icc hij).2
      calc (V i i)⁻¹ * V i j * (V j j)⁻¹
          ≤ (((Fintype.card ι : ℝ) - 1) * m)⁻¹ * M * (((Fintype.card ι : ℝ) - 1) * m)⁻¹ :=
            mul_le_mul
              (mul_le_mul hi_inv hVij_le (hV.offDiag_pos hij).le (inv_nonneg.mpr hden_pos.le))
              hj_inv (inv_nonneg.mpr (hV.diag_pos hn2 j).le)
              (mul_nonneg (inv_nonneg.mpr hden_pos.le) hM.le)
        _ = M / (m ^ 2 * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
            field_simp
  rw [hV.inv_sub_diagInvApprox_mul_self_mul_transpose_eq hn hSymm, _root_.Matrix.add_apply]
  exact (abs_add_le _ _).trans
    (add_le_add (hV.abs_inv_sub_diagInvApprox_le hn i j) hSVS)

end QuadraticResiduals

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 3`: there exists a symmetric matrix `V : Matrix (Fin 3) (Fin 3) ℝ`
satisfying `IsDiagonallyBalanced V 1 2` with non-constant off-diagonal entries (`V 0 1 ≠ V 0 2`),
hence invertible (`IsUnit V`). -/
theorem exists_isDiagonallyBalanced_fin_three :
    ∃ V : _root_.Matrix (Fin 3) (Fin 3) ℝ,
      IsDiagonallyBalanced V 1 2 ∧ V.IsSymm ∧ V 0 1 ≠ V 0 2 ∧ IsUnit V := by
  let V : _root_.Matrix (Fin 3) (Fin 3) ℝ := _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 2
    | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2
    | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 4
  have hV : IsDiagonallyBalanced V 1 2 := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [V, Fin.sum_univ_three, Finset.sum_erase_eq_sub] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢
  have hSymm : V.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V]
  have hne : V 0 1 ≠ V 0 2 := by simp [V]
  exact ⟨V, hV, hSymm, hne, hV.isUnit (by norm_num)⟩

/-- Asymmetric non-vacuity witness on `Fin 3`: there exists a non-symmetric matrix
`V : Matrix (Fin 3) (Fin 3) ℝ` satisfying `IsDiagonallyBalanced V 1 2` with non-constant
off-diagonal entries, yet invertible (`IsUnit V`). -/
theorem exists_isDiagonallyBalanced_not_isSymm_fin_three :
    ∃ V : _root_.Matrix (Fin 3) (Fin 3) ℝ,
      IsDiagonallyBalanced V 1 2 ∧ ¬ V.IsSymm ∧ V 0 1 ≠ V 0 2 ∧ IsUnit V := by
  let V : _root_.Matrix (Fin 3) (Fin 3) ℝ := _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 2
    | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 2
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3
  have hV : IsDiagonallyBalanced V 1 2 := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [V, Fin.sum_univ_three, Finset.sum_erase_eq_sub] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢
  have hnotSymm : ¬ V.IsSymm := fun hs ↦ by
    have h01 := congr_fun (congr_fun hs.eq 0) 1
    simp [V] at h01
  have hne : V 0 1 ≠ V 0 2 := by simp [V]
  exact ⟨V, hV, hnotSymm, hne, hV.isUnit (by norm_num)⟩

/-- Dimension-threshold sharpness witness on `Fin 2`: there exists a matrix
`V : Matrix (Fin 2) (Fin 2) ℝ` satisfying `IsDiagonallyBalanced V 1 1` that is singular
(`¬ IsUnit V`). -/
theorem exists_isDiagonallyBalanced_not_isUnit_fin_two :
    ∃ V : _root_.Matrix (Fin 2) (Fin 2) ℝ, IsDiagonallyBalanced V 1 1 ∧ ¬ IsUnit V := by
  let V : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun _ _ ↦ 1
  have hV : IsDiagonallyBalanced V 1 1 := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_, fun i j _ ↦ by simp [V]⟩
    fin_cases i <;> simp [V]
  have hnot : ¬ IsUnit V := by
    rw [_root_.Matrix.isUnit_iff_isUnit_det]
    have hdet : V.det = 0 := by
      rw [_root_.Matrix.det_fin_two]
      simp [V]
    simp [hdet]
  exact ⟨V, hV, hnot⟩

private lemma isDiagonallyBalanced_constOffDiag {n : ℕ} (hn : 3 ≤ n) {m : ℝ} (hm : 0 < m) :
    IsDiagonallyBalanced
      (_root_.Matrix.of fun i j : Fin n ↦ if i = j then ((n : ℝ) - 1) * m else m) m m := by
  refine ⟨hm, le_rfl, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsum : ∑ j ∈ Finset.univ.erase i,
        (if i = j then ((n : ℝ) - 1) * m else m) = ((n : ℝ) - 1) * m := by
      have hconst : ∑ j ∈ Finset.univ.erase i,
          (if i = j then ((n : ℝ) - 1) * m else m) =
          ∑ _j ∈ Finset.univ.erase i, m :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simpa using hsum.symm
  · simp [hij]

private lemma sum_abs_inv_constOffDiag {n : ℕ} (hn : 3 ≤ n) {m : ℝ} (hm : 0 < m) (i : Fin n) :
    ∑ j : Fin n,
        |(_root_.Matrix.of fun a b : Fin n ↦ if a = b then ((n : ℝ) - 1) * m else m)⁻¹ i j| =
      (3 * (n : ℝ) - 4) / (2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * m) := by
  let V : _root_.Matrix (Fin n) (Fin n) ℝ :=
    _root_.Matrix.of fun a b ↦ if a = b then ((n : ℝ) - 1) * m else m
  let a : ℝ := ((((n : ℝ) - 2) * m))⁻¹
  let b : ℝ := -(2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * m)⁻¹
  let W : _root_.Matrix (Fin n) (Fin n) ℝ := _root_.Matrix.of fun x y ↦ (if x = y then a else 0) + b
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hn2 : (n : ℝ) - 2 ≠ 0 := hn2_pos.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have hVW : V * W = 1 := by
    ext x y
    rw [_root_.Matrix.mul_apply]
    have hsplit : ∀ k : Fin n, V x k * W k y =
        (if x = k then ((n : ℝ) - 2) * m else 0) * ((if k = y then a else 0) + b) +
          m * ((if k = y then a else 0) + b) := fun k ↦ by
      by_cases hxk : x = k <;> simp [V, W, hxk]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hS1 : ∑ k : Fin n,
        (if x = k then ((n : ℝ) - 2) * m else 0) * ((if k = y then a else 0) + b) =
        ((n : ℝ) - 2) * m * ((if x = y then a else 0) + b) := by
      rw [Finset.sum_eq_single x
        (fun k _ hkx ↦ by simp [hkx.symm])
        (fun hx ↦ absurd (Finset.mem_univ x) hx)]
      simp
    have hS2 : ∑ k : Fin n, m * ((if k = y then a else 0) + b) =
        m * (a + (n : ℝ) * b) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have ha_sum : ∑ k : Fin n, (if k = y then a else 0) = a := by simp
      have hb_sum : ∑ _k : Fin n, b = (n : ℝ) * b := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [ha_sum, hb_sum]
    rw [hS1, hS2]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, _root_.Matrix.one_apply_eq, a, b]
      field_simp
      ring
    · simp only [hxy, ite_false, _root_.Matrix.one_apply_ne hxy, zero_add, a, b]
      field_simp
      ring
  have hV_inv : V⁻¹ = W := _root_.Matrix.inv_eq_right_inv hVW
  rw [hV_inv]
  have hdiag_pos : 0 < a + b := by
    simp only [a, b]
    have hden_pos : 0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * m := by positivity
    rw [← sub_eq_add_neg, sub_pos, inv_lt_inv₀ hden_pos (mul_pos hn2_pos hm)]
    nlinarith
  have hoff_neg : b < 0 := by
    simp only [b, neg_lt_zero, inv_pos]
    positivity
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |W i j|) (Finset.mem_univ i)]
  have hWii : |W i i| = a + b := by
    simp only [W, _root_.Matrix.of_apply, ite_true]
    exact abs_of_pos hdiag_pos
  have hW_off : ∑ j ∈ Finset.univ.erase i, |W i j| = ((n : ℝ) - 1) * (-b) := by
    have hconst : ∑ j ∈ Finset.univ.erase i, |W i j| = ∑ _j ∈ Finset.univ.erase i, (-b) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [W, _root_.Matrix.of_apply, hij, ite_false, zero_add]
      exact abs_of_neg hoff_neg
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hWii, hW_off]
  simp only [a, b]
  field_simp
  ring

/-- **Inverse scaling sharpness witness**: for every `c₂ > 0` and every `n ≥ 3`, there exist
`m > 0` and `V : Matrix (Fin n) (Fin n) ℝ` with `IsDiagonallyBalanced V m m` such that
`c₂ * m ^ 2 / ((n : ℝ) * m) < ∑ j : Fin n, |V⁻¹ ⟨0, by omega⟩ j|`. This shows that the
`m ^ 3` factor in the denominator of `sum_abs_inv_le` cannot be replaced by `m`. -/
theorem exists_isDiagonallyBalanced_sum_abs_inv_gt_div_mul {c₂ : ℝ} (hc₂ : 0 < c₂)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ (m : ℝ) (V : _root_.Matrix (Fin n) (Fin n) ℝ),
      IsDiagonallyBalanced V m m ∧
        c₂ * m ^ 2 / ((n : ℝ) * m) < ∑ j : Fin n, |V⁻¹ ⟨0, by omega⟩ j| := by
  let m : ℝ := 1 / (c₂ + 1)
  have hm : 0 < m := by positivity
  let V : _root_.Matrix (Fin n) (Fin n) ℝ :=
    _root_.Matrix.of fun a b ↦ if a = b then ((n : ℝ) - 1) * m else m
  have hV : IsDiagonallyBalanced V m m := isDiagonallyBalanced_constOffDiag hn hm
  refine ⟨m, V, hV, ?_⟩
  rw [sum_abs_inv_constOffDiag hn hm ⟨0, by omega⟩]
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hden_pos : 0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * m := by positivity
  have hnm_pos : 0 < (n : ℝ) * m := by positivity
  have hcm : c₂ * m ^ 2 < 1 := by
    have hpos : 0 < (c₂ + 1) ^ 2 := by positivity
    rw [show m = 1 / (c₂ + 1) from rfl, div_pow, one_pow, ← mul_div_assoc,
      mul_one, div_lt_one hpos]
    nlinarith
  have hlow : 1 / ((n : ℝ) * m) <
      (3 * (n : ℝ) - 4) / (2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * m) := by
    rw [div_lt_div_iff₀ hnm_pos hden_pos]
    nlinarith
  have hcmp : c₂ * m ^ 2 / ((n : ℝ) * m) < 1 / ((n : ℝ) * m) :=
    div_lt_div_of_pos_right hcm hnm_pos
  exact hcmp.trans hlow

end Witnesses

end PaperLib.Matrix
