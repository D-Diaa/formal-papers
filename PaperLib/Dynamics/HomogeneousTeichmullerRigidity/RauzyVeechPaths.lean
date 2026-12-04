module

public import PaperLib.Dynamics.Teichmuller.VeechCriterion

/-!
# Combinatorial Rauzy–Veech Paths, Column Sums, and Positive Transition Matrices

Develops the finite combinatorial path calculus on irreducible permutation pairs
`Dynamics.PermPair`:

1. **Combinatorial Rauzy steps and paths (`Dynamics.rvStepPerm`, `Dynamics.rvStepWinner`,
   `Dynamics.rvStepLoser`, `Dynamics.rvStepMat`, `Dynamics.rvPathPerm`, `Dynamics.rvPathMat`)**:
   Type-0 (`false`) and Type-1 (`true`) elementary steps, path concatenation laws, determinant `1`,
   entrywise nonnegativity, diagonal entries `≥ 1`, and column sums `Dynamics.rvColSum` with exact
   updates under right multiplication by `Dynamics.elemAddMat`.
2. **Graph reachability, bounded exit paths, and strict positivity
   (`Dynamics.exists_rvPath_mem_rightLabels`, `Dynamics.exists_shortest_exit_rvPath`,
   `Dynamics.exists_pos_rvPath`)**: every label appears at a right endpoint along some finite path,
   every proper subset admits an exit path of length at most `(card 𝒜)! ^ 2` staying inside the
   subset until its terminal state, and every irreducible permutation pair admits a finite path
   whose transition matrix has all entries at least `1`.

## Main declarations

- `Dynamics.rvStepPerm`, `Dynamics.rvStepWinner`, `Dynamics.rvStepLoser`, `Dynamics.rvStepMat`,
  `Dynamics.rvPathPerm`, `Dynamics.rvPathMat`, `Dynamics.rvColSum`: combinatorial step/path
  operators and matrix column sums.
- `Dynamics.rvColSum_mul_elemAddMat_self`, `Dynamics.rvColSum_mul_elemAddMat_of_ne`: exact column
  sum transitions for elementary Rauzy–Veech steps.
- `Dynamics.exists_rvPath_mem_rightLabels`, `Dynamics.exists_shortest_exit_rvPath`,
  `Dynamics.exists_pos_rvPath`: reachability, bounded exit paths, and positive transition matrices.
-/

@[expose] public section

open Function Set
open scoped Matrix

namespace Dynamics

section CombinatorialPaths

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Elementary combinatorial Rauzy step on permutation pairs: `false` is Type 0 (`rvZeroPerm`),
`true` is Type 1 (`(rvZeroPerm π.swap).swap`). -/
def rvStepPerm (π : PermPair 𝒜) (b : Bool) : PermPair 𝒜 :=
  if b then (rvZeroPerm π.swap).swap else rvZeroPerm π

/-- Definitional unfolding of `Dynamics.rvStepPerm`. -/
lemma rvStepPerm_def (π : PermPair 𝒜) (b : Bool) :
    rvStepPerm π b = if b then (rvZeroPerm π.swap).swap else rvZeroPerm π := rfl

@[simp, grind =] lemma rvStepPerm_false (π : PermPair 𝒜) :
    rvStepPerm π false = rvZeroPerm π := rfl

@[simp, grind =] lemma rvStepPerm_true (π : PermPair 𝒜) :
    rvStepPerm π true = (rvZeroPerm π.swap).swap := rfl

@[simp] lemma rvStepPerm_swap (π : PermPair 𝒜) (b : Bool) :
    rvStepPerm π.swap b = (rvStepPerm π (!b)).swap := by
  cases b <;> simp [rvStepPerm]

/-- Winning label of an elementary Rauzy step (`topRightLabel` for Type 0, `botRightLabel` for
Type 1). -/
def rvStepWinner (π : PermPair 𝒜) (b : Bool) : 𝒜 :=
  if b then botRightLabel π else topRightLabel π

/-- Losing label of an elementary Rauzy step (`botRightLabel` for Type 0, `topRightLabel` for
Type 1). -/
def rvStepLoser (π : PermPair 𝒜) (b : Bool) : 𝒜 :=
  if b then topRightLabel π else botRightLabel π

@[simp, grind =] lemma rvStepWinner_false (π : PermPair 𝒜) :
    rvStepWinner π false = topRightLabel π := rfl

@[simp, grind =] lemma rvStepWinner_true (π : PermPair 𝒜) :
    rvStepWinner π true = botRightLabel π := rfl

@[simp, grind =] lemma rvStepLoser_false (π : PermPair 𝒜) :
    rvStepLoser π false = botRightLabel π := rfl

@[simp, grind =] lemma rvStepLoser_true (π : PermPair 𝒜) :
    rvStepLoser π true = topRightLabel π := rfl

/-- Elementary transition matrix `elemAddMat (winner) (loser)` of a combinatorial Rauzy step. -/
noncomputable def rvStepMat (π : PermPair 𝒜) (b : Bool) : Matrix 𝒜 𝒜 ℤ :=
  elemAddMat (rvStepWinner π b) (rvStepLoser π b)

/-- Definitional unfolding of `Dynamics.rvStepMat`. -/
lemma rvStepMat_def (π : PermPair 𝒜) (b : Bool) :
    rvStepMat π b = elemAddMat (rvStepWinner π b) (rvStepLoser π b) := rfl

@[simp] lemma rvStepMat_false (π : PermPair 𝒜) :
    rvStepMat π false = elemAddMat (topRightLabel π) (botRightLabel π) := rfl

@[simp] lemma rvStepMat_true (π : PermPair 𝒜) :
    rvStepMat π true = elemAddMat (botRightLabel π) (topRightLabel π) := rfl

/-- Combinatorial Rauzy step preserves irreducibility when `2 ≤ Fintype.card 𝒜`. -/
theorem isIrreduciblePermPair_rvStepPerm {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (b : Bool) :
    IsIrreduciblePermPair (rvStepPerm π b) := by
  cases b
  · exact isIrreduciblePermPair_rvZeroPerm hπ hm
  · exact (isIrreduciblePermPair_rvZeroPerm hπ.swap hm).swap

/-- The winner and loser of a combinatorial Rauzy step on an irreducible pair are distinct. -/
lemma rvStepWinner_ne_rvStepLoser {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (b : Bool) :
    rvStepWinner π b ≠ rvStepLoser π b := by
  cases b
  · exact hπ.topRightLabel_ne_botRightLabel hm
  · exact (hπ.topRightLabel_ne_botRightLabel hm).symm

/-- Type-0 step keeps `topRightLabel` unchanged. -/
@[simp] lemma topRightLabel_rvZeroPerm (π : PermPair 𝒜) :
    topRightLabel (rvZeroPerm π) = topRightLabel π := by
  rw [topRightLabel_def, topRightLabel_def, rvZeroPerm_top]

/-- The winner of a combinatorial step remains at one of the two right endpoints after the step. -/
lemma rvStepWinner_mem_rightLabels_after (π : PermPair 𝒜) (b : Bool) :
    rvStepWinner π b = topRightLabel (rvStepPerm π b) ∨
      rvStepWinner π b = botRightLabel (rvStepPerm π b) := by
  cases b
  · exact Or.inl (topRightLabel_rvZeroPerm π).symm
  · refine Or.inr ?_
    rw [rvStepWinner_true, rvStepPerm_true, botRightLabel_swap, topRightLabel_rvZeroPerm,
      topRightLabel_swap]

/-- Permuted state obtained by following a finite list of Rauzy step types `w : List Bool`. -/
def rvPathPerm (π : PermPair 𝒜) : List Bool → PermPair 𝒜
  | [] => π
  | b :: w => rvPathPerm (rvStepPerm π b) w

@[simp, grind =] lemma rvPathPerm_nil (π : PermPair 𝒜) : rvPathPerm π [] = π := rfl

@[simp, grind =] lemma rvPathPerm_cons (π : PermPair 𝒜) (b : Bool) (w : List Bool) :
    rvPathPerm π (b :: w) = rvPathPerm (rvStepPerm π b) w := rfl

@[simp, grind =] lemma rvPathPerm_append (π : PermPair 𝒜) (w₁ w₂ : List Bool) :
    rvPathPerm π (w₁ ++ w₂) = rvPathPerm (rvPathPerm π w₁) w₂ := by
  induction w₁ generalizing π with
  | nil => rfl
  | cons b w ih => simp [ih]

/-- Irreducibility is preserved along any finite combinatorial Rauzy path. -/
theorem isIrreduciblePermPair_rvPathPerm {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (w : List Bool) :
    IsIrreduciblePermPair (rvPathPerm π w) := by
  induction w generalizing π with
  | nil => exact hπ
  | cons b w ih => exact ih (isIrreduciblePermPair_rvStepPerm hπ hm b)

/-- Cumulative integer transition matrix along a finite combinatorial Rauzy path `w : List Bool`. -/
noncomputable def rvPathMat (π : PermPair 𝒜) : List Bool → Matrix 𝒜 𝒜 ℤ
  | [] => let := Classical.typeDecidableEq 𝒜; 1
  | b :: w => rvStepMat π b * rvPathMat (rvStepPerm π b) w

@[simp, grind =] lemma rvPathMat_nil (π : PermPair 𝒜) :
    rvPathMat π [] = (let := Classical.typeDecidableEq 𝒜; 1) := rfl

lemma rvPathMat_nil_of_decidableEq [DecidableEq 𝒜] (π : PermPair 𝒜) :
    rvPathMat π [] = 1 := by
  ext i j; simp [rvPathMat_nil, Matrix.one_apply]

@[simp, grind =] lemma rvPathMat_cons (π : PermPair 𝒜) (b : Bool) (w : List Bool) :
    rvPathMat π (b :: w) = rvStepMat π b * rvPathMat (rvStepPerm π b) w := rfl

@[simp, grind =] lemma rvPathMat_append (π : PermPair 𝒜) (w₁ w₂ : List Bool) :
    rvPathMat π (w₁ ++ w₂) = rvPathMat π w₁ * rvPathMat (rvPathPerm π w₁) w₂ := by
  classical
  induction w₁ generalizing π with
  | nil => rw [List.nil_append, rvPathPerm_nil, rvPathMat_nil_of_decidableEq, Matrix.one_mul]
  | cons b w ih => simp [ih, Matrix.mul_assoc]

/-- Determinant `1` for any elementary combinatorial Rauzy matrix on an irreducible pair. -/
lemma det_rvStepMat [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (b : Bool) : (rvStepMat π b).det = 1 := by
  rw [rvStepMat_def, elemAddMat_eq_transvection]
  exact Matrix.det_transvection_of_ne _ _ (rvStepWinner_ne_rvStepLoser hπ hm b) 1

/-- Determinant `1` for any finite combinatorial Rauzy path matrix on an irreducible pair. -/
theorem det_rvPathMat [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (w : List Bool) : (rvPathMat π w).det = 1 := by
  induction w generalizing π with
  | nil => rw [rvPathMat_nil_of_decidableEq, Matrix.det_one]
  | cons b w ih =>
    rw [rvPathMat_cons, Matrix.det_mul, det_rvStepMat hπ hm b,
      ih (isIrreduciblePermPair_rvStepPerm hπ hm b), one_mul]

/-- Every entry of `rvStepMat π b` is nonnegative. -/
lemma rvStepMat_nonneg (π : PermPair 𝒜) (b : Bool) (α β : 𝒜) :
    0 ≤ rvStepMat π b α β := by
  rw [rvStepMat_def, elemAddMat_apply]; dsimp only; split_ifs <;> omega

/-- Every diagonal entry of `rvStepMat π b` equals `1` on an irreducible pair. -/
lemma rvStepMat_diag {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (b : Bool) (α : 𝒜) : rvStepMat π b α α = 1 := by
  have hne := rvStepWinner_ne_rvStepLoser hπ hm b
  rw [rvStepMat_def, elemAddMat_apply]; dsimp only
  simp [show ¬ (α = rvStepWinner π b ∧ α = rvStepLoser π b) from fun h ↦ hne (h.1 ▸ h.2)]

/-- Every entry of `rvPathMat π w` is nonnegative. -/
theorem rvPathMat_nonneg (π : PermPair 𝒜) (w : List Bool) (α β : 𝒜) :
    0 ≤ rvPathMat π w α β := by
  classical
  induction w generalizing π α β with
  | nil => rw [rvPathMat_nil_of_decidableEq, Matrix.one_apply]; split_ifs <;> omega
  | cons b w ih =>
    rw [rvPathMat_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun γ _ ↦ mul_nonneg (rvStepMat_nonneg π b α γ) (ih _ γ β)

/-- Every diagonal entry of `rvPathMat π w` is at least `1` on an irreducible pair. -/
theorem one_le_rvPathMat_diag {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (w : List Bool) (α : 𝒜) :
    1 ≤ rvPathMat π w α α := by
  classical
  induction w generalizing π with
  | nil => rw [rvPathMat_nil_of_decidableEq, Matrix.one_apply_eq]
  | cons b w ih =>
    rw [rvPathMat_cons, Matrix.mul_apply]
    have hdiag : 1 ≤ rvStepMat π b α α * rvPathMat (rvStepPerm π b) w α α := by
      rw [rvStepMat_diag hπ hm b α, one_mul]
      exact ih (isIrreduciblePermPair_rvStepPerm hπ hm b)
    exact hdiag.trans (Finset.single_le_sum
      (fun γ _ ↦ mul_nonneg (rvStepMat_nonneg π b α γ) (rvPathMat_nonneg _ w γ α))
      (Finset.mem_univ α))

end CombinatorialPaths

section MatrixColSum

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Column sum `q_j(B) = ∑_i B_{i, j}` of an integer matrix `B`. -/
def rvColSum (B : Matrix 𝒜 𝒜 ℤ) (j : 𝒜) : ℤ := ∑ i : 𝒜, B i j

/-- Definitional unfolding of `Dynamics.rvColSum`. -/
lemma rvColSum_def (B : Matrix 𝒜 𝒜 ℤ) (j : 𝒜) : rvColSum B j = ∑ i : 𝒜, B i j := rfl

@[simp] lemma rvColSum_one [DecidableEq 𝒜] (j : 𝒜) :
    rvColSum (1 : Matrix 𝒜 𝒜 ℤ) j = 1 := by
  rw [rvColSum_def]; simp [Matrix.one_apply]

/-- Column sum formula for matrix multiplication: `q_j(B * C) = ∑_k q_k(B) * C_{k, j}`. -/
lemma rvColSum_mul (B C : Matrix 𝒜 𝒜 ℤ) (j : 𝒜) :
    rvColSum (B * C) j = ∑ k : 𝒜, rvColSum B k * C k j := by
  simp only [rvColSum_def, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Right multiplication by `elemAddMat w l` (`w ≠ l`) adds column `w` to column `l`. -/
theorem rvColSum_mul_elemAddMat_self (B : Matrix 𝒜 𝒜 ℤ) {w l : 𝒜} :
    rvColSum (B * elemAddMat w l) l = rvColSum B l + rvColSum B w := by
  classical
  rw [rvColSum_mul]
  have hentry : ∀ k : 𝒜, elemAddMat w l k l =
      (if k = l then 1 else 0) + (if k = w then 1 else 0) := fun k ↦ by
    rw [elemAddMat_apply]; dsimp only
    split_ifs <;> simp_all
  simp_rw [hentry, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl; simp [hkl]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  · rw [Finset.sum_eq_single w]
    · simp
    · intro k _ hkw; simp [hkw]
    · intro hw; exact absurd (Finset.mem_univ w) hw

/-- Right multiplication by `elemAddMat w l` leaves every column `j ≠ l` unchanged. -/
theorem rvColSum_mul_elemAddMat_of_ne (B : Matrix 𝒜 𝒜 ℤ) {w l j : 𝒜} (hjl : j ≠ l) :
    rvColSum (B * elemAddMat w l) j = rvColSum B j := by
  classical
  rw [rvColSum_mul]
  have hentry : ∀ k : 𝒜, elemAddMat w l k j = if k = j then 1 else 0 := fun k ↦ by
    rw [elemAddMat_apply]; dsimp only
    have hnot : ¬ (k = w ∧ j = l) := fun h ↦ hjl h.2
    simp [hnot]
  simp_rw [hentry]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Nonnegative matrices with diagonal entries `≥ 1` have all column sums `≥ 1`. -/
lemma one_le_rvColSum_of_nonneg_diag {B : Matrix 𝒜 𝒜 ℤ} (hnn : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ j, 1 ≤ B j j) (j : 𝒜) : 1 ≤ rvColSum B j :=
  (hdiag j).trans (Finset.single_le_sum (fun i _ ↦ hnn i j) (Finset.mem_univ j))

/-- Every column sum of `rvPathMat π w` is at least `1` on an irreducible pair. -/
lemma one_le_rvColSum_rvPathMat [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (w : List Bool) (j : 𝒜) :
    1 ≤ rvColSum (rvPathMat π w) j :=
  one_le_rvColSum_of_nonneg_diag (rvPathMat_nonneg π w) (one_le_rvPathMat_diag hπ hm w) j

/-- Right multiplication by a nonnegative matrix with diagonal `≥ 1` never decreases column sums. -/
lemma rvColSum_le_mul_of_nonneg_diag {B C : Matrix 𝒜 𝒜 ℤ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j) (hCd : ∀ j, 1 ≤ C j j) (j : 𝒜) :
    rvColSum B j ≤ rvColSum (B * C) j := by
  rw [rvColSum_mul]
  have hBcol : ∀ k, 0 ≤ rvColSum B k := fun k ↦ Finset.sum_nonneg fun i _ ↦ hB i k
  have hterm : rvColSum B j ≤ rvColSum B j * C j j := by nlinarith [hBcol j, hCd j]
  exact hterm.trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hBcol k) (hC k j))
    (Finset.mem_univ j))

/-- Sum of coordinates of `B *ᵥ v` equals `∑ j, (rvColSum B j : ℝ) * v j`. -/
lemma ietTotalLength_mulVec_eq_sum_rvColSum (B : Matrix 𝒜 𝒜 ℤ) (v : 𝒜 → ℝ) :
    ietTotalLength (B.map (Int.cast : ℤ → ℝ) *ᵥ v) = ∑ j : 𝒜, (rvColSum B j : ℝ) * v j := by
  rw [ietTotalLength_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, rvColSum_def, Int.cast_sum,
    Finset.sum_mul]
  exact Finset.sum_comm

end MatrixColSum

/-! ### 2. Graph Reachability, Shortest Exit Paths, and Positive Transition Matrices -/

section Positivity

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma bot_lt_bot_topRight_of_never_right {π : PermPair 𝒜}
    {W : Set 𝒜} (hW_disj : ∀ (w : List Bool) (x : 𝒜), x ∈ W →
      x ≠ topRightLabel (rvPathPerm π w) ∧ x ≠ botRightLabel (rvPathPerm π w))
    {w : List Bool} {x : 𝒜} (hxW : x ∈ W) :
    ((rvPathPerm π w).bot x : ℕ) <
      ((rvPathPerm π w).bot (topRightLabel (rvPathPerm π w)) : ℕ) := by
  by_contra hnot
  push Not at hnot
  have hlt : ((rvPathPerm π w).bot (topRightLabel (rvPathPerm π w)) : ℕ) <
      ((rvPathPerm π w).bot x : ℕ) := by
    refine lt_of_le_of_ne hnot fun heq ↦ ?_
    have hxe : x = topRightLabel (rvPathPerm π w) :=
      (rvPathPerm π w).bot.injective (Fin.ext heq.symm)
    exact (hW_disj w x hxW).1 hxe
  suffices hpush : ∀ (d : ℕ) (u : List Bool),
      ((rvPathPerm π u).bot (topRightLabel (rvPathPerm π u)) : ℕ) <
        ((rvPathPerm π u).bot x : ℕ) →
      Fintype.card 𝒜 - 1 - ((rvPathPerm π u).bot x : ℕ) = d → False by
    exact hpush _ w hlt rfl
  intro d
  induction d with
  | zero =>
    intro u _ hd
    have hlast : ((rvPathPerm π u).bot x : ℕ) = Fintype.card 𝒜 - 1 := by
      have := ((rvPathPerm π u).bot x).isLt; omega
    exact (hW_disj u x hxW).2 (bot_eq_botRightLabel_iff.mpr hlast)
  | succ k ih =>
    intro u hltu hd
    let ρ := rvPathPerm π u
    have hd' : Fintype.card 𝒜 - 1 - (ρ.bot x : ℕ) = k + 1 := hd
    have hltu' : (ρ.bot (topRightLabel ρ) : ℕ) < (ρ.bot x : ℕ) := hltu
    have hx_lt_last : (ρ.bot x : ℕ) + 1 < Fintype.card 𝒜 := by
      have := (ρ.bot x).isLt; omega
    have hstep_perm : rvPathPerm π (u ++ [false]) = rvZeroPerm ρ := by simp [ρ]
    have hstep_bot_x : ((rvPathPerm π (u ++ [false])).bot x : ℕ) = (ρ.bot x : ℕ) + 1 := by
      rw [hstep_perm, rvZeroPerm_bot_apply]
      exact coe_rvCycle_of_gt_of_lt hltu' hx_lt_last
    have hstep_bot_top : ((rvPathPerm π (u ++ [false])).bot
        (topRightLabel (rvPathPerm π (u ++ [false]))) : ℕ) =
        (ρ.bot (topRightLabel ρ) : ℕ) := by
      rw [hstep_perm, topRightLabel_rvZeroPerm, rvZeroPerm_bot_apply]
      exact coe_rvCycle_of_le le_rfl
    exact ih (u ++ [false]) (by omega) (by omega)

private lemma top_lt_top_botRight_of_never_right {π : PermPair 𝒜}
    {W : Set 𝒜} (hW_disj : ∀ (w : List Bool) (x : 𝒜), x ∈ W →
      x ≠ topRightLabel (rvPathPerm π w) ∧ x ≠ botRightLabel (rvPathPerm π w))
    {w : List Bool} {x : 𝒜} (hxW : x ∈ W) :
    ((rvPathPerm π w).top x : ℕ) <
      ((rvPathPerm π w).top (botRightLabel (rvPathPerm π w)) : ℕ) := by
  have hpath_swap : ∀ (ρ : PermPair 𝒜) (u : List Bool),
      rvPathPerm ρ.swap u = (rvPathPerm ρ (u.map (!·))).swap := by
    intro ρ u
    induction u generalizing ρ with
    | nil => rfl
    | cons b t ih =>
      rw [rvPathPerm_cons, rvStepPerm_swap, List.map_cons, rvPathPerm_cons, ih]
  have hW_swap : ∀ (u : List Bool) (y : 𝒜), y ∈ W →
      y ≠ topRightLabel (rvPathPerm π.swap u) ∧ y ≠ botRightLabel (rvPathPerm π.swap u) := by
    intro u y hy
    rw [hpath_swap π u, topRightLabel_swap, botRightLabel_swap]
    exact ⟨(hW_disj (u.map (!·)) y hy).2, (hW_disj (u.map (!·)) y hy).1⟩
  have hmap_inv : ∀ u : List Bool, (u.map (!·)).map (!·) = u := fun u ↦ by
    induction u with
    | nil => rfl
    | cons b t ih => simp [ih]
  have h := bot_lt_bot_topRight_of_never_right hW_swap (w := w.map (!·)) hxW
  rw [hpath_swap π, hmap_inv w, PermPair.swap_bot, topRightLabel_swap] at h
  exact h

omit [Nonempty 𝒜] in
private lemma card_filter_equiv_lt (e : 𝒜 ≃ Fin (Fintype.card 𝒜)) (k : ℕ)
    (hk : k ≤ Fintype.card 𝒜) :
    (Finset.univ.filter fun y : 𝒜 ↦ (e y : ℕ) < k).card = k := by
  trans (Finset.range k).card
  · exact Finset.card_bij (fun y _ ↦ (e y : ℕ))
      (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
      (fun a _ b _ h ↦ e.injective (Fin.ext h))
      (fun r hr ↦ ⟨e.symm ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hr]⟩, by simp⟩)
  · exact Finset.card_range k

/-- **Reachability Lemma**: from any irreducible permutation pair `π` (`2 ≤ |𝒜|`), every label
`u : 𝒜` appears as `topRightLabel` or `botRightLabel` along some finite Rauzy path. -/
theorem exists_rvPath_mem_rightLabels {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (u : 𝒜) :
    ∃ w : List Bool, u = topRightLabel (rvPathPerm π w) ∨ u = botRightLabel (rvPathPerm π w) := by
  classical
  let W : Set 𝒜 := {x | ∀ w : List Bool,
    x ≠ topRightLabel (rvPathPerm π w) ∧ x ≠ botRightLabel (rvPathPerm π w)}
  by_contra hu
  push Not at hu
  have huW : u ∈ W := hu
  have hW_disj : ∀ (w : List Bool) (x : 𝒜), x ∈ W →
      x ≠ topRightLabel (rvPathPerm π w) ∧ x ≠ botRightLabel (rvPathPerm π w) := fun w x hx ↦ hx w
  have hfix : ∀ (w : List Bool) (x : 𝒜), x ∈ W →
      (rvPathPerm π w).top x = π.top x ∧ (rvPathPerm π w).bot x = π.bot x := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro x _; exact ⟨rfl, rfl⟩
    | append_singleton w b ih =>
      intro x hxW
      obtain ⟨ht, hb⟩ := ih x hxW
      let ρ := rvPathPerm π w
      have hperm : rvPathPerm π (w ++ [b]) = rvStepPerm ρ b := by simp [ρ]
      rw [hperm]
      cases b
      · rw [rvStepPerm_false]
        refine ⟨by simpa [rvZeroPerm_top] using ht, ?_⟩
        apply Fin.ext
        rw [rvZeroPerm_bot_apply,
          coe_rvCycle_of_le (bot_lt_bot_topRight_of_never_right hW_disj (w := w) hxW).le]
        exact congrArg Fin.val hb
      · rw [rvStepPerm_true]
        refine ⟨?_, by simpa [PermPair.swap_bot, rvZeroPerm_top] using hb⟩
        apply Fin.ext
        rw [PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot, topRightLabel_swap,
          coe_rvCycle_of_le (top_lt_top_botRight_of_never_right hW_disj (w := w) hxW).le]
        exact congrArg Fin.val ht
  let Wfin : Finset 𝒜 := Finset.univ.filter fun x ↦ x ∈ W
  have hWne : Wfin.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huW⟩⟩
  let mt : ℕ := Wfin.sup' hWne fun x ↦ (π.top x : ℕ)
  let mb : ℕ := Wfin.sup' hWne fun x ↦ (π.bot x : ℕ)
  obtain ⟨xt, hxt_mem, hxt_eq⟩ := Finset.exists_mem_eq_sup' hWne fun x ↦ (π.top x : ℕ)
  obtain ⟨xb, hxb_mem, hxb_eq⟩ := Finset.exists_mem_eq_sup' hWne fun x ↦ (π.bot x : ℕ)
  have hxt_mt : mt = (π.top xt : ℕ) := hxt_eq
  have hxb_mb : mb = (π.bot xb : ℕ) := hxb_eq
  have hxtW : xt ∈ W := (Finset.mem_filter.mp hxt_mem).2
  have hxbW : xb ∈ W := (Finset.mem_filter.mp hxb_mem).2
  have hmt_lt : mt < Fintype.card 𝒜 - 1 := by
    rw [hxt_mt]; exact top_lt_card_sub_one_iff.mpr (hW_disj [] xt hxtW).1
  have hmb_lt : mb < Fintype.card 𝒜 - 1 := by
    rw [hxb_mb]; exact bot_lt_card_sub_one_iff.mpr (hW_disj [] xb hxbW).2
  have hdown_top : ∀ y : 𝒜, (π.top y : ℕ) ≤ mt → y ∈ W := by
    intro y hy
    have hy_fix : ∀ w : List Bool, (rvPathPerm π w).top y = π.top y := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w b ih =>
        let ρ := rvPathPerm π w
        have hperm : rvPathPerm π (w ++ [b]) = rvStepPerm ρ b := by simp [ρ]
        rw [hperm]
        cases b
        · rw [rvStepPerm_false, rvZeroPerm_top]; exact ih
        · rw [rvStepPerm_true]
          apply Fin.ext
          rw [PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot, topRightLabel_swap]
          have hle : (ρ.top y : ℕ) ≤ (ρ.top (botRightLabel ρ) : ℕ) := by
            have h1 : (ρ.top y : ℕ) = (π.top y : ℕ) := congrArg Fin.val ih
            have h2 : (ρ.top xt : ℕ) = (π.top xt : ℕ) := congrArg Fin.val (hfix w xt hxtW).1
            have h3 : (ρ.top xt : ℕ) < (ρ.top (botRightLabel ρ) : ℕ) :=
              top_lt_top_botRight_of_never_right hW_disj (w := w) hxtW
            omega
          rw [coe_rvCycle_of_le hle]
          exact congrArg Fin.val ih
    intro w
    have hty := congrArg Fin.val (hy_fix w)
    have htx := congrArg Fin.val (hfix w xt hxtW).1
    have hlt_br := top_lt_top_botRight_of_never_right hW_disj (w := w) hxtW
    refine ⟨top_lt_card_sub_one_iff.mp (by omega), fun heq ↦ ?_⟩
    rw [← heq] at hlt_br
    omega
  have hdown_bot : ∀ y : 𝒜, (π.bot y : ℕ) ≤ mb → y ∈ W := by
    intro y hy
    have hy_fix : ∀ w : List Bool, (rvPathPerm π w).bot y = π.bot y := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w b ih =>
        let ρ := rvPathPerm π w
        have hperm : rvPathPerm π (w ++ [b]) = rvStepPerm ρ b := by simp [ρ]
        rw [hperm]
        cases b
        · rw [rvStepPerm_false]
          apply Fin.ext
          rw [rvZeroPerm_bot_apply]
          have hle : (ρ.bot y : ℕ) ≤ (ρ.bot (topRightLabel ρ) : ℕ) := by
            have h1 : (ρ.bot y : ℕ) = (π.bot y : ℕ) := congrArg Fin.val ih
            have h2 : (ρ.bot xb : ℕ) = (π.bot xb : ℕ) := congrArg Fin.val (hfix w xb hxbW).2
            have h3 : (ρ.bot xb : ℕ) < (ρ.bot (topRightLabel ρ) : ℕ) :=
              bot_lt_bot_topRight_of_never_right hW_disj (w := w) hxbW
            omega
          rw [coe_rvCycle_of_le hle]
          exact congrArg Fin.val ih
        · rw [rvStepPerm_true, PermPair.swap_bot, rvZeroPerm_top]; exact ih
    intro w
    have hby := congrArg Fin.val (hy_fix w)
    have hbx := congrArg Fin.val (hfix w xb hxbW).2
    have hlt_tr := bot_lt_bot_topRight_of_never_right hW_disj (w := w) hxbW
    refine ⟨fun heq ↦ ?_, bot_lt_card_sub_one_iff.mp (by omega)⟩
    rw [← heq] at hlt_tr; omega
  have hW_top : W = {y : 𝒜 | (π.top y : ℕ) < mt + 1} := by
    ext y
    refine ⟨fun hy ↦ Nat.lt_succ_of_le (Finset.le_sup' (fun x ↦ (π.top x : ℕ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)),
      fun hy ↦ hdown_top y (Nat.lt_succ_iff.mp hy)⟩
  have hW_bot : W = {y : 𝒜 | (π.bot y : ℕ) < mb + 1} := by
    ext y
    refine ⟨fun hy ↦ Nat.lt_succ_of_le (Finset.le_sup' (fun x ↦ (π.bot x : ℕ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)),
      fun hy ↦ hdown_bot y (Nat.lt_succ_iff.mp hy)⟩
  have hmt_eq_mb : mt + 1 = mb + 1 := by
    have hft : (Finset.univ.filter fun y : 𝒜 ↦ (π.top y : ℕ) < mt + 1) =
        Finset.univ.filter fun y : 𝒜 ↦ (π.bot y : ℕ) < mb + 1 := by
      ext y
      have h1 : y ∈ {z : 𝒜 | (π.top z : ℕ) < mt + 1} ↔
          y ∈ {z : 𝒜 | (π.bot z : ℕ) < mb + 1} := by
        rw [← hW_top, ← hW_bot]
      simpa using h1
    have hc := congrArg Finset.card hft
    rw [card_filter_equiv_lt π.top (mt + 1) (by omega),
      card_filter_equiv_lt π.bot (mb + 1) (by omega)] at hc
    exact hc
  refine isIrreduciblePermPair_iff.mp hπ (mt + 1) (by omega) (by omega) ?_
  rw [← hW_top, hW_bot, ← hmt_eq_mb]

/-- Uniform upper bound `(card α)! ^ 2` on the number of permutation pairs on `α`. -/
def rvMaxPermCount (α : Type*) [Fintype α] : ℕ :=
  (Fintype.card α).factorial ^ 2

/-- **Bounded Shortest Exit Path**: for any irreducible `π` (`2 ≤ |𝒜|`) and proper subset
`L ⊂ Finset.univ`, there exists a path `w` of length `≤ rvMaxPermCount 𝒜` whose intermediate
states all have both rightmost labels inside `L` and whose terminal state has a rightmost label
outside `L`. -/
theorem exists_shortest_exit_rvPath {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {L : Finset 𝒜} (hL : L ≠ Finset.univ) :
    ∃ w : List Bool,
      w.length ≤ rvMaxPermCount 𝒜 ∧
      (∀ k < w.length,
        topRightLabel (rvPathPerm π (w.take k)) ∈ L ∧
        botRightLabel (rvPathPerm π (w.take k)) ∈ L) ∧
      (topRightLabel (rvPathPerm π w) ∉ L ∨ botRightLabel (rvPathPerm π w) ∉ L) := by
  classical
  have hex_out : ∃ u : 𝒜, u ∉ L := by
    by_contra hall; push Not at hall
    exact hL (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨u, hu⟩ := hex_out
  obtain ⟨w₀, hw₀⟩ := exists_rvPath_mem_rightLabels hπ hm u
  have hex_len : ∃ m : ℕ, ∃ w : List Bool, w.length = m ∧
      (topRightLabel (rvPathPerm π w) ∉ L ∨ botRightLabel (rvPathPerm π w) ∉ L) :=
    ⟨w₀.length, w₀, rfl, hw₀.elim (fun h ↦ Or.inl (h ▸ hu)) (fun h ↦ Or.inr (h ▸ hu))⟩
  let m := Nat.find hex_len
  obtain ⟨w, hlen, hexit⟩ := Nat.find_spec hex_len
  have hmid : ∀ k < w.length,
      topRightLabel (rvPathPerm π (w.take k)) ∈ L ∧
      botRightLabel (rvPathPerm π (w.take k)) ∈ L := by
    intro k hk
    by_contra hnot
    rw [not_and_or] at hnot
    exact Nat.find_min hex_len (hlen ▸ hk) ⟨w.take k, List.length_take_of_le hk.le, hnot⟩
  have hlen_le : w.length ≤ rvMaxPermCount 𝒜 := by
    by_contra hgt
    push Not at hgt
    have hcard_e : Fintype.card (𝒜 ≃ Fin (Fintype.card 𝒜)) = (Fintype.card 𝒜).factorial := by
      have hcongr : (𝒜 ≃ Fin (Fintype.card 𝒜)) ≃ Equiv.Perm (Fin (Fintype.card 𝒜)) :=
        Equiv.equivCongr (Fintype.equivFin 𝒜) (Equiv.refl _)
      rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
    have hcard_lt : Fintype.card ((𝒜 ≃ Fin (Fintype.card 𝒜)) × (𝒜 ≃ Fin (Fintype.card 𝒜))) <
        Fintype.card (Fin w.length) := by
      rw [Fintype.card_prod, hcard_e, ← sq, Fintype.card_fin]
      exact hgt
    obtain ⟨i, j, hij, heq_prod⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun k : Fin w.length ↦
        ((rvPathPerm π (w.take k.1)).top, (rvPathPerm π (w.take k.1)).bot)) hcard_lt
    have heq : rvPathPerm π (w.take i.1) = rvPathPerm π (w.take j.1) := by
      have ht := congrArg Prod.fst heq_prod
      have hb := congrArg Prod.snd heq_prod
      cases hi : rvPathPerm π (w.take i.1)
      cases hj : rvPathPerm π (w.take j.1)
      simp only [hi, hj] at ht hb
      congr 1
    have hlt_ord : ∀ a b : Fin w.length, a.1 < b.1 →
        rvPathPerm π (w.take a.1) = rvPathPerm π (w.take b.1) → False := by
      intro a b hab heq'
      let w' : List Bool := w.take a.1 ++ w.drop b.1
      have hlen' : w'.length < m := by
        simp only [w', List.length_append, List.length_take_of_le a.isLt.le, List.length_drop]
        omega
      have hperm' : rvPathPerm π w' = rvPathPerm π w := by
        rw [rvPathPerm_append, heq', ← rvPathPerm_append, List.take_append_drop]
      exact Nat.find_min hex_len hlen' ⟨w', rfl, hperm'.symm ▸ hexit⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt'
    · exact hlt_ord i j hlt heq
    · exact hlt_ord j i hgt' heq.symm
  exact ⟨w, hlen_le, hmid, hexit⟩

private lemma exists_straddle_rvPath {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {U : Finset 𝒜} (hUne : U.Nonempty) (hUprop : U ≠ Finset.univ) :
    ∃ w : List Bool,
      (topRightLabel (rvPathPerm π w) ∈ U ∧ botRightLabel (rvPathPerm π w) ∉ U) ∨
      (botRightLabel (rvPathPerm π w) ∈ U ∧ topRightLabel (rvPathPerm π w) ∉ U) := by
  classical
  by_cases hboth_in : topRightLabel π ∈ U ∧ botRightLabel π ∈ U
  · obtain ⟨w, _, hmid, hexit⟩ := exists_shortest_exit_rvPath hπ hm hUprop
    have hw_pos : 1 ≤ w.length := by
      by_contra h0
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact hexit.elim (fun h ↦ h hboth_in.1) (fun h ↦ h hboth_in.2)
    have hprev := hmid (w.length - 1) (by omega)
    let w_pre := w.take (w.length - 1)
    let b := w[w.length - 1]'(by omega)
    have hw_eq : w = w_pre ++ [b] := by
      have hdrop : w.drop (w.length - 1) = [b] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
      rw [← List.take_append_drop (w.length - 1) w, hdrop]
    have hwin_in : rvStepWinner (rvPathPerm π w_pre) b ∈ U := by
      cases b
      · exact hprev.1
      · exact hprev.2
    have hwin_after := rvStepWinner_mem_rightLabels_after (rvPathPerm π w_pre) b
    have hperm_eq : rvPathPerm π w = rvStepPerm (rvPathPerm π w_pre) b := by
      rw [hw_eq, rvPathPerm_append]; rfl
    rw [← hperm_eq] at hwin_after
    refine ⟨w, ?_⟩
    rcases hwin_after with ht | hb
    · rw [← ht] at hexit
      rcases hexit with hnt | hnb
      · exact absurd hwin_in hnt
      · exact Or.inl ⟨ht ▸ hwin_in, hnb⟩
    · rw [← hb] at hexit
      rcases hexit with hnt | hnb
      · exact Or.inr ⟨hb ▸ hwin_in, hnt⟩
      · exact absurd hwin_in hnb
  · by_cases hboth_out : topRightLabel π ∉ U ∧ botRightLabel π ∉ U
    · have hUc_ne : Uᶜ ≠ Finset.univ := by
        intro h
        obtain ⟨u, hu⟩ := hUne
        have : u ∈ Uᶜ := h ▸ Finset.mem_univ u
        exact (Finset.mem_compl.mp this) hu
      obtain ⟨w, _, hmid, hexit⟩ := exists_shortest_exit_rvPath hπ hm hUc_ne
      have hw_pos : 1 ≤ w.length := by
        by_contra h0
        have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        exact hexit.elim (fun h ↦ h (Finset.mem_compl.mpr hboth_out.1))
          (fun h ↦ h (Finset.mem_compl.mpr hboth_out.2))
      have hprev := hmid (w.length - 1) (by omega)
      let w_pre := w.take (w.length - 1)
      let b := w[w.length - 1]'(by omega)
      have hw_eq : w = w_pre ++ [b] := by
        have hdrop : w.drop (w.length - 1) = [b] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
        rw [← List.take_append_drop (w.length - 1) w, hdrop]
      have hwin_out : rvStepWinner (rvPathPerm π w_pre) b ∉ U := by
        cases b
        · exact Finset.mem_compl.mp hprev.1
        · exact Finset.mem_compl.mp hprev.2
      have hwin_after := rvStepWinner_mem_rightLabels_after (rvPathPerm π w_pre) b
      have hperm_eq : rvPathPerm π w = rvStepPerm (rvPathPerm π w_pre) b := by
        rw [hw_eq, rvPathPerm_append]; rfl
      rw [← hperm_eq] at hwin_after
      refine ⟨w, ?_⟩
      rcases hwin_after with ht | hb
      · rcases hexit with hnt | hnb
        · exact absurd (Finset.mem_compl.mpr (ht ▸ hwin_out)) hnt
        · exact Or.inr ⟨by simpa [Finset.mem_compl] using hnb, ht ▸ hwin_out⟩
      · rcases hexit with hnt | hnb
        · exact Or.inl ⟨by simpa [Finset.mem_compl] using hnt, hb ▸ hwin_out⟩
        · exact absurd (Finset.mem_compl.mpr (hb ▸ hwin_out)) hnb
    · refine ⟨[], ?_⟩
      simp only [rvPathPerm_nil]
      tauto

/-- **Combinatorial Positivity Theorem**: every irreducible permutation pair `π` (`2 ≤ |𝒜|`) admits
a finite Rauzy–Veech path `w` whose transition matrix has all entries at least `1`. -/
theorem exists_pos_rvPath {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    ∃ w : List Bool, ∀ α β : 𝒜, 1 ≤ rvPathMat π w α β := by
  classical
  have hrow : ∀ (ρ : PermPair 𝒜) (A : Matrix 𝒜 𝒜 ℤ),
      IsIrreduciblePermPair ρ → (∀ α β, 0 ≤ A α β) → (∀ α, 1 ≤ A α α) → ∀ r : 𝒜,
      ∃ w : List Bool, ∀ c : 𝒜, 1 ≤ (A * rvPathMat ρ w) r c := by
    intro ρ A hρ hAnn hAd r
    suffices hstrong : ∀ (k : ℕ) (ρ' : PermPair 𝒜) (B : Matrix 𝒜 𝒜 ℤ),
        IsIrreduciblePermPair ρ' → (∀ α β, 0 ≤ B α β) → (∀ α, 1 ≤ B α α) →
        Fintype.card 𝒜 - (Finset.univ.filter fun c : 𝒜 ↦ 1 ≤ B r c).card ≤ k →
        ∃ w : List Bool, ∀ c : 𝒜, 1 ≤ (B * rvPathMat ρ' w) r c from
      hstrong (Fintype.card 𝒜) ρ A hρ hAnn hAd (Nat.sub_le _ _)
    intro k
    induction k with
    | zero =>
      intro ρ' B _ _ _ hk
      refine ⟨[], fun c ↦ ?_⟩
      rw [rvPathMat_nil_of_decidableEq, Matrix.mul_one]
      have hcard : (Finset.univ.filter fun c : 𝒜 ↦ 1 ≤ B r c).card = Fintype.card 𝒜 := by
        have hle := Finset.card_le_univ (Finset.univ.filter fun c : 𝒜 ↦ 1 ≤ B r c)
        omega
      have huniv := Finset.eq_univ_of_card _ hcard
      have hmem : c ∈ Finset.univ.filter (fun c : 𝒜 ↦ 1 ≤ B r c) :=
        huniv.symm ▸ Finset.mem_univ c
      exact (Finset.mem_filter.mp hmem).2
    | succ m ih =>
      intro ρ' B hρ' hBnn hBd hk
      let U : Finset 𝒜 := Finset.univ.filter fun c : 𝒜 ↦ 1 ≤ B r c
      by_cases hUall : U = Finset.univ
      · refine ⟨[], fun c ↦ ?_⟩
        rw [rvPathMat_nil_of_decidableEq, Matrix.mul_one]
        have hmem : c ∈ U := hUall.symm ▸ Finset.mem_univ c
        exact (Finset.mem_filter.mp hmem).2
      · have hUne : U.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hBd r⟩⟩
        obtain ⟨w₀, hstr⟩ := exists_straddle_rvPath hρ' hm hUne hUall
        let ρ₁ := rvPathPerm ρ' w₀
        have hρ₁ : IsIrreduciblePermPair ρ₁ := isIrreduciblePermPair_rvPathPerm hρ' hm w₀
        let b : Bool := if topRightLabel ρ₁ ∈ U then false else true
        have hwin_U : rvStepWinner ρ₁ b ∈ U := by
          dsimp only [b]; split_ifs with h
          · exact h
          · rcases hstr with ⟨ht, _⟩ | ⟨hb, _⟩
            · exact absurd ht h
            · exact hb
        have hlose_notU : rvStepLoser ρ₁ b ∉ U := by
          dsimp only [b]; split_ifs with h
          · rcases hstr with ⟨_, hnb⟩ | ⟨_, hnt⟩
            · exact hnb
            · exact absurd h hnt
          · exact h
        let B₁ := B * rvPathMat ρ' (w₀ ++ [b])
        have hB₁_eq : B₁ = (B * rvPathMat ρ' w₀) * rvStepMat ρ₁ b := by
          simp [B₁, ρ₁, Matrix.mul_assoc]
        have hB₁_nn : ∀ α β, 0 ≤ B₁ α β := fun α β ↦ by
          dsimp only [B₁]; rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun γ _ ↦ mul_nonneg (hBnn α γ) (rvPathMat_nonneg ρ' _ γ β)
        have hB₁_d : ∀ α, 1 ≤ B₁ α α := fun α ↦ by
          dsimp only [B₁]; rw [Matrix.mul_apply]
          have hterm : 1 ≤ B α α * rvPathMat ρ' (w₀ ++ [b]) α α := by
            nlinarith [hBd α, one_le_rvPathMat_diag hρ' hm (w₀ ++ [b]) α]
          exact hterm.trans (Finset.single_le_sum
            (fun γ _ ↦ mul_nonneg (hBnn α γ) (rvPathMat_nonneg ρ' _ γ α)) (Finset.mem_univ α))
        have hmono_entry : ∀ c : 𝒜, B r c ≤ (B * rvPathMat ρ' w₀) r c := fun c ↦ by
          rw [Matrix.mul_apply]
          have hterm : B r c ≤ B r c * rvPathMat ρ' w₀ c c := by
            nlinarith [hBnn r c, one_le_rvPathMat_diag hρ' hm w₀ c]
          exact hterm.trans (Finset.single_le_sum
            (fun γ _ ↦ mul_nonneg (hBnn r γ) (rvPathMat_nonneg ρ' w₀ γ c)) (Finset.mem_univ c))
        have hstep_entry : ∀ c : 𝒜, (B * rvPathMat ρ' w₀) r c ≤ B₁ r c := fun c ↦ by
          rw [hB₁_eq, Matrix.mul_apply]
          have hnn0 : ∀ γ, 0 ≤ (B * rvPathMat ρ' w₀) r γ := fun γ ↦ by
            rw [Matrix.mul_apply]
            exact Finset.sum_nonneg fun δ _ ↦ mul_nonneg (hBnn r δ) (rvPathMat_nonneg ρ' w₀ δ γ)
          have hterm : (B * rvPathMat ρ' w₀) r c ≤
              (B * rvPathMat ρ' w₀) r c * rvStepMat ρ₁ b c c := by
            rw [rvStepMat_diag hρ₁ hm b c, mul_one]
          exact hterm.trans (Finset.single_le_sum
            (fun γ _ ↦ mul_nonneg (hnn0 γ) (rvStepMat_nonneg ρ₁ b γ c)) (Finset.mem_univ c))
        have hlose_pos : 1 ≤ B₁ r (rvStepLoser ρ₁ b) := by
          rw [hB₁_eq, Matrix.mul_apply]
          have hnn0 : ∀ γ, 0 ≤ (B * rvPathMat ρ' w₀) r γ := fun γ ↦ by
            rw [Matrix.mul_apply]
            exact Finset.sum_nonneg fun δ _ ↦ mul_nonneg (hBnn r δ) (rvPathMat_nonneg ρ' w₀ δ γ)
          have hwin_ge : 1 ≤ (B * rvPathMat ρ' w₀) r (rvStepWinner ρ₁ b) :=
            (Finset.mem_filter.mp hwin_U).2.trans (hmono_entry _)
          have hmat_entry : 1 ≤ rvStepMat ρ₁ b (rvStepWinner ρ₁ b) (rvStepLoser ρ₁ b) := by
            rw [rvStepMat_def, elemAddMat_apply]; dsimp only
            split_ifs <;> simp_all
          have hterm : 1 ≤ (B * rvPathMat ρ' w₀) r (rvStepWinner ρ₁ b) *
              rvStepMat ρ₁ b (rvStepWinner ρ₁ b) (rvStepLoser ρ₁ b) := by nlinarith
          exact hterm.trans (Finset.single_le_sum
            (fun γ _ ↦ mul_nonneg (hnn0 γ) (rvStepMat_nonneg ρ₁ b γ _))
            (Finset.mem_univ (rvStepWinner ρ₁ b)))
        let U₁ : Finset 𝒜 := Finset.univ.filter fun c : 𝒜 ↦ 1 ≤ B₁ r c
        have hssub : U ⊂ U₁ := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c,
              (Finset.mem_filter.mp hc).2.trans ((hmono_entry c).trans (hstep_entry c))⟩,
            fun heq ↦ hlose_notU (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlose_pos⟩)⟩
        have hcard_lt : U.card < U₁.card := Finset.card_lt_card hssub
        have hU₁_le : U₁.card ≤ Fintype.card 𝒜 := Finset.card_le_univ U₁
        have hrem_le : Fintype.card 𝒜 - U₁.card ≤ m := by
          dsimp only [U, U₁] at hcard_lt hU₁_le ⊢; omega
        obtain ⟨w_tail, hw_tail⟩ := ih (rvPathPerm ρ' (w₀ ++ [b])) B₁
          (isIrreduciblePermPair_rvPathPerm hρ' hm _) hB₁_nn hB₁_d hrem_le
        refine ⟨(w₀ ++ [b]) ++ w_tail, fun c ↦ ?_⟩
        rw [rvPathMat_append, ← Matrix.mul_assoc]
        exact hw_tail c
  suffices hsub : ∀ s : Finset 𝒜, ∃ w : List Bool, ∀ r ∈ s, ∀ c : 𝒜, 1 ≤ rvPathMat π w r c by
    obtain ⟨w, hw⟩ := hsub Finset.univ
    exact ⟨w, fun α β ↦ hw α (Finset.mem_univ α) β⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨w₁, hw₁⟩ := ih
    let ρ₁ := rvPathPerm π w₁
    let M₁ := rvPathMat π w₁
    have hρ₁ := isIrreduciblePermPair_rvPathPerm hπ hm w₁
    obtain ⟨w₂, hw₂⟩ := hrow ρ₁ M₁ hρ₁ (rvPathMat_nonneg π w₁) (one_le_rvPathMat_diag hπ hm w₁) a
    refine ⟨w₁ ++ w₂, fun r hr c ↦ ?_⟩
    rw [rvPathMat_append]
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact hw₂ c
    · rw [Matrix.mul_apply]
      have hterm : 1 ≤ M₁ r c * rvPathMat ρ₁ w₂ c c := by
        nlinarith [hw₁ r hrs c, one_le_rvPathMat_diag hρ₁ hm w₂ c]
      exact hterm.trans (Finset.single_le_sum
        (fun γ _ ↦ mul_nonneg (rvPathMat_nonneg π w₁ r γ) (rvPathMat_nonneg ρ₁ w₂ γ c))
        (Finset.mem_univ c))

end Positivity

end Dynamics
