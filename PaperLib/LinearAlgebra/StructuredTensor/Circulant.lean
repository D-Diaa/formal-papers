module

public import PaperLib.LinearAlgebra.StructuredTensor.DoubleBTensor

/-!
# Circulant Cubic Tensors and Row-Reduction B-Tensor Criteria

Reusable theory of cyclic shift permutations on `Fin n`, circulant cubic tensors
`CubicTensor.IsCirculant`, mode-0 row and off-diagonal shift bijections, single-row B-tensor
criteria, and equivalence of B-tensors and double B-tensors for circulant tensors (Chen–Qi 2016),
proved under standard Lean axioms.

## Main declarations

* **Cyclic shifts on `Fin n`**: `CubicTensor.finCycSucc`, `CubicTensor.finCycPred`,
  `CubicTensor.finCycShiftEquiv`, `CubicTensor.val_pow_finCycShiftEquiv`, and
  `CubicTensor.pow_finCycShiftEquiv_zero`.
* **Circulant tensors and row-shift equivalences**: `CubicTensor.IsCirculant`,
  `CubicTensor.shiftRowEquiv`, `CubicTensor.shiftOffDiagEquiv`, and row-invariance theorems
  (`IsCirculant.diag_eq_zero`, `IsCirculant.sum_rowIdxSet_eq`, `IsCirculant.offDiagMaxPos_eq`,
  `IsCirculant.sum_offDiagMaxPos_sub_eq`).
* **Single-row B-tensor and double B-tensor equivalence (Chen–Qi 2016)**:
  `CubicTensor.IsCirculant.isBTensor_iff_row_zero`,
  `CubicTensor.IsCirculant.isBTensor_iff_diag_sub_offDiagMaxPos_zero`, and
  `CubicTensor.IsCirculant.isBTensor_iff_isDoubleBTensor`.
* **Separation witness**: `CubicTensor.circulantBTensorWitness` and
  `CubicTensor.exists_isBTensor_not_isDiagDominant`.
-/

public section

namespace CubicTensor

/-! ### Section 1: Cyclic shifts and circulant tensors -/

section CirculantTensors

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def finCycSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

theorem finCycSucc_def {n : ℕ} (i : Fin n) :
    finCycSucc i = ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =] theorem val_finCycSucc {n : ℕ} (i : Fin n) :
    (finCycSucc i).val = (i.val + 1) % n := by rfl

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n`. -/
def finCycPred {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩

theorem finCycPred_def {n : ℕ} (i : Fin n) :
    finCycPred i = ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =] theorem val_finCycPred {n : ℕ} (i : Fin n) :
    (finCycPred i).val = (i.val + n - 1) % n := by rfl

/-- `finCycPred` is the left inverse of `finCycSucc`. -/
@[simp] theorem finCycPred_finCycSucc {n : ℕ} (i : Fin n) : finCycPred (finCycSucc i) = i := by
  ext
  simp only [val_finCycPred, val_finCycSucc]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- `finCycPred` is the right inverse of `finCycSucc`. -/
@[simp] theorem finCycSucc_finCycPred {n : ℕ} (i : Fin n) : finCycSucc (finCycPred i) = i := by
  ext
  simp only [val_finCycSucc, val_finCycPred]
  by_cases h : i.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (show n - 1 < n from Nat.sub_lt i.pos zero_lt_one),
      Nat.sub_add_cancel i.pos, Nat.mod_self]
  · have hlt : i.val - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic shift permutation `i ↦ (i + 1) mod n` on `Fin n`. -/
def finCycShiftEquiv (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := finCycSucc
  invFun := finCycPred
  left_inv := finCycPred_finCycSucc
  right_inv := finCycSucc_finCycPred

theorem finCycShiftEquiv_def (n : ℕ) :
    finCycShiftEquiv n =
      ⟨finCycSucc, finCycPred, finCycPred_finCycSucc, finCycSucc_finCycPred⟩ := by rfl

@[simp, grind =] theorem finCycShiftEquiv_apply (n : ℕ) (i : Fin n) :
    finCycShiftEquiv n i = finCycSucc i := by rfl

@[simp, grind =] theorem finCycShiftEquiv_symm_apply (n : ℕ) (i : Fin n) :
    (finCycShiftEquiv n).symm i = finCycPred i := by rfl

/-- Iterating `finCycShiftEquiv n` `k` times shifts `i` to `(i + k) mod n`. -/
theorem val_pow_finCycShiftEquiv {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finCycShiftEquiv n ^ k) i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finCycShiftEquiv_apply, val_finCycSucc, ih,
      Nat.mod_add_mod, Nat.add_assoc]

/-- Applying `finCycShiftEquiv n ^ i.val` to `0` yields `i`. -/
@[simp] theorem pow_finCycShiftEquiv_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finCycShiftEquiv n ^ i.val) ⟨0, hn⟩ = i := by
  ext; rw [val_pow_finCycShiftEquiv, zero_add, Nat.mod_eq_of_lt i.isLt]

/-- A cubic tensor is **circulant** (Chen–Qi 2016) if its entries are invariant under simultaneous
cyclic successor shifts of all mode indices. -/
def IsCirculant {m n : ℕ} {R : Type*} (A : CubicTensor m n R) : Prop :=
  ∀ idx : Fin m → Fin n, A (finCycSucc ∘ idx) = A idx

theorem isCirculant_def {m n : ℕ} {R : Type*} (A : CubicTensor m n R) :
    A.IsCirculant = (∀ idx : Fin m → Fin n, A (finCycSucc ∘ idx) = A idx) := by rfl

theorem isCirculant_iff {m n : ℕ} {R : Type*} (A : CubicTensor m n R) :
    A.IsCirculant ↔ ∀ idx : Fin m → Fin n, A (finCycSucc ∘ idx) = A idx := by rfl

/-- Circulant invariance under any power `finCycShiftEquiv n ^ k`. -/
theorem IsCirculant.comp_pow_finCycShiftEquiv {m n : ℕ} {R : Type*} {A : CubicTensor m n R}
    (hA : A.IsCirculant) (k : ℕ) (idx : Fin m → Fin n) :
    A (⇑(finCycShiftEquiv n ^ k) ∘ idx) = A idx := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_assoc, finCycShiftEquiv_def]
    exact (hA _).trans ih

private lemma mem_rowIdxSet_comp_perm {m n : ℕ} (σ : Equiv.Perm (Fin n)) (i₁ : Fin n)
    (idx : Fin m → Fin n) : (⇑σ ∘ idx) ∈ rowIdxSet m (σ i₁) ↔ idx ∈ rowIdxSet m i₁ := by
  by_cases hm : 0 < m
  · simp [hm, σ.injective.eq_iff]
  · simp [rowIdxSet_def, hm]

private lemma mem_offDiagRowIdxSet_comp_perm {m n : ℕ} (σ : Equiv.Perm (Fin n)) (i₁ : Fin n)
    (idx : Fin m → Fin n) :
    (⇑σ ∘ idx) ∈ offDiagRowIdxSet m (σ i₁) ↔ idx ∈ offDiagRowIdxSet m i₁ := by
  rw [offDiagRowIdxSet_def, offDiagRowIdxSet_def, Finset.mem_erase, Finset.mem_erase,
    mem_rowIdxSet_comp_perm]
  refine and_congr_left' (not_congr ⟨fun h ↦ funext fun r ↦ σ.injective (congrFun h r),
    fun h ↦ by rw [h]; rfl⟩)

/-- Cyclic shift bijection between mode-0 row index sets `rowIdxSet m i₁` and
`rowIdxSet m ((finCycShiftEquiv n ^ k) i₁)`. -/
def shiftRowEquiv (m : ℕ) {n : ℕ} (k : ℕ) (i₁ : Fin n) :
    rowIdxSet m i₁ ≃ rowIdxSet m ((finCycShiftEquiv n ^ k) i₁) where
  toFun idx := ⟨⇑(finCycShiftEquiv n ^ k) ∘ idx.1,
    (mem_rowIdxSet_comp_perm (finCycShiftEquiv n ^ k) i₁ idx.1).mpr idx.2⟩
  invFun idx := ⟨⇑(finCycShiftEquiv n ^ k).symm ∘ idx.1, by
    have := (mem_rowIdxSet_comp_perm (finCycShiftEquiv n ^ k).symm
      ((finCycShiftEquiv n ^ k) i₁) idx.1).mpr idx.2
    simpa using this⟩
  left_inv idx := Subtype.ext <| funext fun r ↦ by simp
  right_inv idx := Subtype.ext <| funext fun r ↦ by simp

@[simp, grind =] theorem coe_shiftRowEquiv_apply (m : ℕ) {n : ℕ} (k : ℕ) (i₁ : Fin n)
    (idx : rowIdxSet m i₁) :
    (shiftRowEquiv m k i₁ idx : Fin m → Fin n) = ⇑(finCycShiftEquiv n ^ k) ∘ idx.1 := by rfl

@[simp, grind =] theorem coe_shiftRowEquiv_symm_apply (m : ℕ) {n : ℕ} (k : ℕ) (i₁ : Fin n)
    (idx : rowIdxSet m ((finCycShiftEquiv n ^ k) i₁)) :
    ((shiftRowEquiv m k i₁).symm idx : Fin m → Fin n) =
      ⇑(finCycShiftEquiv n ^ k).symm ∘ idx.1 := by rfl

/-- Cyclic shift bijection between off-diagonal row index sets `offDiagRowIdxSet m i₁` and
`offDiagRowIdxSet m ((finCycShiftEquiv n ^ k) i₁)`. -/
def shiftOffDiagEquiv (m : ℕ) {n : ℕ} (k : ℕ) (i₁ : Fin n) :
    offDiagRowIdxSet m i₁ ≃ offDiagRowIdxSet m ((finCycShiftEquiv n ^ k) i₁) where
  toFun idx := ⟨⇑(finCycShiftEquiv n ^ k) ∘ idx.1,
    (mem_offDiagRowIdxSet_comp_perm (finCycShiftEquiv n ^ k) i₁ idx.1).mpr idx.2⟩
  invFun idx := ⟨⇑(finCycShiftEquiv n ^ k).symm ∘ idx.1, by
    have := (mem_offDiagRowIdxSet_comp_perm (finCycShiftEquiv n ^ k).symm
      ((finCycShiftEquiv n ^ k) i₁) idx.1).mpr idx.2
    simpa using this⟩
  left_inv idx := Subtype.ext <| funext fun r ↦ by simp
  right_inv idx := Subtype.ext <| funext fun r ↦ by simp

@[simp, grind =] theorem coe_shiftOffDiagEquiv_apply (m : ℕ) {n : ℕ} (k : ℕ) (i₁ : Fin n)
    (idx : offDiagRowIdxSet m i₁) :
    (shiftOffDiagEquiv m k i₁ idx : Fin m → Fin n) = ⇑(finCycShiftEquiv n ^ k) ∘ idx.1 := by rfl

@[simp, grind =] theorem coe_shiftOffDiagEquiv_symm_apply (m : ℕ) {n : ℕ} (k : ℕ) (i₁ : Fin n)
    (idx : offDiagRowIdxSet m ((finCycShiftEquiv n ^ k) i₁)) :
    ((shiftOffDiagEquiv m k i₁).symm idx : Fin m → Fin n) =
      ⇑(finCycShiftEquiv n ^ k).symm ∘ idx.1 := by rfl

/-- Evaluating a circulant tensor along `shiftOffDiagEquiv` leaves entries unchanged. -/
theorem IsCirculant.apply_shiftOffDiagEquiv {m n : ℕ} {R : Type*} {A : CubicTensor m n R}
    (hA : A.IsCirculant) (k : ℕ) (i₁ : Fin n) (idx : offDiagRowIdxSet m i₁) :
    A (shiftOffDiagEquiv m k i₁ idx) = A idx :=
  hA.comp_pow_finCycShiftEquiv k idx.1

/-- All diagonal entries of a circulant tensor coincide with `A (fun _ ↦ ⟨0, hn⟩)`. -/
theorem IsCirculant.diag_eq_zero {m n : ℕ} {R : Type*} (hn : 0 < n) {A : CubicTensor m n R}
    (hA : A.IsCirculant) (i₁ : Fin n) : A (fun _ ↦ i₁) = A (fun _ ↦ ⟨0, hn⟩) := by
  have hconst : (fun _ : Fin m ↦ i₁) = ⇑(finCycShiftEquiv n ^ i₁.val) ∘ (fun _ ↦ ⟨0, hn⟩) :=
    funext fun _ ↦ (pow_finCycShiftEquiv_zero hn i₁).symm
  rw [hconst, hA.comp_pow_finCycShiftEquiv]

/-- All mode-0 row sums of a circulant tensor coincide with the mode-0 row-0 sum. -/
theorem IsCirculant.sum_rowIdxSet_eq {m n : ℕ} {R : Type*} [AddCommMonoid R] (hn : 0 < n)
    {A : CubicTensor m n R} (hA : A.IsCirculant) (i₁ : Fin n) :
    ∑ idx ∈ rowIdxSet m i₁, A idx = ∑ idx ∈ rowIdxSet m ⟨0, hn⟩, A idx := by
  conv_lhs => rw [← pow_finCycShiftEquiv_zero hn i₁]
  rw [← Finset.sum_coe_sort (rowIdxSet m ((finCycShiftEquiv n ^ i₁.val) ⟨0, hn⟩)),
    ← Finset.sum_coe_sort (rowIdxSet m ⟨0, hn⟩),
    ← Equiv.sum_comp (shiftRowEquiv m i₁.val ⟨0, hn⟩)]
  exact Finset.sum_congr rfl fun idx _ ↦ hA.comp_pow_finCycShiftEquiv i₁.val idx.1

/-- All mode-0 off-diagonal positive maxima of a circulant tensor coincide with row `0`. -/
theorem IsCirculant.offDiagMaxPos_eq {m n : ℕ} (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsCirculant) (i₁ : Fin n) :
    offDiagMaxPos A i₁ = offDiagMaxPos A ⟨0, hn⟩ := by
  conv_lhs => rw [← pow_finCycShiftEquiv_zero hn i₁]
  refine le_antisymm ?_ ?_
  · rw [offDiagMaxPos_le_iff]
    refine ⟨offDiagMaxPos_nonneg A ⟨0, hn⟩, fun idx hidx ↦ ?_⟩
    let idx₀ := (shiftOffDiagEquiv m i₁.val ⟨0, hn⟩).symm ⟨idx, hidx⟩
    have heq : A idx = A idx₀.1 := by
      have h := hA.apply_shiftOffDiagEquiv i₁.val ⟨0, hn⟩ idx₀
      rw [Equiv.apply_symm_apply] at h
      exact h
    rw [heq]
    exact le_offDiagMaxPos_of_mem idx₀.2
  · rw [offDiagMaxPos_le_iff]
    refine ⟨offDiagMaxPos_nonneg A _, fun idx₀ hidx₀ ↦ ?_⟩
    let idx := shiftOffDiagEquiv m i₁.val ⟨0, hn⟩ ⟨idx₀, hidx₀⟩
    rw [← hA.apply_shiftOffDiagEquiv i₁.val ⟨0, hn⟩ ⟨idx₀, hidx₀⟩]
    exact le_offDiagMaxPos_of_mem idx.2

/-- All off-diagonal gap sums of a circulant tensor coincide with row `0`. -/
theorem IsCirculant.sum_offDiagMaxPos_sub_eq {m n : ℕ} (hn : 0 < n) {A : CubicTensor m n ℝ}
    (hA : A.IsCirculant) (i₁ : Fin n) :
    ∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) =
      ∑ idx ∈ offDiagRowIdxSet m ⟨0, hn⟩, (offDiagMaxPos A ⟨0, hn⟩ - A idx) := by
  rw [hA.offDiagMaxPos_eq hn i₁]
  conv_lhs => arg 1; rw [← pow_finCycShiftEquiv_zero hn i₁]
  rw [← Finset.sum_coe_sort (offDiagRowIdxSet m ((finCycShiftEquiv n ^ i₁.val) ⟨0, hn⟩)),
    ← Finset.sum_coe_sort (offDiagRowIdxSet m ⟨0, hn⟩),
    ← Equiv.sum_comp (shiftOffDiagEquiv m i₁.val ⟨0, hn⟩)]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [hA.apply_shiftOffDiagEquiv]

/-- For a circulant tensor in dimension `0 < n`, `IsBTensor` reduces to the single row-`0`
inequality `n ^ (m - 1) * offDiagMaxPos A 0 < ∑_{row 0} A` (Chen–Qi 2016). -/
theorem IsCirculant.isBTensor_iff_row_zero {m n : ℕ} (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsCirculant) :
    A.IsBTensor ↔
      (n : ℝ) ^ (m - 1) * offDiagMaxPos A ⟨0, hn⟩ < ∑ idx ∈ rowIdxSet m ⟨0, hn⟩, A idx := by
  rw [isBTensor_iff_rowSum_gt_offDiagMaxPos]
  refine ⟨fun h ↦ h ⟨0, hn⟩, fun h0 i₁ ↦ ?_⟩
  rwa [hA.offDiagMaxPos_eq hn i₁, hA.sum_rowIdxSet_eq hn i₁]

/-- Equivalent row-`0` off-diagonal gap characterization of circulant B-tensors (`0 < m`,
`0 < n`). -/
theorem IsCirculant.isBTensor_iff_diag_sub_offDiagMaxPos_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsCirculant) :
    A.IsBTensor ↔
      ∑ idx ∈ offDiagRowIdxSet m ⟨0, hn⟩, (offDiagMaxPos A ⟨0, hn⟩ - A idx) <
        A (fun _ ↦ ⟨0, hn⟩) - offDiagMaxPos A ⟨0, hn⟩ := by
  rw [isBTensor_iff_diag_sub_offDiagMaxPos_gt hm]
  refine ⟨fun h ↦ h ⟨0, hn⟩, fun h0 i₁ ↦ ?_⟩
  rwa [hA.sum_offDiagMaxPos_sub_eq hn i₁, hA.diag_eq_zero hn i₁, hA.offDiagMaxPos_eq hn i₁]

/-- **A circulant tensor of order `0 < m` is a B-tensor iff it is a double B-tensor**. -/
theorem IsCirculant.isBTensor_iff_isDoubleBTensor {m n : ℕ} (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsCirculant) :
    A.IsBTensor ↔ A.IsDoubleBTensor := by
  refine ⟨fun hB ↦ hB.isDoubleBTensor hm, fun hDB ↦ ?_⟩
  rw [isDoubleBTensor_iff] at hDB
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (isBTensor_iff A).mpr fun i₁ ↦ Fin.elim0 i₁
  · rw [hA.isBTensor_iff_diag_sub_offDiagMaxPos_zero hm hn]
    by_cases hn2 : 2 ≤ n
    · have hne : (⟨1, hn2⟩ : Fin n) ≠ ⟨0, hn⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
      have hprod := (hDB ⟨0, hn⟩).2.2 ⟨1, hn2⟩ hne
      rw [hA.sum_offDiagMaxPos_sub_eq hn ⟨1, hn2⟩, hA.diag_eq_zero hn ⟨1, hn2⟩,
        hA.offDiagMaxPos_eq hn ⟨1, hn2⟩] at hprod
      have hD : 0 < A (fun _ ↦ ⟨0, hn⟩) - offDiagMaxPos A ⟨0, hn⟩ := sub_pos.mpr (hDB ⟨0, hn⟩).1
      by_contra hge
      push Not at hge
      have hsq : (A (fun _ ↦ ⟨0, hn⟩) - offDiagMaxPos A ⟨0, hn⟩) *
            (A (fun _ ↦ ⟨0, hn⟩) - offDiagMaxPos A ⟨0, hn⟩) ≤
          (∑ idx ∈ offDiagRowIdxSet m ⟨0, hn⟩, (offDiagMaxPos A ⟨0, hn⟩ - A idx)) *
            (∑ idx ∈ offDiagRowIdxSet m ⟨0, hn⟩, (offDiagMaxPos A ⟨0, hn⟩ - A idx)) :=
        mul_le_mul hge hge hD.le (hD.le.trans hge)
      linarith
    · have hn1 : n = 1 := by omega
      subst hn1
      have hemp : offDiagRowIdxSet m (⟨0, hn⟩ : Fin 1) = ∅ :=
        Finset.card_eq_zero.mp (by simp [card_offDiagRowIdxSet hm])
      rw [hemp, Finset.sum_empty]
      exact sub_pos.mpr (hDB ⟨0, hn⟩).1

end CirculantTensors

/-! ### Section 2: Circulant B-tensor separation witness -/

section Witness

/-- Order-4, dimension-2 symmetric circulant tensor with diagonal entries `5` and all `7`
off-diagonal entries per row equal to `1`: a B-tensor (hence positive definite) that is neither
a Z-tensor nor diagonally dominant (`7 * 1 > 5`). -/
def circulantBTensorWitness : CubicTensor 4 2 ℝ :=
  fun idx ↦ if ∀ k : Fin 4, idx k = idx 0 then 5 else 1

theorem circulantBTensorWitness_def :
    circulantBTensorWitness = fun idx ↦ if ∀ k : Fin 4, idx k = idx 0 then 5 else 1 := by rfl

@[simp, grind =] theorem circulantBTensorWitness_apply (idx : Fin 4 → Fin 2) :
    circulantBTensorWitness idx = if ∀ k : Fin 4, idx k = idx 0 then 5 else 1 := by rfl

/-- `circulantBTensorWitness` is symmetric. -/
theorem isSymmetric_circulantBTensorWitness : circulantBTensorWitness.IsSymmetric := by
  refine (isSymmetric_iff _).mpr fun π idx ↦ ?_
  simp only [circulantBTensorWitness_apply, Function.comp_apply]
  refine if_congr ⟨fun h k ↦ ?_, fun h k ↦ (h (π k)).trans (h (π 0)).symm⟩ rfl rfl
  simpa using (h (π.symm k)).trans (h (π.symm 0)).symm

/-- `circulantBTensorWitness` is circulant. -/
theorem isCirculant_circulantBTensorWitness : circulantBTensorWitness.IsCirculant := by
  refine (isCirculant_iff _).mpr fun idx ↦ ?_
  simp only [circulantBTensorWitness_apply, Function.comp_apply,
    (finCycShiftEquiv 2).injective.eq_iff, ← finCycShiftEquiv_apply]

/-- `circulantBTensorWitness` is a B-tensor. -/
theorem isBTensor_circulantBTensorWitness : circulantBTensorWitness.IsBTensor := by
  have hm0 : 0 < 4 := by omega
  have hoff_val (idx : Fin 4 → Fin 2) (h : idx ∈ offDiagRowIdxSet 4 (0 : Fin 2)) :
      circulantBTensorWitness idx = 1 := by
    rcases (mem_offDiagRowIdxSet_iff hm0).mp h with ⟨h0, hne⟩
    rw [circulantBTensorWitness_apply]
    exact ite_eq_right_iff.mpr fun hall ↦ absurd (funext fun k ↦ (hall k).trans h0) hne
  have hmax : offDiagMaxPos circulantBTensorWitness 0 = 1 := by
    refine le_antisymm ?_ ?_
    · exact offDiagMaxPos_le_iff.mpr ⟨by norm_num, fun idx hidx ↦ (hoff_val idx hidx).le⟩
    · obtain ⟨idx, hidx⟩ := nonempty_offDiagRowIdxSet (m := 4) (n := 2) (by omega) (le_refl 2) 0
      exact (hoff_val idx hidx).symm.trans_le (le_offDiagMaxPos_of_mem hidx)
  rw [isCirculant_circulantBTensorWitness.isBTensor_iff_diag_sub_offDiagMaxPos_zero hm0
    Nat.zero_lt_two]
  change ∑ idx ∈ offDiagRowIdxSet 4 (0 : Fin 2),
      (offDiagMaxPos circulantBTensorWitness 0 - circulantBTensorWitness idx) <
    circulantBTensorWitness (fun _ ↦ 0) - offDiagMaxPos circulantBTensorWitness 0
  rw [hmax, Finset.sum_eq_zero fun idx hidx ↦ by rw [hoff_val idx hidx, sub_self]]
  norm_num

/-- `circulantBTensorWitness` is positive definite. -/
theorem isPosDef_circulantBTensorWitness : circulantBTensorWitness.IsPosDef :=
  isSymmetric_circulantBTensorWitness.isPosDef_of_isBTensor ⟨2, rfl⟩ (by omega)
    isBTensor_circulantBTensorWitness

/-- `circulantBTensorWitness` is not a Z-tensor (its off-diagonal entries equal `1 > 0`). -/
theorem not_isZTensor_circulantBTensorWitness : ¬ circulantBTensorWitness.IsZTensor := by
  intro hZ
  have h01 : (![0, 1, 0, 0] : Fin 4 → Fin 2) 0 ≠ (![0, 1, 0, 0] : Fin 4 → Fin 2) 1 :=
    Fin.ne_of_val_ne (by simp)
  have hle := (isZTensor_iff _).mp hZ ![0, 1, 0, 0] 0 1 h01
  have hval : circulantBTensorWitness ![0, 1, 0, 0] = 1 := by
    rw [circulantBTensorWitness_apply]
    exact ite_eq_right_iff.mpr fun hall ↦ absurd (hall 1).symm h01
  linarith

/-- `circulantBTensorWitness` is not diagonally dominant (`7 * |1| = 7 > 5`). -/
theorem not_isDiagDominant_circulantBTensorWitness :
    ¬ circulantBTensorWitness.IsDiagDominant := by
  have hm0 : 0 < 4 := by omega
  intro hdom
  have hsum : ∑ idx ∈ offDiagRowIdxSet 4 (0 : Fin 2), |circulantBTensorWitness idx| = 7 := by
    have h1 : ∀ idx ∈ offDiagRowIdxSet 4 (0 : Fin 2), |circulantBTensorWitness idx| = 1 := by
      intro idx hidx
      rcases (mem_offDiagRowIdxSet_iff hm0).mp hidx with ⟨hi0, hne⟩
      have hval : circulantBTensorWitness idx = 1 := by
        rw [circulantBTensorWitness_apply]
        exact ite_eq_right_iff.mpr fun hall ↦ absurd (funext fun k ↦ (hall k).trans hi0) hne
      rw [hval, abs_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_offDiagRowIdxSet hm0]
    norm_num
  have hdiag : circulantBTensorWitness (fun _ ↦ 0) = 5 := by simp
  rw [isDiagDominant_iff_sum_offDiagRowIdxSet] at hdom
  have h0' := hdom 0
  linarith

/-- Separation witness: there exists an order-4 symmetric circulant B-tensor that is not diagonally
dominant. -/
theorem exists_isBTensor_not_isDiagDominant :
    ∃ A : CubicTensor 4 2 ℝ, A.IsSymmetric ∧ A.IsCirculant ∧ A.IsBTensor ∧ ¬ A.IsDiagDominant :=
  ⟨circulantBTensorWitness, isSymmetric_circulantBTensorWitness,
    isCirculant_circulantBTensorWitness, isBTensor_circulantBTensorWitness,
    not_isDiagDominant_circulantBTensorWitness⟩

end Witness

end CubicTensor
