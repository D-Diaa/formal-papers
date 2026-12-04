module

public import PaperLib.LinearAlgebra.StructuredTensor.BTensor

import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue

/-!
# Double B-Tensors, Mode-0 Slice Bounds, and Positive Definiteness

Reusable theory of mode-0 row slice index sets, positive off-diagonal row maxima, row-index
characterizations of Z-tensors, diagonal dominance, and B-tensors, and Li–Li double B-tensors on
order-`m`, dimension-`n` cubic tensors `CubicTensor m n R`, proved under standard Lean axioms.

## Main declarations

* **Mode-0 slice index sets and positive off-diagonal maxima**: `CubicTensor.rowIdxSet`,
  `CubicTensor.offDiagRowIdxSet`, `CubicTensor.offDiagMaxPos`, with membership, cardinality
  (`n ^ (m - 1)` and `n ^ (m - 1) - 1`), row-splitting (`sum_rowIdxSet_eq_diag_add_offDiag`,
  `vecContract_eq_diag_add_offDiag`), bridges to `rowSum` and `offDiagRowAbsSum`, and order APIs.
* **Row-index characterizations**: `CubicTensor.isZTensor_iff_forall_offDiagRowIdxSet`,
  `CubicTensor.IsZTensor.offDiagMaxPos_eq_zero`,
  `CubicTensor.isDiagDominant_iff_sum_offDiagRowIdxSet`,
  `CubicTensor.isStrictlyDiagDominant_iff_sum_offDiagRowIdxSet`,
  `CubicTensor.sum_offDiagRowIdxSet_two`, `CubicTensor.isDiagDominant_two_iff`,
  `CubicTensor.isStrictlyDiagDominant_two_iff`, `CubicTensor.isBTensor_iff_rowIdxSet`,
  `CubicTensor.rowSum_sub_pow_mul_offDiagMaxPos`,
  `CubicTensor.isBTensor_iff_rowSum_gt_offDiagMaxPos`,
  `CubicTensor.isBTensor_iff_diag_sub_offDiagMaxPos_gt`,
  `CubicTensor.IsBTensor.diag_gt_offDiagMaxPos`,
  and `CubicTensor.IsZTensor.isBTensor_iff_rowSum_idxSet_pos`.
* **Double B-tensors and dichotomy (Li–Li 2015)**: `CubicTensor.IsDoubleBTensor`,
  `CubicTensor.IsBTensor.isDoubleBTensor`,
  `CubicTensor.IsDoubleBTensor.isBTensor_or_existsUnique_eq`.
* **Positive definiteness and P-tensor criteria**:
  `CubicTensor.IsDoubleBTensor.isPosDef_of_isSymmetric`,
  `CubicTensor.IsDoubleBTensor.isPTensor_of_isSymmetric`.
* **Separation witness**: `CubicTensor.doubleBNotBWitness` and
  `CubicTensor.exists_isDoubleBTensor_not_isBTensor`.
-/

public section

namespace CubicTensor

/-! ### Section 1: Mode-0 row index sets and positive off-diagonal maxima -/

section RowIdxSet

/-- The mode-0 slice index finset `{idx : Fin m → Fin n | idx 0 = i₁}` when `0 < m`, and `∅`
when `m = 0`. -/
def rowIdxSet (m : ℕ) {n : ℕ} (i₁ : Fin n) : Finset (Fin m → Fin n) :=
  if hm : 0 < m then Finset.univ.filter (fun idx ↦ idx ⟨0, hm⟩ = i₁) else ∅

theorem rowIdxSet_def (m : ℕ) {n : ℕ} (i₁ : Fin n) :
    rowIdxSet m i₁ =
      if hm : 0 < m then Finset.univ.filter (fun idx ↦ idx ⟨0, hm⟩ = i₁) else ∅ := by rfl

@[simp] theorem rowIdxSet_zero {n : ℕ} (i₁ : Fin n) : rowIdxSet 0 i₁ = ∅ := by rfl

@[simp, grind =] theorem mem_rowIdxSet_iff {m n : ℕ} (hm : 0 < m) {i₁ : Fin n}
    {idx : Fin m → Fin n} : idx ∈ rowIdxSet m i₁ ↔ idx ⟨0, hm⟩ = i₁ := by
  simp [rowIdxSet_def, hm]

/-- The constant multi-index `(i₁, ..., i₁)` lies in `rowIdxSet m i₁` whenever `0 < m`. -/
theorem const_mem_rowIdxSet {m n : ℕ} (hm : 0 < m) (i₁ : Fin n) :
    (fun _ ↦ i₁) ∈ rowIdxSet m i₁ :=
  (mem_rowIdxSet_iff hm).mpr rfl

private def rowIdxTailEquiv {m n : ℕ} (hm : 0 < m) (i₁ : Fin n) :
    rowIdxSet m i₁ ≃ (Finset.univ.erase (⟨0, hm⟩ : Fin m) → Fin n) where
  toFun idx k := idx.1 k.1
  invFun g := ⟨fun k ↦ if hk : k = ⟨0, hm⟩ then i₁ else g ⟨k, Finset.mem_erase.mpr ⟨hk,
      Finset.mem_univ k⟩⟩, (mem_rowIdxSet_iff hm).mpr (by simp)⟩
  left_inv idx := Subtype.ext <| funext fun k ↦ by
    by_cases hk : k = ⟨0, hm⟩
    · subst hk; exact ((mem_rowIdxSet_iff hm).mp idx.2).symm
    · simp [hk]
  right_inv g := funext fun ⟨k, hk⟩ ↦ by
    have hne : k ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp hk).1
    simp [hne]

/-- For `0 < m`, `rowIdxSet m i₁` has cardinality `n ^ (m - 1)`. -/
@[simp] theorem card_rowIdxSet {m n : ℕ} (hm : 0 < m) (i₁ : Fin n) :
    (rowIdxSet m i₁).card = n ^ (m - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (rowIdxTailEquiv hm i₁), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- The off-diagonal mode-0 slice finset `(rowIdxSet m i₁).erase (fun _ ↦ i₁)`. -/
def offDiagRowIdxSet (m : ℕ) {n : ℕ} (i₁ : Fin n) : Finset (Fin m → Fin n) :=
  (rowIdxSet m i₁).erase (fun _ ↦ i₁)

theorem offDiagRowIdxSet_def (m : ℕ) {n : ℕ} (i₁ : Fin n) :
    offDiagRowIdxSet m i₁ = (rowIdxSet m i₁).erase (fun _ ↦ i₁) := by rfl

@[simp] theorem offDiagRowIdxSet_zero {n : ℕ} (i₁ : Fin n) : offDiagRowIdxSet 0 i₁ = ∅ := by rfl

@[simp, grind =] theorem mem_offDiagRowIdxSet_iff {m n : ℕ} (hm : 0 < m) {i₁ : Fin n}
    {idx : Fin m → Fin n} :
    idx ∈ offDiagRowIdxSet m i₁ ↔ idx ⟨0, hm⟩ = i₁ ∧ idx ≠ (fun _ ↦ i₁) := by
  rw [offDiagRowIdxSet_def, Finset.mem_erase, mem_rowIdxSet_iff hm, and_comm]

/-- The constant multi-index `(i₁, ..., i₁)` never belongs to `offDiagRowIdxSet m i₁`. -/
theorem not_const_mem_offDiagRowIdxSet {m n : ℕ} (i₁ : Fin n) :
    (fun _ ↦ i₁) ∉ offDiagRowIdxSet m i₁ :=
  Finset.notMem_erase _ _

/-- `offDiagRowIdxSet m i₁` is contained in `rowIdxSet m i₁`. -/
theorem offDiagRowIdxSet_subset_rowIdxSet {m n : ℕ} (i₁ : Fin n) :
    offDiagRowIdxSet m i₁ ⊆ rowIdxSet m i₁ :=
  Finset.erase_subset _ _

/-- Splitting a mode-0 row sum into its diagonal term and its off-diagonal sum (`0 < m`). -/
theorem sum_rowIdxSet_eq_diag_add_offDiag {m n : ℕ} {R : Type*} [AddCommMonoid R] (hm : 0 < m)
    (i₁ : Fin n) (f : (Fin m → Fin n) → R) :
    ∑ idx ∈ rowIdxSet m i₁, f idx =
      f (fun _ ↦ i₁) + ∑ idx ∈ offDiagRowIdxSet m i₁, f idx := by
  rw [offDiagRowIdxSet_def, Finset.add_sum_erase _ _ (const_mem_rowIdxSet hm i₁)]

/-- Expressing `A.vecContract x i₁` as a sum over `rowIdxSet m i₁` when `0 < m`. -/
theorem vecContract_eq_sum_rowIdxSet {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (x : Fin n → R) (i₁ : Fin n) :
    A.vecContract x i₁ =
      ∑ idx ∈ rowIdxSet m i₁, A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) := by
  simp only [vecContract_apply_of_pos hm, rowIdxSet_def, hm, ↓reduceDIte, Finset.sum_filter]

/-- Splitting `A.vecContract x i₁` into its diagonal term and off-diagonal sum (`0 < m`). -/
theorem vecContract_eq_diag_add_offDiag {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (x : Fin n → R) (i₁ : Fin n) :
    A.vecContract x i₁ = A (fun _ ↦ i₁) * x i₁ ^ (m - 1) +
      ∑ idx ∈ offDiagRowIdxSet m i₁, A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) := by
  rw [vecContract_eq_sum_rowIdxSet hm, sum_rowIdxSet_eq_diag_add_offDiag hm]
  simp [Finset.card_erase_of_mem (Finset.mem_univ _)]

/-- Expressing `A.rowSum i₁` as a sum over `rowIdxSet m i₁`. -/
theorem rowSum_eq_sum_rowIdxSet {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : CubicTensor m n R) (i₁ : Fin n) :
    A.rowSum i₁ = ∑ idx ∈ rowIdxSet m i₁, A idx := by
  by_cases hm : 0 < m
  · simp only [rowSum_apply_of_pos hm, rowIdxSet_def, hm, ↓reduceDIte, Finset.sum_filter]
  · simp [rowSum_def, rowIdxSet_def, hm]

/-- Expressing `A.offDiagRowAbsSum i₁` as a sum over `offDiagRowIdxSet m i₁`. -/
theorem offDiagRowAbsSum_eq_sum_offDiagRowIdxSet {m n : ℕ} (A : CubicTensor m n ℝ)
    (i₁ : Fin n) :
    A.offDiagRowAbsSum i₁ = ∑ idx ∈ offDiagRowIdxSet m i₁, |A idx| := by
  by_cases hm : 0 < m
  · rw [offDiagRowAbsSum_apply_of_pos hm, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext idx; simp [hm]) fun _ _ ↦ rfl
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    simp [offDiagRowAbsSum_def]

/-- For `0 < m`, `offDiagRowIdxSet m i₁` has cardinality `n ^ (m - 1) - 1`. -/
@[simp] theorem card_offDiagRowIdxSet {m n : ℕ} (hm : 0 < m) (i₁ : Fin n) :
    (offDiagRowIdxSet m i₁).card = n ^ (m - 1) - 1 := by
  rw [offDiagRowIdxSet_def, Finset.card_erase_of_mem (const_mem_rowIdxSet hm i₁),
    card_rowIdxSet hm]

/-- `offDiagRowIdxSet m i₁` is nonempty whenever `2 ≤ m` and `2 ≤ n`. -/
theorem nonempty_offDiagRowIdxSet {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (i₁ : Fin n) :
    (offDiagRowIdxSet m i₁).Nonempty := by
  have hm0 : 0 < m := by omega
  let j₁ : Fin n := if i₁.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₁ : j₁ ≠ i₁ := by
    intro h; have hv := congrArg Fin.val h
    by_cases hi : i₁.val = 0 <;> simp [j₁, hi] at hv; omega
  refine ⟨fun k ↦ if k = ⟨0, hm0⟩ then i₁ else j₁,
    (mem_offDiagRowIdxSet_iff hm0).mpr ⟨by simp, fun h ↦ hj₁ ?_⟩⟩
  have h1 := congrFun h ⟨1, hm⟩
  have h10 : (⟨1, hm⟩ : Fin m) ≠ ⟨0, hm0⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
  simpa [h10] using h1

/-- Every multi-index in `offDiagRowIdxSet m i₁` differs from `i₁` at some nonzero mode `k`. -/
theorem exists_ne_of_mem_offDiagRowIdxSet {m n : ℕ} (hm : 0 < m) {i₁ : Fin n}
    {idx : Fin m → Fin n} (h : idx ∈ offDiagRowIdxSet m i₁) :
    ∃ k : Fin m, k ≠ ⟨0, hm⟩ ∧ idx k ≠ i₁ := by
  rcases (mem_offDiagRowIdxSet_iff hm).mp h with ⟨h0, hne⟩
  by_contra hall
  push Not at hall
  exact hne <| funext fun k ↦ by
    by_cases hk : k = ⟨0, hm⟩
    · exact hk ▸ h0
    · exact hall k hk

/-- Maximum positive off-diagonal entry `γ⁺_{i₁}(A)` in mode-0 row `i₁`. -/
noncomputable def offDiagMaxPos {m n : ℕ} (A : CubicTensor m n ℝ) (i₁ : Fin n) : ℝ :=
  (insert (0 : ℝ) ((offDiagRowIdxSet m i₁).image A)).max' (Finset.insert_nonempty _ _)

theorem offDiagMaxPos_def {m n : ℕ} (A : CubicTensor m n ℝ) (i₁ : Fin n) :
    offDiagMaxPos A i₁ =
      (insert (0 : ℝ) ((offDiagRowIdxSet m i₁).image A)).max'
        (Finset.insert_nonempty _ _) := by rfl

/-- `offDiagMaxPos A i₁` is always nonnegative. -/
theorem offDiagMaxPos_nonneg {m n : ℕ} (A : CubicTensor m n ℝ) (i₁ : Fin n) :
    0 ≤ offDiagMaxPos A i₁ :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- Every off-diagonal entry in mode-0 row `i₁` is bounded above by `offDiagMaxPos A i₁`. -/
theorem le_offDiagMaxPos_of_mem {m n : ℕ} {A : CubicTensor m n ℝ} {i₁ : Fin n}
    {idx : Fin m → Fin n} (h : idx ∈ offDiagRowIdxSet m i₁) :
    A idx ≤ offDiagMaxPos A i₁ :=
  Finset.le_max' _ (A idx) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem A h))

/-- `offDiagMaxPos A i₁ - A idx` is nonnegative for every `idx ∈ offDiagRowIdxSet m i₁`. -/
theorem sub_nonneg_of_mem_offDiagRowIdxSet {m n : ℕ} {A : CubicTensor m n ℝ} {i₁ : Fin n}
    {idx : Fin m → Fin n} (h : idx ∈ offDiagRowIdxSet m i₁) :
    0 ≤ offDiagMaxPos A i₁ - A idx :=
  sub_nonneg.mpr (le_offDiagMaxPos_of_mem h)

/-- The off-diagonal gap sum `∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx)` is
nonnegative. -/
theorem sum_offDiagMaxPos_sub_nonneg {m n : ℕ} (A : CubicTensor m n ℝ) (i₁ : Fin n) :
    0 ≤ ∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) :=
  Finset.sum_nonneg fun _ h ↦ sub_nonneg_of_mem_offDiagRowIdxSet h

@[simp] theorem offDiagMaxPos_lt_iff {m n : ℕ} {A : CubicTensor m n ℝ} {i₁ : Fin n} {c : ℝ} :
    offDiagMaxPos A i₁ < c ↔ 0 < c ∧ ∀ idx ∈ offDiagRowIdxSet m i₁, A idx < c := by
  rw [offDiagMaxPos_def, Finset.max'_lt_iff, Finset.forall_mem_insert, Finset.forall_mem_image]

@[simp] theorem offDiagMaxPos_le_iff {m n : ℕ} {A : CubicTensor m n ℝ} {i₁ : Fin n} {c : ℝ} :
    offDiagMaxPos A i₁ ≤ c ↔ 0 ≤ c ∧ ∀ idx ∈ offDiagRowIdxSet m i₁, A idx ≤ c := by
  rw [offDiagMaxPos_def, Finset.max'_le_iff, Finset.forall_mem_insert, Finset.forall_mem_image]

/-- When `0 < offDiagMaxPos A i₁`, the maximum is attained at some off-diagonal index in
row `i₁`. -/
theorem exists_mem_offDiagRowIdxSet_eq_offDiagMaxPos {m n : ℕ} {A : CubicTensor m n ℝ}
    {i₁ : Fin n} (hpos : 0 < offDiagMaxPos A i₁) :
    ∃ idx ∈ offDiagRowIdxSet m i₁, offDiagMaxPos A i₁ = A idx := by
  have hmem := Finset.max'_mem (insert (0 : ℝ) ((offDiagRowIdxSet m i₁).image A))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h0 | himg
  · exact absurd h0 hpos.ne'
  · rcases Finset.mem_image.mp himg with ⟨idx, hidx, hA⟩
    exact ⟨idx, hidx, hA.symm⟩

/-- `offDiagMaxPos A i₁ = 0` iff every off-diagonal entry in mode-0 row `i₁` is nonpositive. -/
theorem offDiagMaxPos_eq_zero_iff {m n : ℕ} {A : CubicTensor m n ℝ} {i₁ : Fin n} :
    offDiagMaxPos A i₁ = 0 ↔ ∀ idx ∈ offDiagRowIdxSet m i₁, A idx ≤ 0 := by
  rw [le_antisymm_iff, and_iff_left (offDiagMaxPos_nonneg A i₁), offDiagMaxPos_le_iff,
    and_iff_right le_rfl]

end RowIdxSet

/-! ### Section 2: Row-index characterizations of Z-tensors, diagonal dominance, and B-tensors -/

section Characterizations

/-- For `0 < m`, `A` is a Z-tensor iff its entries are `≤ 0` on every `offDiagRowIdxSet m i₁`. -/
theorem isZTensor_iff_forall_offDiagRowIdxSet {m n : ℕ} {R : Type*} [Zero R] [LE R]
    (hm : 0 < m) (A : CubicTensor m n R) :
    A.IsZTensor ↔
      ∀ (i₁ : Fin n) (idx : Fin m → Fin n), idx ∈ offDiagRowIdxSet m i₁ → A idx ≤ 0 := by
  constructor
  · intro hA i₁ idx hidx
    obtain ⟨k, _, hk⟩ := exists_ne_of_mem_offDiagRowIdxSet hm hidx
    have h0 : idx ⟨0, hm⟩ = i₁ := ((mem_offDiagRowIdxSet_iff hm).mp hidx).1
    exact (isZTensor_iff A).mp hA idx k ⟨0, hm⟩ (h0 ▸ hk)
  · intro h
    refine (isZTensor_iff A).mpr fun idx j k hjk ↦ h (idx ⟨0, hm⟩) idx ?_
    refine (mem_offDiagRowIdxSet_iff hm).mpr ⟨rfl, fun hconst ↦ hjk ?_⟩
    rw [congrFun hconst j, congrFun hconst k]

/-- For a real Z-tensor of order `0 < m`, `offDiagMaxPos A i₁ = 0` in every mode-0 row. -/
theorem IsZTensor.offDiagMaxPos_eq_zero {m n : ℕ} (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsZTensor) (i₁ : Fin n) : offDiagMaxPos A i₁ = 0 :=
  offDiagMaxPos_eq_zero_iff.mpr ((isZTensor_iff_forall_offDiagRowIdxSet hm A).mp hA i₁)

/-- Row-index-set characterization of weak diagonal dominance. -/
theorem isDiagDominant_iff_sum_offDiagRowIdxSet {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsDiagDominant ↔
      ∀ i₁ : Fin n, ∑ idx ∈ offDiagRowIdxSet m i₁, |A idx| ≤ A (fun _ ↦ i₁) := by
  simp_rw [isDiagDominant_iff, offDiagRowAbsSum_eq_sum_offDiagRowIdxSet]

/-- Row-index-set characterization of strict diagonal dominance. -/
theorem isStrictlyDiagDominant_iff_sum_offDiagRowIdxSet {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsStrictlyDiagDominant ↔
      ∀ i₁ : Fin n, ∑ idx ∈ offDiagRowIdxSet m i₁, |A idx| < A (fun _ ↦ i₁) := by
  simp_rw [isStrictlyDiagDominant_iff, offDiagRowAbsSum_eq_sum_offDiagRowIdxSet]

/-- Order-2 off-diagonal row sum identity: summing over `offDiagRowIdxSet 2 i₁` equals summing
`![i₁, j]` over `j ∈ Finset.univ.erase i₁`. -/
theorem sum_offDiagRowIdxSet_two {n : ℕ} {R : Type*} [AddCommMonoid R] (i₁ : Fin n)
    (f : (Fin 2 → Fin n) → R) :
    ∑ idx ∈ offDiagRowIdxSet 2 i₁, f idx = ∑ j ∈ Finset.univ.erase i₁, f ![i₁, j] := by
  have hm0 : 0 < 2 := Nat.zero_lt_two
  symm
  refine Finset.sum_bij (fun j _ ↦ ![i₁, j]) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun idx hidx ↦ ?_) (fun _ _ ↦ rfl)
  · refine (mem_offDiagRowIdxSet_iff hm0).mpr ⟨rfl, fun hc ↦ (Finset.mem_erase.mp hj).1 ?_⟩
    simpa using congrFun hc 1
  · simpa using congrFun h 1
  · rcases (mem_offDiagRowIdxSet_iff hm0).mp hidx with ⟨h0, hne⟩
    refine ⟨idx 1, Finset.mem_erase.mpr ⟨fun h1 ↦ hne ?_, Finset.mem_univ _⟩, ?_⟩
    · funext k; fin_cases k <;> assumption
    · funext k; fin_cases k
      · exact h0.symm
      · rfl

/-- Order-2 diagonal dominance bridge to `Matrix.IsRowDiagDominant`. -/
theorem isDiagDominant_two_iff {n : ℕ} (A : CubicTensor 2 n ℝ) :
    A.IsDiagDominant ↔ (∀ i, 0 ≤ A.toMatrix i i) ∧ A.toMatrix.IsRowDiagDominant := by
  have hconst (i : Fin n) : (fun _ : Fin 2 ↦ i) = ![i, i] := by
    funext k; fin_cases k <;> rfl
  rw [isDiagDominant_iff_sum_offDiagRowIdxSet, Matrix.isRowDiagDominant_iff]
  simp_rw [Matrix.offDiagRowSum_def, sum_offDiagRowIdxSet_two, toMatrix_apply,
    Real.norm_eq_abs, hconst]
  refine ⟨fun h ↦ ⟨fun i ↦ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (h i), fun i ↦ ?_⟩,
    fun ⟨hd, h⟩ i ↦ ?_⟩
  · exact (h i).trans (le_abs_self _)
  · simpa [abs_of_nonneg (hd i)] using h i

/-- Order-2 strict diagonal dominance bridge to `Matrix.IsStrictlyRowDiagDominant`. -/
theorem isStrictlyDiagDominant_two_iff {n : ℕ} (A : CubicTensor 2 n ℝ) :
    A.IsStrictlyDiagDominant ↔
      (∀ i, 0 < A.toMatrix i i) ∧ A.toMatrix.IsStrictlyRowDiagDominant := by
  have hconst (i : Fin n) : (fun _ : Fin 2 ↦ i) = ![i, i] := by
    funext k; fin_cases k <;> rfl
  rw [isStrictlyDiagDominant_iff_sum_offDiagRowIdxSet, Matrix.isStrictlyRowDiagDominant_iff]
  simp_rw [Matrix.offDiagRowSum_def, sum_offDiagRowIdxSet_two, toMatrix_apply,
    Real.norm_eq_abs, hconst]
  refine ⟨fun h ↦ ⟨fun i ↦ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans_lt (h i),
    fun i ↦ ?_⟩, fun ⟨hd, h⟩ i ↦ ?_⟩
  · exact (h i).trans_le (le_abs_self _)
  · simpa [abs_of_pos (hd i)] using h i

/-- Row-index-set characterization of `CubicTensor.IsBTensor`. -/
theorem isBTensor_iff_rowIdxSet {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsBTensor ↔ ∀ i₁ : Fin n, (0 < ∑ idx ∈ rowIdxSet m i₁, A idx) ∧
      ∀ idx ∈ offDiagRowIdxSet m i₁,
        A idx < (1 / (n : ℝ) ^ (m - 1)) * ∑ jdx ∈ rowIdxSet m i₁, A jdx := by
  rw [isBTensor_iff]
  refine forall_congr' fun i₁ ↦ ?_
  rw [rowSum_eq_sum_rowIdxSet A i₁]
  by_cases hm : 0 < m
  · refine and_congr_right fun _ ↦ ?_
    simp_rw [mem_offDiagRowIdxSet_iff hm, one_div, inv_mul_eq_div]
    exact ⟨fun h idx ⟨h0, hne⟩ ↦ h hm idx h0 hne, fun h _ idx h0 hne ↦ h idx ⟨h0, hne⟩⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    simp

/-- Exact mode-0 row algebraic identity linking the row-sum margin over `n ^ (m - 1) * γ⁺` and
the diagonal gap margin over the off-diagonal gap sum (`0 < m`). -/
theorem rowSum_sub_pow_mul_offDiagMaxPos {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ)
    (i₁ : Fin n) :
    (∑ idx ∈ rowIdxSet m i₁, A idx) - (n : ℝ) ^ (m - 1) * offDiagMaxPos A i₁ =
      (A (fun _ ↦ i₁) - offDiagMaxPos A i₁) -
        ∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) := by
  have hn : 0 < n := i₁.pos
  have hpow : 1 ≤ n ^ (m - 1) := Nat.one_le_pow _ _ hn
  rw [sum_rowIdxSet_eq_diag_add_offDiag hm i₁ A, Finset.sum_sub_distrib, Finset.sum_const,
    card_offDiagRowIdxSet hm i₁, nsmul_eq_mul, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
  ring

/-- Characterization of B-tensors via `n ^ (m - 1) * offDiagMaxPos A i₁ < ∑_row A`
(Qi–Song 2014). -/
theorem isBTensor_iff_rowSum_gt_offDiagMaxPos {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsBTensor ↔ ∀ i₁ : Fin n,
      (n : ℝ) ^ (m - 1) * offDiagMaxPos A i₁ < ∑ idx ∈ rowIdxSet m i₁, A idx := by
  rw [isBTensor_iff_rowIdxSet]
  refine forall_congr' fun i₁ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i₁.pos) (m - 1)
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) ^ (m - 1) := one_div_pos.mpr hn_pos
  rw [show ((n : ℝ) ^ (m - 1) * offDiagMaxPos A i₁ < ∑ idx ∈ rowIdxSet m i₁, A idx) ↔
      offDiagMaxPos A i₁ < (1 / (n : ℝ) ^ (m - 1)) * ∑ idx ∈ rowIdxSet m i₁, A idx by
    rw [one_div, lt_inv_mul_iff₀ hn_pos]]
  rw [offDiagMaxPos_lt_iff, mul_pos_iff_of_pos_left hinv_pos]

/-- Characterization of B-tensors via off-diagonal gap sums (Qi–Song 2014). -/
theorem isBTensor_iff_diag_sub_offDiagMaxPos_gt {m n : ℕ} (hm : 0 < m)
    (A : CubicTensor m n ℝ) :
    A.IsBTensor ↔ ∀ i₁ : Fin n,
      ∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) <
        A (fun _ ↦ i₁) - offDiagMaxPos A i₁ := by
  rw [isBTensor_iff_rowSum_gt_offDiagMaxPos]
  refine forall_congr' fun i₁ ↦ ?_
  have hid := rowSum_sub_pow_mul_offDiagMaxPos hm A i₁
  constructor <;> intro h <;> linarith

/-- Every B-tensor of order `0 < m` satisfies `offDiagMaxPos A i₁ < A (fun _ ↦ i₁)` (hence has
strictly positive diagonal entries). -/
theorem IsBTensor.diag_gt_offDiagMaxPos {m n : ℕ} (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsBTensor) (i₁ : Fin n) : offDiagMaxPos A i₁ < A (fun _ ↦ i₁) := by
  have hgap := (isBTensor_iff_diag_sub_offDiagMaxPos_gt hm A).mp hA i₁
  have hnn := sum_offDiagMaxPos_sub_nonneg A i₁
  linarith

/-- For a Z-tensor of order `0 < m`, `IsBTensor` is equivalent to positive sums over
`rowIdxSet m i₁` (Song–Qi 2015). -/
theorem IsZTensor.isBTensor_iff_rowSum_idxSet_pos {m n : ℕ} (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) :
    A.IsBTensor ↔ ∀ i₁ : Fin n, 0 < ∑ idx ∈ rowIdxSet m i₁, A idx := by
  rw [isBTensor_iff_rowSum_gt_offDiagMaxPos]
  exact forall_congr' fun i₁ ↦ by rw [hZ.offDiagMaxPos_eq_zero hm i₁, mul_zero]

end Characterizations

/-! ### Section 3: Double B-tensors and dichotomy -/

section DoubleBTensors

/-- A real cubic tensor is a **double B-tensor** (Li–Li 2015) if every diagonal entry strictly
exceeds `offDiagMaxPos`, every row satisfies the weak off-diagonal gap bound, and every pair of
distinct rows satisfies the strict multiplicative Brauer gap inequality. -/
def IsDoubleBTensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ i₁ : Fin n, offDiagMaxPos A i₁ < A (fun _ ↦ i₁) ∧
    (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) ≤
      A (fun _ ↦ i₁) - offDiagMaxPos A i₁) ∧
    ∀ j₁ : Fin n, j₁ ≠ i₁ →
      (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx)) *
        (∑ jdx ∈ offDiagRowIdxSet m j₁, (offDiagMaxPos A j₁ - A jdx)) <
      (A (fun _ ↦ i₁) - offDiagMaxPos A i₁) * (A (fun _ ↦ j₁) - offDiagMaxPos A j₁)

theorem isDoubleBTensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsDoubleBTensor = (∀ i₁ : Fin n, offDiagMaxPos A i₁ < A (fun _ ↦ i₁) ∧
      (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) ≤
        A (fun _ ↦ i₁) - offDiagMaxPos A i₁) ∧
      ∀ j₁ : Fin n, j₁ ≠ i₁ →
        (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx)) *
          (∑ jdx ∈ offDiagRowIdxSet m j₁, (offDiagMaxPos A j₁ - A jdx)) <
        (A (fun _ ↦ i₁) - offDiagMaxPos A i₁) * (A (fun _ ↦ j₁) - offDiagMaxPos A j₁)) := by
  rfl

@[simp, grind =] theorem isDoubleBTensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsDoubleBTensor ↔ ∀ i₁ : Fin n, offDiagMaxPos A i₁ < A (fun _ ↦ i₁) ∧
      (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) ≤
        A (fun _ ↦ i₁) - offDiagMaxPos A i₁) ∧
      ∀ j₁ : Fin n, j₁ ≠ i₁ →
        (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx)) *
          (∑ jdx ∈ offDiagRowIdxSet m j₁, (offDiagMaxPos A j₁ - A jdx)) <
        (A (fun _ ↦ i₁) - offDiagMaxPos A i₁) * (A (fun _ ↦ j₁) - offDiagMaxPos A j₁) := by
  rfl

/-- Every B-tensor of order `0 < m` is a double B-tensor (Li–Li 2015). -/
theorem IsBTensor.isDoubleBTensor {m n : ℕ} (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsBTensor) : A.IsDoubleBTensor := by
  have hlt := (isBTensor_iff_diag_sub_offDiagMaxPos_gt hm A).mp hA
  refine fun i₁ ↦ ⟨hA.diag_gt_offDiagMaxPos hm i₁, (hlt i₁).le, fun j₁ _ ↦ ?_⟩
  have hD : 0 < A (fun _ ↦ j₁) - offDiagMaxPos A j₁ :=
    sub_pos.mpr (hA.diag_gt_offDiagMaxPos hm j₁)
  calc (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx)) *
          (∑ jdx ∈ offDiagRowIdxSet m j₁, (offDiagMaxPos A j₁ - A jdx))
      ≤ (∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx)) *
          (A (fun _ ↦ j₁) - offDiagMaxPos A j₁) :=
        mul_le_mul_of_nonneg_left (hlt j₁).le (sum_offDiagMaxPos_sub_nonneg A i₁)
    _ < (A (fun _ ↦ i₁) - offDiagMaxPos A i₁) * (A (fun _ ↦ j₁) - offDiagMaxPos A j₁) :=
        mul_lt_mul_of_pos_right (hlt i₁) hD

/-- **Double B-tensor dichotomy** (Li–Li 2015): a double B-tensor of order `0 < m` is either a
B-tensor (with strict inequality in every row) or fails to be a B-tensor with equality in a unique
mode-0 row `j₁` and strict inequality in all other rows. -/
theorem IsDoubleBTensor.isBTensor_or_existsUnique_eq {m n : ℕ} (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hA : A.IsDoubleBTensor) :
    (A.IsBTensor ∧ ¬ ∃ j₁ : Fin n, A (fun _ ↦ j₁) - offDiagMaxPos A j₁ =
        ∑ idx ∈ offDiagRowIdxSet m j₁, (offDiagMaxPos A j₁ - A idx)) ∨
      (¬ A.IsBTensor ∧ ∃! j₁ : Fin n,
        (A (fun _ ↦ j₁) - offDiagMaxPos A j₁ =
          ∑ idx ∈ offDiagRowIdxSet m j₁, (offDiagMaxPos A j₁ - A idx)) ∧
        ∀ i₁ : Fin n, i₁ ≠ j₁ →
          ∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) <
            A (fun _ ↦ i₁) - offDiagMaxPos A i₁) := by
  by_cases hex : ∃ j₁ : Fin n, A (fun _ ↦ j₁) - offDiagMaxPos A j₁ =
      ∑ idx ∈ offDiagRowIdxSet m j₁, (offDiagMaxPos A j₁ - A idx)
  · right
    rcases hex with ⟨j₁, hj₁⟩
    have hnotB : ¬ A.IsBTensor := fun hB ↦
      ((isBTensor_iff_diag_sub_offDiagMaxPos_gt hm A).mp hB j₁).ne hj₁.symm
    have hstrict : ∀ i₁ : Fin n, i₁ ≠ j₁ →
        ∑ idx ∈ offDiagRowIdxSet m i₁, (offDiagMaxPos A i₁ - A idx) <
          A (fun _ ↦ i₁) - offDiagMaxPos A i₁ := fun i₁ hi₁ ↦ by
      refine lt_of_le_of_ne (hA j₁ |>.2.1 |> fun _ ↦ (hA i₁).2.1) fun heq ↦ ?_
      have hprod := (hA j₁).2.2 i₁ hi₁
      rw [← hj₁, heq] at hprod
      exact lt_irrefl _ hprod
    refine ⟨hnotB, j₁, ⟨hj₁, hstrict⟩, fun j₂ ⟨hj₂, _⟩ ↦ ?_⟩
    by_contra hne
    exact (hstrict j₂ hne).ne hj₂.symm
  · left
    refine ⟨(isBTensor_iff_diag_sub_offDiagMaxPos_gt hm A).mpr fun i₁ ↦ ?_, hex⟩
    exact lt_of_le_of_ne (hA i₁).2.1 fun heq ↦ hex ⟨i₁, heq.symm⟩

end DoubleBTensors

/-! ### Section 4: Positive definiteness and P-tensor theorems for double B-tensors -/

section PositivityAndPTensor

private noncomputable def minEntryTensor {m n : ℕ} (hm : 0 < m) (γ : Fin n → ℝ) :
    CubicTensor m n ℝ :=
  fun idx ↦ (Finset.univ.image (fun r : Fin m ↦ γ (idx r))).min'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image _)

private lemma minEntryTensor_le_apply {m n : ℕ} (hm : 0 < m) (γ : Fin n → ℝ)
    (idx : Fin m → Fin n) (r : Fin m) : minEntryTensor hm γ idx ≤ γ (idx r) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))

private lemma le_minEntryTensor_iff {m n : ℕ} (hm : 0 < m) (γ : Fin n → ℝ)
    (idx : Fin m → Fin n) (c : ℝ) :
    c ≤ minEntryTensor hm γ idx ↔ ∀ r : Fin m, c ≤ γ (idx r) := by
  dsimp only [minEntryTensor]
  rw [Finset.le_min'_iff]
  simp

private lemma minEntryTensor_const {m n : ℕ} (hm : 0 < m) (γ : Fin n → ℝ) (i : Fin n) :
    minEntryTensor hm γ (fun _ ↦ i) = γ i :=
  le_antisymm (minEntryTensor_le_apply hm γ (fun _ ↦ i) ⟨0, hm⟩)
    ((le_minEntryTensor_iff hm γ (fun _ ↦ i) (γ i)).mpr fun _ ↦ le_rfl)

private lemma isSymmetric_minEntryTensor {m n : ℕ} (hm : 0 < m) (γ : Fin n → ℝ) :
    (minEntryTensor hm γ).IsSymmetric := by
  refine (isSymmetric_iff _).mpr fun π idx ↦ le_antisymm ?_ ?_
  · exact (le_minEntryTensor_iff hm γ idx _).mpr fun r ↦ by
      simpa using minEntryTensor_le_apply hm γ (idx ∘ π) (π.symm r)
  · exact (le_minEntryTensor_iff hm γ (idx ∘ π) _).mpr fun r ↦
      minEntryTensor_le_apply hm γ idx (π r)

private lemma homogForm_minEntryTensor_nonneg {m n : ℕ} (he : Even m) (hm : 0 < m)
    {γ : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i) (x : Fin n → ℝ) :
    0 ≤ (minEntryTensor hm γ).homogForm x := by
  set k := (Finset.univ.filter (fun i : Fin n ↦ 0 < γ i)).card with hk_def
  clear_value k
  induction k using Nat.strong_induction_on generalizing γ with
  | ind k ih =>
    let S := Finset.univ.filter (fun i : Fin n ↦ 0 < γ i)
    by_cases hS : S.Nonempty
    · have hSimg : (S.image γ).Nonempty := hS.image γ
      let μ := (S.image γ).min' hSimg
      obtain ⟨i₀, hi₀S, hi₀μ⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSimg)
      have hpos₀ : 0 < γ i₀ := (Finset.mem_filter.mp hi₀S).2
      have hμ : 0 < μ := hi₀μ.symm.trans_gt hpos₀
      have hμ_le : ∀ i ∈ S, μ ≤ γ i := fun i hi ↦
        Finset.min'_le _ _ (Finset.mem_image_of_mem γ hi)
      let γ' : Fin n → ℝ := fun i ↦ if 0 < γ i then γ i - μ else 0
      have hγ' : ∀ i, 0 ≤ γ' i := fun i ↦ by
        dsimp only [γ']; split_ifs with hi
        · exact sub_nonneg.mpr (hμ_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        · exact le_rfl
      have hcard_lt : (Finset.univ.filter (fun i : Fin n ↦ 0 < γ' i)).card < k := by
        rw [hk_def]
        refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
        · have hi' : 0 < γ' i := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_contra hle
          dsimp only [γ'] at hi'
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle] at hi'
          exact lt_irrefl 0 hi'
        · have hi₀' : 0 < γ' i₀ := (Finset.mem_filter.mp (hsub hi₀S)).2
          have hγ'0 : γ' i₀ = γ i₀ - μ := by
            dsimp only [γ']
            exact ite_eq_left_iff.mpr fun h ↦ absurd hpos₀ h
          linarith [show γ i₀ = μ from hi₀μ]
      have hdecomp (idx : Fin m → Fin n) : minEntryTensor hm γ idx =
          minEntryTensor hm γ' idx + μ * ∏ r : Fin m, if idx r ∈ S then (1 : ℝ) else 0 := by
        by_cases hall : ∀ r : Fin m, idx r ∈ S
        · rw [Finset.prod_eq_one fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall r) h, mul_one]
          have hadd (r : Fin m) : γ (idx r) = γ' (idx r) + μ := by
            have hr : 0 < γ (idx r) := (Finset.mem_filter.mp (hall r)).2
            simp [γ', hr]
          refine le_antisymm ?_ ?_
          · rw [← sub_le_iff_le_add, le_minEntryTensor_iff]
            intro r; linarith [minEntryTensor_le_apply hm γ idx r, hadd r]
          · rw [le_minEntryTensor_iff]
            intro r; linarith [minEntryTensor_le_apply hm γ' idx r, hadd r]
        · push Not at hall
          rcases hall with ⟨r₀, hr₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀)
            (ite_eq_right_iff.mpr fun h ↦ absurd h hr₀), mul_zero, add_zero]
          have hle₀ : γ (idx r₀) ≤ 0 := not_lt.mp fun hp ↦
            hr₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          have hz : γ (idx r₀) = 0 := le_antisymm hle₀ (hγ _)
          have hz' : γ' (idx r₀) = 0 := by simp [γ', hz]
          have h1 : minEntryTensor hm γ idx = 0 :=
            le_antisymm ((minEntryTensor_le_apply hm γ idx r₀).trans_eq hz)
              ((le_minEntryTensor_iff hm γ idx 0).mpr fun r ↦ hγ (idx r))
          have h2 : minEntryTensor hm γ' idx = 0 :=
            le_antisymm ((minEntryTensor_le_apply hm γ' idx r₀).trans_eq hz')
              ((le_minEntryTensor_iff hm γ' idx 0).mpr fun r ↦ hγ' (idx r))
          rw [h1, h2]
      have hform : (minEntryTensor hm γ).homogForm x =
          (minEntryTensor hm γ').homogForm x + μ * (∑ i ∈ S, x i) ^ m := by
        simp only [homogForm_def, hdecomp, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum]
        congr 2
        have hpow : (∑ i ∈ S, x i) ^ m =
            ∏ _r : Fin m, ∑ i : Fin n, if i ∈ S then x i else 0 := by
          simp
        rw [hpow, show (∏ _r : Fin m, ∑ i : Fin n, if i ∈ S then x i else 0) =
            ∑ idx : Fin m → Fin n, ∏ r : Fin m, if idx r ∈ S then x (idx r) else 0 by
          simpa [Fintype.piFinset_univ] using
            Fintype.prod_sum fun (_ : Fin m) (i : Fin n) ↦ if i ∈ S then x i else 0]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> simp
      rw [hform]
      exact add_nonneg (ih _ hcard_lt hγ' rfl) (mul_nonneg hμ.le (he.pow_nonneg _))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hzero : minEntryTensor hm γ = 0 := funext fun idx ↦ by
        have h0 : ∀ i, γ i = 0 := fun i ↦ le_antisymm
          (not_lt.mp fun hp ↦ by
            have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
            simp [hS] at this) (hγ i)
        exact le_antisymm ((minEntryTensor_le_apply hm γ idx ⟨0, hm⟩).trans_eq (h0 _))
          ((le_minEntryTensor_iff hm γ idx 0).mpr fun r ↦ (h0 _).ge)
      rw [hzero, homogForm_zero_left]

private lemma prod_le_const_pow {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hc : 0 ≤ c) (hle : ∀ a ∈ s, f a ≤ c) :
    ∏ a ∈ s, f a ≤ c ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    exact mul_le_mul (hle a (Finset.mem_cons_self a s))
      (ih (fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
        (fun b hb ↦ hle b (Finset.mem_cons_of_mem hb)))
      (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)) hc

private lemma isPosDef_of_brauer_bounds {m n : ℕ} (he : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {B : CubicTensor m n ℝ} (hBSymm : B.IsSymmetric)
    (hBdiag : ∀ i : Fin n, 0 < B (fun _ ↦ i))
    (hBdom : ∀ i : Fin n, ∑ idx ∈ offDiagRowIdxSet m i, |B idx| ≤ B (fun _ ↦ i))
    (hBbrauer : ∀ i j : Fin n, j ≠ i →
      (∑ idx ∈ offDiagRowIdxSet m i, |B idx|) * (∑ jdx ∈ offDiagRowIdxSet m j, |B jdx|) <
        B (fun _ ↦ i) * B (fun _ ↦ j)) : B.IsPosDef := by
  have hm0 : 0 < m := by omega
  rw [isPosDef_iff, forall_ne_zero_homogForm_pos_iff_minHEigenvalue_pos he hm hn hBSymm]
  obtain ⟨x, hxpair⟩ := (isHEigenvalue_iff B B.minHEigenvalue).mp
    ((mem_hEigenvalueSet_iff B B.minHEigenvalue).mp
      (minHEigenvalue_mem_hEigenvalueSet he hm hn hBSymm))
  set lam := B.minHEigenvalue
  rcases (isHEigenpair_iff B lam x).mp hxpair with ⟨hx, hvec⟩
  by_contra hlam_not_pos
  have hlam : lam ≤ 0 := not_lt.mp hlam_not_pos
  have hrow_ineq (i : Fin n) : (B (fun _ ↦ i) - lam) * |x i| ^ (m - 1) ≤
      ∑ idx ∈ offDiagRowIdxSet m i,
        |B idx| * ∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, |x (idx k)| := by
    have hci := congrFun hvec i
    simp only [Pi.smul_apply, smul_eq_mul, powVec_apply,
      vecContract_eq_diag_add_offDiag hm0] at hci
    have hsub : (B (fun _ ↦ i) - lam) * x i ^ (m - 1) =
        -(∑ idx ∈ offDiagRowIdxSet m i,
          B idx * ∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, x (idx k)) := by linarith
    have habs := congrArg abs hsub
    have hpos_i : 0 < B (fun _ ↦ i) - lam := by linarith [hBdiag i]
    rw [abs_mul, abs_of_pos hpos_i, abs_pow, abs_neg] at habs
    exact habs.le.trans <| (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun idx _ ↦ by rw [abs_mul, Finset.abs_prod]
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i₁, _, hmax₁⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |x i|) ⟨i₀, Finset.mem_univ i₀⟩
  have hxi₁ : 0 < |x i₁| := (abs_pos.mpr hi₀).trans_le (hmax₁ i₀ (Finset.mem_univ i₀))
  have hpos_i₁ : 0 < B (fun _ ↦ i₁) - lam := by linarith [hBdiag i₁]
  by_cases hex : ∃ j : Fin n, j ≠ i₁ ∧ x j ≠ 0
  · rcases hex with ⟨j₀, hj₀_ne, hj₀_nz⟩
    obtain ⟨j₁, hj₁_mem, hmax₂⟩ := Finset.exists_max_image (Finset.univ.erase i₁)
      (fun j : Fin n ↦ |x j|) ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩⟩
    have hj₁_ne : j₁ ≠ i₁ := (Finset.mem_erase.mp hj₁_mem).1
    have hxj₁_pos : 0 < |x j₁| := (abs_pos.mpr hj₀_nz).trans_le
      (hmax₂ j₀ (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩))
    have hxj₁_le : |x j₁| ≤ |x i₁| := hmax₁ j₁ (Finset.mem_univ j₁)
    have hrow₁ : (B (fun _ ↦ i₁) - lam) * |x i₁| ≤
        (∑ idx ∈ offDiagRowIdxSet m i₁, |B idx|) * |x j₁| := by
      have hbound (idx : Fin m → Fin n) (hidx : idx ∈ offDiagRowIdxSet m i₁) :
          |B idx| * (∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, |x (idx k)|) ≤
            |B idx| * (|x j₁| * |x i₁| ^ (m - 2)) := by
        obtain ⟨k₀, hk₀_ne, hk₀_val⟩ := exists_ne_of_mem_offDiagRowIdxSet hm0 hidx
        have hk₀_mem : k₀ ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m) :=
          Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Finset.mul_prod_erase (Finset.univ.erase ⟨0, hm0⟩) (fun k ↦ |x (idx k)|) hk₀_mem]
        have hf₁ : |x (idx k₀)| ≤ |x j₁| :=
          hmax₂ (idx k₀) (Finset.mem_erase.mpr ⟨hk₀_val, Finset.mem_univ _⟩)
        have hf₂ :
            ∏ k ∈ (Finset.univ.erase (⟨0, hm0⟩ : Fin m)).erase k₀, |x (idx k)| ≤
              |x i₁| ^ (m - 2) := by
          have hcard : ((Finset.univ.erase (⟨0, hm0⟩ : Fin m)).erase k₀).card = m - 2 := by
            rw [Finset.card_erase_of_mem hk₀_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          rw [← hcard]
          exact prod_le_const_pow _ (fun _ _ ↦ abs_nonneg _) hxi₁.le
            (fun _ _ ↦ hmax₁ _ (Finset.mem_univ _))
        exact mul_le_mul hf₁ hf₂ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hxj₁_pos.le
      have h1 : (B (fun _ ↦ i₁) - lam) * |x i₁| ^ (m - 1) ≤
          (∑ idx ∈ offDiagRowIdxSet m i₁, |B idx|) * (|x j₁| * |x i₁| ^ (m - 2)) :=
        (hrow_ineq i₁).trans ((Finset.sum_le_sum hbound).trans_eq (Finset.sum_mul _ _ _).symm)
      have hpow : |x i₁| ^ (m - 1) = |x i₁| * |x i₁| ^ (m - 2) := by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
      rw [hpow, ← mul_assoc] at h1
      exact le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) (pow_pos hxi₁ (m - 2))
    rcases lt_or_eq_of_le hxj₁_le with hlt | heq
    · have hR_le : ∑ idx ∈ offDiagRowIdxSet m i₁, |B idx| ≤ B (fun _ ↦ i₁) - lam := by
        linarith [hBdom i₁]
      have hcontra : (∑ idx ∈ offDiagRowIdxSet m i₁, |B idx|) * |x j₁| <
          (B (fun _ ↦ i₁) - lam) * |x i₁| :=
        calc (∑ idx ∈ offDiagRowIdxSet m i₁, |B idx|) * |x j₁|
            ≤ (B (fun _ ↦ i₁) - lam) * |x j₁| := mul_le_mul_of_nonneg_right hR_le hxj₁_pos.le
          _ < (B (fun _ ↦ i₁) - lam) * |x i₁| := mul_lt_mul_of_pos_left hlt hpos_i₁
      linarith
    · rw [heq] at hrow₁
      have hBi₁ : B (fun _ ↦ i₁) ≤ ∑ idx ∈ offDiagRowIdxSet m i₁, |B idx| := by
        linarith [le_of_mul_le_mul_right hrow₁ hxi₁]
      have hrow₂ : (B (fun _ ↦ j₁) - lam) * |x j₁| ^ (m - 1) ≤
          (∑ idx ∈ offDiagRowIdxSet m j₁, |B idx|) * |x j₁| ^ (m - 1) := by
        have hbound₂ (idx : Fin m → Fin n) (_ : idx ∈ offDiagRowIdxSet m j₁) :
            |B idx| * (∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, |x (idx k)|) ≤
              |B idx| * |x j₁| ^ (m - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hcard : (Finset.univ.erase (⟨0, hm0⟩ : Fin m)).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [heq, ← hcard]
          exact prod_le_const_pow _ (fun _ _ ↦ abs_nonneg _) hxi₁.le
            (fun _ _ ↦ hmax₁ _ (Finset.mem_univ _))
        exact (hrow_ineq j₁).trans
          ((Finset.sum_le_sum hbound₂).trans_eq (Finset.sum_mul _ _ _).symm)
      have hBj₁ : B (fun _ ↦ j₁) ≤ ∑ idx ∈ offDiagRowIdxSet m j₁, |B idx| := by
        linarith [le_of_mul_le_mul_right hrow₂ (pow_pos hxj₁_pos (m - 1))]
      have hmul : B (fun _ ↦ i₁) * B (fun _ ↦ j₁) ≤
          (∑ idx ∈ offDiagRowIdxSet m i₁, |B idx|) *
            (∑ jdx ∈ offDiagRowIdxSet m j₁, |B jdx|) :=
        mul_le_mul hBi₁ hBj₁ (hBdiag j₁).le ((hBdiag i₁).le.trans hBi₁)
      linarith [hBbrauer i₁ j₁ hj₁_ne]
  · push Not at hex
    have hrhs_zero : ∑ idx ∈ offDiagRowIdxSet m i₁,
        |B idx| * ∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, |x (idx k)| = 0 :=
      Finset.sum_eq_zero fun idx hidx ↦ by
        obtain ⟨k₀, hk₀_ne, hk₀_val⟩ := exists_ne_of_mem_offDiagRowIdxSet hm0 hidx
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩)
          (by simp [hex _ hk₀_val]), mul_zero]
    have hle := (hrow_ineq i₁).trans_eq hrhs_zero
    linarith [mul_pos hpos_i₁ (pow_pos hxi₁ (m - 1))]

/-- **Every even-order symmetric double B-tensor is positive definite** (Li–Li 2015). -/
theorem IsDoubleBTensor.isPosDef_of_isSymmetric {m n : ℕ} (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hSymm : A.IsSymmetric) (hDB : A.IsDoubleBTensor) : A.IsPosDef := by
  have hm0 : 0 < m := by omega
  by_cases hn : 0 < n
  · let γ : Fin n → ℝ := fun i ↦ offDiagMaxPos A i
    let C : CubicTensor m n ℝ := minEntryTensor hm0 γ
    let B : CubicTensor m n ℝ := A - C
    have hCSymm : C.IsSymmetric := isSymmetric_minEntryTensor hm0 γ
    have hBSymm : B.IsSymmetric := isSymmetric_sub hSymm hCSymm
    have hBdiag (i : Fin n) : B (fun _ ↦ i) = A (fun _ ↦ i) - γ i := by
      change A (fun _ ↦ i) - minEntryTensor hm0 γ (fun _ ↦ i) = _
      rw [minEntryTensor_const]
    have hR_le (i₁ : Fin n) : ∑ idx ∈ offDiagRowIdxSet m i₁, |B idx| ≤
        ∑ idx ∈ offDiagRowIdxSet m i₁, (γ i₁ - A idx) := by
      refine Finset.sum_le_sum fun idx hidx ↦ ?_
      have hle_C : A idx ≤ C idx := by
        refine (le_minEntryTensor_iff hm0 γ idx (A idx)).mpr fun r ↦ ?_
        have hmem_swap : idx ∘ Equiv.swap ⟨0, hm0⟩ r ∈ offDiagRowIdxSet m (idx r) := by
          rcases (mem_offDiagRowIdxSet_iff hm0).mp hidx with ⟨h0, hne⟩
          refine (mem_offDiagRowIdxSet_iff hm0).mpr ⟨by simp, fun hconst ↦ hne ?_⟩
          have hall (k : Fin m) : idx k = idx r := by
            simpa using congrFun hconst (Equiv.swap ⟨0, hm0⟩ r k)
          have hr : idx r = i₁ := (hall ⟨0, hm0⟩).symm.trans h0
          funext k; exact (hall k).trans hr
        rw [← (isSymmetric_iff A).mp hSymm (Equiv.swap ⟨0, hm0⟩ r) idx]
        exact le_offDiagMaxPos_of_mem hmem_swap
      have hC_le : C idx ≤ γ i₁ := by
        have h0 : idx ⟨0, hm0⟩ = i₁ := ((mem_offDiagRowIdxSet_iff hm0).mp hidx).1
        simpa [C, h0] using minEntryTensor_le_apply hm0 γ idx ⟨0, hm0⟩
      change |A idx - C idx| ≤ γ i₁ - A idx
      rw [abs_of_nonpos (sub_nonpos.mpr hle_C)]
      linarith
    have hBposDef : B.IsPosDef := isPosDef_of_brauer_bounds he hm hn hBSymm
      (fun i ↦ by rw [hBdiag]; exact sub_pos.mpr (hDB i).1)
      (fun i ↦ (hR_le i).trans ((hDB i).2.1.trans_eq (hBdiag i).symm))
      (fun i j hji ↦ by
        calc (∑ idx ∈ offDiagRowIdxSet m i, |B idx|) *
              (∑ jdx ∈ offDiagRowIdxSet m j, |B jdx|)
            ≤ (∑ idx ∈ offDiagRowIdxSet m i, (γ i - A idx)) *
              (∑ jdx ∈ offDiagRowIdxSet m j, (γ j - A jdx)) :=
              mul_le_mul (hR_le i) (hR_le j) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (sum_offDiagMaxPos_sub_nonneg A i)
          _ < (A (fun _ ↦ i) - γ i) * (A (fun _ ↦ j) - γ j) := (hDB i).2.2 j hji
          _ = B (fun _ ↦ i) * B (fun _ ↦ j) := by rw [hBdiag i, hBdiag j])
    rw [isPosDef_iff]
    intro x hx
    have hadd : A.homogForm x = B.homogForm x + C.homogForm x := by
      rw [← homogForm_add, show B + C = A from sub_add_cancel A C]
    rw [hadd]
    exact add_pos_of_pos_of_nonneg (hBposDef x hx)
      (homogForm_minEntryTensor_nonneg he hm0 (fun i ↦ offDiagMaxPos_nonneg A i) x)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact (isPosDef_iff A).mpr fun x hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx

/-- Every even-order symmetric double B-tensor is a P-tensor (Li–Li 2015). -/
theorem IsDoubleBTensor.isPTensor_of_isSymmetric {m n : ℕ} (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hSymm : A.IsSymmetric) (hDB : A.IsDoubleBTensor) : A.IsPTensor :=
  (hDB.isPosDef_of_isSymmetric he hm hSymm).isPTensor (by omega)

end PositivityAndPTensor

/-! ### Section 5: Concrete separation witness -/

section Witness

/-- Symmetric order-2, dimension-2 tensor `[[1, -1], [-1, 2]]`: a double B-tensor (and Z-tensor,
hence positive definite) that is neither a B-tensor nor strictly diagonally dominant. -/
def doubleBNotBWitness : CubicTensor 2 2 ℝ :=
  ofMatrix (Matrix.of ![![1, -1], ![-1, 2]])

theorem doubleBNotBWitness_def :
    doubleBNotBWitness = ofMatrix (Matrix.of ![![1, -1], ![-1, 2]]) := by rfl

@[simp, grind =] theorem doubleBNotBWitness_apply (idx : Fin 2 → Fin 2) :
    doubleBNotBWitness idx = (![![(1 : ℝ), -1], ![-1, 2]]) (idx 0) (idx 1) := by rfl

/-- `doubleBNotBWitness` is symmetric. -/
theorem isSymmetric_doubleBNotBWitness : doubleBNotBWitness.IsSymmetric := by
  rw [doubleBNotBWitness_def, isSymmetric_ofMatrix_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `doubleBNotBWitness` is a Z-tensor. -/
theorem isZTensor_doubleBNotBWitness : doubleBNotBWitness.IsZTensor := by
  refine (isZTensor_iff_forall_offDiagRowIdxSet Nat.zero_lt_two _).mpr fun i₁ idx hidx ↦ ?_
  rcases (mem_offDiagRowIdxSet_iff Nat.zero_lt_two).mp hidx with ⟨h0, hne⟩
  have h1 : idx 1 ≠ i₁ := fun e ↦ hne (funext fun k ↦ by fin_cases k <;> assumption)
  rw [doubleBNotBWitness_apply, show idx 0 = i₁ from h0]
  fin_cases i₁
  · have hv : idx 1 = 1 := by
      have := (idx 1).isLt; have := Fin.val_ne_of_ne h1; ext; dsimp at *; omega
    rw [hv]; norm_num
  · have hv : idx 1 = 0 := by
      have := (idx 1).isLt; have := Fin.val_ne_of_ne h1; ext; dsimp at *; omega
    rw [hv]; norm_num

/-- `doubleBNotBWitness` is a genuine double B-tensor. -/
theorem isDoubleBTensor_doubleBNotBWitness : doubleBNotBWitness.IsDoubleBTensor := by
  have hm0 : 0 < 2 := Nat.zero_lt_two
  have hoff0 (i : Fin 2) : offDiagMaxPos doubleBNotBWitness i = 0 :=
    isZTensor_doubleBNotBWitness.offDiagMaxPos_eq_zero hm0 i
  have hconst0 : doubleBNotBWitness (fun _ ↦ 0) = 1 := rfl
  have hconst1 : doubleBNotBWitness (fun _ ↦ 1) = 2 := rfl
  have hsum (i : Fin 2) :
      ∑ idx ∈ offDiagRowIdxSet 2 i,
        (offDiagMaxPos doubleBNotBWitness i - doubleBNotBWitness idx) = 1 := by
    rw [hoff0 i, sum_offDiagRowIdxSet_two]
    fin_cases i <;> dsimp
    · rw [show Finset.univ.erase (0 : Fin 2) = {1} by ext x; fin_cases x <;> simp]
      norm_num
    · rw [show Finset.univ.erase (1 : Fin 2) = {0} by ext x; fin_cases x <;> simp]
      norm_num
  rw [isDoubleBTensor_iff]
  intro i₁
  simp_rw [hsum, hoff0]
  fin_cases i₁ <;> dsimp
  · rw [hconst0]
    refine ⟨by norm_num, by norm_num, fun j₁ hj₁ ↦ ?_⟩
    fin_cases j₁ <;> dsimp at hj₁ ⊢
    · exact absurd rfl hj₁
    · rw [hconst1]; norm_num
  · rw [hconst1]
    refine ⟨by norm_num, by norm_num, fun j₁ hj₁ ↦ ?_⟩
    fin_cases j₁ <;> dsimp at hj₁ ⊢
    · rw [hconst0]; norm_num
    · exact absurd rfl hj₁

/-- `doubleBNotBWitness` is positive definite (as a symmetric even-order double B-tensor). -/
theorem isPosDef_doubleBNotBWitness : doubleBNotBWitness.IsPosDef :=
  isDoubleBTensor_doubleBNotBWitness.isPosDef_of_isSymmetric ⟨1, rfl⟩ (le_refl 2)
    isSymmetric_doubleBNotBWitness

/-- `doubleBNotBWitness` is not a B-tensor (row `0` has entry sum `1 + (-1) = 0`). -/
theorem not_isBTensor_doubleBNotBWitness : ¬ doubleBNotBWitness.IsBTensor := by
  rw [isZTensor_doubleBNotBWitness.isBTensor_iff_rowSum_idxSet_pos Nat.zero_lt_two]
  intro h
  have h0 := h 0
  rw [sum_rowIdxSet_eq_diag_add_offDiag Nat.zero_lt_two 0, sum_offDiagRowIdxSet_two,
    show Finset.univ.erase (0 : Fin 2) = {1} by ext x; fin_cases x <;> simp] at h0
  norm_num [doubleBNotBWitness_apply] at h0

/-- `doubleBNotBWitness` is not strictly diagonally dominant. -/
theorem not_isStrictlyDiagDominant_doubleBNotBWitness :
    ¬ doubleBNotBWitness.IsStrictlyDiagDominant :=
  mt (isZTensor_doubleBNotBWitness.isBTensor_iff_isStrictlyDiagDominant Nat.zero_lt_two).mpr
    not_isBTensor_doubleBNotBWitness

/-- Strict inclusion witness: there exists a symmetric order-2 double B-tensor that is not a
B-tensor. -/
theorem exists_isDoubleBTensor_not_isBTensor :
    ∃ A : CubicTensor 2 2 ℝ, A.IsSymmetric ∧ A.IsDoubleBTensor ∧ ¬ A.IsBTensor :=
  ⟨doubleBNotBWitness, isSymmetric_doubleBNotBWitness, isDoubleBTensor_doubleBNotBWitness,
    not_isBTensor_doubleBNotBWitness⟩

end Witness

end CubicTensor
