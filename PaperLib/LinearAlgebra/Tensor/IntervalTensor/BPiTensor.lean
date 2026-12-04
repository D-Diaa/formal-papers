module

public import PaperLib.LinearAlgebra.Tensor.IntervalTensor.Basic
public import PaperLib.LinearAlgebra.StructuredTensor.BTensor

/-!
# $B_{\pi}^{R}$-Tensors and Their Structural Properties

Reusable theory of Orera–Peña $B_{\pi}^{R}$-tensors on real cubic tensors
`CubicTensor m n ℝ`.

## Main definitions

* `PaperLib.CubicTensor.piProd`: multi-index product weight `∏ k : Fin (m - 1), π (J k)`.
* `PaperLib.CubicTensor.IsBPiWeight`: validity of nonnegative weight vector `π : Fin n → ℝ`.
* `PaperLib.CubicTensor.rowTailIdx`, `PaperLib.CubicTensor.rowTailProj`, and
  `PaperLib.CubicTensor.headTailIdxEquiv`: head/tail multi-index projections and equivalence.
* `PaperLib.CubicTensor.IsBPiRTensor`: Orera–Peña $B_{\pi}^{R}$-tensors on `CubicTensor m n ℝ`.
* `PaperLib.CubicTensor.weightedPartiallyAllOne`: $\pi$-weighted partially all-one tensor.

## Main results

* **Weights and characterizations**: `PaperLib.CubicTensor.piProd_sum_eq_sum_pow`,
  `PaperLib.CubicTensor.isBPiWeight_iff_sum_pow`,
  `PaperLib.CubicTensor.isBPiWeight_iff_sum_of_two_le`,
  `PaperLib.CubicTensor.isBPiRTensor_iff_fullIdx`,
  `PaperLib.CubicTensor.isBPiRTensor_identity`.
* **Positivity, strict semi-positivity, and weighted Yuan–You decomposition**:
  `PaperLib.CubicTensor.IsBPiRTensor.isStrictlySemiPos`,
  `PaperLib.CubicTensor.IsBPiRTensor.isPowPTensor_of_odd`,
  `PaperLib.CubicTensor.IsBPiRTensor.decomp_of_isPosOffDiagSymmetric`,
  `PaperLib.CubicTensor.IsBPiRTensor.decomp_of_isSymmetric`,
  `PaperLib.CubicTensor.IsBPiRTensor.isPosDef_of_isSymmetric`,
  `PaperLib.CubicTensor.IsBPiRTensor.isPTensor_of_even_symmetric`,
  `PaperLib.CubicTensor.IsBPiRTensor.isPowPTensor_of_even_symmetric`.
* **$Z$-tensors, monotonicity, entry inequalities, closures, and $B$-tensor link**:
  `PaperLib.CubicTensor.IsZTensor.isBPiRTensor_iff_isStrictlyDiagDominant`,
  `PaperLib.CubicTensor.IsZTensor.isStrictlyDiagDominant_of_isBPiRTensor`,
  `PaperLib.CubicTensor.IsBPiRTensor.mono_weight`,
  `PaperLib.CubicTensor.IsBPiRTensor.diag_gt_piProd_mul_rowSum`,
  `PaperLib.CubicTensor.IsBPiRTensor.diag_gt_offDiag_of_piProd_ge`,
  `PaperLib.CubicTensor.IsBPiRTensor.diag_gt_offDiag_of_argmax`,
  `PaperLib.CubicTensor.IsBPiRTensor.offDiag_neg_of_piProd_eq_zero`,
  `PaperLib.CubicTensor.IsBPiRTensor.conic_add`,
  `PaperLib.CubicTensor.IsBPiRTensor.conic_add_self`,
  `PaperLib.CubicTensor.IsBPiRTensor.add_diagonal`,
  `PaperLib.CubicTensor.IsBPiRTensor.permModes`,
  `PaperLib.CubicTensor.isBTensor_iff_isBPiRTensor_uniform`.

## References

* H. Orera and J. M. Peña, *$B_\pi^R$-tensors*, Linear Algebra Appl. 582 (2019), 159–174.
  doi:10.1016/j.laa.2019.07.015
* L. Qi and Y. Song, *An even order symmetric $B$ tensor is positive definite*,
  Linear Algebra Appl. 457 (2014), 303–312. doi:10.1016/j.laa.2014.05.026
* L. Qi and Z. Luo, *Tensor Analysis: Spectral Theory and Special Tensors*, SIAM, 2017.
  doi:10.1137/1.9781611974751
-/

public section

open scoped Matrix

namespace PaperLib.CubicTensor

open _root_.CubicTensor

private lemma exists_ne_of_ne_const' {m n : ℕ} {idx : Fin m → Fin n} {i : Fin n} {k₀ : Fin m}
    (hk₀ : idx k₀ = i) (hne : idx ≠ fun _ ↦ i) : ∃ j k : Fin m, idx j ≠ idx k := by
  by_contra hall; push Not at hall
  exact hne (funext fun j ↦ (hall j k₀).trans hk₀)

private lemma mem_posOffDiagRows_of_pos_of_ne_const' {m n : ℕ} (hm : 0 < m)
    {A : _root_.CubicTensor m n ℝ} (hpos : A.IsPosOffDiagSymmetric) {idx : Fin m → Fin n}
    (hA : 0 < A idx) (hne : ∃ j k : Fin m, idx j ≠ idx k) (l : Fin m) :
    idx l ∈ posOffDiagRows hm A := by
  rw [mem_posOffDiagRows]
  let π : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ l
  refine ⟨idx ∘ π, by simp [π], ?_, ?_⟩
  · rcases hne with ⟨j, k, hjk⟩
    intro heq
    have h1 := congrFun heq (π.symm j)
    have h2 := congrFun heq (π.symm k)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
    exact hjk (h1.trans h2.symm)
  · rwa [hpos π idx hA hne]

private lemma apply_le_zero_of_not_mem_posOffDiagRows' {m n : ℕ} (hm : 0 < m)
    {A : _root_.CubicTensor m n ℝ} (hpos : A.IsPosOffDiagSymmetric) {idx : Fin m → Fin n}
    (hne : ∃ j k : Fin m, idx j ≠ idx k) {l : Fin m} (hl : idx l ∉ posOffDiagRows hm A) :
    A idx ≤ 0 := by
  by_contra hgt; push Not at hgt
  exact hl (mem_posOffDiagRows_of_pos_of_ne_const' hm hpos hgt hne l)

/-! ### Section 1: Product weights `piProd`, valid weights, and `IsBPiRTensor` -/

section Definitions
variable {m n : ℕ}

/-- Multi-index weight product `∏ k : Fin (m - 1), π (J k)`. -/
@[expose] def piProd (π : Fin n → ℝ) (J : Fin (m - 1) → Fin n) : ℝ :=
  ∏ k : Fin (m - 1), π (J k)

theorem piProd_def (π : Fin n → ℝ) (J : Fin (m - 1) → Fin n) :
    piProd π J = ∏ k : Fin (m - 1), π (J k) := rfl

@[simp, grind =] theorem piProd_apply (π : Fin n → ℝ) (J : Fin (m - 1) → Fin n) :
    piProd π J = ∏ k : Fin (m - 1), π (J k) := rfl

theorem piProd_const (π : Fin n → ℝ) (i : Fin n) :
    piProd (m := m) π (fun _ ↦ i) = π i ^ (m - 1) := by
  simp [piProd_apply, Finset.prod_const, Fintype.card_fin]

theorem piProd_nonneg {π : Fin n → ℝ} (hπ : ∀ j, 0 ≤ π j) (J : Fin (m - 1) → Fin n) :
    0 ≤ piProd π J :=
  Finset.prod_nonneg fun k _ ↦ hπ (J k)

theorem piProd_mono {π α : Fin n → ℝ} (hπ : ∀ j, 0 ≤ π j) (hle : ∀ j, π j ≤ α j)
    (J : Fin (m - 1) → Fin n) : piProd π J ≤ piProd α J :=
  Finset.prod_le_prod₀ (fun k _ ↦ hπ (J k)) (fun k _ ↦ hle (J k))

/-- Sum of all product weights `∑ J, piProd π J = (∑ j, π j) ^ (m - 1)`. -/
theorem piProd_sum_eq_sum_pow (m : ℕ) (π : Fin n → ℝ) :
    ∑ J : Fin (m - 1) → Fin n, piProd π J = (∑ j : Fin n, π j) ^ (m - 1) := by
  have hpow : (∑ j : Fin n, π j) ^ (m - 1) = ∏ _k : Fin (m - 1), ∑ j : Fin n, π j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, Fintype.prod_sum fun (_k : Fin (m - 1)) (j : Fin n) ↦ π j]
  rfl

/-- Validity of weight vector `π : Fin n → ℝ` for order `m`: `∀ j, 0 ≤ π j` and
`0 < ∑ J : Fin (m - 1) → Fin n, piProd π J ≤ 1`. -/
@[expose] def IsBPiWeight (m : ℕ) (π : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 ≤ π j) ∧
    0 < ∑ J : Fin (m - 1) → Fin n, piProd π J ∧
    ∑ J : Fin (m - 1) → Fin n, piProd π J ≤ 1

theorem isBPiWeight_def (m : ℕ) (π : Fin n → ℝ) :
    IsBPiWeight m π =
      ((∀ j : Fin n, 0 ≤ π j) ∧
        0 < ∑ J : Fin (m - 1) → Fin n, piProd π J ∧
        ∑ J : Fin (m - 1) → Fin n, piProd π J ≤ 1) := rfl

@[grind =] theorem isBPiWeight_iff (m : ℕ) (π : Fin n → ℝ) :
    IsBPiWeight m π ↔
      (∀ j : Fin n, 0 ≤ π j) ∧
        0 < ∑ J : Fin (m - 1) → Fin n, piProd π J ∧
        ∑ J : Fin (m - 1) → Fin n, piProd π J ≤ 1 := Iff.rfl

/-- Alternative form of `IsBPiWeight` in terms of `(∑ j, π j) ^ (m - 1)`. -/
theorem isBPiWeight_iff_sum_pow (m : ℕ) (π : Fin n → ℝ) :
    IsBPiWeight m π ↔
      (∀ j : Fin n, 0 ≤ π j) ∧
        0 < (∑ j : Fin n, π j) ^ (m - 1) ∧
        (∑ j : Fin n, π j) ^ (m - 1) ≤ 1 := by
  simp only [isBPiWeight_iff, piProd_sum_eq_sum_pow]

/-- When `2 ≤ m`, `IsBPiWeight m π` is equivalent to `∀ j, 0 ≤ π j`, `0 < ∑ j, π j`,
and `∑ j, π j ≤ 1`. -/
theorem isBPiWeight_iff_sum_of_two_le (hm : 2 ≤ m) (π : Fin n → ℝ) :
    IsBPiWeight m π ↔
      (∀ j : Fin n, 0 ≤ π j) ∧ 0 < ∑ j : Fin n, π j ∧ ∑ j : Fin n, π j ≤ 1 := by
  rw [isBPiWeight_iff_sum_pow]
  have hm1 : m - 1 ≠ 0 := by omega
  constructor
  · rintro ⟨hnn, hpos, hle⟩
    have hs_nn : 0 ≤ ∑ j : Fin n, π j := Finset.sum_nonneg fun j _ ↦ hnn j
    refine ⟨hnn, ?_, ?_⟩
    · by_contra hle0
      have hs0 : ∑ j : Fin n, π j = 0 := le_antisymm (not_lt.mp hle0) hs_nn
      rw [hs0, zero_pow hm1] at hpos; exact lt_irrefl 0 hpos
    · by_contra hgt1; push Not at hgt1
      have hgt : 1 < (∑ j : Fin n, π j) ^ (m - 1) := one_lt_pow₀ hgt1 hm1
      linarith
  · rintro ⟨hnn, hpos, hle⟩
    exact ⟨hnn, pow_pos hpos _, pow_le_one₀ hpos.le hle⟩

/-- Any strictly positive weight vector with `∑ j, π j ≤ 1` (and `0 < n`) is valid. -/
theorem isBPiWeight_of_pos_sum_le_one (hn : 0 < n) {π : Fin n → ℝ}
    (hpos : ∀ j, 0 < π j) (hs : ∑ j : Fin n, π j ≤ 1) :
    IsBPiWeight m π := by
  rw [isBPiWeight_iff_sum_pow]
  have hsum_pos : 0 < ∑ j : Fin n, π j :=
    Finset.sum_pos (fun j _ ↦ hpos j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨fun j ↦ (hpos j).le, pow_pos hsum_pos _, pow_le_one₀ hsum_pos.le hs⟩

/-- Uniform weight `fun _ ↦ (n : ℝ)⁻¹` is a valid `B_π`-weight whenever `0 < n`. -/
theorem isBPiWeight_uniform (m : ℕ) (hn : 0 < n) :
    IsBPiWeight m (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
  rw [isBPiWeight_iff_sum_pow]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : (∑ _j : Fin n, (n : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  rw [hsum, one_pow]
  exact ⟨fun _ ↦ inv_nonneg.mpr hn_pos.le, zero_lt_one, le_rfl⟩

/-- When `IsBPiWeight m π` holds, every product weight satisfies `piProd π J ≤ 1`. -/
theorem IsBPiWeight.piProd_le_one {π : Fin n → ℝ} (hπ : IsBPiWeight m π)
    (J : Fin (m - 1) → Fin n) : piProd π J ≤ 1 :=
  (Finset.single_le_sum (fun K _ ↦ piProd_nonneg hπ.1 K) (Finset.mem_univ J)).trans hπ.2.2

/-- A valid weight vector has at least one strictly positive coordinate when `2 ≤ m`. -/
theorem IsBPiWeight.exists_pos {π : Fin n → ℝ} (hm : 2 ≤ m) (hπ : IsBPiWeight m π) :
    ∃ j : Fin n, 0 < π j := by
  have hs := ((isBPiWeight_iff_sum_of_two_le hm π).mp hπ).2.1
  by_contra hall; push Not at hall
  have h0 : ∑ j : Fin n, π j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
  linarith

/-- Reconstruct a full order-`m` multi-index from head row `i : Fin n` and tail
`J : Fin (m - 1) → Fin n` when `0 < m`. -/
@[expose] def rowTailIdx (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n) : Fin m → Fin n :=
  fun k ↦ if hk : k.val = 0 then i else J ⟨k.val - 1, by omega⟩

theorem rowTailIdx_def (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n) :
    rowTailIdx hm i J = fun k ↦ if hk : k.val = 0 then i else J ⟨k.val - 1, by omega⟩ := rfl

@[simp] theorem rowTailIdx_head (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n) :
    rowTailIdx hm i J ⟨0, hm⟩ = i := by simp [rowTailIdx]

@[simp] theorem rowTailIdx_tail (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n)
    (k : Fin (m - 1)) : rowTailIdx hm i J ⟨k.val + 1, by omega⟩ = J k := by
  simp [rowTailIdx]

/-- Extract the tail `(m - 1)`-tuple of a multi-index `idx : Fin m → Fin n` when `0 < m`. -/
@[expose] def rowTailProj (_hm : 0 < m) (idx : Fin m → Fin n) : Fin (m - 1) → Fin n :=
  fun k ↦ idx ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩

theorem rowTailProj_def (_hm : 0 < m) (idx : Fin m → Fin n) :
    rowTailProj _hm idx = fun k ↦ idx ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := rfl

@[simp, grind =] theorem rowTailProj_apply (_hm : 0 < m) (idx : Fin m → Fin n)
    (k : Fin (m - 1)) :
    rowTailProj _hm idx k = idx ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := rfl

@[simp] theorem rowTailProj_rowTailIdx (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n) :
    rowTailProj hm (rowTailIdx hm i J) = J := by
  funext k; simp [rowTailProj, rowTailIdx]

/-- Equivalence between `Fin m → Fin n` and `Fin n × (Fin (m - 1) → Fin n)` when `0 < m`. -/
@[expose] def headTailIdxEquiv (hm : 0 < m) :
    (Fin m → Fin n) ≃ Fin n × (Fin (m - 1) → Fin n) where
  toFun idx := (idx ⟨0, hm⟩, rowTailProj hm idx)
  invFun p := rowTailIdx hm p.1 p.2
  left_inv idx := funext fun k ↦ by
    dsimp [rowTailIdx, rowTailProj]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte]; exact congrArg idx (Fin.ext hk.symm)
    · simp only [hk, ↓reduceDIte]
      exact congrArg idx (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext
    · simp [rowTailIdx]
    · simp [rowTailProj, rowTailIdx]

@[simp] theorem headTailIdxEquiv_symm (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n) :
    (headTailIdxEquiv (n := n) hm).symm (i, J) = rowTailIdx hm i J := rfl

@[simp] theorem rowTailIdx_diag (hm : 0 < m) (i : Fin n) :
    rowTailIdx hm i (fun _ ↦ i) = fun _ ↦ i := by
  funext k; dsimp [rowTailIdx]; split_ifs <;> rfl

@[simp] theorem rowTailIdx_eq_const_iff (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n) :
    rowTailIdx hm i J = (fun _ ↦ i) ↔ J = (fun _ ↦ i) := by
  constructor
  · intro h; funext k
    have hk := congrFun h ⟨k.val + 1, by omega⟩
    simpa [rowTailIdx_tail] using hk
  · intro h; subst h; exact rowTailIdx_diag hm i

theorem rowTailIdx_ne_const_iff (hm : 0 < m) (i : Fin n) (J : Fin (m - 1) → Fin n) :
    rowTailIdx hm i J ≠ (fun _ ↦ i) ↔ J ≠ (fun _ ↦ i) :=
  not_congr (rowTailIdx_eq_const_iff hm i J)

theorem rowTailIdx_rowTailProj (hm : 0 < m) {idx : Fin m → Fin n} {i : Fin n}
    (h0 : idx ⟨0, hm⟩ = i) : rowTailIdx hm i (rowTailProj hm idx) = idx := by
  funext t; dsimp [rowTailIdx, rowTailProj]; split_ifs with ht
  · rw [← h0]; exact congrArg idx (Fin.ext ht.symm)
  · exact congrArg idx (Fin.ext (by dsimp; omega))

/-- Row sum rewritten directly over tail indices `J : Fin (m - 1) → Fin n`. -/
theorem rowSum_eq_sum_rowTailIdx (hm : 0 < m) (A : _root_.CubicTensor m n ℝ) (i : Fin n) :
    A.rowSum i = ∑ J : Fin (m - 1) → Fin n, A (rowTailIdx hm i J) := by
  rw [rowSum_apply_of_pos hm, ← Equiv.sum_comp (headTailIdxEquiv (n := n) hm).symm,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp [rowTailIdx_head]
  · intro a _ ha
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    simp [rowTailIdx_head, ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Product of `x (idx k)` over `k ≠ ⟨0, hm⟩` equals `∏ k : Fin (m - 1), x (J k)` on
`rowTailIdx hm i J`. -/
theorem prod_erase_head_rowTailIdx {S : Type*} [CommMonoid S] (hm : 0 < m) (x : Fin n → S)
    (i : Fin n) (J : Fin (m - 1) → Fin n) :
    (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (rowTailIdx hm i J k)) = ∏ k : Fin (m - 1), x (J k) := by
  let f : Fin (m - 1) → Fin m := fun k ↦ ⟨k.val + 1, by omega⟩
  refine (Finset.prod_bij (fun k _ ↦ f k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [f]), Finset.mem_univ _⟩)
    (fun a _ b _ hab ↦ Fin.ext (by
      have hv := congrArg Fin.val hab; simp only [f] at hv; omega))
    (fun l hl ↦ by
      have hne : l.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h0)
      refine ⟨⟨l.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [f]; omega)⟩)
    (fun k _ ↦ by simp [f])).symm

/-- Rewriting `A.vecContract x i` over tail indices `J : Fin (m - 1) → Fin n`. -/
theorem vecContract_eq_sum_rowTailIdx (hm : 0 < m) (A : _root_.CubicTensor m n ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    A.vecContract x i =
      ∑ J : Fin (m - 1) → Fin n, A (rowTailIdx hm i J) * ∏ k : Fin (m - 1), x (J k) := by
  rw [vecContract_apply_of_pos hm, ← Equiv.sum_comp (headTailIdxEquiv (n := n) hm).symm,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp [rowTailIdx_head, prod_erase_head_rowTailIdx]
  · intro a _ ha
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    simp [rowTailIdx_head, ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- A real cubic tensor `A : CubicTensor m n ℝ` is a **$B_{\pi}^R$-tensor** (Orera–Peña) with
respect to weight vector `π : Fin n → ℝ` if `π` is valid (`IsBPiWeight m π`), every mode-0
row sum `A.rowSum i` is strictly positive, and every off-diagonal entry in row `i` satisfies
`A (rowTailIdx hm i J) < piProd π J * A.rowSum i` (requiring `0 < m`). -/
@[expose] def IsBPiRTensor (A : _root_.CubicTensor m n ℝ) (π : Fin n → ℝ) : Prop :=
  0 < m ∧ IsBPiWeight m π ∧
    ∀ i : Fin n, 0 < A.rowSum i ∧
      ∀ (hm : 0 < m) (J : Fin (m - 1) → Fin n), J ≠ (fun _ ↦ i) →
        A (rowTailIdx hm i J) < piProd π J * A.rowSum i

theorem isBPiRTensor_def (A : _root_.CubicTensor m n ℝ) (π : Fin n → ℝ) :
    IsBPiRTensor A π =
      (0 < m ∧ IsBPiWeight m π ∧
        ∀ i : Fin n, 0 < A.rowSum i ∧
          ∀ (hm : 0 < m) (J : Fin (m - 1) → Fin n), J ≠ (fun _ ↦ i) →
            A (rowTailIdx hm i J) < piProd π J * A.rowSum i) := rfl

@[grind =] theorem isBPiRTensor_iff (A : _root_.CubicTensor m n ℝ) (π : Fin n → ℝ) :
    IsBPiRTensor A π ↔
      0 < m ∧ IsBPiWeight m π ∧
        ∀ i : Fin n, 0 < A.rowSum i ∧
          ∀ (hm : 0 < m) (J : Fin (m - 1) → Fin n), J ≠ (fun _ ↦ i) →
            A (rowTailIdx hm i J) < piProd π J * A.rowSum i := Iff.rfl

/-- Characterization of `IsBPiRTensor` using full multi-indices `idx : Fin m → Fin n`. -/
theorem isBPiRTensor_iff_fullIdx (hm : 0 < m) (A : _root_.CubicTensor m n ℝ) (π : Fin n → ℝ) :
    IsBPiRTensor A π ↔
      IsBPiWeight m π ∧
        ∀ i : Fin n, 0 < A.rowSum i ∧ ∀ idx : Fin m → Fin n,
          idx ⟨0, hm⟩ = i → idx ≠ (fun _ ↦ i) →
            A idx < piProd π (rowTailProj hm idx) * A.rowSum i := by
  constructor
  · rintro ⟨_, hπ, hrow⟩
    refine ⟨hπ, fun i ↦ ⟨(hrow i).1, fun idx h0 hne ↦ ?_⟩⟩
    have hidx : rowTailIdx hm i (rowTailProj hm idx) = idx := rowTailIdx_rowTailProj hm h0
    have hJne : rowTailProj hm idx ≠ (fun _ ↦ i) := fun hJ ↦ hne (by
      rw [← hidx, hJ, rowTailIdx_diag])
    rw [← hidx]
    exact (hrow i).2 hm (rowTailProj hm idx) hJne
  · rintro ⟨hπ, hrow⟩
    refine ⟨hm, hπ, fun i ↦ ⟨(hrow i).1, fun hm' J hJne ↦ ?_⟩⟩
    have hneq : rowTailIdx hm' i J ≠ (fun _ ↦ i) := (rowTailIdx_ne_const_iff hm' i J).mpr hJne
    have h0 : rowTailIdx hm' i J ⟨0, hm⟩ = i := rowTailIdx_head hm' i J
    have hlt := (hrow i).2 (rowTailIdx hm' i J) h0 hneq
    simpa [rowTailProj_rowTailIdx] using hlt

theorem IsBPiRTensor.pos_order {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) : 0 < m := hA.1

theorem IsBPiRTensor.bpiWeight {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) : IsBPiWeight m π := hA.2.1

theorem IsBPiRTensor.rowSum_pos {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (i : Fin n) : 0 < A.rowSum i := (hA.2.2 i).1

theorem IsBPiRTensor.offDiag_lt {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hm : 0 < m) {i : Fin n} {J : Fin (m - 1) → Fin n}
    (hJ : J ≠ (fun _ ↦ i)) : A (rowTailIdx hm i J) < piProd π J * A.rowSum i :=
  (hA.2.2 i).2 hm J hJ

/-- The identity cubic tensor of order `0 < m` is a `B_π^R`-tensor whenever `π` is a strictly
positive valid weight vector. -/
theorem isBPiRTensor_identity (hm : 0 < m) {π : Fin n → ℝ} (hπ : IsBPiWeight m π)
    (hpos : ∀ j, 0 < π j) :
    IsBPiRTensor (identity m n : _root_.CubicTensor m n ℝ) π := by
  refine ⟨hm, hπ, fun i ↦ ?_⟩
  rw [identity_def, rowSum_diagonal hm]
  refine ⟨zero_lt_one, fun hm' J hJne ↦ ?_⟩
  have hneq : rowTailIdx hm' i J ≠ (fun _ ↦ i) := (rowTailIdx_ne_const_iff hm' i J).mpr hJne
  have hdiff : ∃ j k : Fin m, rowTailIdx hm' i J j ≠ rowTailIdx hm' i J k :=
    exists_ne_of_ne_const' (rowTailIdx_head hm' i J) hneq
  rcases hdiff with ⟨j, k, hjk⟩
  rw [diagonal_apply_of_ne _ hjk, mul_one]
  exact Finset.prod_pos fun l _ ↦ hpos (J l)

end Definitions

/-!
### Section 2: Strict semi-positivity, odd-order power P-property, and weighted decomposition
-/

section PositivityAndDecomp
variable {m n : ℕ}

private def bpiRankOne {m n : ℕ} (hm : 0 < m) (A : _root_.CubicTensor m n ℝ) (π : Fin n → ℝ) :
    _root_.CubicTensor m n ℝ :=
  fun idx ↦ piProd π (rowTailProj hm idx) * A.rowSum (idx ⟨0, hm⟩)

private lemma bpiRankOne_vecContract {m n : ℕ} (hm : 0 < m) (A : _root_.CubicTensor m n ℝ)
    (π : Fin n → ℝ) (x : Fin n → ℝ) (k : Fin n) :
    (bpiRankOne hm A π).vecContract x k = A.rowSum k * (∑ j : Fin n, π j * x j) ^ (m - 1) := by
  rw [vecContract_eq_sum_rowTailIdx hm]
  simp only [bpiRankOne, rowTailIdx_head, rowTailProj_rowTailIdx, piProd_apply]
  have hterm (J : Fin (m - 1) → Fin n) :
      ((∏ l : Fin (m - 1), π (J l)) * A.rowSum k) * (∏ l : Fin (m - 1), x (J l)) =
        A.rowSum k * ∏ l : Fin (m - 1), (π (J l) * x (J l)) := by
    rw [mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hpow : (∑ j : Fin n, π j * x j) ^ (m - 1) =
      ∏ _l : Fin (m - 1), ∑ j : Fin n, π j * x j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, Fintype.prod_sum fun (_l : Fin (m - 1)) (j : Fin n) ↦ π j * x j]

private lemma vecContract_add_left' {m n : ℕ} (hm : 0 < m) (A B : _root_.CubicTensor m n ℝ)
    (x : Fin n → ℝ) (k : Fin n) :
    (A + B).vecContract x k = A.vecContract x k + B.vecContract x k := by
  rw [vecContract_apply_of_pos hm, vecContract_apply_of_pos hm, vecContract_apply_of_pos hm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs <;> simp [add_mul]

private lemma bpiResidual_rowSum {m n : ℕ} (hm : 0 < m) (A : _root_.CubicTensor m n ℝ)
    (π : Fin n → ℝ) (k : Fin n) :
    (A - bpiRankOne hm A π).rowSum k =
      A.rowSum k * (1 - ∑ J : Fin (m - 1) → Fin n, piProd π J) := by
  rw [rowSum_eq_sum_rowTailIdx hm]
  simp only [bpiRankOne, Pi.sub_apply, rowTailIdx_head, rowTailProj_rowTailIdx,
    Finset.sum_sub_distrib]
  have hA_s : ∑ J : Fin (m - 1) → Fin n, A (rowTailIdx hm k J) = A.rowSum k :=
    (rowSum_eq_sum_rowTailIdx hm A k).symm
  have hC_s :
      ∑ J : Fin (m - 1) → Fin n, piProd π J * A.rowSum k =
        A.rowSum k * ∑ J : Fin (m - 1) → Fin n, piProd π J := by
    rw [← Finset.sum_mul, mul_comm]
  rw [hA_s, hC_s]; ring

private lemma bpiResidual_offDiag_neg {m n : ℕ} (hm : 0 < m) {A : _root_.CubicTensor m n ℝ}
    {π : Fin n → ℝ} (hA : IsBPiRTensor A π) {k : Fin n} {J : Fin (m - 1) → Fin n}
    (hJ : J ≠ (fun _ ↦ k)) : (A - bpiRankOne hm A π) (rowTailIdx hm k J) < 0 := by
  dsimp only [bpiRankOne, Pi.sub_apply]
  rw [rowTailIdx_head, rowTailProj_rowTailIdx]
  exact sub_neg.mpr (hA.offDiag_lt hm hJ)

private lemma bpiResidual_vecContract_eq {m n : ℕ} (hm : 0 < m) (A : _root_.CubicTensor m n ℝ)
    (π : Fin n → ℝ) (x : Fin n → ℝ) (k : Fin n) :
    (A - bpiRankOne hm A π).vecContract x k =
      (A - bpiRankOne hm A π).rowSum k * x k ^ (m - 1) +
        ∑ J : Fin (m - 1) → Fin n,
          (-(A - bpiRankOne hm A π) (rowTailIdx hm k J)) *
            (x k ^ (m - 1) - ∏ l : Fin (m - 1), x (J l)) := by
  rw [vecContract_eq_sum_rowTailIdx hm, rowSum_eq_sum_rowTailIdx hm,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ by ring

private lemma bpiResidual_vecContract_pos_of_absmax {m n : ℕ} (hm : 2 ≤ m)
    {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ} (hA : IsBPiRTensor A π)
    (k : Fin n) (x : Fin n → ℝ) (hxmax : ∀ j : Fin n, |x j| ≤ |x k|)
    (hxk_pos : 0 < x k ^ (m - 1)) :
    0 ≤ (A - bpiRankOne (by omega) A π).vecContract x k ∧
      (∀ (J₀ : Fin (m - 1) → Fin n), J₀ ≠ (fun _ ↦ k) →
        (∏ l : Fin (m - 1), x (J₀ l) < x k ^ (m - 1)) →
        0 < (A - bpiRankOne (by omega) A π).vecContract x k) := by
  have hm0 : 0 < m := by omega
  set B := A - bpiRankOne hm0 A π
  have hRB_nn : 0 ≤ B.rowSum k := by
    rw [bpiResidual_rowSum hm0]
    exact mul_nonneg (hA.rowSum_pos k).le (sub_nonneg.mpr hA.bpiWeight.2.2)
  have hprod_le (J : Fin (m - 1) → Fin n) : ∏ l : Fin (m - 1), x (J l) ≤ x k ^ (m - 1) := by
    by_cases hpow : ∏ l : Fin (m - 1), x (J l) ≤ 0
    · exact hpow.trans hxk_pos.le
    · push Not at hpow
      have h1 : ∏ l : Fin (m - 1), x (J l) ≤ |∏ l : Fin (m - 1), x (J l)| := le_abs_self _
      have h2 : |∏ l : Fin (m - 1), x (J l)| ≤ |x k| ^ (m - 1) := by
        rw [Finset.abs_prod, show |x k| ^ (m - 1) = ∏ _l : Fin (m - 1), |x k| by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun l _ ↦ hxmax (J l))
      have h3 : |x k| ^ (m - 1) ≤ x k ^ (m - 1) := by
        rw [← abs_pow]; exact le_of_eq (abs_of_pos hxk_pos)
      exact h1.trans (h2.trans h3)
  have hterm_nn (J : Fin (m - 1) → Fin n) :
      0 ≤ (-B (rowTailIdx hm0 k J)) * (x k ^ (m - 1) - ∏ l : Fin (m - 1), x (J l)) := by
    by_cases hJ : J = (fun _ ↦ k)
    · subst hJ
      have hz : x k ^ (m - 1) - ∏ _l : Fin (m - 1), x k = 0 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_self]
      rw [hz, mul_zero]
    · exact mul_nonneg (neg_nonneg.mpr (bpiResidual_offDiag_neg hm0 hA hJ).le)
        (sub_nonneg.mpr (hprod_le J))
  refine ⟨?_, fun J₀ hJ₀_ne hJ₀ ↦ ?_⟩
  · rw [bpiResidual_vecContract_eq hm0]
    exact add_nonneg (mul_nonneg hRB_nn hxk_pos.le) (Finset.sum_nonneg fun J _ ↦ hterm_nn J)
  · have hpos_term :
        0 < (-B (rowTailIdx hm0 k J₀)) * (x k ^ (m - 1) - ∏ l : Fin (m - 1), x (J₀ l)) :=
      mul_pos (neg_pos.mpr (bpiResidual_offDiag_neg hm0 hA hJ₀_ne)) (sub_pos.mpr hJ₀)
    rw [bpiResidual_vecContract_eq hm0]
    have hsum_pos : 0 < ∑ J : Fin (m - 1) → Fin n,
        (-B (rowTailIdx hm0 k J)) * (x k ^ (m - 1) - ∏ l : Fin (m - 1), x (J l)) :=
      Finset.sum_pos' (fun J _ ↦ hterm_nn J) ⟨J₀, Finset.mem_univ _, hpos_term⟩
    linarith [mul_nonneg hRB_nn hxk_pos.le]

/-- **Strict semi-positivity of `B_π^R`-tensors** (for `m ≥ 2`): for every nonnegative nonzero
vector `x : Fin n → ℝ`, there exists `i : Fin n` with `0 < x i` and `0 < A.vecContract x i`. -/
theorem IsBPiRTensor.isStrictlySemiPos (hm : 2 ≤ m) {A : _root_.CubicTensor m n ℝ}
    {π : Fin n → ℝ} (hA : IsBPiRTensor A π) :
    ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → x ≠ 0 →
      ∃ i : Fin n, 0 < x i ∧ 0 < A.vecContract x i := by
  intro x hx_nn hx0
  have hne : ∃ j₀ : Fin n, x j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨k, -, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) x
    ⟨j₀, Finset.mem_univ j₀⟩
  have hxk : 0 < x k :=
    (lt_of_le_of_ne (hx_nn j₀) hj₀.symm).trans_le (hkmax j₀ (Finset.mem_univ j₀))
  have hxmax : ∀ j, |x j| ≤ |x k| := fun j ↦ by
    rw [abs_of_nonneg (hx_nn j), abs_of_nonneg hxk.le]; exact hkmax j (Finset.mem_univ j)
  have hB := bpiResidual_vecContract_pos_of_absmax hm hA k x hxmax (pow_pos hxk _)
  have hm0 : 0 < m := by omega
  have hA_split : A.vecContract x k =
      (A - bpiRankOne hm0 A π).vecContract x k + (bpiRankOne hm0 A π).vecContract x k := by
    have hEq : A = (A - bpiRankOne hm0 A π) + bpiRankOne hm0 A π := (sub_add_cancel _ _).symm
    conv_lhs => rw [hEq]
    exact vecContract_add_left' hm0 _ _ x k
  have hC_nn : 0 ≤ (bpiRankOne hm0 A π).vecContract x k := by
    rw [bpiRankOne_vecContract]
    exact mul_nonneg (hA.rowSum_pos k).le
      (pow_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.bpiWeight.1 j) (hx_nn j)) _)
  by_cases hall_eq : ∀ j : Fin n, x j = x k
  · have hC_pos : 0 < (bpiRankOne hm0 A π).vecContract x k := by
      rw [bpiRankOne_vecContract]
      have hs : ∑ j : Fin n, π j * x j = x k * ∑ j : Fin n, π j := by
        simp_rw [hall_eq, mul_comm _ (x k), ← Finset.mul_sum]
      rw [hs, mul_pow, ← mul_assoc]
      have hπ_pos : 0 < (∑ j : Fin n, π j) ^ (m - 1) := by
        rw [← piProd_sum_eq_sum_pow]; exact hA.bpiWeight.2.1
      exact mul_pos (mul_pos (hA.rowSum_pos k) (pow_pos hxk _)) hπ_pos
    exact ⟨k, hxk, by rw [hA_split]; linarith [hB.1]⟩
  · push Not at hall_eq
    obtain ⟨j₁, hj₁_ne⟩ := hall_eq
    have hj₁_lt : x j₁ < x k := lt_of_le_of_ne (hkmax j₁ (Finset.mem_univ j₁)) hj₁_ne
    have hj₁_prod : ∏ _l : Fin (m - 1), x j₁ < x k ^ (m - 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_lt_pow_left₀ hj₁_lt (hx_nn j₁) (by omega)
    have hJ₁_ne : (fun _ : Fin (m - 1) ↦ j₁) ≠ (fun _ ↦ k) := fun h ↦
      hj₁_ne (congrArg x (congrFun h ⟨0, by omega⟩))
    exact ⟨k, hxk, by rw [hA_split]; linarith [hB.2 (fun _ ↦ j₁) hJ₁_ne hj₁_prod]⟩

/-- **Orera–Peña (odd-order `IsPowPTensor`)**: every odd-order `B_π^R`-tensor (with valid
nonnegative weight `π`) is a Ding–Luo–Qi power `P`-tensor
(`PaperLib.CubicTensor.IsPowPTensor`). -/
theorem IsBPiRTensor.isPowPTensor_of_odd (ho : Odd m) {A : _root_.CubicTensor m n ℝ}
    {π : Fin n → ℝ} (hA : IsBPiRTensor A π) : IsPowPTensor A := by
  have hm0 : 0 < m := hA.pos_order
  rcases Nat.lt_trichotomy m 1 with hlt | rfl | hm2
  · omega
  · intro x hx
    have hne : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i, _⟩ := hne
    have hrow : A.vecContract x i = A.rowSum i := by
      rw [vecContract_eq_sum_rowTailIdx hm0, rowSum_eq_sum_rowTailIdx hm0]; simp
    refine ⟨i, ?_⟩
    rw [Nat.sub_self, pow_zero, one_mul, hrow]
    exact hA.rowSum_pos i
  · have hm_ge2 : 2 ≤ m := hm2
    have he1 : Even (m - 1) := by rcases ho with ⟨t, rfl⟩; exact ⟨t, by omega⟩
    intro x hx
    have hne : ∃ j₀ : Fin n, x j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨k, -, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun j ↦ |x j|) ⟨j₀, Finset.mem_univ j₀⟩
    have hxk_ne : x k ≠ 0 := fun h0 ↦ by
      have hle := hkmax j₀ (Finset.mem_univ j₀)
      rw [h0, abs_zero] at hle
      exact hj₀ (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    have hxk_pow_pos : 0 < x k ^ (m - 1) := he1.pow_pos hxk_ne
    have hB := bpiResidual_vecContract_pos_of_absmax hm_ge2 hA k x
      (fun j ↦ hkmax j (Finset.mem_univ j)) hxk_pow_pos
    have hA_split : A.vecContract x k =
        (A - bpiRankOne hm0 A π).vecContract x k + (bpiRankOne hm0 A π).vecContract x k := by
      have hEq : A = (A - bpiRankOne hm0 A π) + bpiRankOne hm0 A π := (sub_add_cancel _ _).symm
      conv_lhs => rw [hEq]
      exact vecContract_add_left' hm0 _ _ x k
    have hC_nn : 0 ≤ (bpiRankOne hm0 A π).vecContract x k := by
      rw [bpiRankOne_vecContract]
      exact mul_nonneg (hA.rowSum_pos k).le (he1.pow_nonneg _)
    by_cases hsum_zero : ∑ j : Fin n, π j * x j = 0
    · by_cases hex_lt : ∃ j₁ : Fin n, |x j₁| < |x k|
      · obtain ⟨j₁, hj₁⟩ := hex_lt
        have hj₁_ne : j₁ ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hj₁
        have hJ₁_ne : (fun _ : Fin (m - 1) ↦ j₁) ≠ (fun _ ↦ k) := fun h ↦
          hj₁_ne (congrFun h ⟨0, by omega⟩)
        have hpow_lt : ∏ _l : Fin (m - 1), x j₁ < x k ^ (m - 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← he1.pow_abs (x j₁), ← he1.pow_abs (x k)]
          exact pow_lt_pow_left₀ hj₁ (abs_nonneg _) (by omega)
        have hpos_k : 0 < A.vecContract x k := by
          rw [hA_split]; linarith [hB.2 (fun _ ↦ j₁) hJ₁_ne hpow_lt]
        exact ⟨k, mul_pos hxk_pow_pos hpos_k⟩
      · push Not at hex_lt
        have hall_abs : ∀ j : Fin n, |x j| = |x k| := fun j ↦
          le_antisymm (hkmax j (Finset.mem_univ j)) (hex_lt j)
        have hj_opp : ∃ j_opp : Fin n, x j_opp = -x k := by
          by_contra hall_same; push Not at hall_same
          have hall_eq : ∀ j : Fin n, x j = x k := fun j ↦
            (abs_eq_abs.mp (hall_abs j)).resolve_right fun h ↦ hall_same j h
          have hs : ∑ j : Fin n, π j * x j = x k * ∑ j : Fin n, π j := by
            simp_rw [hall_eq, mul_comm _ (x k), ← Finset.mul_sum]
          have hs_ne : ∑ j : Fin n, π j * x j ≠ 0 := by
            rw [hs]; refine mul_ne_zero hxk_ne ?_
            exact (((isBPiWeight_iff_sum_of_two_le hm_ge2 π).mp hA.bpiWeight).2.1).ne'
          exact hs_ne hsum_zero
        obtain ⟨j_opp, hj_opp⟩ := hj_opp
        have hm3 : 3 ≤ m := by
          rcases ho with ⟨t, rfl⟩
          omega
        let J₀ : Fin (m - 1) → Fin n := fun l ↦ if l.val = 0 then j_opp else k
        have hJ₀_ne : J₀ ≠ (fun _ ↦ k) := fun h ↦ by
          have h0 := congrFun h ⟨0, by omega⟩
          simp only [J₀, ↓reduceIte] at h0
          have heqk : x j_opp = x k := congrArg x h0
          rw [hj_opp] at heqk
          exact hxk_ne (by linarith)
        have hJ₀_prod : ∏ l : Fin (m - 1), x (J₀ l) = -x k ^ (m - 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _
            (Finset.mem_univ (⟨0, by omega⟩ : Fin (m - 1)))]
          have h0 : x (J₀ ⟨0, by omega⟩) = -x k := by simp [J₀, hj_opp]
          have hrest :
              ∏ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (m - 1)), x (J₀ l) =
                x k ^ (m - 2) := by
            have hterm :
                ∀ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (m - 1)), x (J₀ l) = x k :=
              fun l hl ↦ by
                have hne0 : l.val ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hl).1 (Fin.ext hval)
                simp [J₀, hne0]
            rw [Finset.prod_congr rfl hterm, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              show m - 1 - 1 = m - 2 from by omega]
          rw [h0, hrest, neg_mul, ← pow_succ', show m - 2 + 1 = m - 1 from by omega]
        have hJ₀_lt : ∏ l : Fin (m - 1), x (J₀ l) < x k ^ (m - 1) := by
          rw [hJ₀_prod]; linarith
        exact ⟨k, mul_pos hxk_pow_pos (by rw [hA_split]; linarith [hB.2 J₀ hJ₀_ne hJ₀_lt])⟩
    · have hC_pos : 0 < (bpiRankOne hm0 A π).vecContract x k := by
        rw [bpiRankOne_vecContract]
        exact mul_pos (hA.rowSum_pos k) (he1.pow_pos hsum_zero)
      exact ⟨k, mul_pos hxk_pow_pos (by rw [hA_split]; linarith [hB.1])⟩

/-! ### Weighted Yuan–You tensors and even-order symmetric decomposition -/

/-- The **$\pi$-weighted partially all-one tensor** supported on `J : Finset (Fin n)`: entry at
`idx` is `∏ k, π (idx k)` when `∀ k, idx k ∈ J`, and `0` otherwise. -/
@[expose] def weightedPartiallyAllOne (m : ℕ) {n : ℕ} (π : Fin n → ℝ) (J : Finset (Fin n)) :
    _root_.CubicTensor m n ℝ :=
  fun idx ↦ if ∀ k : Fin m, idx k ∈ J then ∏ k : Fin m, π (idx k) else 0

theorem weightedPartiallyAllOne_def (m : ℕ) {n : ℕ} (π : Fin n → ℝ) (J : Finset (Fin n)) :
    weightedPartiallyAllOne m π J =
      fun idx ↦ if ∀ k : Fin m, idx k ∈ J then ∏ k : Fin m, π (idx k) else 0 := rfl

@[simp, grind =] theorem weightedPartiallyAllOne_apply {m n : ℕ} (π : Fin n → ℝ)
    (J : Finset (Fin n)) (idx : Fin m → Fin n) :
    weightedPartiallyAllOne m π J idx =
      if ∀ k : Fin m, idx k ∈ J then ∏ k : Fin m, π (idx k) else 0 := rfl

/-- Every `weightedPartiallyAllOne m π J` is symmetric. -/
theorem isSymmetric_weightedPartiallyAllOne (m : ℕ) {n : ℕ} (π : Fin n → ℝ)
    (J : Finset (Fin n)) : (weightedPartiallyAllOne m π J).IsSymmetric := by
  intro σ idx
  simp only [weightedPartiallyAllOne_apply, Function.comp_apply]
  have heq : (∀ k : Fin m, idx (σ k) ∈ J) ↔ ∀ k : Fin m, idx k ∈ J :=
    ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩
  by_cases h1 : ∀ k : Fin m, idx (σ k) ∈ J
  · simp [h1, heq.mp h1, Equiv.prod_comp σ (fun k ↦ π (idx k))]
  · have h2 : ¬ ∀ k : Fin m, idx k ∈ J := fun h ↦ h1 (heq.mpr h)
    simp [h1, h2]

/-- Homogeneous form of `weightedPartiallyAllOne m π J`:
`(weightedPartiallyAllOne m π J).homogForm x = (∑ j ∈ J, π j * x j) ^ m`. -/
theorem homogForm_weightedPartiallyAllOne (π : Fin n → ℝ) (J : Finset (Fin n))
    (x : Fin n → ℝ) :
    (weightedPartiallyAllOne m π J).homogForm x = (∑ j ∈ J, π j * x j) ^ m := by
  classical
  have hsum : ∑ j ∈ J, π j * x j = ∑ j : Fin n, if j ∈ J then π j * x j else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, show (∑ j : Fin n, if j ∈ J then π j * x j else 0) ^ m =
      ∏ _k : Fin m, ∑ j : Fin n, if j ∈ J then π j * x j else 0 by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [Fintype.prod_sum fun (_k : Fin m) (j : Fin n) ↦ if j ∈ J then π j * x j else 0,
    homogForm_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hc : ∀ k : Fin m, idx k ∈ J
  · simp [weightedPartiallyAllOne_apply, hc, Finset.prod_mul_distrib]
  · have hnc := hc; push Not at hnc; obtain ⟨k, hk⟩ := hnc
    simp only [weightedPartiallyAllOne_apply, hc, ↓reduceIte, zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm

/-- Every even-order `weightedPartiallyAllOne` tensor is positive semidefinite. -/
theorem isPosSemidef_weightedPartiallyAllOne (he : Even m) (π : Fin n → ℝ) (J : Finset (Fin n)) :
    (weightedPartiallyAllOne m π J).IsPosSemidef := fun x ↦ by
  rw [homogForm_weightedPartiallyAllOne]; exact he.pow_nonneg _

/-- Mode-0 row sum of `weightedPartiallyAllOne m π J` when `0 < m`. -/
theorem rowSum_weightedPartiallyAllOne (hm : 0 < m) (π : Fin n → ℝ) (J : Finset (Fin n))
    (i : Fin n) :
    (weightedPartiallyAllOne m π J).rowSum i =
      if i ∈ J then π i * (∑ j ∈ J, π j) ^ (m - 1) else 0 := by
  classical
  rw [rowSum_eq_sum_rowTailIdx hm]
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte]
    have hterm (K : Fin (m - 1) → Fin n) :
        weightedPartiallyAllOne m π J (rowTailIdx hm i K) =
          π i * ∏ l : Fin (m - 1), (if K l ∈ J then π (K l) else 0) := by
      rw [weightedPartiallyAllOne_apply]
      by_cases hc : ∀ k : Fin m, rowTailIdx hm i K k ∈ J
      · have hK : ∀ l : Fin (m - 1), K l ∈ J := fun l ↦ by
          simpa [rowTailIdx_tail] using hc ⟨l.val + 1, by omega⟩
        split_ifs
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩),
          rowTailIdx_head, prod_erase_head_rowTailIdx hm]
        congr 1
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        split_ifs with hKl
        · rfl
        · exact absurd (hK l) hKl
      · have hnc : ∃ l : Fin (m - 1), K l ∉ J := by
          by_contra hall; push Not at hall
          apply hc; intro k
          by_cases hk0 : k.val = 0
          · have hk : k = ⟨0, hm⟩ := Fin.ext hk0
            rw [hk, rowTailIdx_head]; exact hi
          · dsimp [rowTailIdx]; simp only [hk0, ↓reduceDIte]; exact hall _
        obtain ⟨l, hl⟩ := hnc
        simp only [hc, ↓reduceIte]
        have h0 : ∏ l' : Fin (m - 1), (if K l' ∈ J then π (K l') else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
        rw [h0, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hs : ∑ j ∈ J, π j = ∑ j : Fin n, if j ∈ J then π j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hs, show (∑ j : Fin n, if j ∈ J then π j else 0) ^ (m - 1) =
        ∏ _l : Fin (m - 1), ∑ j : Fin n, if j ∈ J then π j else 0 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    exact (Fintype.prod_sum fun (_l : Fin (m - 1)) (j : Fin n) ↦ if j ∈ J then π j else 0).symm
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    have hnot : ¬ ∀ k : Fin m, rowTailIdx hm i K k ∈ J := fun hc ↦
      hi (by simpa [rowTailIdx_head] using hc ⟨0, hm⟩)
    simp [weightedPartiallyAllOne_apply, hnot]

private lemma pos_entries_of_bpi_posOffDiag {m n : ℕ} (hm : 0 < m)
    {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ} (hA : IsBPiRTensor A π)
    (hpos : A.IsPosOffDiagSymmetric) {i : Fin n} (hi : i ∈ posOffDiagRows hm A) : 0 < π i := by
  obtain ⟨idx, h0, hne, hgt⟩ := (mem_posOffDiagRows hm A i).mp hi
  have ⟨l, hl_ne0, hli⟩ : ∃ l : Fin m, l ≠ ⟨0, hm⟩ ∧ idx l ≠ i := by
    by_contra hall; push Not at hall
    apply hne; funext t
    by_cases ht : t = ⟨0, hm⟩
    · rw [ht, h0]
    · exact hall t ht
  let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ l
  have hgt' : 0 < A (idx ∘ τ) := by
    rw [hpos τ idx hgt ⟨⟨0, hm⟩, l, h0.symm ▸ hli.symm⟩]; exact hgt
  let i' := (idx ∘ τ) ⟨0, hm⟩
  have hneq' : idx ∘ τ ≠ fun _ ↦ i' := fun h ↦ hli <| by
    have ht := congrFun h l
    have hl_eq : (idx ∘ τ) l = i := by simp [τ, h0]
    have h0_eq : i' = idx l := by simp [i', τ]
    rw [hl_eq, h0_eq] at ht; exact ht.symm
  have hlt := ((isBPiRTensor_iff_fullIdx hm A π).mp hA).2 i' |>.2 (idx ∘ τ) rfl hneq'
  have hprod_pos :
      0 < piProd (m := m) π (fun t : Fin (m - 1) ↦ (idx ∘ τ) ⟨t.val + 1, by omega⟩) :=
    pos_of_mul_pos_left (hgt'.trans hlt) ((hA.rowSum_pos i').le)
  have hl_pos : 0 < l.val := Nat.pos_of_ne_zero fun h ↦ hl_ne0 (Fin.ext h)
  let t₀ : Fin (m - 1) := ⟨l.val - 1, by omega⟩
  have ht₀_eq : (idx ∘ τ) ⟨t₀.val + 1, by omega⟩ = i := by
    have : (⟨t₀.val + 1, by omega⟩ : Fin m) = l := Fin.ext (by simp [t₀]; omega)
    rw [this, Function.comp_apply]; simp [τ, h0]
  have hmem := Finset.mem_univ t₀
  by_contra hpi_le
  have hpi0 : π i = 0 := le_antisymm (not_lt.mp hpi_le) (hA.bpiWeight.1 i)
  have hprod0 :
      piProd (m := m) π (fun t : Fin (m - 1) ↦ (idx ∘ τ) ⟨t.val + 1, by omega⟩) = 0 :=
    Finset.prod_eq_zero hmem (by dsimp only; rw [ht₀_eq, hpi0])
  linarith

private lemma step_bpi_decomp (hm : 0 < m) {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hpos : A.IsPosOffDiagSymmetric) (hA : IsBPiRTensor A π)
    (hK : (posOffDiagRows hm A).Nonempty) :
    ∃ (h : ℝ) (A' : _root_.CubicTensor m n ℝ), 0 < h ∧
      A = A' + h • weightedPartiallyAllOne m π (posOffDiagRows hm A) ∧
      A'.IsPosOffDiagSymmetric ∧ IsBPiRTensor A' π ∧
      posOffDiagRows hm A' ⊂ posOffDiagRows hm A := by
  set K := posOffDiagRows hm A
  have hπ_K : ∀ i ∈ K, 0 < π i := fun i hi ↦ pos_entries_of_bpi_posOffDiag hm hA hpos hi
  let offSet (i : Fin n) : Finset (Fin (m - 1) → Fin n) :=
    Finset.univ.filter fun J : Fin (m - 1) → Fin n ↦ J ≠ (fun _ ↦ i)
  have h_exists_max (i : Fin n) : ∃ J : Fin (m - 1) → Fin n,
      (i ∈ K → J ∈ offSet i ∧ 0 < piProd π J ∧
        ∀ L ∈ offSet i, 0 < A (rowTailIdx hm i L) →
          A (rowTailIdx hm i L) / (π i * piProd π L) ≤
            A (rowTailIdx hm i J) / (π i * piProd π J)) := by
    by_cases hi : i ∈ K
    · obtain ⟨idx, h0, hne, hgt⟩ := (mem_posOffDiagRows hm A i).mp hi
      let J₀ : Fin (m - 1) → Fin n := fun l ↦ idx ⟨l.val + 1, by omega⟩
      have hidx₀ : idx = rowTailIdx hm i J₀ := by
        funext t; dsimp [rowTailIdx, J₀]; split_ifs with ht
        · exact (congrArg idx (Fin.ext ht)).trans h0
        · exact congrArg idx (Fin.ext (by dsimp; omega))
      have hJ₀_ne : J₀ ≠ fun _ ↦ i := fun h ↦ hne (by rw [hidx₀, h]; funext t; simp [rowTailIdx])
      let posOff : Finset (Fin (m - 1) → Fin n) :=
        (offSet i).filter fun L ↦ 0 < A (rowTailIdx hm i L)
      have hJ₀_mem : J₀ ∈ posOff :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ₀_ne⟩, hidx₀ ▸ hgt⟩
      obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image posOff
        (fun L ↦ A (rowTailIdx hm i L) / (π i * piProd π L)) ⟨J₀, hJ₀_mem⟩
      rw [Finset.mem_filter] at hJmem
      have hJ_pos : 0 < A (rowTailIdx hm i J) := hJmem.2
      have hJ_off : J ∈ offSet i := hJmem.1
      have hJ_ne : J ≠ fun _ ↦ i := (Finset.mem_filter.mp hJ_off).2
      have hJ_pi : 0 < piProd π J :=
        pos_of_mul_pos_left (hJ_pos.trans (hA.offDiag_lt hm hJ_ne)) (hA.rowSum_pos i).le
      refine ⟨J, fun _ ↦ ⟨hJ_off, hJ_pi, fun L hL hLpos ↦ ?_⟩⟩
      exact hJmax L (Finset.mem_filter.mpr ⟨hL, hLpos⟩)
    · exact ⟨fun _ ↦ i, fun h ↦ absurd h hi⟩
  choose Jmax hJmax using h_exists_max
  let d : Fin n → ℝ := fun i ↦
    A (rowTailIdx hm i (Jmax i)) / (π i * piProd π (Jmax i))
  have hd_pos : ∀ i ∈ K, 0 < d i := fun i hi ↦ by
    obtain ⟨idx, h0, hne, hgt⟩ := (mem_posOffDiagRows hm A i).mp hi
    let L₀ : Fin (m - 1) → Fin n := fun l ↦ idx ⟨l.val + 1, by omega⟩
    have hidx₀ : idx = rowTailIdx hm i L₀ := by
      funext t; dsimp [rowTailIdx, L₀]; split_ifs with ht
      · exact (congrArg idx (Fin.ext ht)).trans h0
      · exact congrArg idx (Fin.ext (by dsimp; omega))
    have hL₀_off : L₀ ∈ offSet i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
      hne (by rw [hidx₀, h]; funext t; simp [rowTailIdx])⟩
    have hL₀_pos : 0 < A (rowTailIdx hm i L₀) := hidx₀ ▸ hgt
    have hL₀_pi : 0 < piProd π L₀ :=
      pos_of_mul_pos_left (hL₀_pos.trans (hA.offDiag_lt hm (Finset.mem_filter.mp hL₀_off).2))
        (hA.rowSum_pos i).le
    have hL₀_div : 0 < A (rowTailIdx hm i L₀) / (π i * piProd π L₀) :=
      div_pos hL₀_pos (mul_pos (hπ_K i hi) hL₀_pi)
    exact hL₀_div.trans_le ((hJmax i hi).2.2 L₀ hL₀_off hL₀_pos)
  obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image K d hK
  set h : ℝ := d i₀
  have hh_pos : 0 < h := hd_pos i₀ hi₀
  set A' : _root_.CubicTensor m n ℝ := A - h • weightedPartiallyAllOne m π K
  have hEq : A = A' + h • weightedPartiallyAllOne m π K := (sub_add_cancel _ _).symm
  have hpos' : A'.IsPosOffDiagSymmetric := by
    intro σ idx hA' hne
    have hE_nn : 0 ≤ weightedPartiallyAllOne m π K idx := by
      rw [weightedPartiallyAllOne_apply]; split_ifs
      · exact Finset.prod_nonneg fun l _ ↦ hA.bpiWeight.1 (idx l)
      · exact le_rfl
    have hA_pos : 0 < A idx := by
      have hidx := congrFun hEq idx
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hidx
      linarith [mul_nonneg hh_pos.le hE_nn]
    have hsymmA := hpos σ idx hA_pos hne
    have hsymmE := isSymmetric_weightedPartiallyAllOne m π K σ idx
    simp only [A', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsymmA, hsymmE]
  have hrow_not_mem (i : Fin n) (hi : i ∉ K) :
      A'.rowSum i = A.rowSum i ∧ ∀ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i → A' idx = A idx := by
    have hE0 (idx : Fin m → Fin n) (h0 : idx ⟨0, hm⟩ = i) :
        weightedPartiallyAllOne m π K idx = 0 := by
      rw [weightedPartiallyAllOne_apply]; split_ifs with hc
      · exact absurd (h0 ▸ hc ⟨0, hm⟩) hi
      · rfl
    have hentry (idx : Fin m → Fin n) (h0 : idx ⟨0, hm⟩ = i) : A' idx = A idx := by
      dsimp only [A']; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hE0 idx h0, mul_zero, sub_zero]
    refine ⟨?_, hentry⟩
    rw [rowSum_apply_of_pos hm, rowSum_apply_of_pos hm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs with h0
    · exact hentry idx h0
    · rfl
  have hSK_le : (∑ j ∈ K, π j) ^ (m - 1) ≤ 1 := by
    have hsum_le : ∑ j ∈ K, π j ≤ ∑ j : Fin n, π j :=
      Finset.sum_le_univ_sum_of_nonneg hA.bpiWeight.1
    have hpow_le : (∑ j ∈ K, π j) ^ (m - 1) ≤ (∑ j : Fin n, π j) ^ (m - 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hA.bpiWeight.1 j) hsum_le _
    exact hpow_le.trans ((piProd_sum_eq_sum_pow m π) ▸ hA.bpiWeight.2.2)
  have hrow_mem (i : Fin n) (hi : i ∈ K) :
      A'.rowSum i = A.rowSum i - h * (π i * (∑ j ∈ K, π j) ^ (m - 1)) := by
    have hr := rowSum_weightedPartiallyAllOne hm π K i
    simp only [hi, ↓reduceIte] at hr
    rw [show A' = A - h • weightedPartiallyAllOne m π K from rfl,
      rowSum_sub, rowSum_smul, hr, smul_eq_mul]
  have hA'_rowSum_pos (i : Fin n) : 0 < A'.rowSum i := by
    by_cases hi : i ∈ K
    · obtain ⟨hJoff, hJpi, _⟩ := hJmax i hi
      have hJne : Jmax i ≠ fun _ ↦ i := (Finset.mem_filter.mp hJoff).2
      have hlt_A : A (rowTailIdx hm i (Jmax i)) < piProd π (Jmax i) * A.rowSum i :=
        hA.offDiag_lt hm hJne
      have hd_lt : π i * d i < A.rowSum i := by
        dsimp only [d]
        rw [show π i * (A (rowTailIdx hm i (Jmax i)) / (π i * piProd π (Jmax i))) =
            A (rowTailIdx hm i (Jmax i)) / piProd π (Jmax i) by
          field_simp [(hπ_K i hi).ne', hJpi.ne']]
        exact (div_lt_iff₀ hJpi).mpr (by linarith)
      have hh_lt : h * π i < A.rowSum i :=
        (mul_le_mul_of_nonneg_right (hi₀min i hi) (hπ_K i hi).le).trans_lt (by linarith)
      have hsub_lt : h * (π i * (∑ j ∈ K, π j) ^ (m - 1)) ≤ h * π i := by
        rw [← mul_assoc]
        simpa using mul_le_mul_of_nonneg_left hSK_le (mul_nonneg hh_pos.le (hπ_K i hi).le)
      rw [hrow_mem i hi]; linarith
    · rw [(hrow_not_mem i hi).1]; exact hA.rowSum_pos i
  have hA'_bpi : IsBPiRTensor A' π := by
    refine ⟨hm, hA.bpiWeight, fun i ↦ ⟨hA'_rowSum_pos i, fun hm' J hJne ↦ ?_⟩⟩
    by_cases hi : i ∈ K
    · have hE_val : weightedPartiallyAllOne m π K (rowTailIdx hm' i J) =
          if ∀ l : Fin (m - 1), J l ∈ K then π i * piProd π J else 0 := by
        rw [weightedPartiallyAllOne_apply]
        by_cases hc : ∀ l : Fin (m - 1), J l ∈ K
        · have hall : ∀ t : Fin m, rowTailIdx hm' i J t ∈ K := fun t ↦ by
            by_cases ht0 : t.val = 0
            · have : t = ⟨0, hm'⟩ := Fin.ext ht0
              rw [this, rowTailIdx_head]; exact hi
            · dsimp [rowTailIdx]; simp only [ht0, ↓reduceDIte]; exact hc _
          split_ifs
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm'⟩),
            rowTailIdx_head, prod_erase_head_rowTailIdx hm']
          rfl
        · have hnot : ¬ ∀ t : Fin m, rowTailIdx hm' i J t ∈ K := fun hall ↦ hc fun l ↦ by
            simpa [rowTailIdx_tail] using hall ⟨l.val + 1, by omega⟩
          split_ifs
          rfl
      by_cases hc : ∀ l : Fin (m - 1), J l ∈ K
      · have hE_eq : weightedPartiallyAllOne m π K (rowTailIdx hm' i J) = π i * piProd π J := by
          rw [hE_val]; split_ifs; rfl
        have hlt_A : A (rowTailIdx hm' i J) < piProd π J * A.rowSum i := hA.offDiag_lt hm' hJne
        have hr_eq : piProd π J * A'.rowSum i =
            piProd π J * A.rowSum i - h * (π i * piProd π J) * (∑ j ∈ K, π j) ^ (m - 1) := by
          rw [hrow_mem i hi]; ring
        have hle_drop : h * (π i * piProd π J) * (∑ j ∈ K, π j) ^ (m - 1) ≤
            h * (π i * piProd π J) := by
          exact mul_le_of_le_one_right
            (mul_nonneg hh_pos.le (mul_nonneg (hπ_K i hi).le (piProd_nonneg hA.bpiWeight.1 J)))
            hSK_le
        have hA'_entry :
            A' (rowTailIdx hm' i J) = A (rowTailIdx hm' i J) - h * (π i * piProd π J) := by
          dsimp only [A']; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hE_eq]
        rw [hA'_entry, hr_eq]; linarith
      · have hE_eq : weightedPartiallyAllOne m π K (rowTailIdx hm' i J) = 0 := by
          rw [hE_val]; split_ifs; rfl
        have hA_le0 : A (rowTailIdx hm' i J) ≤ 0 := by
          push Not at hc; obtain ⟨l, hl⟩ := hc
          have hidx_ne : ∃ a b : Fin m, rowTailIdx hm' i J a ≠ rowTailIdx hm' i J b := by
            by_contra hall; push Not at hall
            exact hJne ((rowTailIdx_eq_const_iff hm' i J).mp
              (funext fun t ↦ (hall t ⟨0, hm'⟩).trans (rowTailIdx_head hm' i J)))
          have hmem_l : rowTailIdx hm' i J ⟨l.val + 1, by omega⟩ ∉ K := by
            simpa [rowTailIdx_tail] using hl
          exact apply_le_zero_of_not_mem_posOffDiagRows' hm hpos hidx_ne hmem_l
        have hA'_entry : A' (rowTailIdx hm' i J) = A (rowTailIdx hm' i J) := by
          dsimp only [A']
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hE_eq, mul_zero, sub_zero]
        rw [hA'_entry]
        by_cases hpi0 : piProd π J = 0
        · have hnot_lt : A (rowTailIdx hm' i J) < 0 := by
            have hlt := hA.offDiag_lt hm' hJne
            rwa [hpi0, zero_mul] at hlt
          rwa [hpi0, zero_mul]
        · have hpi_pos : 0 < piProd π J :=
            lt_of_le_of_ne (piProd_nonneg hA.bpiWeight.1 J) (Ne.symm hpi0)
          exact hA_le0.trans_lt (mul_pos hpi_pos (hA'_rowSum_pos i))
    · rw [(hrow_not_mem i hi).1, (hrow_not_mem i hi).2 _ (rowTailIdx_head hm' i J)]
      exact hA.offDiag_lt hm' hJne
  have hsub : posOffDiagRows hm A' ⊂ K := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₀, hi₀, fun hmem ↦ ?_⟩
      obtain ⟨idx, h0, hne, hgt⟩ := (mem_posOffDiagRows hm A' i₀).mp hmem
      let L : Fin (m - 1) → Fin n := fun l ↦ idx ⟨l.val + 1, by omega⟩
      have hidx : idx = rowTailIdx hm i₀ L := by
        funext t; dsimp [rowTailIdx, L]; split_ifs with ht
        · exact (congrArg idx (Fin.ext ht)).trans h0
        · exact congrArg idx (Fin.ext (by dsimp; omega))
      have hL_off : L ∈ offSet i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        hne (by rw [hidx, h]; funext t; simp [rowTailIdx])⟩
      have hc : ∀ l : Fin (m - 1), L l ∈ K := fun l ↦ by
        by_contra hl
        have hA_le : A idx ≤ 0 := apply_le_zero_of_not_mem_posOffDiagRows' hm hpos
          (exists_ne_of_ne_const' h0 hne) (by
            have : idx ⟨l.val + 1, by omega⟩ ∉ K := hl
            exact this)
        have hE_nn : 0 ≤ weightedPartiallyAllOne m π K idx := by
          rw [weightedPartiallyAllOne_apply]; split_ifs
          · exact Finset.prod_nonneg fun t _ ↦ hA.bpiWeight.1 (idx t)
          · exact le_rfl
        have hA'_le : A' idx ≤ 0 := by
          dsimp only [A']; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith [mul_nonneg hh_pos.le hE_nn]
        linarith
      have hallK : ∀ t : Fin m, idx t ∈ K := fun t ↦ by
        by_cases ht0 : t.val = 0
        · have : t = ⟨0, hm⟩ := Fin.ext ht0
          rw [this, h0]; exact hi₀
        · have hL := hc ⟨t.val - 1, by omega⟩
          have ht_eq : (⟨t.val - 1 + 1, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
          simpa [L, ht_eq] using hL
      have hE_eq : weightedPartiallyAllOne m π K idx = π i₀ * piProd π L := by
        rw [weightedPartiallyAllOne_apply]; split_ifs
        rw [hidx, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩),
          rowTailIdx_head, prod_erase_head_rowTailIdx hm]
        rfl
      have hA_pos : 0 < A (rowTailIdx hm i₀ L) := by
        have hE_nn : 0 ≤ weightedPartiallyAllOne m π K idx := by
          rw [hE_eq]
          exact mul_nonneg (hπ_K i₀ hi₀).le (piProd_nonneg hA.bpiWeight.1 L)
        have hA'eq : A' idx = A idx - h * weightedPartiallyAllOne m π K idx := rfl
        rw [← hidx]; linarith [mul_nonneg hh_pos.le hE_nn]
      have hdiv_le := (hJmax i₀ hi₀).2.2 L hL_off hA_pos
      have hL_pi : 0 < piProd π L :=
        pos_of_mul_pos_left (hA_pos.trans (hA.offDiag_lt hm (Finset.mem_filter.mp hL_off).2))
          (hA.rowSum_pos i₀).le
      have hden_pos : 0 < π i₀ * piProd π L := mul_pos (hπ_K i₀ hi₀) hL_pi
      have hAle : A (rowTailIdx hm i₀ L) ≤ h * (π i₀ * piProd π L) :=
        (div_le_iff₀ hden_pos).mp hdiv_le
      have hA'_le : A' (rowTailIdx hm i₀ L) ≤ 0 := by
        have hA'eq : A' idx = A idx - h * weightedPartiallyAllOne m π K idx := rfl
        rw [hE_eq, hidx] at hA'eq; linarith
      rw [hidx] at hgt; linarith
    · intro i hi'
      by_contra hi
      obtain ⟨idx, h0, hne, hgt'⟩ := (mem_posOffDiagRows hm A' i).mp hi'
      rw [(hrow_not_mem i hi).2 idx h0] at hgt'
      exact hi ((mem_posOffDiagRows hm A i).mpr ⟨idx, h0, hne, hgt'⟩)
  exact ⟨h, A', hh_pos, hEq, hpos', hA'_bpi, hsub⟩

private lemma bpi_decomp_aux (hm : 0 < m) :
    ∀ (k : ℕ) (A : _root_.CubicTensor m n ℝ) (π : Fin n → ℝ),
      A.IsPosOffDiagSymmetric →
      IsBPiRTensor A π →
      (posOffDiagRows hm A).card ≤ k →
      (A.IsZTensor ∧ A.IsStrictlyDiagDominant) ∨
      ∃ (s : ℕ) (hs : 0 < s) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n))
          (M : _root_.CubicTensor m n ℝ),
        J ⟨0, hs⟩ = posOffDiagRows hm A ∧
        (∀ p, 0 < h p) ∧ (∀ p, (J p).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ M.IsStrictlyDiagDominant ∧
        A = M + ∑ p : Fin s, h p • weightedPartiallyAllOne m π (J p) := by
  intro k
  induction k with
  | zero =>
    intro A π _ hA hk
    have hZ : A.IsZTensor :=
      (posOffDiagRows_eq_empty_iff_isZTensor hm A).mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hk))
    refine Or.inl ⟨hZ, fun i ↦ ?_⟩
    have hsum := hA.rowSum_pos i
    rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hm hZ i] at hsum
    linarith
  | succ k ih =>
    intro A π hpos hA hk
    by_cases hK : (posOffDiagRows hm A).Nonempty
    · obtain ⟨h₀, A', hh₀, hEq, hpos', hA', hsub⟩ := step_bpi_decomp hm hpos hA hK
      have hcard' : (posOffDiagRows hm A').card ≤ k :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hk)
      rcases ih A' π hpos' hA' hcard' with ⟨hZ', hdom'⟩ |
          ⟨s', hs', h', J', M, hJ'0, hh', hJ'ne, hJ'anti, hMZ, hMdom, hA'eq⟩
      · refine Or.inr ⟨1, Nat.one_pos, ![h₀], ![posOffDiagRows hm A], A', rfl, ?_, ?_, ?_,
          hZ', hdom', ?_⟩
        · intro p; fin_cases p; exact hh₀
        · intro p; fin_cases p; exact hK
        · intro a b hab; exact absurd (Subsingleton.elim a b) hab.ne
        · rw [Fin.sum_univ_one]; exact hEq
      · refine Or.inr ⟨s' + 1, Nat.succ_pos s', Fin.cons h₀ h',
          Fin.cons (posOffDiagRows hm A) J', M, rfl, ?_, ?_, ?_, hMZ, hMdom, ?_⟩
        · intro p; induction p using Fin.cases with
          | zero => simpa using hh₀
          | succ p => simpa using hh' p
        · intro p; induction p using Fin.cases with
          | zero => simpa using hK
          | succ p => simpa using hJ'ne p
        · intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ c =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hle : J' c ≤ J' ⟨0, hs'⟩ :=
                hJ'anti.antitone (Fin.le_def.mpr (Nat.zero_le c.val))
              exact hle.trans_lt (hJ'0 ▸ hsub)
          | succ c =>
            induction b using Fin.cases with
            | zero => exact absurd hab (Fin.succ_pos c).not_gt
            | succ d => simp only [Fin.cons_succ]; exact hJ'anti (Fin.succ_lt_succ_iff.mp hab)
        · conv_lhs => rw [hEq, hA'eq]
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; abel
    · have hemp : posOffDiagRows hm A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK
      have hZ : A.IsZTensor := (posOffDiagRows_eq_empty_iff_isZTensor hm A).mp hemp
      refine Or.inl ⟨hZ, fun i ↦ ?_⟩
      have hsum := hA.rowSum_pos i
      rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hm hZ i] at hsum
      linarith

/-- **Orera–Peña weighted Yuan–You decomposition**: every positive-off-diagonal symmetric
`B_π^R`-tensor `A` is either a strictly diagonally dominant `Z`-tensor or decomposes as
`M + ∑ p, h p • weightedPartiallyAllOne m π (J p)` with `M` strictly diagonally dominant
`Z`-tensor, `h p > 0`, and strictly nested nonempty supports `J p`. -/
theorem IsBPiRTensor.decomp_of_isPosOffDiagSymmetric {A : _root_.CubicTensor m n ℝ}
    {π : Fin n → ℝ} (hA : IsBPiRTensor A π) (hpos : A.IsPosOffDiagSymmetric) :
    (A.IsZTensor ∧ A.IsStrictlyDiagDominant) ∨
      ∃ (s : ℕ) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n)) (M : _root_.CubicTensor m n ℝ),
        0 < s ∧ (∀ p, 0 < h p) ∧ (∀ p, (J p).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ M.IsStrictlyDiagDominant ∧
        A = M + ∑ p : Fin s, h p • weightedPartiallyAllOne m π (J p) := by
  rcases bpi_decomp_aux hA.pos_order (posOffDiagRows hA.pos_order A).card A π hpos hA le_rfl with
      ⟨hZ, hdom⟩ | ⟨s, hs, h, J, M, _, hh, hJne, hJanti, hMZ, hMdom, hEq⟩
  · exact Or.inl ⟨hZ, hdom⟩
  · exact Or.inr ⟨s, h, J, M, hs, hh, hJne, hJanti, hMZ, hMdom, hEq⟩

/-- Symmetric weighted Yuan–You decomposition specialization for `IsSymmetric`. -/
theorem IsBPiRTensor.decomp_of_isSymmetric {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hSymm : A.IsSymmetric) :
    (A.IsZTensor ∧ A.IsStrictlyDiagDominant) ∨
      ∃ (s : ℕ) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n)) (M : _root_.CubicTensor m n ℝ),
        0 < s ∧ (∀ p, 0 < h p) ∧ (∀ p, (J p).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ M.IsStrictlyDiagDominant ∧
        A = M + ∑ p : Fin s, h p • weightedPartiallyAllOne m π (J p) :=
  hA.decomp_of_isPosOffDiagSymmetric hSymm.isPosOffDiagSymmetric

/-- If `A` is symmetric and equals `M + ∑ p, h p • weightedPartiallyAllOne m π (J p)`, then
`M` is symmetric. -/
theorem IsSymmetric.of_eq_add_sum_weightedPartiallyAllOne {A M : _root_.CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (π : Fin n → ℝ) {s : ℕ} (h : Fin s → ℝ) (J : Fin s → Finset (Fin n))
    (hEq : A = M + ∑ p : Fin s, h p • weightedPartiallyAllOne m π (J p)) : M.IsSymmetric := by
  have hS : (∑ p : Fin s, h p • weightedPartiallyAllOne m π (J p)).IsSymmetric := by
    refine Finset.sum_induction (p := fun T : _root_.CubicTensor m n ℝ ↦ T.IsSymmetric) _
      (fun _ _ ha hb ↦ isSymmetric_add ha hb) isSymmetric_zero fun p _ ↦
      isSymmetric_smul _ (isSymmetric_weightedPartiallyAllOne m π (J p))
  have hM_eq : M = A - ∑ p : Fin s, h p • weightedPartiallyAllOne m π (J p) :=
    eq_sub_of_add_eq hEq.symm
  rw [hM_eq]; exact isSymmetric_sub hA hS

private lemma isPosSemidef_sum_smul_weightedPartiallyAllOne (he : Even m) (π : Fin n → ℝ)
    {s : ℕ} (h : Fin s → ℝ) (hh : ∀ p, 0 < h p) (J : Fin s → Finset (Fin n)) :
    (∑ p : Fin s, h p • weightedPartiallyAllOne m π (J p)).IsPosSemidef := by
  refine Finset.sum_induction (p := fun T : _root_.CubicTensor m n ℝ ↦ T.IsPosSemidef) _
    (fun _ _ ha hb ↦ isPosSemidef_add ha hb) isPosSemidef_zero fun p _ ↦
    isPosSemidef_smul (hh p).le (isPosSemidef_weightedPartiallyAllOne he π (J p))

/-- **Orera–Peña (even-order symmetric definiteness)**: every even-order symmetric
`B_π^R`-tensor is positive definite (`CubicTensor.IsPosDef`). -/
theorem IsBPiRTensor.isPosDef_of_isSymmetric (he : Even m) {A : _root_.CubicTensor m n ℝ}
    {π : Fin n → ℝ} (hA : IsBPiRTensor A π) (hSymm : A.IsSymmetric) : A.IsPosDef := by
  have hm0 := hA.pos_order
  rcases hA.decomp_of_isSymmetric hSymm with
      ⟨_, hdom⟩ | ⟨s, h, J, M, _, hh, _, _, _, hMdom, hEq⟩
  · exact hdom.isPosDef_of_isSymmetric he hm0 hSymm
  · have hMsymm : M.IsSymmetric :=
      IsSymmetric.of_eq_add_sum_weightedPartiallyAllOne hSymm π h J hEq
    have hMpd : M.IsPosDef := hMdom.isPosDef_of_isSymmetric he hm0 hMsymm
    have hSpsd := isPosSemidef_sum_smul_weightedPartiallyAllOne he π h hh J
    intro x hx; rw [hEq, homogForm_add]; exact add_pos_of_pos_of_nonneg (hMpd x hx) (hSpsd x)

/-- Every even-order symmetric `B_π^R`-tensor is a `P`-tensor. -/
theorem IsBPiRTensor.isPTensor_of_even_symmetric (he : Even m) {A : _root_.CubicTensor m n ℝ}
    {π : Fin n → ℝ} (hA : IsBPiRTensor A π) (hSymm : A.IsSymmetric) : A.IsPTensor :=
  (hA.isPosDef_of_isSymmetric he hSymm).isPTensor hA.pos_order

/-- Every even-order symmetric `B_π^R`-tensor is a Ding–Luo–Qi power `P`-tensor. -/
theorem IsBPiRTensor.isPowPTensor_of_even_symmetric (he : Even m) {A : _root_.CubicTensor m n ℝ}
    {π : Fin n → ℝ} (hA : IsBPiRTensor A π) (hSymm : A.IsSymmetric) : IsPowPTensor A :=
  IsPosDef.isPowPTensor he hA.pos_order (hA.isPosDef_of_isSymmetric he hSymm)

end PositivityAndDecomp

/-!
### Section 3: $Z$-tensor equivalence, entry inequalities, monotonicity, closures, and $B$-tensors
-/

section StructureAndClosures
variable {m n : ℕ}

/-- **Orera–Peña $Z$-tensor equivalence**: for a $Z$-tensor `A` of order `0 < m` and a strictly
positive valid weight vector `π`, `A` is a `B_π^R`-tensor iff `A` is strictly diagonally dominant.
(Strict positivity of `π` ensures `0 > a_{i J}` can hold even when off-diagonal entries of `A` are
`0`.) -/
theorem IsZTensor.isBPiRTensor_iff_isStrictlyDiagDominant (hm : 0 < m)
    {A : _root_.CubicTensor m n ℝ} (hZ : A.IsZTensor) {π : Fin n → ℝ} (hπ : IsBPiWeight m π)
    (hpos : ∀ j, 0 < π j) :
    IsBPiRTensor A π ↔ A.IsStrictlyDiagDominant := by
  constructor
  · intro hB i
    have hsum := hB.rowSum_pos i
    rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hm hZ i] at hsum
    linarith
  · intro hdom
    refine ⟨hm, hπ, fun i ↦ ⟨?_, fun hm' J hJne ↦ ?_⟩⟩
    · rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hm hZ i]
      linarith [hdom i]
    · have hrow_pos : 0 < A.rowSum i := by
        rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hm hZ i]
        linarith [hdom i]
      have hidx_ne : rowTailIdx hm' i J ≠ fun _ ↦ i :=
        (rowTailIdx_ne_const_iff hm' i J).mpr hJne
      have hA_le0 : A (rowTailIdx hm' i J) ≤ 0 :=
        hZ.apply_le_zero_of_ne_const (rowTailIdx_head hm' i J) hidx_ne
      have hpi_pos : 0 < piProd π J := Finset.prod_pos fun k _ ↦ hpos (J k)
      exact hA_le0.trans_lt (mul_pos hpi_pos hrow_pos)

/-- For a $Z$-tensor of order `0 < m` with any valid weight `π`, `IsBPiRTensor A π` implies
strict diagonal dominance. -/
theorem IsZTensor.isStrictlyDiagDominant_of_isBPiRTensor {A : _root_.CubicTensor m n ℝ}
    (hZ : A.IsZTensor) {π : Fin n → ℝ} (hB : IsBPiRTensor A π) :
    A.IsStrictlyDiagDominant := fun i ↦ by
  have hsum := hB.rowSum_pos i
  rw [rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor hB.pos_order hZ i] at hsum
  linarith

/-- Weight monotonicity: replacing `π` by a componentwise larger valid weight `α ≥ π` preserves
the `B_π^R`-property. -/
theorem IsBPiRTensor.mono_weight {A : _root_.CubicTensor m n ℝ} {π α : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hα : IsBPiWeight m α) (hle : ∀ j, π j ≤ α j) :
    IsBPiRTensor A α := by
  refine ⟨hA.pos_order, hα, fun i ↦ ⟨hA.rowSum_pos i, fun hm' J hJne ↦ ?_⟩⟩
  have hlt := hA.offDiag_lt hm' hJne
  have hprod : piProd π J ≤ piProd α J := piProd_mono hA.bpiWeight.1 hle J
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hprod (hA.rowSum_pos i).le)

/-- Diagonal bound (valid when `2 ≤ m` and `2 ≤ n` so row `i` contains at least one off-diagonal
entry): `A (fun _ ↦ i) > π i ^ (m - 1) * A.rowSum i`. -/
theorem IsBPiRTensor.diag_gt_piProd_mul_rowSum (hm : 2 ≤ m) (hn : 2 ≤ n)
    {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ} (hA : IsBPiRTensor A π) (i : Fin n) :
    piProd (m := m) π (fun _ ↦ i) * A.rowSum i < A (fun _ ↦ i) := by
  have hm0 : 0 < m := hA.pos_order
  have hrow : A.rowSum i = A (fun _ ↦ i) +
      ∑ J ∈ Finset.univ.erase (fun _ : Fin (m - 1) ↦ i), A (rowTailIdx hm0 i J) := by
    rw [rowSum_eq_sum_rowTailIdx hm0,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (m - 1) ↦ i))]
    congr 1; simp
  have hoff_lt :
      ∑ J ∈ Finset.univ.erase (fun _ : Fin (m - 1) ↦ i), A (rowTailIdx hm0 i J) <
        ∑ J ∈ Finset.univ.erase (fun _ : Fin (m - 1) ↦ i), piProd π J * A.rowSum i := by
    have hne : ∃ j : Fin n, j ≠ i := by
      rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hne
      · exact ⟨⟨1, hn⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      · exact ⟨⟨0, by omega⟩, hne.symm⟩
    obtain ⟨j, hj⟩ := hne
    let J₀ : Fin (m - 1) → Fin n := fun _ ↦ j
    have hJ₀_mem : J₀ ∈ Finset.univ.erase (fun _ : Fin (m - 1) ↦ i) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hj (congrFun h ⟨0, by omega⟩), Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty ⟨J₀, hJ₀_mem⟩ fun J hJ ↦
      hA.offDiag_lt hm0 (Finset.ne_of_mem_erase hJ)
  have hsum_pi :
      ∑ J ∈ Finset.univ.erase (fun _ : Fin (m - 1) ↦ i), piProd π J * A.rowSum i =
        (∑ J : Fin (m - 1) → Fin n, piProd π J - piProd (m := m) π (fun _ ↦ i)) *
          A.rowSum i := by
    rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ (fun _ : Fin (m - 1) ↦ i))]
  have hpi_le : ∑ J : Fin (m - 1) → Fin n, piProd π J ≤ 1 := hA.bpiWeight.2.2
  have hrow_pos : 0 < A.rowSum i := hA.rowSum_pos i
  linarith [mul_le_mul_of_nonneg_right hpi_le hrow_pos.le]

/-- Diagonal dominates off-diagonal entries whenever `piProd π (fun _ ↦ i) ≥ piProd π J`
(holds for all `m > 0`, including `n = 1` vacuously). -/
theorem IsBPiRTensor.diag_gt_offDiag_of_piProd_ge {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hm : 0 < m) {i : Fin n} {J : Fin (m - 1) → Fin n}
    (hJ : J ≠ fun _ ↦ i) (hle : piProd π J ≤ piProd (m := m) π (fun _ ↦ i)) :
    A (rowTailIdx hm i J) < A (fun _ ↦ i) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt; push Not at hlt
    have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact hJ (funext fun _ ↦ Subsingleton.elim _ _)
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · exfalso; exact hJ (funext fun k ↦ Fin.elim0 k)
  · have h1 := hA.offDiag_lt hm hJ
    have h2 : piProd π J * A.rowSum i ≤ piProd (m := m) π (fun _ ↦ i) * A.rowSum i :=
      mul_le_mul_of_nonneg_right hle (hA.rowSum_pos i).le
    have h3 := hA.diag_gt_piProd_mul_rowSum hm2 hn2 i
    exact h1.trans (h2.trans_lt h3)

/-- Specialization to the argmax weight coordinate `k`: `A (fun _ ↦ k) > A (rowTailIdx hm k J)`. -/
theorem IsBPiRTensor.diag_gt_offDiag_of_argmax {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hm : 0 < m) {k : Fin n} (hk : ∀ j : Fin n, π j ≤ π k)
    {J : Fin (m - 1) → Fin n} (hJ : J ≠ fun _ ↦ k) :
    A (rowTailIdx hm k J) < A (fun _ ↦ k) := by
  apply hA.diag_gt_offDiag_of_piProd_ge hm hJ
  simp only [piProd_apply]
  exact Finset.prod_le_prod₀ (fun l _ ↦ hA.bpiWeight.1 (J l)) (fun l _ ↦ hk (J l))

/-- Any off-diagonal entry with `piProd π J = 0` is strictly negative in a `B_π^R`-tensor. -/
theorem IsBPiRTensor.offDiag_neg_of_piProd_eq_zero {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hm : 0 < m) {i : Fin n} {J : Fin (m - 1) → Fin n}
    (hJ : J ≠ fun _ ↦ i) (h0 : piProd π J = 0) : A (rowTailIdx hm i J) < 0 := by
  have hlt := hA.offDiag_lt hm hJ
  rwa [h0, zero_mul] at hlt

/-- **Conic combination closure**: if `A` is `B_π^R`, `B` is `B_α^R`, `A.rowSum = B.rowSum`,
`s, t ≥ 0` with `s + t > 0`, and valid `π'` dominates `max (π j) (α j)`, then `s • A + t • B` is
a `B_{π'}^R`-tensor. -/
theorem IsBPiRTensor.conic_add {A B : _root_.CubicTensor m n ℝ} {π α π' : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hB : IsBPiRTensor B α)
    (hrow : ∀ i : Fin n, A.rowSum i = B.rowSum i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) (hπ' : IsBPiWeight m π')
    (hge : ∀ j : Fin n, max (π j) (α j) ≤ π' j) :
    IsBPiRTensor (s • A + t • B) π' := by
  refine ⟨hA.pos_order, hπ', fun i ↦ ⟨?_, fun hm' J hJne ↦ ?_⟩⟩
  · rw [rowSum_add, rowSum_smul, rowSum_smul, smul_eq_mul, smul_eq_mul, ← hrow i]
    nlinarith [hA.rowSum_pos i]
  · have hpi'_ge_pi : piProd π J ≤ piProd π' J :=
      piProd_mono hA.bpiWeight.1 (fun j ↦ (le_max_left _ _).trans (hge j)) J
    have hpi'_ge_al : piProd α J ≤ piProd π' J :=
      piProd_mono hB.bpiWeight.1 (fun j ↦ (le_max_right _ _).trans (hge j)) J
    have hR : (s • A + t • B).rowSum i = (s + t) * A.rowSum i := by
      rw [rowSum_add, rowSum_smul, rowSum_smul, smul_eq_mul, smul_eq_mul, ← hrow i]; ring
    have hA_lt := hA.offDiag_lt hm' hJne
    have hB_lt := hB.offDiag_lt hm' hJne
    rw [hrow i] at hA_lt
    have hstrict :
        s * A (rowTailIdx hm' i J) + t * B (rowTailIdx hm' i J) <
          (s * piProd π J + t * piProd α J) * B.rowSum i := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht_pos : 0 < t := by linarith
        simp only [zero_mul, zero_add, mul_assoc]
        exact mul_lt_mul_of_pos_left hB_lt ht_pos
      · have h1 : s * A (rowTailIdx hm' i J) < s * (piProd π J * B.rowSum i) :=
          mul_lt_mul_of_pos_left hA_lt hs_pos
        have h2 : t * B (rowTailIdx hm' i J) ≤ t * (piProd α J * B.rowSum i) :=
          mul_le_mul_of_nonneg_left hB_lt.le ht
        linarith
    have hcomb :
        (s * piProd π J + t * piProd α J) * B.rowSum i ≤
          piProd π' J * ((s + t) * A.rowSum i) := by
      rw [hrow i]
      have h1 : s * piProd π J ≤ s * piProd π' J := mul_le_mul_of_nonneg_left hpi'_ge_pi hs
      have h2 : t * piProd α J ≤ t * piProd π' J := mul_le_mul_of_nonneg_left hpi'_ge_al ht
      have hle : s * piProd π J + t * piProd α J ≤ piProd π' J * (s + t) := by linarith
      calc (s * piProd π J + t * piProd α J) * B.rowSum i
          ≤ (piProd π' J * (s + t)) * B.rowSum i :=
            mul_le_mul_of_nonneg_right hle (hB.rowSum_pos i).le
        _ = piProd π' J * ((s + t) * B.rowSum i) := by ring
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hR]
    exact hstrict.trans_le hcomb

/-- Equal-weight conic combination corollary (`α = π`). -/
theorem IsBPiRTensor.conic_add_self {A B : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hB : IsBPiRTensor B π) (hrow : ∀ i : Fin n, A.rowSum i = B.rowSum i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) :
    IsBPiRTensor (s • A + t • B) π :=
  hA.conic_add hB hrow hs ht hst hA.bpiWeight fun _ ↦ max_self _ |>.le

/-- Nonnegative diagonal increments preserve `IsBPiRTensor`. -/
theorem IsBPiRTensor.add_diagonal {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsBPiRTensor (A + diagonal d) π := by
  refine ⟨hA.pos_order, hA.bpiWeight, fun i ↦ ⟨?_, fun hm' J hJne ↦ ?_⟩⟩
  · rw [rowSum_add, rowSum_diagonal hA.pos_order]; linarith [hA.rowSum_pos i, hd i]
  · have hne_idx : rowTailIdx hm' i J ≠ fun _ ↦ i :=
      (rowTailIdx_ne_const_iff hm' i J).mpr hJne
    have hdiff : ∃ j k : Fin m, rowTailIdx hm' i J j ≠ rowTailIdx hm' i J k := by
      by_contra hall; push Not at hall
      exact hne_idx (funext fun t ↦ (hall t ⟨0, hm'⟩).trans (rowTailIdx_head hm' i J))
    rcases hdiff with ⟨j, k, hjk⟩
    rw [Pi.add_apply, diagonal_apply_of_ne d hjk, add_zero, rowSum_add, rowSum_diagonal hm']
    have hlt := hA.offDiag_lt hm' hJne
    have hpi_nn : 0 ≤ piProd π J := piProd_nonneg hA.bpiWeight.1 J
    nlinarith [hd i]

/-- Mode permutations fixing mode `0` preserve `IsBPiRTensor`. -/
theorem IsBPiRTensor.permModes {A : _root_.CubicTensor m n ℝ} {π : Fin n → ℝ}
    (hA : IsBPiRTensor A π) (hm : 0 < m) {σ : Equiv.Perm (Fin m)}
    (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) : IsBPiRTensor (permModes A σ) π := by
  rw [isBPiRTensor_iff_fullIdx hm]
  refine ⟨hA.bpiWeight, fun i ↦ ⟨?_, fun idx h0 hne ↦ ?_⟩⟩
  · rw [rowSum_permModes hm A hσ i]; exact hA.rowSum_pos i
  · rw [rowSum_permModes hm A hσ i, permModes_apply]
    have h0' : (idx ∘ σ) ⟨0, hm⟩ = i := by simpa [hσ] using h0
    have hne' : idx ∘ σ ≠ fun _ ↦ i := fun h ↦ hne (funext fun t ↦ by
      simpa using congrFun h (σ.symm t))
    have hlt := ((isBPiRTensor_iff_fullIdx hm A π).mp hA).2 i |>.2 (idx ∘ σ) h0' hne'
    have hpi_eq :
        piProd (m := m) π (fun k ↦ (idx ∘ σ) ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) =
          piProd (m := m) π (fun k ↦ idx ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) := by
      simp only [piProd_apply, Function.comp_apply]
      have hperm_tail (t : Fin (m - 1)) :
          (σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val ≠ 0 := fun hval ↦ by
        have h1 : σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩ = σ ⟨0, hm⟩ := by
          rw [hσ]; exact Fin.ext hval
        have h2 := σ.injective h1
        have hval2 := congrArg Fin.val h2; simp at hval2
      have hsymm_tail (t : Fin (m - 1)) :
          (σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val ≠ 0 := fun hval ↦ by
        have h1 : σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩ = σ.symm ⟨0, hm⟩ := by
          rw [σ.symm_apply_eq.mpr hσ.symm]; exact Fin.ext hval
        have h2 := σ.symm.injective h1
        have hval2 := congrArg Fin.val h2; simp at hval2
      let σ' : Equiv.Perm (Fin (m - 1)) :=
        { toFun := fun t ↦
            ⟨(σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val - 1, by
              have hlt1 := (σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).isLt
              have hne0 := hperm_tail t
              omega⟩
          invFun := fun t ↦
            ⟨(σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val - 1, by
              have hlt1 := (σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).isLt
              have hne0 := hsymm_tail t
              omega⟩
          left_inv := fun t ↦ by
            have hne0 := hperm_tail t
            have heq : (⟨(σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val - 1 + 1,
                by have := (σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).isLt; omega⟩ : Fin m) =
                σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩ := Fin.ext (by dsimp; omega)
            ext; simp only [heq, Equiv.symm_apply_apply, Nat.add_sub_cancel_right]
          right_inv := fun t ↦ by
            have hsymm_tail :
                (σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val ≠ 0 := fun hval ↦ by
              have h1 : σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩ = σ.symm ⟨0, hm⟩ := by
                rw [σ.symm_apply_eq.mpr hσ.symm]; exact Fin.ext hval
              have h2 := σ.symm.injective h1
              have hval2 := congrArg Fin.val h2; simp at hval2
            have heq : (⟨(σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val - 1 + 1,
                by have := (σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).isLt; omega⟩ :
                Fin m) = σ.symm ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩ :=
              Fin.ext (by dsimp; omega)
            ext; simp only [heq, Equiv.apply_symm_apply, Nat.add_sub_cancel_right] }
      rw [← Equiv.prod_comp σ'
        (fun k : Fin (m - 1) ↦ π (idx ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩))]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hne0 := hperm_tail t
      have heq : (⟨(σ' t).val + 1, Nat.add_lt_of_lt_sub (σ' t).isLt⟩ : Fin m) =
          σ ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩ :=
        Fin.ext (by simp [σ']; omega)
      rw [heq]
    exact hpi_eq ▸ hlt

/-- **Link to Song–Qi $B$-tensors**: for `0 < m` and `0 < n`, `A` is a $B$-tensor iff it is a
`B_π^R`-tensor with uniform weight `π = fun _ ↦ (n : ℝ)⁻¹`. -/
theorem isBTensor_iff_isBPiRTensor_uniform (hm : 0 < m) (hn : 0 < n)
    (A : _root_.CubicTensor m n ℝ) :
    A.IsBTensor ↔ IsBPiRTensor A (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
  rw [isBTensor_iff, isBPiRTensor_iff_fullIdx hm]
  have hvalid := isBPiWeight_uniform m (n := n) hn
  constructor
  · intro hB
    refine ⟨hvalid, fun i ↦ ⟨(hB i).1, fun idx h0 hne ↦ ?_⟩⟩
    have hpi : piProd (m := m) (fun _ : Fin n ↦ (n : ℝ)⁻¹) (rowTailProj hm idx) =
        ((n : ℝ) ^ (m - 1))⁻¹ := by
      simp [piProd_apply, Finset.prod_const, Fintype.card_fin]
    rw [hpi, inv_mul_eq_div]
    exact (hB i).2 hm idx h0 hne
  · rintro ⟨_, hrow⟩ i
    refine ⟨(hrow i).1, fun hm' idx h0 hne ↦ ?_⟩
    have hlt := (hrow i).2 idx h0 hne
    have hpi : piProd (m := m) (fun _ : Fin n ↦ (n : ℝ)⁻¹) (rowTailProj hm idx) =
        ((n : ℝ) ^ (m - 1))⁻¹ := by
      simp [piProd_apply, Finset.prod_const, Fintype.card_fin]
    rwa [hpi, inv_mul_eq_div] at hlt

end StructureAndClosures

end PaperLib.CubicTensor
