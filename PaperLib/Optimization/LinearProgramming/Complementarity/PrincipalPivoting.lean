module

public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Principal Pivoting Methods for P-Matrix Linear Complementarity Problems

Active-set basic iterates, Murty's least-index principal pivoting algorithm, finite termination via
Fiedler–Pták acyclicity, block exchange repair, and bound-constrained strictly convex quadratic
programming reduction.

## Main declarations

- `PaperLib.Complementarity.basicPrincipalSubmatrix`,
  `PaperLib.Complementarity.isUnit_basicPrincipalSubmatrix_of_isPMatrix`,
  `PaperLib.Complementarity.basicComplementZ`, `PaperLib.Complementarity.basicComplementW`,
  `PaperLib.Complementarity.basicComplementZ_eq_zero_of_notMem`,
  `PaperLib.Complementarity.basicComplementW_eq_zero_of_mem`,
  `PaperLib.Complementarity.eq_basicComplementZ_of_spec`.
- `PaperLib.Complementarity.offendingSet`,
  `PaperLib.Complementarity.isLCPSolution_basicComplement_iff_offendingSet_empty`,
  `PaperLib.Complementarity.murtyPivotStep`, `PaperLib.Complementarity.blockExchangeStep`,
  `PaperLib.Complementarity.blockExchangeStep_eq_self_iff`.
- `PaperLib.Complementarity.murtyPivotStep_acyclic_of_isPMatrix`,
  `PaperLib.Complementarity.exists_le_card_pow_murtyPivotStep_offendingSet_eq_empty`,
  `PaperLib.Complementarity.exists_isLCPSolution_of_murtyPivotStep`.
- `PaperLib.Complementarity.isLCPSolution_inv_iff_isQPKKT_lowerBound`,
  `PaperLib.Complementarity.exists_kkt_via_murtyPivotStep_of_posDef_lowerBound`.
- `PaperLib.Complementarity.exists_not_isUnit_basicPrincipalSubmatrix_psd_fin2`,
  `PaperLib.Complementarity.exists_blockExchangeStep_cycle_fin2`.
-/

public section

open Matrix Complementarity

namespace PaperLib.Complementarity

/-! ### Basic Active-Set Complementary Iterates and Pivot Steps -/

section Submatrix

variable {ι : Type*}

/-- The principal submatrix of `M : Matrix ι ι ℝ` indexed by a finite subset `𝒜 : Finset ι`. -/
def basicPrincipalSubmatrix (M : Matrix ι ι ℝ) (𝒜 : Finset ι) : Matrix ↥𝒜 ↥𝒜 ℝ :=
  M.submatrix Subtype.val Subtype.val

theorem basicPrincipalSubmatrix_def (M : Matrix ι ι ℝ) (𝒜 : Finset ι) :
    basicPrincipalSubmatrix M 𝒜 = M.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem basicPrincipalSubmatrix_apply (M : Matrix ι ι ℝ) (𝒜 : Finset ι) (i j : ↥𝒜) :
    basicPrincipalSubmatrix M 𝒜 i j = M i.1 j.1 := by rfl

/-- Every principal submatrix `basicPrincipalSubmatrix M 𝒜` of a P-matrix `M` is invertible. -/
theorem isUnit_basicPrincipalSubmatrix_of_isPMatrix [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsPMatrix) (𝒜 : Finset ι) : IsUnit (basicPrincipalSubmatrix M 𝒜) :=
  (hM.submatrix_injective Subtype.val_injective).isUnit

end Submatrix

section BasicComplementZ

variable {ι : Type*} [DecidableEq ι]

/-- The basic complementary `z`-vector associated with active index set `𝒜`:
`z_𝒜 = -(M_{𝒜,𝒜})⁻¹ q_𝒜` and `z_{𝒜ᶜ} = 0`. -/
noncomputable def basicComplementZ (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) : ι → ℝ :=
  fun i ↦ if h : i ∈ 𝒜 then
    -((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ (fun j : ↥𝒜 ↦ q j.1)) ⟨i, h⟩ else 0

theorem basicComplementZ_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) :
    basicComplementZ M q 𝒜 = fun i ↦ if h : i ∈ 𝒜 then
      -((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ (fun j : ↥𝒜 ↦ q j.1)) ⟨i, h⟩ else 0 := by rfl

@[simp, grind =]
theorem basicComplementZ_apply_of_mem {M : Matrix ι ι ℝ} {q : ι → ℝ} {𝒜 : Finset ι} {i : ι}
    (hi : i ∈ 𝒜) : basicComplementZ M q 𝒜 i =
      -((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ (fun j : ↥𝒜 ↦ q j.1)) ⟨i, hi⟩ := by
  simp [basicComplementZ_def, hi]

/-- Evaluation of `PaperLib.Complementarity.basicComplementZ` at an inactive index `i ∉ 𝒜`. -/
@[simp, grind =]
theorem basicComplementZ_eq_zero_of_notMem (M : Matrix ι ι ℝ) (q : ι → ℝ) {𝒜 : Finset ι} {i : ι}
    (hi : i ∉ 𝒜) : basicComplementZ M q 𝒜 i = 0 := by
  simp [basicComplementZ_def, hi]

end BasicComplementZ

section BasicIterate

private lemma mulVec_eq_basicPrincipalSubmatrix_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {z : ι → ℝ} {𝒜 : Finset ι} (hz0 : ∀ j, j ∉ 𝒜 → z j = 0) (i : ↥𝒜) :
    (M *ᵥ z) i.1 = ((basicPrincipalSubmatrix M 𝒜) *ᵥ (fun j : ↥𝒜 ↦ z j.1)) i := by
  classical
  simp only [mulVec, dotProduct, basicPrincipalSubmatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ 𝒜) fun k _ hk ↦ by rw [hz0 k hk, mul_zero]]
  exact (Finset.sum_coe_sort 𝒜 (fun k ↦ M i.1 k * z k)).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The basic complementary `w`-vector `M *ᵥ basicComplementZ M q 𝒜 + q`. -/
noncomputable def basicComplementW (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) : ι → ℝ :=
  M *ᵥ basicComplementZ M q 𝒜 + q

theorem basicComplementW_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) :
    basicComplementW M q 𝒜 = M *ᵥ basicComplementZ M q 𝒜 + q := by rfl

@[simp, grind =]
theorem basicComplementW_apply (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) (i : ι) :
    basicComplementW M q 𝒜 i = (M *ᵥ basicComplementZ M q 𝒜 + q) i := by rfl

/-- When the principal submatrix `basicPrincipalSubmatrix M 𝒜` is a unit, the complementary
residual `basicComplementW M q 𝒜` vanishes on every active index `i ∈ 𝒜`. -/
@[grind =]
theorem basicComplementW_eq_zero_of_mem {M : Matrix ι ι ℝ} {q : ι → ℝ} {𝒜 : Finset ι}
    (hunit : IsUnit (basicPrincipalSubmatrix M 𝒜)) {i : ι} (hi : i ∈ 𝒜) :
    basicComplementW M q 𝒜 i = 0 := by
  have hdet := (basicPrincipalSubmatrix M 𝒜).isUnit_iff_isUnit_det.mp hunit
  have hsub : (basicPrincipalSubmatrix M 𝒜) *ᵥ
      (fun j : ↥𝒜 ↦ basicComplementZ M q 𝒜 j.1) = -(fun j : ↥𝒜 ↦ q j.1) := by
    rw [show (fun j : ↥𝒜 ↦ basicComplementZ M q 𝒜 j.1) =
        -((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ (fun j : ↥𝒜 ↦ q j.1)) by ext j; simp,
      mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hi_eq := congrFun hsub ⟨i, hi⟩
  have hsum : (M *ᵥ basicComplementZ M q 𝒜) i =
      ((basicPrincipalSubmatrix M 𝒜) *ᵥ (fun j : ↥𝒜 ↦ basicComplementZ M q 𝒜 j.1)) ⟨i, hi⟩ :=
    mulVec_eq_basicPrincipalSubmatrix_mulVec M
      (fun _ hj ↦ basicComplementZ_eq_zero_of_notMem M q hj) ⟨i, hi⟩
  simp only [basicComplementW_apply, Pi.add_apply, hsum, hi_eq, Pi.neg_apply, neg_add_cancel]

/-- Uniqueness of the basic complementary vector: if `z` vanishes outside `𝒜`, `(M *ᵥ z + q) i = 0`
for all `i ∈ 𝒜`, and `basicPrincipalSubmatrix M 𝒜` is a unit, then `z = basicComplementZ M q 𝒜`. -/
theorem eq_basicComplementZ_of_spec {M : Matrix ι ι ℝ} {q z : ι → ℝ} {𝒜 : Finset ι}
    (hunit : IsUnit (basicPrincipalSubmatrix M 𝒜))
    (hz0 : ∀ i, i ∉ 𝒜 → z i = 0) (hw0 : ∀ i ∈ 𝒜, (M *ᵥ z + q) i = 0) :
    z = basicComplementZ M q 𝒜 := by
  have hdet := (basicPrincipalSubmatrix M 𝒜).isUnit_iff_isUnit_det.mp hunit
  have hsub : (basicPrincipalSubmatrix M 𝒜) *ᵥ (fun j : ↥𝒜 ↦ z j.1) = -(fun j : ↥𝒜 ↦ q j.1) := by
    ext j; have hwj := hw0 j.1 j.2; simp only [Pi.add_apply] at hwj
    linarith [mulVec_eq_basicPrincipalSubmatrix_mulVec M hz0 j, Pi.neg_apply (fun k : ↥𝒜 ↦ q k.1) j]
  have hsol : (fun j : ↥𝒜 ↦ z j.1) =
      -((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ (fun j : ↥𝒜 ↦ q j.1)) := by
    have h := congrArg ((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ ·) hsub
    rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_neg] at h
  ext i
  by_cases hi : i ∈ 𝒜
  · rw [basicComplementZ_apply_of_mem hi]; exact congrFun hsol ⟨i, hi⟩
  · rw [basicComplementZ_eq_zero_of_notMem M q hi, hz0 i hi]

/-- The **offending index set** for candidate active set `𝒜`: indices `i ∈ 𝒜` with `z_i < 0` or
indices `i ∉ 𝒜` with `w_i < 0`. -/
noncomputable def offendingSet (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) : Finset ι :=
  Finset.univ.filter fun i ↦
    (i ∈ 𝒜 ∧ basicComplementZ M q 𝒜 i < 0) ∨ (i ∉ 𝒜 ∧ basicComplementW M q 𝒜 i < 0)

theorem offendingSet_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) :
    offendingSet M q 𝒜 = Finset.univ.filter fun i ↦
      (i ∈ 𝒜 ∧ basicComplementZ M q 𝒜 i < 0) ∨
        (i ∉ 𝒜 ∧ basicComplementW M q 𝒜 i < 0) := by rfl

@[simp, grind =]
theorem mem_offendingSet {M : Matrix ι ι ℝ} {q : ι → ℝ} {𝒜 : Finset ι} {i : ι} :
    i ∈ offendingSet M q 𝒜 ↔
      (i ∈ 𝒜 ∧ basicComplementZ M q 𝒜 i < 0) ∨ (i ∉ 𝒜 ∧ basicComplementW M q 𝒜 i < 0) := by
  exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))

/-- When `basicPrincipalSubmatrix M 𝒜` is a unit, the basic complementary vector solves
`LCP(M, q)` if and only if `offendingSet M q 𝒜 = ∅`. -/
theorem isLCPSolution_basicComplement_iff_offendingSet_empty {M : Matrix ι ι ℝ} {q : ι → ℝ}
    {𝒜 : Finset ι} (hunit : IsUnit (basicPrincipalSubmatrix M 𝒜)) :
    IsLCPSolution M q (basicComplementZ M q 𝒜) ↔ offendingSet M q 𝒜 = ∅ := by
  rw [isLCPSolution_iff, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun ⟨hz, hw, _⟩ i hi ↦ ?_, fun hno ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases mem_offendingSet.mp hi with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · exact not_lt_of_ge (hz i) hlt
    · exact not_lt_of_ge (hw i) hlt
  · by_cases hi : i ∈ 𝒜
    · exact not_lt.mp fun hlt ↦ hno i (mem_offendingSet.mpr (Or.inl ⟨hi, hlt⟩))
    · rw [basicComplementZ_eq_zero_of_notMem M q hi]
  · by_cases hi : i ∈ 𝒜
    · change 0 ≤ basicComplementW M q 𝒜 i; rw [basicComplementW_eq_zero_of_mem hunit hi]
    · exact not_lt.mp fun hlt ↦ hno i (mem_offendingSet.mpr (Or.inr ⟨hi, hlt⟩))
  · by_cases hi : i ∈ 𝒜
    · change basicComplementZ M q 𝒜 i * basicComplementW M q 𝒜 i = 0
      rw [basicComplementW_eq_zero_of_mem hunit hi, mul_zero]
    · rw [basicComplementZ_eq_zero_of_notMem M q hi, zero_mul]

/-- One step of **Murty's least-index principal pivoting** rule: if `offendingSet M q 𝒜` is
nonempty, exchange its minimum element `i*` with `𝒜` via `symmDiff 𝒜 {i*}`; otherwise leave `𝒜`
unchanged. -/
noncomputable def murtyPivotStep [LinearOrder ι] (M : Matrix ι ι ℝ) (q : ι → ℝ)
    (𝒜 : Finset ι) : Finset ι :=
  if h : (offendingSet M q 𝒜).Nonempty then symmDiff 𝒜 {(offendingSet M q 𝒜).min' h} else 𝒜

theorem murtyPivotStep_def [LinearOrder ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) :
    murtyPivotStep M q 𝒜 =
      if h : (offendingSet M q 𝒜).Nonempty then symmDiff 𝒜 {(offendingSet M q 𝒜).min' h}
      else 𝒜 := by rfl

@[simp, grind =]
theorem murtyPivotStep_of_offendingSet_eq_empty [LinearOrder ι] (M : Matrix ι ι ℝ) (q : ι → ℝ)
    {𝒜 : Finset ι} (h : offendingSet M q 𝒜 = ∅) : murtyPivotStep M q 𝒜 = 𝒜 := by
  simp [murtyPivotStep_def, h]

theorem murtyPivotStep_of_nonempty [LinearOrder ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) {𝒜 : Finset ι}
    (h : (offendingSet M q 𝒜).Nonempty) :
    murtyPivotStep M q 𝒜 = symmDiff 𝒜 {(offendingSet M q 𝒜).min' h} := by
  simp [murtyPivotStep_def, h]

/-- One step of the **block exchange** (primal–dual active-set) repair rule: keep indices in `𝒜`
with `0 ≤ z_i`, and add all indices with `w_i < 0`. -/
noncomputable def blockExchangeStep (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) : Finset ι :=
  Finset.univ.filter fun i ↦
    (i ∈ 𝒜 ∧ 0 ≤ basicComplementZ M q 𝒜 i) ∨ basicComplementW M q 𝒜 i < 0

theorem blockExchangeStep_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (𝒜 : Finset ι) :
    blockExchangeStep M q 𝒜 = Finset.univ.filter fun i ↦
      (i ∈ 𝒜 ∧ 0 ≤ basicComplementZ M q 𝒜 i) ∨ basicComplementW M q 𝒜 i < 0 := by rfl

@[simp, grind =]
theorem mem_blockExchangeStep {M : Matrix ι ι ℝ} {q : ι → ℝ} {𝒜 : Finset ι} {i : ι} :
    i ∈ blockExchangeStep M q 𝒜 ↔
      (i ∈ 𝒜 ∧ 0 ≤ basicComplementZ M q 𝒜 i) ∨ basicComplementW M q 𝒜 i < 0 := by
  exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))

/-- When `basicPrincipalSubmatrix M 𝒜` is a unit, `blockExchangeStep M q 𝒜 = 𝒜` if and only if
`offendingSet M q 𝒜 = ∅`. -/
theorem blockExchangeStep_eq_self_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} {𝒜 : Finset ι}
    (hunit : IsUnit (basicPrincipalSubmatrix M 𝒜)) :
    blockExchangeStep M q 𝒜 = 𝒜 ↔ offendingSet M q 𝒜 = ∅ := by
  rw [Finset.ext_iff, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun i ↦ ?_
  rw [mem_blockExchangeStep, mem_offendingSet]
  by_cases hi : i ∈ 𝒜
  · have hw : basicComplementW M q 𝒜 i = 0 := basicComplementW_eq_zero_of_mem hunit hi
    refine ⟨fun hiff ↦ ?_, fun hno ↦
      ⟨fun _ ↦ hi, fun _ ↦ Or.inl ⟨hi, not_lt.mp fun hlt ↦ hno (Or.inl ⟨hi, hlt⟩)⟩⟩⟩
    have h0 : 0 ≤ basicComplementZ M q 𝒜 i :=
      (hiff.mpr hi).elim And.right fun hlt ↦ absurd (hw ▸ hlt) (lt_irrefl 0)
    rintro (⟨_, hlt⟩ | ⟨hnot, _⟩) <;> [exact not_lt_of_ge h0 hlt; exact hnot hi]
  · simp [hi]

private lemma basicComplement_mul_eq_zero {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q : ι → ℝ)
    (𝒜 : Finset ι) (i : ι) :
    basicComplementZ M q 𝒜 i * basicComplementW M q 𝒜 i = 0 := by
  by_cases hi : i ∈ 𝒜
  · rw [basicComplementW_eq_zero_of_mem (isUnit_basicPrincipalSubmatrix_of_isPMatrix hM 𝒜) hi,
      mul_zero]
  · rw [basicComplementZ_eq_zero_of_notMem M q hi, zero_mul]

end BasicIterate

/-! ### Acyclicity and Finite Termination of Murty's Principal Pivoting Method -/

section MurtyTermination

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]

private lemma basicComplement_nonneg_of_lt_min {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q : ι → ℝ)
    {𝒜 : Finset ι} (hne : (offendingSet M q 𝒜).Nonempty) {i : ι}
    (hlt : i < (offendingSet M q 𝒜).min' hne) :
    0 ≤ basicComplementZ M q 𝒜 i ∧ 0 ≤ basicComplementW M q 𝒜 i := by
  have hnot : i ∉ offendingSet M q 𝒜 := fun hi ↦ not_lt_of_ge (Finset.min'_le _ i hi) hlt
  rw [mem_offendingSet] at hnot
  by_cases hiA : i ∈ 𝒜
  · exact ⟨not_lt.mp fun h ↦ hnot (Or.inl ⟨hiA, h⟩),
      by rw [basicComplementW_eq_zero_of_mem
        (isUnit_basicPrincipalSubmatrix_of_isPMatrix hM 𝒜) hiA]⟩
  · exact ⟨by rw [basicComplementZ_eq_zero_of_notMem M q hiA],
      not_lt.mp fun h ↦ hnot (Or.inr ⟨hiA, h⟩)⟩

private lemma exists_pivot_with_prop_of_cycle {α : Type*} [DecidableEq α] {k₁ k₂ : ℕ}
    {seq : ℕ → Finset α} {piv : ∀ k, k ∈ Finset.Ico k₁ k₂ → α} (hcyc : seq k₁ = seq k₂)
    (hstep : ∀ k (hk : k ∈ Finset.Ico k₁ k₂), seq (k + 1) = symmDiff (seq k) {piv k hk})
    {r : α} {m₀ : ℕ} (hm₀ : m₀ ∈ Finset.Ico k₁ k₂) (hpiv₀ : piv m₀ hm₀ = r) (b : Bool) :
    ∃ m : {k // k ∈ Finset.Ico k₁ k₂}, piv m.1 m.2 = r ∧ (decide (r ∈ seq m.1) = b) := by
  have hmem_step : ∀ k (hk : k ∈ Finset.Ico k₁ k₂),
      (piv k hk ≠ r → decide (r ∈ seq (k + 1)) = decide (r ∈ seq k)) ∧
      (piv k hk = r → decide (r ∈ seq (k + 1)) = !decide (r ∈ seq k)) := fun k hk ↦ by
    rw [hstep k hk]
    exact ⟨fun hne ↦ by simp [Finset.mem_symmDiff, hne.symm],
      fun heq ↦ by rw [heq]; by_cases hr : r ∈ seq k <;> simp [Finset.mem_symmDiff, hr]⟩
  by_cases hb₀ : decide (r ∈ seq m₀) = b
  · exact ⟨⟨m₀, hm₀⟩, hpiv₀, hb₀⟩
  · have hb₀' : decide (r ∈ seq m₀) = !b := Bool.eq_not_iff.mpr hb₀
    by_contra hno; push Not at hno
    have hall : ∀ k (hk : k ∈ Finset.Ico k₁ k₂), piv k hk = r → decide (r ∈ seq k) = !b :=
      fun k hk hp ↦ Bool.eq_not_iff.mpr (hno ⟨k, hk⟩ hp)
    have hright : ∀ m, m₀ < m → m ≤ k₂ → decide (r ∈ seq m) = b := by
      intro m hm1 hm2; induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm1) with rfl | hlt
        · rw [(hmem_step m₀ hm₀).2 hpiv₀, hb₀', Bool.not_not]
        · have hm_Ico : m ∈ Finset.Ico k₁ k₂ := Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp hm₀).1.trans hlt.le, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm2⟩
          have hrm := ih hlt (Nat.le_of_succ_le hm2)
          exact ((hmem_step m hm_Ico).1 fun hp ↦ by
            have heq := hall m hm_Ico hp; rw [hrm] at heq; cases b <;> cases heq).trans hrm
    have hr_k1 : decide (r ∈ seq k₁) = b := hcyc.symm ▸ hright k₂ (Finset.mem_Ico.mp hm₀).2 le_rfl
    have hleft : ∀ m, k₁ ≤ m → m ≤ m₀ → decide (r ∈ seq m) = b := by
      intro m hm1 hm2; induction m with
      | zero => have hk10 := Nat.le_zero.mp hm1; subst hk10; exact hr_k1
      | succ m ih =>
        rcases eq_or_lt_of_le hm1 with rfl | hlt
        · exact hr_k1
        · have hm_Ico : m ∈ Finset.Ico k₁ k₂ := Finset.mem_Ico.mpr ⟨Nat.lt_succ_iff.mp hlt,
            lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm2)
              (Finset.mem_Ico.mp hm₀).2.le⟩
          have hrm := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hm2)
          exact ((hmem_step m hm_Ico).1 fun hp ↦ by
            have heq := hall m hm_Ico hp; rw [hrm] at heq; cases b <;> cases heq).trans hrm
    exact hb₀ (hleft m₀ (Finset.mem_Ico.mp hm₀).1 le_rfl)

private lemma exists_entry_and_exit_of_cycle {α : Type*} [DecidableEq α] {k₁ k₂ : ℕ}
    {seq : ℕ → Finset α} {piv : ∀ k, k ∈ Finset.Ico k₁ k₂ → α} (hcyc : seq k₁ = seq k₂)
    (hstep : ∀ k (hk : k ∈ Finset.Ico k₁ k₂), seq (k + 1) = symmDiff (seq k) {piv k hk})
    {r : α} {m₀ : ℕ} (hm₀ : m₀ ∈ Finset.Ico k₁ k₂) (hpiv₀ : piv m₀ hm₀ = r) :
    (∃ m₁ : {k // k ∈ Finset.Ico k₁ k₂}, piv m₁.1 m₁.2 = r ∧ r ∈ seq m₁.1) ∧
    (∃ m₂ : {k // k ∈ Finset.Ico k₁ k₂}, piv m₂.1 m₂.2 = r ∧ r ∉ seq m₂.1) := by
  obtain ⟨m₁, hp₁, hm₁⟩ := exists_pivot_with_prop_of_cycle hcyc hstep hm₀ hpiv₀ true
  obtain ⟨m₂, hp₂, hm₂⟩ := exists_pivot_with_prop_of_cycle hcyc hstep hm₀ hpiv₀ false
  exact ⟨⟨m₁, hp₁, of_decide_eq_true hm₁⟩, ⟨m₂, hp₂, of_decide_eq_false hm₂⟩⟩

/-- **Murty's acyclicity theorem**: for a P-matrix `M`, if Murty's least-index pivot sequence
revisits a working set (`(murtyPivotStep M q)^[k₁] 𝒜₀ = (murtyPivotStep M q)^[k₂] 𝒜₀` with
`k₁ < k₂`), then it has already reached a solution
(`offendingSet M q ((murtyPivotStep M q)^[k₁] 𝒜₀) = ∅`). -/
theorem murtyPivotStep_acyclic_of_isPMatrix {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q : ι → ℝ)
    (𝒜₀ : Finset ι) {k₁ k₂ : ℕ} (hk : k₁ < k₂)
    (hcyc : (murtyPivotStep M q)^[k₁] 𝒜₀ = (murtyPivotStep M q)^[k₂] 𝒜₀) :
    offendingSet M q ((murtyPivotStep M q)^[k₁] 𝒜₀) = ∅ := by
  by_contra hne
  let seq : ℕ → Finset ι := fun k ↦ (murtyPivotStep M q)^[k] 𝒜₀
  have hcyc_seq : seq k₁ = seq k₂ := hcyc
  have hne_seq : offendingSet M q (seq k₁) ≠ ∅ := hne
  have hne_all : ∀ k ∈ Finset.Ico k₁ k₂, (offendingSet M q (seq k)).Nonempty := fun k hk_Ico ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hconst : ∀ m, seq (k + m) = seq k := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hstep_m : seq (k + (m + 1)) = murtyPivotStep M q (seq (k + m)) :=
          Function.iterate_succ_apply' (murtyPivotStep M q) (k + m) 𝒜₀
        rw [hstep_m, ih, murtyPivotStep_of_offendingSet_eq_empty M q hemp]
    have hseqk2 : seq k₂ = seq k := by
      simpa [Nat.add_sub_of_le (Finset.mem_Ico.mp hk_Ico).2.le] using hconst (k₂ - k)
    exact hne_seq (by rw [hcyc_seq, hseqk2]; exact hemp)
  let piv : ∀ k, k ∈ Finset.Ico k₁ k₂ → ι := fun k hk_Ico ↦
    (offendingSet M q (seq k)).min' (hne_all k hk_Ico)
  have hstep : ∀ k (hk_Ico : k ∈ Finset.Ico k₁ k₂),
      seq (k + 1) = symmDiff (seq k) {piv k hk_Ico} := fun k hk_Ico ↦ by
    have hs : seq (k + 1) = murtyPivotStep M q (seq k) :=
      Function.iterate_succ_apply' (murtyPivotStep M q) k 𝒜₀
    rw [hs, murtyPivotStep_of_nonempty M q (hne_all k hk_Ico)]
  let chosen : Finset ι := (Finset.Ico k₁ k₂).attach.image fun k ↦ piv k.1 k.2
  have hchosen_ne : chosen.Nonempty := ⟨piv k₁ (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩),
    Finset.mem_image.mpr ⟨⟨k₁, Finset.mem_Ico.mpr ⟨le_rfl, hk⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
  let r : ι := chosen.max' hchosen_ne
  rcases Finset.mem_image.mp (Finset.max'_mem chosen hchosen_ne) with ⟨⟨m₀, hm₀_Ico⟩, _, hm₀_eq⟩
  have hle_r : ∀ k (hk_Ico : k ∈ Finset.Ico k₁ k₂), piv k hk_Ico ≤ r := fun k hk_Ico ↦
    Finset.le_max' chosen _ (Finset.mem_image.mpr ⟨⟨k, hk_Ico⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨⟨m₁, hpiv₁, hr_in₁⟩, ⟨m₂, hpiv₂, hr_out₂⟩⟩ :=
    exists_entry_and_exit_of_cycle (r := r) hcyc_seq hstep hm₀_Ico hm₀_eq
  have hgt_inv : ∀ i : ι, r < i → ∀ m, k₁ ≤ m → m ≤ k₂ → (i ∈ seq m ↔ i ∈ seq k₁) := by
    intro i hir m hm1 hm2; induction m with
    | zero => have hk10 := Nat.le_zero.mp hm1; subst hk10; rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hm1 with rfl | hlt
      · rfl
      · have hm_Ico : m ∈ Finset.Ico k₁ k₂ :=
          Finset.mem_Ico.mpr ⟨Nat.lt_succ_iff.mp hlt, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm2⟩
        have hne_ir : i ≠ piv m hm_Ico := (lt_of_le_of_lt (hle_r m hm_Ico) hir).ne'
        rw [hstep m hm_Ico, Finset.mem_symmDiff, Finset.mem_singleton]
        simp only [hne_ir, false_and, not_false_eq_true, and_true, or_false]
        exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hm2)
  let 𝒜₁ : Finset ι := seq m₁.1; let 𝒜₂ : Finset ι := seq m₂.1
  let z₁ : ι → ℝ := basicComplementZ M q 𝒜₁; let z₂ : ι → ℝ := basicComplementZ M q 𝒜₂
  let w₁ : ι → ℝ := basicComplementW M q 𝒜₁; let w₂ : ι → ℝ := basicComplementW M q 𝒜₂
  have hz₁_r : z₁ r < 0 := by
    have hr_off : r ∈ offendingSet M q 𝒜₁ := by
      rw [← hpiv₁]; exact Finset.min'_mem _ (hne_all m₁.1 m₁.2)
    exact (mem_offendingSet.mp hr_off).elim And.right fun ⟨hnot, _⟩ ↦ absurd hr_in₁ hnot
  have hw₁_r : w₁ r = 0 :=
    basicComplementW_eq_zero_of_mem (isUnit_basicPrincipalSubmatrix_of_isPMatrix hM 𝒜₁) hr_in₁
  have hz₂_r : z₂ r = 0 := basicComplementZ_eq_zero_of_notMem M q hr_out₂
  have hw₂_r : w₂ r < 0 := by
    have hr_off : r ∈ offendingSet M q 𝒜₂ := by
      rw [← hpiv₂]; exact Finset.min'_mem _ (hne_all m₂.1 m₂.2)
    exact (mem_offendingSet.mp hr_off).elim (fun ⟨hin, _⟩ ↦ absurd hin hr_out₂) And.right
  have hdiff_ne : z₁ - z₂ ≠ 0 := fun h0 ↦
    hz₁_r.ne (by simpa [hz₂_r] using congrFun h0 r)
  obtain ⟨i, hi_pos⟩ := hM.exists_mul_mulVec_pos hdiff_ne
  have hMdiff : (M *ᵥ (z₁ - z₂)) i = w₁ i - w₂ i := by
    simp only [w₁, w₂, basicComplementW_apply, mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring
  rw [Pi.sub_apply, hMdiff] at hi_pos
  rcases lt_trichotomy i r with hir | heq_ir | hri
  · have hb₁ := basicComplement_nonneg_of_lt_min hM q (hne_all m₁.1 m₁.2)
      (by simpa only [piv] using hir.trans_eq hpiv₁.symm)
    have hb₂ := basicComplement_nonneg_of_lt_min hM q (hne_all m₂.1 m₂.2)
      (by simpa only [piv] using hir.trans_eq hpiv₂.symm)
    have hprod : (z₁ i - z₂ i) * (w₁ i - w₂ i) = -(z₁ i * w₂ i + z₂ i * w₁ i) := by
      linear_combination basicComplement_mul_eq_zero hM q 𝒜₁ i +
        basicComplement_mul_eq_zero hM q 𝒜₂ i
    linarith [mul_nonneg hb₁.1 hb₂.2, mul_nonneg hb₂.1 hb₁.2]
  · rw [heq_ir] at hi_pos
    have hprod : (z₁ r - z₂ r) * (w₁ r - w₂ r) = -(z₁ r * w₂ r) := by rw [hw₁_r, hz₂_r]; ring
    linarith [mul_pos_of_neg_of_neg hz₁_r hw₂_r]
  · have heq_mem : i ∈ 𝒜₁ ↔ i ∈ 𝒜₂ :=
      (hgt_inv i hri m₁.1 (Finset.mem_Ico.mp m₁.2).1 (Finset.mem_Ico.mp m₁.2).2.le).trans
        (hgt_inv i hri m₂.1 (Finset.mem_Ico.mp m₂.2).1 (Finset.mem_Ico.mp m₂.2).2.le).symm
    by_cases hi₁ : i ∈ 𝒜₁
    · have hw10 : w₁ i = 0 :=
        basicComplementW_eq_zero_of_mem (isUnit_basicPrincipalSubmatrix_of_isPMatrix hM 𝒜₁) hi₁
      have hw20 : w₂ i = 0 :=
        basicComplementW_eq_zero_of_mem
          (isUnit_basicPrincipalSubmatrix_of_isPMatrix hM 𝒜₂) (heq_mem.mp hi₁)
      rw [hw10, hw20, sub_self, mul_zero] at hi_pos; exact lt_irrefl 0 hi_pos
    · have hz10 : z₁ i = 0 := basicComplementZ_eq_zero_of_notMem M q hi₁
      have hz20 : z₂ i = 0 := basicComplementZ_eq_zero_of_notMem M q fun h ↦ hi₁ (heq_mem.mpr h)
      rw [hz10, hz20, sub_self, zero_mul] at hi_pos; exact lt_irrefl 0 hi_pos

/-- **Murty's finite termination theorem**: for any P-matrix `M`, vector `q`, and initial active
set `𝒜₀`, Murty's least-index pivot rule reaches `offendingSet = ∅` in at most
`Fintype.card (Finset ι)` steps. -/
theorem exists_le_card_pow_murtyPivotStep_offendingSet_eq_empty {M : Matrix ι ι ℝ}
    (hM : M.IsPMatrix) (q : ι → ℝ) (𝒜₀ : Finset ι) :
    ∃ k ≤ Fintype.card (Finset ι),
      offendingSet M q ((murtyPivotStep M q)^[k] 𝒜₀) = ∅ := by
  let N : ℕ := Fintype.card (Finset ι)
  let f : Fin (N + 1) → Finset ι := fun k ↦ (murtyPivotStep M q)^[k.1] 𝒜₀
  have hcard : Fintype.card (Finset ι) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self N
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact ⟨a.1, Nat.le_of_lt_succ a.2, murtyPivotStep_acyclic_of_isPMatrix hM q 𝒜₀ hlt hab_eq⟩
  · exact ⟨b.1, Nat.le_of_lt_succ b.2, murtyPivotStep_acyclic_of_isPMatrix hM q 𝒜₀ hgt hab_eq.symm⟩

/-- **Constructive LCP solvability via Murty's principal pivoting**: for any P-matrix `M`, vector
`q`, and initial active set `𝒜₀`, at most `Fintype.card (Finset ι)` Murty pivot steps produce the
unique solution of `LCP(M, q)`. -/
theorem exists_isLCPSolution_of_murtyPivotStep {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q : ι → ℝ)
    (𝒜₀ : Finset ι) :
    ∃ k ≤ Fintype.card (Finset ι),
      IsLCPSolution M q (basicComplementZ M q ((murtyPivotStep M q)^[k] 𝒜₀)) := by
  obtain ⟨k, hk, hemp⟩ := exists_le_card_pow_murtyPivotStep_offendingSet_eq_empty hM q 𝒜₀
  exact ⟨k, hk, (isLCPSolution_basicComplement_iff_offendingSet_empty
    (isUnit_basicPrincipalSubmatrix_of_isPMatrix hM _)).mpr hemp⟩

end MurtyTermination

/-! ### Bound-Constrained Strictly Convex Quadratic Programming Bridge -/

section BoundConstrainedQP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence between the dual linear complementarity problem `LCP(G⁻¹, G⁻¹ *ᵥ a - b)` in the
multiplier `lam` and the KKT optimality system
`Optimization.IsQPKKT G (-a) (-1) (-b) (G⁻¹ *ᵥ (a + lam)) lam` of the lower-bound quadratic program
`min_{x ≥ b} ((1 / 2) xᵀ G x - aᵀ x)` for positive-definite `G`. -/
theorem isLCPSolution_inv_iff_isQPKKT_lowerBound {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (a b lam : ι → ℝ) :
    IsLCPSolution G⁻¹ (G⁻¹ *ᵥ a - b) lam ↔
      Optimization.IsQPKKT G (-a) (-1) (-b) (G⁻¹ *ᵥ (a + lam)) lam := by
  have hdet : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG.isUnit
  have hslack : ∀ i, (-b) i + ((1 : Matrix ι ι ℝ) *ᵥ (G⁻¹ *ᵥ (a + lam))) i =
      (G⁻¹ *ᵥ lam + (G⁻¹ *ᵥ a - b)) i := fun i ↦ by
    rw [one_mulVec, mulVec_add]; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
  have hstat : -a + G *ᵥ (G⁻¹ *ᵥ (a + lam)) - (1 : Matrix ι ι ℝ)ᵀ *ᵥ lam = 0 := by
    rw [transpose_one, one_mulVec, mulVec_mulVec, mul_nonsing_inv G hdet, one_mulVec]; abel
  rw [isLCPSolution_iff, Optimization.isQPKKT_neg_iff]
  simp_rw [hslack, hstat, and_true]
  exact ⟨fun ⟨hlam, hsl, hcomp⟩ ↦ ⟨hsl, hlam, hcomp⟩,
    fun ⟨hsl, hlam, hcomp⟩ ↦ ⟨hlam, hsl, hcomp⟩⟩

/-- For any positive-definite Hessian `G`, linear vector `a`, lower-bound vector `b`, and initial
active set `𝒜₀`, Murty's principal pivoting rule on `LCP(G⁻¹, G⁻¹ *ᵥ a - b)` produces in at most
`Fintype.card (Finset ι)` steps a multiplier vector `lam` and primal vector `x = G⁻¹ *ᵥ (a + lam)`
satisfying both `Optimization.IsQPKKT G (-a) (-1) (-b) x lam` and
`Optimization.IsQPPrimalOpt G (-a) (-1) (-b) x`. -/
theorem exists_kkt_via_murtyPivotStep_of_posDef_lowerBound [LinearOrder ι] {G : Matrix ι ι ℝ}
    (hG : G.PosDef) (a b : ι → ℝ) (𝒜₀ : Finset ι) :
    ∃ k ≤ Fintype.card (Finset ι),
      let 𝒜 := (murtyPivotStep G⁻¹ (G⁻¹ *ᵥ a - b))^[k] 𝒜₀
      let lam := basicComplementZ G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜
      let x := G⁻¹ *ᵥ (a + lam)
      Optimization.IsQPKKT G (-a) (-1) (-b) x lam ∧
        Optimization.IsQPPrimalOpt G (-a) (-1) (-b) x := by
  obtain ⟨k, hk, hsol⟩ := exists_isLCPSolution_of_murtyPivotStep
    (isPMatrix_of_posDef hG.inv) (G⁻¹ *ᵥ a - b) 𝒜₀
  have hkkt := (isLCPSolution_inv_iff_isQPKKT_lowerBound hG a b _).mp hsol
  exact ⟨k, hk, hkkt, Optimization.isQPPrimalOpt_of_isQPKKT hG.posSemidef hkkt⟩

end BoundConstrainedQP

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Non-symmetric P-matrix witness on `Fin 2`: `M = Matrix.of ![![1, 1], ![-4, 1]]` is a
non-symmetric P-matrix, and from `𝒜₀ = ∅` with `q = ![-1, -1]` Murty's least-index pivot rule
terminates at `offendingSet = ∅` (and solves `LCP(M, q)`). -/
private theorem exists_murtyPivotStep_fin2_nonSymm_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ),
      M = Matrix.of ![![1, 1], ![-4, 1]] ∧ M.IsPMatrix ∧ ¬ M.IsSymm ∧ offendingSet M q ∅ ≠ ∅ ∧
        ∃ k ≤ Fintype.card (Finset (Fin 2)),
          offendingSet M q ((murtyPivotStep M q)^[k] ∅) = ∅ ∧
            IsLCPSolution M q (basicComplementZ M q ((murtyPivotStep M q)^[k] ∅)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![-4, 1]]
  let q : Fin 2 → ℝ := ![-1, -1]
  have hP : M.IsPMatrix := isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ by
    by_contra hno; push Not at hno; have h0 := hno 0; have h1 := hno 1
    simp only [M, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one] at h0 h1
    rcases (by by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h]) :
        x 0 ≠ 0 ∨ x 1 ≠ 0) with hx0 | hx1
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (2 * x 0 - x 1)]
    · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (2 * x 0 - x 1)]
  have hnotSymm : ¬ M.IsSymm := fun h ↦ by have h01 := congr_fun₂ h 0 1; norm_num [M] at h01
  have hoff0 : offendingSet M q ∅ ≠ ∅ := fun hemp ↦ Finset.notMem_empty 0 <| hemp ▸
    mem_offendingSet.mpr (Or.inr ⟨Finset.notMem_empty 0, by
      have hz0 : basicComplementZ M q ∅ = 0 := by ext j; simp
      simp [basicComplementW_apply, hz0, q]⟩)
  obtain ⟨k, hk, hfin⟩ := exists_le_card_pow_murtyPivotStep_offendingSet_eq_empty hP q ∅
  exact ⟨M, q, rfl, hP, hnotSymm, hoff0, k, hk, hfin,
    (isLCPSolution_basicComplement_iff_offendingSet_empty
      (isUnit_basicPrincipalSubmatrix_of_isPMatrix hP _)).mpr hfin⟩

/-- Symmetric positive-semidefinite rank-deficient witness on `Fin 2`: the rank-one matrix
`M = Matrix.of ![![1, 1], ![1, 1]]` is symmetric and positive semidefinite, yet its full principal
submatrix `basicPrincipalSubmatrix M Finset.univ` is not a unit. -/
theorem exists_not_isUnit_basicPrincipalSubmatrix_psd_fin2 :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M = Matrix.of ![![1, 1], ![1, 1]] ∧
        M.IsSymm ∧ M.PosSemidef ∧ ¬ IsUnit (basicPrincipalSubmatrix M Finset.univ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hSymm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hPSD : M.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr hSymm) fun x ↦ by
      rw [show star x ⬝ᵥ (M *ᵥ x) = (x 0 + x 1) ^ 2 by
        simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring]
      exact sq_nonneg _
  have hnotUnit : ¬ IsUnit (basicPrincipalSubmatrix M Finset.univ) := fun hu ↦ by
    have hdet : (basicPrincipalSubmatrix M Finset.univ).det = 0 := by
      rw [basicPrincipalSubmatrix_def, ← principalMinor_def, principalMinor_univ, det_fin_two]
      norm_num [M]
    exact ((basicPrincipalSubmatrix M Finset.univ).isUnit_iff_isUnit_det.mp hu).ne_zero hdet
  exact ⟨M, rfl, hSymm, hPSD, hnotUnit⟩

/-- Cycling witness for `blockExchangeStep` on `Fin 2`: for the symmetric non-P-matrix
`M = Matrix.of ![![1, 2], ![2, 1]]` and `q = ![1, 1]`, `blockExchangeStep` oscillates in a 2-cycle
`{0} ↔ {1}`. -/
theorem exists_blockExchangeStep_cycle_fin2 :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ),
      M = Matrix.of ![![1, 2], ![2, 1]] ∧ q = ![1, 1] ∧ ¬ M.IsPMatrix ∧
        blockExchangeStep M q {0} = {1} ∧ blockExchangeStep M q {1} = {0} := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 1]]
  let q : Fin 2 → ℝ := ![1, 1]
  have hnotP : ¬ M.IsPMatrix := fun hP ↦ by
    have hdet := hP.det_pos; rw [det_fin_two] at hdet; norm_num [M] at hdet
  have hu : ∀ i : Fin 2, IsUnit (basicPrincipalSubmatrix M {i}) := fun i ↦ by
    rw [isUnit_iff_isUnit_det, basicPrincipalSubmatrix_def, ← principalMinor_def,
      principalMinor_singleton]
    fin_cases i <;> norm_num [M]
  have hz0 : basicComplementZ M q {0} = ![-1, 0] := (eq_basicComplementZ_of_spec (hu 0)
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢; simp [M, q, mulVec, dotProduct])).symm
  have hz1 : basicComplementZ M q {1} = ![0, -1] := (eq_basicComplementZ_of_spec (hu 1)
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢; simp [M, q, mulVec, dotProduct])).symm
  have hb0 : blockExchangeStep M q {0} = {1} := by
    ext i; rw [mem_blockExchangeStep, basicComplementW_apply, hz0]; fin_cases i <;> simp [M, q]
  have hb1 : blockExchangeStep M q {1} = {0} := by
    ext i; rw [mem_blockExchangeStep, basicComplementW_apply, hz1]; fin_cases i <;> simp [M, q]
  exact ⟨M, q, rfl, rfl, hnotP, hb0, hb1⟩

end Witnesses

end PaperLib.Complementarity
