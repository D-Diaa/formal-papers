module

public import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
public import PaperLib.Analysis.TorusSobolev.SplitBracketConv

/-!
# Time-Toeplitz Operators, Off-Diagonal Sobolev Norms, and Frequency Cutoffs

Develops the Fourier matrix representation (`fourierMatrixCoeff`), the time-Toeplitz predicate
(`IsTimeToeplitz`), the off-diagonal decay profile and Sobolev norm (`offDiagProfile`,
`HasOffDiagBound`, `offDiagNorm`), off-diagonal interpolation (`offDiagNorm_interp_le`),
diagonal-shift projectors (`diagShiftCLM`), and constant-1 off-diagonal frequency cutoffs
(`toeplitzTrunc`, `toeplitzTruncPerp`) on product tori `UnitAddTorus (ι₁ ⊕ ι₂)`.

## Main declarations

* `UnitAddTorus.fourierMatrixCoeff`, `UnitAddTorus.toeplitzKernel`,
  `UnitAddTorus.IsTimeToeplitz`, `UnitAddTorus.mFourierCoeff_apply_eq_tsum`,
  `UnitAddTorus.fourierMatrixCoeff_comp`, `UnitAddTorus.IsTimeToeplitz.comp`.
* `UnitAddTorus.offDiagProfile`, `UnitAddTorus.HasOffDiagBound`, `UnitAddTorus.offDiagNorm`,
  `UnitAddTorus.offDiagNorm_interp_le`.
* `UnitAddTorus.splitBall`, `UnitAddTorus.diagShiftCLM`, `UnitAddTorus.toeplitzTruncCLM`,
  `UnitAddTorus.toeplitzTrunc`, `UnitAddTorus.toeplitzTruncPerpCLM`,
  `UnitAddTorus.toeplitzTruncPerp`, `UnitAddTorus.offDiagNorm_toeplitzTrunc_le`,
  `UnitAddTorus.offDiagNorm_toeplitzTruncPerp_le`.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace UnitAddTorus

open FracSobolev

/-! ### 1. Fourier Matrix Representation, Time-Toeplitz Predicate & Action Expansion -/

section MatrixRep

private def sumElimEquiv (ι₁ ι₂ : Type*) : (ι₁ → ℤ) × (ι₂ → ℤ) ≃ (ι₁ ⊕ ι₂ → ℤ) where
  toFun p := Sum.elim p.1 p.2
  invFun k := (fun i ↦ k (Sum.inl i), fun j ↦ k (Sum.inr j))
  left_inv _ := by ext <;> rfl
  right_inv k := by ext x; cases x <;> rfl

@[simp] private theorem sumElimEquiv_apply {ι₁ ι₂ : Type*} (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    sumElimEquiv ι₁ ι₂ p = Sum.elim p.1 p.2 := by rfl

@[simp] private theorem sumElimEquiv_symm_apply {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) :
    (sumElimEquiv ι₁ ι₂).symm k = (fun i ↦ k (Sum.inl i), fun j ↦ k (Sum.inr j)) := by rfl

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- Fourier matrix entry `A_{l₀, j₀}^{l, j}` of a bounded linear operator `A` on
`FracSobolev (ι₁ ⊕ ι₂) r₀`. -/
def fourierMatrixCoeff (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) : ℂ :=
  mFourierCoeff (A (singleMode r₀ (Sum.elim l₀ j₀) 1)).val (Sum.elim l j)

theorem fourierMatrixCoeff_def (r₀ : ℝ) (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    (fourierMatrixCoeff (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) · l₀ l j₀ j) =
      fun A ↦ mFourierCoeff (A (singleMode r₀ (Sum.elim l₀ j₀) 1)).val (Sum.elim l j) := by
  rfl

@[grind =]
theorem fourierMatrixCoeff_apply (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff A l₀ l j₀ j =
      mFourierCoeff (A (singleMode r₀ (Sum.elim l₀ j₀) 1)).val (Sum.elim l j) := by rfl

/-- Continuous `ℂ`-linear functional extracting the Fourier matrix entry `(l₀, j₀) ↦ (l, j)`. -/
def fourierMatrixCoeffCLM (r₀ : ℝ) (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) →L[ℂ] ℂ :=
  (mFourierCoeffCLM (Sum.elim l j)).comp
    (ContinuousLinearMap.apply ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀) (singleMode r₀ (Sum.elim l₀ j₀) 1))

@[simp, grind =]
theorem fourierMatrixCoeffCLM_apply
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeffCLM r₀ l₀ l j₀ j A = fourierMatrixCoeff A l₀ l j₀ j := by
  simp only [fourierMatrixCoeffCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, mFourierCoeffCLM_apply, fourierMatrixCoeff_apply]

theorem fourierMatrixCoeffCLM_def (r₀ : ℝ) (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    (fourierMatrixCoeffCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ l₀ l j₀ j :
      (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) → ℂ) =
      fun A ↦ fourierMatrixCoeff A l₀ l j₀ j :=
  funext fun A ↦ fourierMatrixCoeffCLM_apply A l₀ l j₀ j

theorem fourierMatrixCoeff_zero (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
      l₀ l j₀ j = 0 := by simp only [← fourierMatrixCoeffCLM_apply, map_zero]

theorem fourierMatrixCoeff_add (A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (A + B) l₀ l j₀ j =
      fourierMatrixCoeff A l₀ l j₀ j + fourierMatrixCoeff B l₀ l j₀ j := by
  simp only [← fourierMatrixCoeffCLM_apply, map_add]

theorem fourierMatrixCoeff_neg (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (-A) l₀ l j₀ j = -fourierMatrixCoeff A l₀ l j₀ j := by
  simp only [← fourierMatrixCoeffCLM_apply, map_neg]

theorem fourierMatrixCoeff_sub (A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (A - B) l₀ l j₀ j =
      fourierMatrixCoeff A l₀ l j₀ j - fourierMatrixCoeff B l₀ l j₀ j := by
  simp only [← fourierMatrixCoeffCLM_apply, map_sub]

theorem fourierMatrixCoeff_smul (c : ℂ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (c • A) l₀ l j₀ j = c * fourierMatrixCoeff A l₀ l j₀ j := by
  simp only [← fourierMatrixCoeffCLM_apply, map_smul, smul_eq_mul]

theorem fourierMatrixCoeff_smul_real (c : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (c • A) l₀ l j₀ j = (c : ℂ) * fourierMatrixCoeff A l₀ l j₀ j := by
  simpa using fourierMatrixCoeff_smul (c : ℂ) A l₀ l j₀ j

theorem fourierMatrixCoeff_id (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) l₀ l j₀ j =
      if l = l₀ ∧ j = j₀ then 1 else 0 := by
  rw [fourierMatrixCoeff_apply, ContinuousLinearMap.id_apply, mFourierCoeff_singleMode]
  have hiff : Sum.elim l j = Sum.elim l₀ j₀ ↔ l = l₀ ∧ j = j₀ :=
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  simp [hiff]

theorem norm_fourierMatrixCoeff_le
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    ‖fourierMatrixCoeff A l₀ l j₀ j‖ ≤ torusBracketSq (Sum.elim l j) ^ (-(r₀ / 2)) * ‖A‖ *
      torusBracketSq (Sum.elim l₀ j₀) ^ (r₀ / 2) := by
  rw [fourierMatrixCoeff_apply]
  refine (norm_mFourierCoeff_le _ _).trans ?_
  have hA := A.le_opNorm (singleMode r₀ (Sum.elim l₀ j₀) 1)
  rw [norm_singleMode, norm_one, mul_one] at hA
  exact (mul_le_mul_of_nonneg_left hA (torusBracketSq_rpow_nonneg _ _)).trans_eq (by ring)

/-- Reduced Toeplitz kernel `A_{0, j₀}^{l, j}` associated with `A`. -/
def toeplitzKernel (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) : ℂ :=
  fourierMatrixCoeff A 0 l j₀ j

theorem toeplitzKernel_def (r₀ : ℝ) (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    (toeplitzKernel (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) · l j₀ j) =
      fun A ↦ fourierMatrixCoeff A 0 l j₀ j := by rfl

@[simp, grind =]
theorem toeplitzKernel_apply (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    toeplitzKernel A l j₀ j = fourierMatrixCoeff A 0 l j₀ j := by rfl

theorem toeplitzKernel_zero (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    toeplitzKernel (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) l j₀ j = 0 :=
  fourierMatrixCoeff_zero 0 l j₀ j

theorem toeplitzKernel_add (A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    toeplitzKernel (A + B) l j₀ j = toeplitzKernel A l j₀ j + toeplitzKernel B l j₀ j :=
  fourierMatrixCoeff_add A B 0 l j₀ j

theorem toeplitzKernel_neg (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    toeplitzKernel (-A) l j₀ j = -toeplitzKernel A l j₀ j :=
  fourierMatrixCoeff_neg A 0 l j₀ j

theorem toeplitzKernel_sub (A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    toeplitzKernel (A - B) l j₀ j = toeplitzKernel A l j₀ j - toeplitzKernel B l j₀ j :=
  fourierMatrixCoeff_sub A B 0 l j₀ j

theorem toeplitzKernel_smul (c : ℂ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    toeplitzKernel (c • A) l j₀ j = c * toeplitzKernel A l j₀ j :=
  fourierMatrixCoeff_smul c A 0 l j₀ j

theorem toeplitzKernel_smul_real (c : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    toeplitzKernel (c • A) l j₀ j = (c : ℂ) * toeplitzKernel A l j₀ j :=
  fourierMatrixCoeff_smul_real c A 0 l j₀ j

/-- Time-Toeplitz predicate: the Fourier matrix entry `A_{l₀, j₀}^{l, j}` depends on `l, l₀`
only through the difference `l - l₀`. -/
def IsTimeToeplitz (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) : Prop :=
  ∀ l l₀ j j₀, fourierMatrixCoeff A l₀ l j₀ j = fourierMatrixCoeff A 0 (l - l₀) j₀ j

theorem isTimeToeplitz_def (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsTimeToeplitz A ↔
      ∀ l l₀ j j₀, fourierMatrixCoeff A l₀ l j₀ j = fourierMatrixCoeff A 0 (l - l₀) j₀ j :=
  Iff.rfl

@[simp, grind =]
theorem isTimeToeplitz_iff (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    IsTimeToeplitz A ↔
      ∀ l l₀ j j₀, fourierMatrixCoeff A l₀ l j₀ j = fourierMatrixCoeff A 0 (l - l₀) j₀ j :=
  Iff.rfl

theorem IsTimeToeplitz.fourierMatrixCoeff_eq
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A)
    (l l₀ : ι₁ → ℤ) (j j₀ : ι₂ → ℤ) :
    fourierMatrixCoeff A l₀ l j₀ j = toeplitzKernel A (l - l₀) j₀ j := hA l l₀ j j₀

theorem isTimeToeplitz_zero :
    IsTimeToeplitz (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :=
  fun _ _ _ _ ↦ by simp only [fourierMatrixCoeff_zero]

theorem isTimeToeplitz_id :
    IsTimeToeplitz (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) :=
  fun l l₀ j j₀ ↦ by simp only [fourierMatrixCoeff_id, sub_eq_zero]

theorem IsTimeToeplitz.add {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsTimeToeplitz A) (hB : IsTimeToeplitz B) : IsTimeToeplitz (A + B) :=
  fun l l₀ j j₀ ↦ by simp only [fourierMatrixCoeff_add, hA l l₀ j j₀, hB l l₀ j j₀]

theorem IsTimeToeplitz.neg {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsTimeToeplitz A) : IsTimeToeplitz (-A) :=
  fun l l₀ j j₀ ↦ by simp only [fourierMatrixCoeff_neg, hA l l₀ j j₀]

theorem IsTimeToeplitz.sub {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : IsTimeToeplitz A) (hB : IsTimeToeplitz B) : IsTimeToeplitz (A - B) :=
  fun l l₀ j j₀ ↦ by simp only [fourierMatrixCoeff_sub, hA l l₀ j j₀, hB l l₀ j j₀]

theorem IsTimeToeplitz.smul (c : ℂ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A) :
    IsTimeToeplitz (c • A) :=
  fun l l₀ j j₀ ↦ by simp only [fourierMatrixCoeff_smul, hA l l₀ j j₀]

theorem IsTimeToeplitz.smul_real (c : ℝ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A) :
    IsTimeToeplitz (c • A) :=
  fun l l₀ j j₀ ↦ by simp only [fourierMatrixCoeff_smul_real, hA l l₀ j j₀]

theorem isClosed_isTimeToeplitz : IsClosed
    { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ | IsTimeToeplitz A } := by
  have heq : { A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ | IsTimeToeplitz A } =
      ⋂ l, ⋂ l₀, ⋂ j, ⋂ j₀, { A | fourierMatrixCoeffCLM r₀ l₀ l j₀ j A =
        fourierMatrixCoeffCLM r₀ 0 (l - l₀) j₀ j A } := by ext; simp
  rw [heq]
  exact isClosed_iInter fun l ↦ isClosed_iInter fun l₀ ↦ isClosed_iInter fun j ↦
    isClosed_iInter fun j₀ ↦ isClosed_eq (fourierMatrixCoeffCLM r₀ l₀ l j₀ j).continuous
      (fourierMatrixCoeffCLM r₀ 0 (l - l₀) j₀ j).continuous

private theorem freqTrunc_eq_sum_singleMode {s : ℝ} (S : Finset (ι₁ ⊕ ι₂ → ℤ))
    (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    freqTrunc S u = ∑ k ∈ S, mFourierCoeff u.val k • singleMode s k 1 := by
  classical
  refine FracSobolev.eq_of_mFourierCoeff_eq fun n ↦ ?_
  rw [mFourierCoeff_freqTrunc]
  conv_rhs => rw [← mFourierCoeffCLM_apply, map_sum]
  simp only [map_smul, mFourierCoeffCLM_apply, smul_eq_mul, mFourierCoeff_singleMode]
  by_cases hn : n ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, Finset.sum_eq_single n]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hmem; exact absurd hn hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact (Finset.sum_eq_zero fun k hk ↦ by
      have hne : n ≠ k := fun h ↦ hn (h ▸ hk); simp [hne]).symm

/-- Series expansion of `mFourierCoeff (A u).val (Sum.elim l j)` over the Fourier matrix
entries of `A`. -/
theorem hasSum_fourierMatrixCoeff_mul_mFourierCoeff
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) r₀) (l : ι₁ → ℤ) (j : ι₂ → ℤ) :
    HasSum (fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
        fourierMatrixCoeff A p.1 l p.2 j * mFourierCoeff u.val (Sum.elim p.1 p.2))
      (mFourierCoeff (A u).val (Sum.elim l j)) := by
  let L : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] ℂ := (mFourierCoeffCLM (Sum.elim l j)).comp A
  have ht := L.continuous.continuousAt.tendsto.comp (tendsto_freqTrunc u)
  let e := sumElimEquiv ι₁ ι₂
  have hemb : Tendsto (fun S : Finset ((ι₁ → ℤ) × (ι₂ → ℤ)) ↦ S.map e.toEmbedding) atTop atTop :=
    tendsto_atTop_atTop.2 fun T ↦ ⟨T.map e.symm.toEmbedding, fun S hS k hk ↦
      Finset.mem_map.2 ⟨e.symm k, hS (Finset.mem_map.2 ⟨k, hk, rfl⟩), e.apply_symm_apply k⟩⟩
  have hLu : L u = mFourierCoeff (A u).val (Sum.elim l j) := by
    simp only [L, ContinuousLinearMap.comp_apply, mFourierCoeffCLM_apply]
  refine (hLu ▸ ht.comp hemb).congr fun S ↦ ?_
  change mFourierCoeffCLM (Sum.elim l j) (A (freqTrunc (S.map e.toEmbedding) u)) = _
  rw [freqTrunc_eq_sum_singleMode, map_sum, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  simp only [mFourierCoeffCLM_apply, e, Equiv.coe_toEmbedding,
    sumElimEquiv_apply, fourierMatrixCoeff_apply]

/-- `tsum` expansion of `mFourierCoeff (A u).val (Sum.elim l j)` over the Fourier matrix
of `A`. -/
theorem mFourierCoeff_apply_eq_tsum
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) r₀) (l : ι₁ → ℤ) (j : ι₂ → ℤ) :
    mFourierCoeff (A u).val (Sum.elim l j) =
      ∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
        fourierMatrixCoeff A p.1 l p.2 j * mFourierCoeff u.val (Sum.elim p.1 p.2) :=
  (hasSum_fourierMatrixCoeff_mul_mFourierCoeff A u l j).tsum_eq.symm

/-- Matrix product `HasSum` identity for composition `A₁ ∘L A₂`. -/
theorem hasSum_fourierMatrixCoeff_comp
    (A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    HasSum (fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
        fourierMatrixCoeff A₁ p.1 l p.2 j * fourierMatrixCoeff A₂ l₀ p.1 j₀ p.2)
      (fourierMatrixCoeff (A₁.comp A₂) l₀ l j₀ j) := by
  simpa only [fourierMatrixCoeff_apply, ContinuousLinearMap.comp_apply] using
    hasSum_fourierMatrixCoeff_mul_mFourierCoeff A₁ (A₂ (singleMode r₀ (Sum.elim l₀ j₀) 1)) l j

/-- Matrix product formula for composition `A₁ ∘L A₂`. -/
theorem fourierMatrixCoeff_comp
    (A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (A₁.comp A₂) l₀ l j₀ j =
      ∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
        fourierMatrixCoeff A₁ p.1 l p.2 j * fourierMatrixCoeff A₂ l₀ p.1 j₀ p.2 :=
  (hasSum_fourierMatrixCoeff_comp A₁ A₂ l₀ l j₀ j).tsum_eq.symm

/-- Composition of two time-Toeplitz operators is time-Toeplitz. -/
theorem IsTimeToeplitz.comp
    {A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h₁ : IsTimeToeplitz A₁) (h₂ : IsTimeToeplitz A₂) : IsTimeToeplitz (A₁.comp A₂) := by
  intro l l₀ j j₀
  rw [fourierMatrixCoeff_comp, fourierMatrixCoeff_comp]
  let e : (ι₁ → ℤ) × (ι₂ → ℤ) ≃ (ι₁ → ℤ) × (ι₂ → ℤ) :=
    { toFun := fun p ↦ (p.1 + l₀, p.2), invFun := fun p ↦ (p.1 - l₀, p.2)
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 l₀) rfl
      right_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 l₀) rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have he : e p = (p.1 + l₀, p.2) := by rfl
  simp only [he, h₁.fourierMatrixCoeff_eq, h₂.fourierMatrixCoeff_eq, sub_zero,
    add_sub_cancel_right, show l - (p.1 + l₀) = l - l₀ - p.1 by abel]

end MatrixRep

/-! ### 2. Off-Diagonal Decay Profile, `HasOffDiagBound`, `offDiagNorm`, and Interpolation -/

section OffDiagNorm

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

private theorem rpow_le_max_mul_rpow_od {a b c₁ c₂ s : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (h1 : a ≤ c₁ * b) (h2 : b ≤ c₂ * a) (hb0 : 0 ≤ b) (ha0 : 0 ≤ a) :
    a ^ s ≤ max (c₁ ^ s) (c₂ ^ (-s)) * b ^ s := by
  rcases le_total 0 s with hs | hs
  · exact (Real.rpow_le_rpow ha0 h1 hs).trans ((Real.mul_rpow hc1.le hb0).symm ▸
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb0 s))
  · rcases eq_or_lt_of_le hb0 with rfl | hbpos
    · have ha' : a = 0 := le_antisymm (by simpa using h1) ha0
      subst ha'; by_cases hs0 : s = 0 <;> simp [hs0]
    · have hr := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hc2) hbpos)
        ((inv_mul_le_iff₀ hc2).2 h2) hs
      rw [Real.mul_rpow (inv_pos.2 hc2).le hb0, ← Real.rpow_neg_one, ← Real.rpow_mul hc2.le,
        neg_one_mul] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb0 s))

private theorem torusBracketSq_rpow_equiv (s : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
    torusBracketSq k ^ s ≤ max (3 ^ s) (C ^ (-2 * s)) * torusSplitBracket k ^ (2 * s) ∧
      torusSplitBracket k ^ (2 * s) ≤ max (C ^ (2 * s)) (3 ^ (-s)) * torusBracketSq k ^ s := by
  let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
  have hC : 1 ≤ C := le_max_left _ _
  have hsq : torusSplitBracket k ^ 2 ≤ C ^ 2 * torusBracketSq k := by
    have h := pow_le_pow_left₀ (torusSplitBracket_pos k).le
      (torusSplitBracket_le_mul_sqrt_torusBracketSq k) 2
    rwa [mul_pow, Real.sq_sqrt (torusBracketSq_pos k).le] at h
  have h1 := rpow_le_max_mul_rpow_od (by norm_num) (pow_pos (by linarith : 0 < C) 2)
    (torusBracketSq_le_three_mul_torusSplitBracket_sq k) hsq (sq_nonneg _)
    (torusBracketSq_pos k).le (s := s)
  have h2 := rpow_le_max_mul_rpow_od (pow_pos (by linarith : 0 < C) 2) (by norm_num)
    hsq (torusBracketSq_le_three_mul_torusSplitBracket_sq k) (torusBracketSq_pos k).le
    (sq_nonneg _) (s := s)
  have h2s (x : ℝ) (hx : 0 ≤ x) (t : ℝ) : (x ^ (2 : ℕ)) ^ t = x ^ (2 * t) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; simp
  rw [h2s _ (torusSplitBracket_pos k).le] at h1 h2
  rw [h2s _ (by linarith : 0 ≤ C)] at h1 h2
  rw [show (2 : ℝ) * -s = -2 * s by ring] at h1
  exact ⟨h1, h2⟩

private theorem torusBracketSq_rpow_ratio_le (r : ℝ) (k₀ k₁ : ι₁ ⊕ ι₂ → ℤ) :
    let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
    torusBracketSq k₁ ^ (-(r / 2)) * torusBracketSq k₀ ^ (r / 2) ≤
      (2 * C * Real.sqrt 3) ^ |r| * torusSplitBracket (k₁ - k₀) ^ |r| := by
  have hnonneg : ∀ {t : ℝ} (_ : 0 ≤ t) (a b : ι₁ ⊕ ι₂ → ℤ),
      let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
      torusBracketSq b ^ (-(t / 2)) * torusBracketSq a ^ (t / 2) ≤
        (2 * C * Real.sqrt 3) ^ t * torusSplitBracket (b - a) ^ t := by
    intro t ht a b C
    have hC : 1 ≤ C := le_max_left _ _
    have h1 := (torusBracketSq_rpow_equiv (-t) b).1
    have h2 := (torusBracketSq_rpow_equiv t a).1
    have hmx1 : max ((3 : ℝ) ^ (-t)) (C ^ (-2 * -t)) ≤ C ^ (2 * t) :=
      max_le ((Real.rpow_le_rpow_of_nonpos zero_lt_one (by norm_num : (1 : ℝ) ≤ 3)
        (neg_nonpos.2 ht)).trans ((Real.one_rpow (-t)).le.trans
          (Real.one_le_rpow hC (by linarith))))
        (le_of_eq (congrArg (C ^ ·) (by ring)))
    have h3eq : (3 : ℝ) ^ t = Real.sqrt 3 ^ (2 * t) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), show (1 / 2 : ℝ) * (2 * t) = t by ring]
    have hmx2 : max ((3 : ℝ) ^ t) (C ^ (-2 * t)) ≤ Real.sqrt 3 ^ (2 * t) :=
      max_le h3eq.le ((Real.rpow_le_rpow_of_nonpos zero_lt_one hC (by linarith)).trans
        ((Real.one_rpow (-2 * t)).le.trans
          (Real.one_le_rpow (Real.one_le_sqrt.2 (by norm_num)) (by linarith))))
    have hba : torusSplitBracket a ≤ 2 * torusSplitBracket (b - a) * torusSplitBracket b := by
      have ha1 := one_le_torusSplitBracket a
      have hb1 := one_le_torusSplitBracket b
      have hd1 := one_le_torusSplitBracket (b - a)
      have htri : torusSplitBracket a ≤ torusSplitBracket b + torusSplitBracket (b - a) := by
        calc torusSplitBracket a = torusSplitBracket (b + (-(b - a))) := by congr 1; abel
          _ ≤ _ := (torusSplitBracket_add_le _ _).trans_eq (by rw [torusSplitBracket_neg])
      nlinarith
    have hpow : torusSplitBracket a ^ (2 * t) ≤
        2 ^ (2 * t) * torusSplitBracket (b - a) ^ (2 * t) * torusSplitBracket b ^ (2 * t) := by
      have hle := Real.rpow_le_rpow (z := 2 * t) (torusSplitBracket_pos a).le hba (by linarith)
      rwa [Real.mul_rpow (mul_nonneg zero_le_two (torusSplitBracket_pos _).le)
        (torusSplitBracket_pos b).le, Real.mul_rpow zero_le_two
        (torusSplitBracket_pos _).le] at hle
    have hsq_le : (torusBracketSq b ^ (-(t / 2)) * torusBracketSq a ^ (t / 2)) ^ 2 ≤
        ((2 * C * Real.sqrt 3) ^ t * torusSplitBracket (b - a) ^ t) ^ 2 := by
      have hs1 : (torusBracketSq b ^ (-(t / 2)) * torusBracketSq a ^ (t / 2)) ^ 2 =
          torusBracketSq b ^ (-t) * torusBracketSq a ^ t := by
        rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (torusBracketSq_pos b).le,
          ← Real.rpow_mul (torusBracketSq_pos a).le, show -(t / 2) * 2 = -t by ring,
          show t / 2 * 2 = t by ring]
      have hs2 : ((2 * C * Real.sqrt 3) ^ t * torusSplitBracket (b - a) ^ t) ^ 2 =
          C ^ (2 * t) * Real.sqrt 3 ^ (2 * t) * 2 ^ (2 * t) *
            torusSplitBracket (b - a) ^ (2 * t) := by
        rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (torusSplitBracket_pos _).le, mul_comm t 2,
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
          Real.mul_rpow zero_le_two (by linarith)]
        ring
      have hprod := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right hmx1
        (torusSplitBracket_rpow_nonneg _ _))) (h2.trans (mul_le_mul_of_nonneg_right hmx2
        (torusSplitBracket_rpow_nonneg _ _))) (torusBracketSq_rpow_nonneg _ _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (torusSplitBracket_rpow_nonneg _ _))
      rw [show (2 : ℝ) * -t = -2 * t by ring] at hprod
      have hcanc : torusSplitBracket b ^ (-2 * t) * torusSplitBracket b ^ (2 * t) = 1 := by
        rw [← torusSplitBracket_rpow_add, show -2 * t + 2 * t = 0 by ring, Real.rpow_zero]
      rw [hs1, hs2]
      calc torusBracketSq b ^ (-t) * torusBracketSq a ^ t
          ≤ (C ^ (2 * t) * torusSplitBracket b ^ (-2 * t)) *
              (Real.sqrt 3 ^ (2 * t) * torusSplitBracket a ^ (2 * t)) := hprod
        _ ≤ (C ^ (2 * t) * torusSplitBracket b ^ (-2 * t)) * (Real.sqrt 3 ^ (2 * t) *
              (2 ^ (2 * t) * torusSplitBracket (b - a) ^ (2 * t) *
                torusSplitBracket b ^ (2 * t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
              (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
              (mul_nonneg (Real.rpow_nonneg (by positivity) _) (torusSplitBracket_rpow_nonneg _ _))
        _ = C ^ (2 * t) * Real.sqrt 3 ^ (2 * t) * 2 ^ (2 * t) *
              torusSplitBracket (b - a) ^ (2 * t) *
              (torusSplitBracket b ^ (-2 * t) * torusSplitBracket b ^ (2 * t)) := by ring
        _ = _ := by rw [hcanc, mul_one]
    exact le_of_sq_le_sq hsq_le
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (torusSplitBracket_rpow_nonneg _ _))
  rcases le_total 0 r with hr | hr
  · simpa only [abs_of_nonneg hr] using hnonneg hr k₀ k₁
  · have h := hnonneg (neg_nonneg.2 hr) k₁ k₀
    have hneg : torusSplitBracket (k₀ - k₁) = torusSplitBracket (k₁ - k₀) := by
      rw [← torusSplitBracket_neg (k₁ - k₀), neg_sub]
    rw [hneg, show -(-r / 2) = r / 2 by ring, show -r / 2 = -(r / 2) by ring,
      mul_comm (torusBracketSq k₀ ^ _)] at h
    simpa only [abs_of_nonpos hr] using h

/-- Off-diagonal decay profile `⨆ j₀, ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖` of `A`. -/
def offDiagProfile (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) : ℝ :=
  ⨆ j₀ : ι₂ → ℤ, ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖

theorem offDiagProfile_def (r₀ : ℝ) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    (offDiagProfile (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) · p) =
      fun A ↦ ⨆ j₀ : ι₂ → ℤ, ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖ := by rfl

@[simp, grind =]
theorem offDiagProfile_apply (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile A p = ⨆ j₀ : ι₂ → ℤ, ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖ := by rfl

theorem bddAbove_norm_toeplitzKernel
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖) := by
  let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
  refine ⟨(2 * C * Real.sqrt 3) ^ |r₀| * torusSplitBracket (Sum.elim p.1 p.2) ^ |r₀| * ‖A‖, ?_⟩
  rintro _ ⟨j₀, rfl⟩
  dsimp only
  rw [toeplitzKernel_apply]
  refine (norm_fourierMatrixCoeff_le A 0 p.1 j₀ (j₀ + p.2)).trans ?_
  have hsub : Sum.elim p.1 (j₀ + p.2) - Sum.elim (0 : ι₁ → ℤ) j₀ = Sum.elim p.1 p.2 := by
    ext x; cases x <;> simp
  have hr := torusBracketSq_rpow_ratio_le r₀ (Sum.elim (0 : ι₁ → ℤ) j₀) (Sum.elim p.1 (j₀ + p.2))
  rw [hsub] at hr
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg A)).trans_eq' (by ring)

theorem offDiagProfile_nonneg (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) : 0 ≤ offDiagProfile A p :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem norm_toeplitzKernel_le_offDiagProfile
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ m : ι₂ → ℤ) :
    ‖toeplitzKernel A l j₀ (j₀ + m)‖ ≤ offDiagProfile A (l, m) :=
  le_ciSup (bddAbove_norm_toeplitzKernel A (l, m)) j₀

theorem norm_toeplitzKernel_sub_le_offDiagProfile
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    ‖toeplitzKernel A l j₀ j‖ ≤ offDiagProfile A (l, j - j₀) := by
  simpa only [add_sub_cancel] using norm_toeplitzKernel_le_offDiagProfile A l j₀ (j - j₀)

theorem offDiagProfile_zero (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) p = 0 := by
  simp only [offDiagProfile_apply, toeplitzKernel_zero, norm_zero, ciSup_const]

theorem offDiagProfile_id (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) p =
      if p = 0 then 1 else 0 := by
  rw [offDiagProfile_apply]
  by_cases hp : p = 0
  · subst hp
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, toeplitzKernel_apply,
      fourierMatrixCoeff_id, and_self, ↓reduceIte, norm_one, ciSup_const]
  · have hzero (j₀ : ι₂ → ℤ) :
        ‖toeplitzKernel (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) p.1 j₀ (j₀ + p.2)‖ =
          0 := by
      rw [toeplitzKernel_apply, fourierMatrixCoeff_id]
      have hne : ¬(p.1 = 0 ∧ j₀ + p.2 = j₀) := by
        rintro ⟨h1, h2⟩; apply hp; ext i
        · exact congrFun h1 i
        · exact add_left_cancel (by simpa using congrFun h2 i : j₀ i + p.2 i = j₀ i + 0)
      simp only [hne, ↓reduceIte, norm_zero]
    simp only [hp, ↓reduceIte, hzero, ciSup_const]

theorem offDiagProfile_neg (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) : offDiagProfile (-A) p = offDiagProfile A p := by
  simp only [offDiagProfile_apply, toeplitzKernel_neg, norm_neg]

theorem offDiagProfile_smul (c : ℂ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) : offDiagProfile (c • A) p = ‖c‖ * offDiagProfile A p := by
  simp only [offDiagProfile_apply, toeplitzKernel_smul, norm_mul,
    Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem offDiagProfile_smul_real (c : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (c • A) p = |c| * offDiagProfile A p := by
  simpa using offDiagProfile_smul (c : ℂ) A p

theorem offDiagProfile_add_le (A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (A + B) p ≤ offDiagProfile A p + offDiagProfile B p := by
  refine ciSup_le fun j₀ ↦ ?_
  rw [toeplitzKernel_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_toeplitzKernel_le_offDiagProfile A p.1 j₀ p.2)
    (norm_toeplitzKernel_le_offDiagProfile B p.1 j₀ p.2))

theorem offDiagProfile_sub_le (A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (A - B) p ≤ offDiagProfile A p + offDiagProfile B p := by
  rw [sub_eq_add_neg]; exact (offDiagProfile_add_le A (-B) p).trans_eq (by rw [offDiagProfile_neg])

/-- Predicate `HasOffDiagBound s A`: `A` has finite `s`-weighted off-diagonal Sobolev norm. -/
def HasOffDiagBound (s : ℝ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) : Prop :=
  (∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖)) ∧
    Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2

theorem hasOffDiagBound_def (s : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    HasOffDiagBound s A ↔
      (∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
          BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖)) ∧
        Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
          torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2 := Iff.rfl

@[simp, grind =]
theorem hasOffDiagBound_iff (s : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    HasOffDiagBound s A ↔
      (∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
          BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖toeplitzKernel A p.1 j₀ (j₀ + p.2)‖)) ∧
        Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
          torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2 := Iff.rfl

theorem hasOffDiagBound_iff_summable (s : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    HasOffDiagBound s A ↔ Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨bddAbove_norm_toeplitzKernel A, h⟩⟩

theorem HasOffDiagBound.of_summable {s : ℝ}
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2) :
    HasOffDiagBound s A := (hasOffDiagBound_iff_summable s A).2 h

theorem HasOffDiagBound.summable {s : ℝ}
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (h : HasOffDiagBound s A) :
    Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2 := h.2

/-- **Off-diagonal operator norm** `‖A‖_{O-d, s}` of `A`. -/
def offDiagNorm (s : ℝ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) : ℝ :=
  Real.sqrt (∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
    torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2)

theorem offDiagNorm_def (s : ℝ) (r₀ : ℝ) :
    (offDiagNorm (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) s) = fun A ↦ Real.sqrt (∑' p,
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2) := by rfl

@[simp, grind =]
theorem offDiagNorm_apply (s : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    offDiagNorm s A = Real.sqrt (∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2) := by rfl

theorem offDiagNorm_sq (s : ℝ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    offDiagNorm s A ^ 2 = ∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))

theorem offDiagNorm_nonneg (s : ℝ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    0 ≤ offDiagNorm s A := Real.sqrt_nonneg _

theorem hasOffDiagBound_zero_op (s : ℝ) :
    HasOffDiagBound s (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :=
  HasOffDiagBound.of_summable (summable_zero.congr fun _ ↦ by
    simp only [offDiagProfile_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero])

theorem offDiagNorm_zero_op (s : ℝ) :
    offDiagNorm s (0 : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) = 0 := by
  simp only [offDiagNorm_apply, offDiagProfile_zero, zero_pow two_ne_zero, mul_zero, tsum_zero,
    Real.sqrt_zero]

theorem hasOffDiagBound_id (s : ℝ) :
    HasOffDiagBound s (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) :=
  HasOffDiagBound.of_summable <|
    summable_of_ne_finset_zero (s := {(0 : (ι₁ → ℤ) × (ι₂ → ℤ))}) fun p hp ↦ by
      have hne : p ≠ 0 := by simpa using hp
      simp only [offDiagProfile_id, hne, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]

theorem offDiagNorm_id (s : ℝ) :
    offDiagNorm s (ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) = 1 := by
  rw [offDiagNorm_apply, tsum_eq_single (0 : (ι₁ → ℤ) × (ι₂ → ℤ))]
  · have hz : Sum.elim (0 : ι₁ → ℤ) (0 : ι₂ → ℤ) = 0 := by ext x; cases x <;> rfl
    simp only [Prod.fst_zero, Prod.snd_zero, hz, torusSplitBracket_zero, Real.one_rpow,
      offDiagProfile_id, ↓reduceIte, one_pow, mul_one, Real.sqrt_one]
  · intro p hp
    simp only [offDiagProfile_id, hp, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]

theorem HasOffDiagBound.neg {s : ℝ}
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    HasOffDiagBound s (-A) :=
  HasOffDiagBound.of_summable (hA.summable.congr fun _ ↦ by simp only [offDiagProfile_neg])

theorem offDiagNorm_neg (s : ℝ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    offDiagNorm s (-A) = offDiagNorm s A := by simp only [offDiagNorm_apply, offDiagProfile_neg]

theorem HasOffDiagBound.smul {s : ℝ} (c : ℂ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    HasOffDiagBound s (c • A) :=
  HasOffDiagBound.of_summable <|
    (hA.summable.mul_left (‖c‖ ^ 2)).congr fun _ ↦ by rw [offDiagProfile_smul, mul_pow]; ring

theorem offDiagNorm_smul (s : ℝ) (c : ℂ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    offDiagNorm s (c • A) = ‖c‖ * offDiagNorm s A := by
  rw [offDiagNorm_apply, offDiagNorm_apply, ← Real.sqrt_sq (norm_nonneg c),
    ← Real.sqrt_mul (sq_nonneg _), ← tsum_mul_left]
  exact congrArg Real.sqrt (tsum_congr fun _ ↦ by rw [offDiagProfile_smul, mul_pow]; ring)

theorem HasOffDiagBound.smul_real {s : ℝ} (c : ℝ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    HasOffDiagBound s (c • A) := by simpa using hA.smul (c : ℂ)

theorem offDiagNorm_smul_real (s : ℝ) (c : ℝ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    offDiagNorm s (c • A) = |c| * offDiagNorm s A := by simpa using offDiagNorm_smul s (c : ℂ) A

theorem HasOffDiagBound.add {s : ℝ} {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : HasOffDiagBound s A) (hB : HasOffDiagBound s B) : HasOffDiagBound s (A + B) :=
  HasOffDiagBound.of_summable <| Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
    (fun p ↦ by
      have h1 := pow_le_pow_left₀ (offDiagProfile_nonneg _ _) (offDiagProfile_add_le A B p) 2
      have hsq : offDiagProfile (A + B) p ^ 2 ≤
          2 * (offDiagProfile A p ^ 2 + offDiagProfile B p ^ 2) := by
        nlinarith [sq_nonneg (offDiagProfile A p - offDiagProfile B p)]
      exact (mul_le_mul_of_nonneg_left hsq (torusSplitBracket_rpow_nonneg _ _)).trans_eq (by ring))
    ((hA.summable.add hB.summable).mul_left 2)

theorem HasOffDiagBound.sub {s : ℝ} {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : HasOffDiagBound s A) (hB : HasOffDiagBound s B) : HasOffDiagBound s (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

private theorem sqrt_tsum_sq_add_le {κ : Type*} {a b c : κ → ℝ} (hc0 : ∀ k, 0 ≤ c k)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2)
    (hpt : ∀ k, c k ≤ a k + b k) :
    Real.sqrt (∑' k, c k ^ 2) ≤ Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (∑' k, b k ^ 2) := by
  have hfin (S : Finset κ) :
      ∑ k ∈ S, c k ^ 2 ≤ (Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (∑' k, b k ^ 2)) ^ 2 := by
    have hcs := (Real.sum_mul_le_sqrt_mul_sqrt S a b).trans (mul_le_mul
      (Real.sqrt_le_sqrt (ha.sum_le_tsum S fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_le_sqrt (hb.sum_le_tsum S fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc ∑ k ∈ S, c k ^ 2 ≤ ∑ k ∈ S, (a k + b k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hc0 k) (hpt k) 2
      _ = ∑ k ∈ S, a k ^ 2 + 2 * ∑ k ∈ S, a k * b k + ∑ k ∈ S, b k ^ 2 := by
          simp only [add_sq, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
      _ ≤ (∑' k, a k ^ 2) + 2 * (Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2)) +
            ∑' k, b k ^ 2 := by
          linarith [ha.sum_le_tsum S fun _ _ ↦ sq_nonneg _, hb.sum_le_tsum S fun _ _ ↦ sq_nonneg _]
      _ = _ := by
          rw [add_sq, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
            Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]; ring
  exact (Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin)).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem offDiagNorm_add_le {s : ℝ} {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : HasOffDiagBound s A) (hB : HasOffDiagBound s B) :
    offDiagNorm s (A + B) ≤ offDiagNorm s A + offDiagNorm s B := by
  let w (p : (ι₁ → ℤ) × (ι₂ → ℤ)) : ℝ := torusSplitBracket (Sum.elim p.1 p.2) ^ s
  have hw2 (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
      w p ^ 2 = torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) := by
    dsimp only [w]
    rw [← Real.rpow_two (torusSplitBracket _ ^ s), ← Real.rpow_mul (torusSplitBracket_pos _).le,
      mul_comm s 2]
  have hsq (X : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
      (fun p ↦ (w p * offDiagProfile X p) ^ 2) =
        fun p ↦ torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile X p ^ 2 :=
    funext fun p ↦ by rw [mul_pow, hw2]
  simp only [offDiagNorm_apply, ← hsq]
  exact sqrt_tsum_sq_add_le
    (fun p ↦ mul_nonneg (torusSplitBracket_rpow_nonneg s _) (offDiagProfile_nonneg _ p))
    ((hsq A).symm ▸ hA.summable) ((hsq B).symm ▸ hB.summable)
    fun p ↦ (mul_le_mul_of_nonneg_left (offDiagProfile_add_le A B p)
      (torusSplitBracket_rpow_nonneg s _)).trans_eq (mul_add _ _ _)

theorem offDiagNorm_sub_le {s : ℝ} {A B : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : HasOffDiagBound s A) (hB : HasOffDiagBound s B) :
    offDiagNorm s (A - B) ≤ offDiagNorm s A + offDiagNorm s B := by
  rw [sub_eq_add_neg]; exact (offDiagNorm_add_le hA hB.neg).trans_eq (by rw [offDiagNorm_neg])

theorem HasOffDiagBound.of_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s₂ A) :
    HasOffDiagBound s₁ A :=
  HasOffDiagBound.of_summable <| Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
    (fun _ ↦ mul_le_mul_of_nonneg_right (torusSplitBracket_rpow_le_rpow (by linarith) _)
      (sq_nonneg _)) hA.summable

theorem offDiagNorm_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s₂ A) :
    offDiagNorm s₁ A ≤ offDiagNorm s₂ A :=
  Real.sqrt_le_sqrt ((hA.of_le h).summable.tsum_le_tsum (fun _ ↦ mul_le_mul_of_nonneg_right
    (torusSplitBracket_rpow_le_rpow (by linarith) _) (sq_nonneg _)) hA.summable)

theorem eq_zero_of_isTimeToeplitz_of_offDiagNorm_eq_zero {s : ℝ}
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (h0 : offDiagNorm s A = 0) : A = 0 := by
  have hsq : ∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2 = 0 := by
    rw [← offDiagNorm_sq, h0, sq, zero_mul]
  have hterm (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * offDiagProfile A p ^ 2 = 0 :=
    le_antisymm ((hA.summable.le_tsum p fun _ _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _)
      (sq_nonneg _)).trans_eq hsq) (mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
  have hk0 (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) : toeplitzKernel A l j₀ j = 0 := by
    rcases mul_eq_zero.1 (hterm (l, j - j₀)) with hw | hpr
    · exact absurd hw (torusSplitBracket_rpow_pos _ _).ne'
    · exact norm_le_zero_iff.1 ((norm_toeplitzKernel_sub_le_offDiagProfile A l j₀ j).trans_eq
        (sq_eq_zero_iff.1 hpr))
  refine ContinuousLinearMap.ext fun u ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [show k = Sum.elim (fun i ↦ k (Sum.inl i)) (fun j ↦ k (Sum.inr j)) from
    by ext x; cases x <;> rfl]
  rw [mFourierCoeff_apply_eq_tsum, zero_apply, ← mFourierCoeffCLM_apply, map_zero]
  exact (tsum_congr fun p ↦ by rw [hAtt.fourierMatrixCoeff_eq, hk0, zero_mul]).trans tsum_zero

/-- **Off-diagonal Sobolev interpolation inequality**. -/
theorem offDiagNorm_interp_le {s₁ s₂ s₃ θ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs₃ : s₃ = θ * s₁ + (1 - θ) * s₂)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s₂ A) :
    offDiagNorm s₃ A ≤ offDiagNorm s₁ A ^ θ * offDiagNorm s₂ A ^ (1 - θ) := by
  have h1 := hA.of_le hs₁₂
  rw [offDiagNorm_apply, offDiagNorm_apply, offDiagNorm_apply]
  have hcore := tsum_rpow_interp_le
    (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
    (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
    (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
    h1.summable hA.summable hθ0 hθ1 fun p ↦ by
      let w := torusSplitBracket (Sum.elim p.1 p.2)
      let c := offDiagProfile A p
      have hW : w ^ (2 * s₃) = w ^ (2 * s₁ * θ) * w ^ (2 * s₂ * (1 - θ)) := by
        rw [← Real.rpow_add (torusSplitBracket_pos _), hs₃]; congr 1; ring
      have hC : c ^ 2 = (c ^ 2) ^ θ * (c ^ 2) ^ (1 - θ) := by
        rw [← Real.rpow_add' (sq_nonneg c) (by norm_num : θ + (1 - θ) ≠ 0),
          add_sub_cancel, Real.rpow_one]
      have hcalc : w ^ (2 * s₃) * c ^ 2 =
          (w ^ (2 * s₁) * c ^ 2) ^ θ * (w ^ (2 * s₂) * c ^ 2) ^ (1 - θ) := by
        calc w ^ (2 * s₃) * c ^ 2
            = (w ^ (2 * s₁ * θ) * w ^ (2 * s₂ * (1 - θ))) *
                ((c ^ 2) ^ θ * (c ^ 2) ^ (1 - θ)) := by nth_rw 1 [hW, hC]
          _ = (w ^ (2 * s₁) * c ^ 2) ^ θ * (w ^ (2 * s₂) * c ^ 2) ^ (1 - θ) := by
              rw [Real.mul_rpow (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg c),
                Real.mul_rpow (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg c),
                ← Real.rpow_mul (torusSplitBracket_pos _).le,
                ← Real.rpow_mul (torusSplitBracket_pos _).le]; ring
      dsimp only [w, c] at hcalc
      exact hcalc.le
  have hA0 : 0 ≤ ∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s₁) * offDiagProfile A p ^ 2 :=
    tsum_nonneg fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _)
  have hB0 : 0 ≤ ∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s₂) * offDiagProfile A p ^ 2 :=
    tsum_nonneg fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hcore
  rwa [Real.sqrt_eq_rpow (_ ^ θ * _ ^ (1 - θ)), Real.mul_rpow (Real.rpow_nonneg hA0 _)
    (Real.rpow_nonneg hB0 _), ← Real.rpow_mul hA0, ← Real.rpow_mul hB0, mul_comm θ _,
    mul_comm (1 - θ) _, Real.rpow_mul hA0, Real.rpow_mul hB0, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at hsqrt

end OffDiagNorm

/-! ### 3. Frequency Cutoffs and Constant-1 Projector Bounds -/

section Cutoffs

private def fstZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) : ι₁ → ℤ := fun i ↦ k (Sum.inl i)

private def sndZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) : ι₂ → ℤ := fun j ↦ k (Sum.inr j)

private theorem sumElim_fstZ_sndZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) :
    Sum.elim (fstZ k) (sndZ k) = k := by ext x; cases x <;> rfl

private theorem sumElim_sub_fstZ_sndZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    Sum.elim (fstZ k - p.1) (sndZ k - p.2) = k - Sum.elim p.1 p.2 := by ext x; cases x <;> rfl

/-- Finite index ball `{p | torusSplitBracket (Sum.elim p.1 p.2) ≤ N}` for off-diagonal shifts. -/
def splitBall (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (N : ℕ) :
    Finset ((ι₁ → ℤ) × (ι₂ → ℤ)) :=
  let _ := Classical.decEq ι₁
  let _ := Classical.decEq ι₂
  let b1 := Fintype.piFinset fun _ : ι₁ ↦ Finset.Icc (-(N : ℤ)) N
  let b2 := Fintype.piFinset fun _ : ι₂ ↦ Finset.Icc (-(N : ℤ)) N
  @Finset.filter _ (fun p ↦ torusSplitBracket (Sum.elim p.1 p.2) ≤ N)
    (fun _ ↦ Classical.propDecidable _) (b1 ×ˢ b2)

theorem splitBall_def (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (N : ℕ) :
    splitBall ι₁ ι₂ N =
      @Finset.filter _ (fun p ↦ torusSplitBracket (Sum.elim p.1 p.2) ≤ N)
        (fun _ ↦ Classical.propDecidable _)
        ((@Fintype.piFinset ι₁ (Classical.decEq ι₁) _ (fun _ ↦ ℤ) fun _ ↦
            Finset.Icc (-(N : ℤ)) N) ×ˢ
          (@Fintype.piFinset ι₂ (Classical.decEq ι₂) _ (fun _ ↦ ℤ) fun _ ↦
            Finset.Icc (-(N : ℤ)) N)) := by rfl

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

@[simp, grind =]
theorem mem_splitBall_iff {N : ℕ} {p : (ι₁ → ℤ) × (ι₂ → ℤ)} :
    p ∈ splitBall ι₁ ι₂ N ↔ torusSplitBracket (Sum.elim p.1 p.2) ≤ N := by
  let _ := Classical.decEq ι₁
  let _ := Classical.decEq ι₂
  rw [splitBall_def, Finset.mem_filter, Finset.mem_product,
    Fintype.mem_piFinset, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, h⟩⟩
  · have hi : |(p.1 i : ℝ)| ≤ N :=
      (Finset.single_le_sum (f := fun i' ↦ |(p.1 i' : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (by
        simpa only [torusSplitBracket_apply, Sum.elim_inl] using h)))
    exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hi))
  · have hj : |(p.2 j : ℝ)| ≤ N :=
      (Finset.single_le_sum (f := fun j' ↦ |(p.2 j' : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (by
        simpa only [torusSplitBracket_apply, Sum.elim_inr] using h)))
    exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hj))

omit [Fintype ι₁] [Fintype ι₂] in
private theorem norm_ofCoefficients_le {d : Type*} [Fintype d] {s : ℝ} (c : (d → ℤ) → ℂ)
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : d → ℤ ↦ ‖c k‖ ^ 2) {M : ℝ} (hM0 : 0 ≤ M)
    (hbd : ∑' k : d → ℤ, torusBracketSq k ^ s * ‖c k‖ ^ 2 ≤ M ^ 2) :
    ‖ofCoefficients c hs hl2‖ ≤ M := by
  have hsq : ‖ofCoefficients c hs hl2‖ ^ 2 ≤ M ^ 2 := by
    rw [norm_sq_eq_tsum]
    exact (tsum_congr fun k ↦ by rw [mFourierCoeff_ofCoefficients]).trans_le hbd
  nlinarith [norm_nonneg (ofCoefficients c hs hl2)]

private theorem diagShift_pt_le {r₀ : ℝ} (p : (ι₁ → ℤ) × (ι₂ → ℤ))
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) r₀) (k : ι₁ ⊕ ι₂ → ℤ) :
    torusBracketSq k ^ r₀ * ‖fourierMatrixCoeff A (fstZ k - p.1) (fstZ k) (sndZ k - p.2)
        (sndZ k) * mFourierCoeff u.val (k - Sum.elim p.1 p.2)‖ ^ 2 ≤
      ‖A‖ ^ 2 * (torusBracketSq (k - Sum.elim p.1 p.2) ^ r₀ *
        ‖mFourierCoeff u.val (k - Sum.elim p.1 p.2)‖ ^ 2) := by
  have hf := norm_fourierMatrixCoeff_le A (fstZ k - p.1) (fstZ k) (sndZ k - p.2) (sndZ k)
  rw [sumElim_fstZ_sndZ, sumElim_sub_fstZ_sndZ] at hf
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hf 2
  rw [mul_pow, mul_pow, ← Real.rpow_two (torusBracketSq k ^ _),
    ← Real.rpow_two (torusBracketSq (k - Sum.elim p.1 p.2) ^ _),
    ← Real.rpow_mul (torusBracketSq_pos _).le, ← Real.rpow_mul (torusBracketSq_pos _).le,
    show -(r₀ / 2) * 2 = -r₀ by ring, show r₀ / 2 * 2 = r₀ by ring] at hsq
  calc torusBracketSq k ^ r₀ * ‖_ * _‖ ^ 2
      = torusBracketSq k ^ r₀ * ‖fourierMatrixCoeff A (fstZ k - p.1) (fstZ k) (sndZ k - p.2)
          (sndZ k)‖ ^ 2 * ‖mFourierCoeff u.val (k - Sum.elim p.1 p.2)‖ ^ 2 := by
        rw [norm_mul, mul_pow]; ring
    _ ≤ torusBracketSq k ^ r₀ * (torusBracketSq k ^ (-r₀) * ‖A‖ ^ 2 *
          torusBracketSq (k - Sum.elim p.1 p.2) ^ r₀) *
          ‖mFourierCoeff u.val (k - Sum.elim p.1 p.2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
          (torusBracketSq_rpow_nonneg _ _)) (sq_nonneg _)
    _ = (torusBracketSq k ^ r₀ * torusBracketSq k ^ (-r₀)) *
          (‖A‖ ^ 2 * (torusBracketSq (k - Sum.elim p.1 p.2) ^ r₀ *
            ‖mFourierCoeff u.val (k - Sum.elim p.1 p.2)‖ ^ 2)) := by ring
    _ = _ := by
        rw [← torusBracketSq_rpow_add, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem diagShift_summable {r₀ : ℝ} (p : (ι₁ → ℤ) × (ι₂ → ℤ))
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) r₀) :
    let c := fun k ↦ fourierMatrixCoeff A (fstZ k - p.1) (fstZ k) (sndZ k - p.2) (sndZ k) *
      mFourierCoeff u.val (k - Sum.elim p.1 p.2)
    Summable (fun k ↦ torusBracketSq k ^ r₀ * ‖c k‖ ^ 2) ∧ Summable (fun k ↦ ‖c k‖ ^ 2) := by
  intro c
  have hu := (memFracSobolev_iff r₀ u.val).1 u.mem
  have hs : Summable fun k ↦ torusBracketSq k ^ r₀ * ‖c k‖ ^ 2 := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ _) (sq_nonneg _))
    (diagShift_pt_le p A u)
    (((Equiv.subRight (Sum.elim p.1 p.2)).summable_iff
      (f := fun k ↦ torusBracketSq k ^ r₀ * ‖mFourierCoeff u.val k‖ ^ 2)).2 hu |>.mul_left _)
  let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
  let M : ℝ := (2 * C * Real.sqrt 3) ^ |r₀| * torusSplitBracket (Sum.elim p.1 p.2) ^ |r₀| * ‖A‖
  have hl2 : Summable fun k ↦ ‖c k‖ ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by
      have hf := norm_fourierMatrixCoeff_le A (fstZ k - p.1) (fstZ k) (sndZ k - p.2) (sndZ k)
      have hr := torusBracketSq_rpow_ratio_le r₀ (k - Sum.elim p.1 p.2) k
      rw [show k - (k - Sum.elim p.1 p.2) = Sum.elim p.1 p.2 by abel] at hr
      rw [sumElim_fstZ_sndZ, sumElim_sub_fstZ_sndZ] at hf
      have hbd : ‖fourierMatrixCoeff A (fstZ k - p.1) (fstZ k) (sndZ k - p.2) (sndZ k)‖ ≤ M :=
        hf.trans ((mul_le_mul_of_nonneg_right hr (norm_nonneg A)).trans_eq' (by ring))
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (sq_nonneg _))
    (((Equiv.subRight (Sum.elim p.1 p.2)).summable_iff
      (f := fun k ↦ ‖mFourierCoeff u.val k‖ ^ 2)).2
      (by simpa only [Real.rpow_zero, one_mul] using
        (memFracSobolev_iff 0 u.val).1 (memFracSobolev_zero_order u.val)) |>.mul_left (M ^ 2))
  exact ⟨hs, hl2⟩

private theorem mFourierCoeff_val_add {d : Type*} [Fintype d] {s : ℝ}
    (u v : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (u + v).val k = mFourierCoeff u.val k + mFourierCoeff v.val k := by
  rw [← mFourierCoeffCLM_apply, map_add, mFourierCoeffCLM_apply, mFourierCoeffCLM_apply]

private theorem mFourierCoeff_val_smul {d : Type*} [Fintype d] {s : ℝ}
    (c : ℂ) (u : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (c • u).val k = c * mFourierCoeff u.val k := by
  rw [← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply, smul_eq_mul]

private def diagShiftOp (r₀ : ℝ) (p : (ι₁ → ℤ) × (ι₂ → ℤ))
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofCoefficients
        (fun k ↦ fourierMatrixCoeff A (fstZ k - p.1) (fstZ k) (sndZ k - p.2) (sndZ k) *
          mFourierCoeff u.val (k - Sum.elim p.1 p.2))
        (diagShift_summable p A u).1 (diagShift_summable p A u).2
      map_add' := fun u v ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        rw [mFourierCoeff_ofCoefficients, mFourierCoeff_val_add, mFourierCoeff_val_add,
          mFourierCoeff_ofCoefficients, mFourierCoeff_ofCoefficients, mul_add]
      map_smul' := fun a u ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        rw [RingHom.id_apply, mFourierCoeff_ofCoefficients, mFourierCoeff_val_smul,
          mFourierCoeff_val_smul, mFourierCoeff_ofCoefficients]; ring }
    ‖A‖ fun u ↦ norm_ofCoefficients_le _ _ _ (mul_nonneg (norm_nonneg A) (norm_nonneg u)) <| by
      have hu := (memFracSobolev_iff r₀ u.val).1 u.mem
      refine ((diagShift_summable p A u).1.tsum_le_tsum (diagShift_pt_le p A u)
        (((Equiv.subRight (Sum.elim p.1 p.2)).summable_iff
          (f := fun m ↦ torusBracketSq m ^ r₀ * ‖mFourierCoeff u.val m‖ ^ 2)).2 hu
            |>.mul_left _)).trans_eq ?_
      rw [tsum_mul_left]
      have hsub : ∑' c : ι₁ ⊕ ι₂ → ℤ, torusBracketSq (c - Sum.elim p.1 p.2) ^ r₀ *
            ‖mFourierCoeff u.val (c - Sum.elim p.1 p.2)‖ ^ 2 =
          ∑' m : ι₁ ⊕ ι₂ → ℤ, torusBracketSq m ^ r₀ * ‖mFourierCoeff u.val m‖ ^ 2 :=
        (Equiv.subRight (Sum.elim p.1 p.2)).tsum_eq
          (fun m ↦ torusBracketSq m ^ r₀ * ‖mFourierCoeff u.val m‖ ^ 2)
      rw [hsub, ← norm_sq_eq_tsum, mul_pow]

/-- Continuous linear map extracting the off-diagonal shift `p = (l - l₀, j - j₀)` of `A`. -/
def diagShiftCLM (r₀ : ℝ) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) →L[ℂ]
      (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :=
  LinearMap.mkContinuous
    { toFun := diagShiftOp r₀ p
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun u ↦
        FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
          change mFourierCoeff (diagShiftOp r₀ p (A + B) u).val k =
            mFourierCoeff (diagShiftOp r₀ p A u + diagShiftOp r₀ p B u).val k
          rw [mFourierCoeff_val_add]
          simp only [diagShiftOp, LinearMap.mkContinuous_apply,
            LinearMap.coe_mk, AddHom.coe_mk, mFourierCoeff_ofCoefficients,
            fourierMatrixCoeff_add, add_mul]
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun u ↦
        FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
          change mFourierCoeff (diagShiftOp r₀ p (c • A) u).val k =
            mFourierCoeff ((RingHom.id ℂ c) • diagShiftOp r₀ p A u).val k
          rw [RingHom.id_apply, mFourierCoeff_val_smul]
          simp only [diagShiftOp, LinearMap.mkContinuous_apply,
            LinearMap.coe_mk, AddHom.coe_mk, mFourierCoeff_ofCoefficients,
            fourierMatrixCoeff_smul]; ring }
    1 fun A ↦ by
      simpa only [one_mul] using ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u ↦ by
        change ‖diagShiftOp r₀ p A u‖ ≤ ‖A‖ * ‖u‖
        exact (diagShiftOp r₀ p A).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right
          (by dsimp only [diagShiftOp]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _)
          (norm_nonneg u))

@[simp, grind =]
theorem mFourierCoeff_diagShiftCLM {r₀ : ℝ} (p : (ι₁ → ℤ) × (ι₂ → ℤ))
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) r₀) (k : ι₁ ⊕ ι₂ → ℤ) :
    mFourierCoeff (diagShiftCLM r₀ p A u).val k =
      fourierMatrixCoeff A (fun i ↦ k (Sum.inl i) - p.1 i) (fun i ↦ k (Sum.inl i))
        (fun j ↦ k (Sum.inr j) - p.2 j) (fun j ↦ k (Sum.inr j)) *
        mFourierCoeff u.val (k - Sum.elim p.1 p.2) := by
  simp only [diagShiftCLM, diagShiftOp, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, mFourierCoeff_ofCoefficients]
  rfl

theorem diagShiftCLM_def (r₀ : ℝ) (p : (ι₁ → ℤ) × (ι₂ → ℤ))
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) r₀) (k : ι₁ ⊕ ι₂ → ℤ) :
    mFourierCoeff (diagShiftCLM r₀ p A u).val k =
      fourierMatrixCoeff A (fun i ↦ k (Sum.inl i) - p.1 i) (fun i ↦ k (Sum.inl i))
        (fun j ↦ k (Sum.inr j) - p.2 j) (fun j ↦ k (Sum.inr j)) *
        mFourierCoeff u.val (k - Sum.elim p.1 p.2) :=
  mFourierCoeff_diagShiftCLM p A u k

theorem norm_diagShiftCLM_le (r₀ : ℝ) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    ‖diagShiftCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ p‖ ≤ 1 := by
  dsimp only [diagShiftCLM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =]
theorem fourierMatrixCoeff_diagShiftCLM {r₀ : ℝ} (p : (ι₁ → ℤ) × (ι₂ → ℤ))
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (diagShiftCLM r₀ p A) l₀ l j₀ j =
      if (l - l₀, j - j₀) = p then fourierMatrixCoeff A l₀ l j₀ j else 0 := by
  rw [fourierMatrixCoeff_apply, mFourierCoeff_diagShiftCLM, mFourierCoeff_singleMode]
  have hiff : Sum.elim l j - Sum.elim p.1 p.2 = Sum.elim l₀ j₀ ↔ (l - l₀, j - j₀) = p :=
    ⟨fun h ↦ Prod.ext
      (funext fun i ↦ by
        have hi := congrFun h (Sum.inl i); simp only [Pi.sub_apply, Sum.elim_inl] at hi ⊢; omega)
      (funext fun i ↦ by
        have hi := congrFun h (Sum.inr i); simp only [Pi.sub_apply, Sum.elim_inr] at hi ⊢; omega),
      fun h ↦ by rcases h with rfl; ext x; cases x <;> simp⟩
  rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  by_cases hp : (l - l₀, j - j₀) = p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, ite_eq_left_iff.mpr fun h ↦ absurd hp h, mul_one]
    congr 1
    · ext i; have h1 := congrFun (congrArg Prod.fst hp) i
      simp only [Pi.sub_apply, Sum.elim_inl] at h1 ⊢; omega
    · ext i; have h2 := congrFun (congrArg Prod.snd hp) i
      simp only [Pi.sub_apply, Sum.elim_inr] at h2 ⊢; omega
  · simp [hp]

/-- Continuous linear projector truncating operators to off-diagonal shifts
`torusSplitBracket (Sum.elim (l - l₀) (j - j₀)) ≤ N`. -/
def toeplitzTruncCLM (r₀ : ℝ) (N : ℕ) :
    (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) →L[ℂ]
      (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :=
  ∑ p ∈ splitBall ι₁ ι₂ N, diagShiftCLM r₀ p

/-- Off-diagonal frequency cutoff `P_N A` keeping shifts with
`torusSplitBracket (Sum.elim (l - l₀) (j - j₀)) ≤ N`. -/
def toeplitzTrunc {r₀ : ℝ} (N : ℕ) (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ :=
  toeplitzTruncCLM r₀ N A

theorem toeplitzTrunc_def {r₀ : ℝ} (N : ℕ) :
    (toeplitzTrunc (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) N) = fun A ↦ toeplitzTruncCLM r₀ N A := by
  rfl

theorem toeplitzTrunc_apply {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    toeplitzTrunc N A = toeplitzTruncCLM r₀ N A := by rfl

theorem toeplitzTruncCLM_def (r₀ : ℝ) (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    toeplitzTruncCLM r₀ N A = toeplitzTrunc N A := by rfl

@[simp, grind =]
theorem toeplitzTruncCLM_apply {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    toeplitzTruncCLM r₀ N A = toeplitzTrunc N A := by rfl

@[simp, grind =]
theorem fourierMatrixCoeff_toeplitzTrunc {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (toeplitzTrunc N A) l₀ l j₀ j =
      if torusSplitBracket (Sum.elim (l - l₀) (j - j₀)) ≤ N
      then fourierMatrixCoeff A l₀ l j₀ j else 0 := by
  rw [toeplitzTrunc_apply, toeplitzTruncCLM, sum_apply, ← fourierMatrixCoeffCLM_apply, map_sum]
  simp only [fourierMatrixCoeffCLM_apply, fourierMatrixCoeff_diagShiftCLM]
  by_cases h : torusSplitBracket (Sum.elim (l - l₀) (j - j₀)) ≤ N
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', Finset.sum_eq_single (l - l₀, j - j₀)]
    · simp
    · intro p _ hp; simp [hp.symm]
    · intro hm; exact absurd (mem_splitBall_iff.2 h) hm
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have hne : (l - l₀, j - j₀) ≠ p := fun heq ↦ h (mem_splitBall_iff.1 (heq ▸ hp))
      simp [hne]

/-- Continuous linear complementary high-frequency projector `P_N^⊥ = id - P_N`. -/
def toeplitzTruncPerpCLM (r₀ : ℝ) (N : ℕ) :
    (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) →L[ℂ]
      (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :=
  ContinuousLinearMap.id ℂ _ - toeplitzTruncCLM r₀ N

/-- Complementary off-diagonal frequency cutoff `P_N^⊥ A = A - P_N A`. -/
def toeplitzTruncPerp {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀ :=
  A - toeplitzTrunc N A

theorem toeplitzTruncPerp_def (r₀ : ℝ) (N : ℕ) :
    (toeplitzTruncPerp (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) N) = fun A ↦ A - toeplitzTrunc N A := by
  rfl

theorem toeplitzTruncPerp_apply {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    toeplitzTruncPerp N A = A - toeplitzTrunc N A := by rfl

theorem toeplitzTruncPerpCLM_def (r₀ : ℝ) (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    toeplitzTruncPerpCLM r₀ N A = toeplitzTruncPerp N A := by rfl

@[simp, grind =]
theorem toeplitzTruncPerpCLM_apply {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    toeplitzTruncPerpCLM r₀ N A = toeplitzTruncPerp N A := by rfl

theorem toeplitzTrunc_add_toeplitzTruncPerp {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    toeplitzTrunc N A + toeplitzTruncPerp N A = A := by
  rw [toeplitzTruncPerp_apply, add_sub_cancel]

@[simp, grind =]
theorem fourierMatrixCoeff_toeplitzTruncPerp {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (toeplitzTruncPerp N A) l₀ l j₀ j =
      if torusSplitBracket (Sum.elim (l - l₀) (j - j₀)) ≤ N
      then 0 else fourierMatrixCoeff A l₀ l j₀ j := by
  rw [toeplitzTruncPerp_apply, fourierMatrixCoeff_sub, fourierMatrixCoeff_toeplitzTrunc]
  split_ifs <;> ring

theorem IsTimeToeplitz.toeplitzTrunc {r₀ : ℝ} (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A) :
    IsTimeToeplitz (toeplitzTrunc N A) := fun l l₀ j j₀ ↦ by
  simp only [fourierMatrixCoeff_toeplitzTrunc, sub_zero, hA l l₀ j j₀]

theorem IsTimeToeplitz.toeplitzTruncPerp {r₀ : ℝ} (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : IsTimeToeplitz A) :
    IsTimeToeplitz (toeplitzTruncPerp N A) := fun l l₀ j j₀ ↦ by
  simp only [fourierMatrixCoeff_toeplitzTruncPerp, sub_zero, hA l l₀ j j₀]

theorem offDiagProfile_toeplitzTrunc {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (toeplitzTrunc N A) p =
      if torusSplitBracket (Sum.elim p.1 p.2) ≤ N then offDiagProfile A p else 0 := by
  rw [offDiagProfile_apply, offDiagProfile_apply]
  split_ifs with hp
  · refine congrArg iSup (funext fun j₀ ↦ congrArg norm ?_)
    rw [toeplitzKernel_apply, fourierMatrixCoeff_toeplitzTrunc]
    simp only [sub_zero, add_sub_cancel_left, hp, ↓reduceIte, toeplitzKernel_apply]
  · simp only [toeplitzKernel_apply, fourierMatrixCoeff_toeplitzTrunc, sub_zero,
      add_sub_cancel_left, hp, ↓reduceIte, norm_zero, ciSup_const]

theorem offDiagProfile_toeplitzTruncPerp {r₀ : ℝ} (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (toeplitzTruncPerp N A) p =
      if torusSplitBracket (Sum.elim p.1 p.2) ≤ N then 0 else offDiagProfile A p := by
  rw [offDiagProfile_apply, offDiagProfile_apply]
  split_ifs with hp
  · simp only [toeplitzKernel_apply, fourierMatrixCoeff_toeplitzTruncPerp, sub_zero,
      add_sub_cancel_left, hp, ↓reduceIte, norm_zero, ciSup_const]
  · refine congrArg iSup (funext fun j₀ ↦ congrArg norm ?_)
    rw [toeplitzKernel_apply, fourierMatrixCoeff_toeplitzTruncPerp]
    simp only [sub_zero, add_sub_cancel_left, hp, ↓reduceIte, toeplitzKernel_apply]

theorem hasOffDiagBound_toeplitzTrunc {r₀ : ℝ} (s : ℝ) (N : ℕ)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    HasOffDiagBound s (toeplitzTrunc N A) :=
  HasOffDiagBound.of_summable <| summable_of_ne_finset_zero (s := splitBall ι₁ ι₂ N) fun p hp ↦ by
    have hnot : ¬ torusSplitBracket (Sum.elim p.1 p.2) ≤ N := fun h ↦ hp (mem_splitBall_iff.2 h)
    simp only [offDiagProfile_toeplitzTrunc, hnot, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]

theorem HasOffDiagBound.toeplitzTruncPerp {r₀ s : ℝ} (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    HasOffDiagBound s (toeplitzTruncPerp N A) :=
  HasOffDiagBound.of_summable <| Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
    (fun p ↦ by
      rw [offDiagProfile_toeplitzTruncPerp]; split_ifs
      · simp only [zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _)
      · exact le_rfl) hA.summable

theorem offDiagNorm_toeplitzTrunc_le_self {r₀ s : ℝ} (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    offDiagNorm s (toeplitzTrunc N A) ≤ offDiagNorm s A :=
  Real.sqrt_le_sqrt ((hasOffDiagBound_toeplitzTrunc s N A).summable.tsum_le_tsum (fun p ↦ by
    rw [offDiagProfile_toeplitzTrunc]; split_ifs
    · exact le_rfl
    · simp only [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _)) hA.summable)

theorem offDiagNorm_toeplitzTruncPerp_le_self {r₀ s : ℝ} (N : ℕ)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    offDiagNorm s (toeplitzTruncPerp N A) ≤ offDiagNorm s A :=
  Real.sqrt_le_sqrt ((hA.toeplitzTruncPerp N).summable.tsum_le_tsum (fun p ↦ by
    rw [offDiagProfile_toeplitzTruncPerp]; split_ifs
    · simp only [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _)
    · exact le_rfl) hA.summable)

/-- **Exact constant-1 off-diagonal low-pass projector bound**. -/
theorem offDiagNorm_toeplitzTrunc_le {r₀ s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    offDiagNorm (s + t) (toeplitzTrunc N A) ≤ (N : ℝ) ^ t * offDiagNorm s A := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [offDiagNorm_apply, offDiagNorm_apply, ← Real.sqrt_sq (Real.rpow_nonneg hNpos.le t),
    ← Real.sqrt_mul (sq_nonneg _), ← tsum_mul_left]
  refine Real.sqrt_le_sqrt ((hasOffDiagBound_toeplitzTrunc (s + t) N A).summable.tsum_le_tsum
    (fun p ↦ ?_) (hA.summable.mul_left _))
  rw [offDiagProfile_toeplitzTrunc]; split_ifs with hp
  · have hpow : torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * t) ≤ ((N : ℝ) ^ t) ^ 2 := by
      rw [← Real.rpow_two ((N : ℝ) ^ t), ← Real.rpow_mul hNpos.le, mul_comm t 2]
      exact Real.rpow_le_rpow (torusSplitBracket_pos _).le hp (by linarith)
    rw [show 2 * (s + t) = 2 * t + 2 * s by ring, torusSplitBracket_rpow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
  · simp only [zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))

/-- **Exact constant-1 off-diagonal high-pass projector bound**. -/
theorem offDiagNorm_toeplitzTruncPerp_le {r₀ s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hA : HasOffDiagBound (s + t) A) :
    offDiagNorm s (toeplitzTruncPerp N A) ≤ (N : ℝ) ^ (-t) * offDiagNorm (s + t) A := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [offDiagNorm_apply, offDiagNorm_apply, ← Real.sqrt_sq (Real.rpow_nonneg hNpos.le (-t)),
    ← Real.sqrt_mul (sq_nonneg _), ← tsum_mul_left]
  refine Real.sqrt_le_sqrt (((hA.toeplitzTruncPerp N).of_le
    (le_add_of_nonneg_right ht)).summable.tsum_le_tsum (fun p ↦ ?_) (hA.summable.mul_left _))
  rw [offDiagProfile_toeplitzTruncPerp]; split_ifs with hp
  · simp only [zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
  · have hpow : torusSplitBracket (Sum.elim p.1 p.2) ^ (-2 * t) ≤ ((N : ℝ) ^ (-t)) ^ 2 := by
      rw [← Real.rpow_two ((N : ℝ) ^ (-t)), ← Real.rpow_mul hNpos.le,
        show (-t) * 2 = -2 * t by ring]
      exact Real.rpow_le_rpow_of_nonpos hNpos (le_of_not_ge hp) (by linarith)
    rw [show 2 * s = -2 * t + 2 * (s + t) by ring, torusSplitBracket_rpow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))

end Cutoffs

end UnitAddTorus
