module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Statistics.Whitening.Basic

/-!
# Canonical Correlation Analysis: Block Covariance Bounds, Whitened SVD, and Uniqueness

This module formalizes the finite-dimensional matrix theory of Canonical Correlation Analysis (CCA)
for pairs of real vectors inside `namespace Matrix`:

1. **Variational CCA objective and block PSD Cauchy–Schwarz**: `Matrix.ccaVariationalObj`,
   `(fromBlocks SX SXY SXYᵀ SY).PosSemidef → (α ⬝ᵥ SXY *ᵥ β) ^ 2 ≤ (α ⬝ᵥ SX *ᵥ α) * (β ⬝ᵥ SY *ᵥ β)`,
   and `|Matrix.ccaVariationalObj SX SY SXY α β| ≤ 1`.
2. **Rank-`r` CCA decomposition and canonical correlations**: `Matrix.ccaCorrelation`,
   `Matrix.IsCCADecomp`, and the leading eigengap predicate `Matrix.HasLeadingCCAGap`
   (handling both `r = 1` via `ε < Λ 0` and `r ≥ 2` via `ε < Λ 0 - Λ 1`).
3. **Whitening equivalence, existence, variational optimality, and sign-flip uniqueness**:
   bridging `IsCCADecomp` on `(SX, SY, SXY)` to `CompactSVD.IsOrderedThinSVD` of the whitened
   cross-covariance `posDefInvSqrt SX * SXY * posDefInvSqrt SY` via `Matrix.covSqrt`, giving
   rank equality, unconditional existence `Matrix.exists_isCCADecomp_of_rank`, canonical
   correlation uniqueness, variational optimality of `(U · 0, V · 0)`, and uniqueness of the
   leading canonical direction pair up to a simultaneous sign flip under `HasLeadingCCAGap`.
4. **Non-vacuity and sharpness witnesses (`Fin 2`)**: an explicit `2 × 2` strictly gapped PSD
   CCA system and a tied-spectrum `Fin 2` counterexample showing necessity of the eigengap.
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Variational CCA Objective and Block PSD Cauchy–Schwarz -/

section BlockCauchySchwarz

/-- Sample or population CCA variational correlation quotient
`(α ⬝ᵥ SXY *ᵥ β) / (√(α ⬝ᵥ SX *ᵥ α) * √(β ⬝ᵥ SY *ᵥ β))`. -/
def ccaVariationalObj {p q : Type*} [Fintype p] [Fintype q] (SX : Matrix p p ℝ)
    (SY : Matrix q q ℝ) (SXY : Matrix p q ℝ) (α : p → ℝ) (β : q → ℝ) : ℝ :=
  (α ⬝ᵥ SXY *ᵥ β) / (Real.sqrt (α ⬝ᵥ SX *ᵥ α) * Real.sqrt (β ⬝ᵥ SY *ᵥ β))

/-- Definitional expansion of `Matrix.ccaVariationalObj`. -/
theorem ccaVariationalObj_def {p q : Type*} [Fintype p] [Fintype q] (SX : Matrix p p ℝ)
    (SY : Matrix q q ℝ) (SXY : Matrix p q ℝ) (α : p → ℝ) (β : q → ℝ) :
    ccaVariationalObj SX SY SXY α β =
      (α ⬝ᵥ SXY *ᵥ β) / (Real.sqrt (α ⬝ᵥ SX *ᵥ α) * Real.sqrt (β ⬝ᵥ SY *ᵥ β)) := rfl

@[simp]
theorem ccaVariationalObj_neg_left {p q : Type*} [Fintype p] [Fintype q] (SX : Matrix p p ℝ)
    (SY : Matrix q q ℝ) (SXY : Matrix p q ℝ) (α : p → ℝ) (β : q → ℝ) :
    ccaVariationalObj SX SY SXY (-α) β = -ccaVariationalObj SX SY SXY α β := by
  simp only [ccaVariationalObj_def, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg,
    neg_div]

@[simp]
theorem ccaVariationalObj_neg_right {p q : Type*} [Fintype p] [Fintype q] (SX : Matrix p p ℝ)
    (SY : Matrix q q ℝ) (SXY : Matrix p q ℝ) (α : p → ℝ) (β : q → ℝ) :
    ccaVariationalObj SX SY SXY α (-β) = -ccaVariationalObj SX SY SXY α β := by
  simp only [ccaVariationalObj_def, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    neg_div]

theorem ccaVariationalObj_neg_neg {p q : Type*} [Fintype p] [Fintype q] (SX : Matrix p p ℝ)
    (SY : Matrix q q ℝ) (SXY : Matrix p q ℝ) (α : p → ℝ) (β : q → ℝ) :
    ccaVariationalObj SX SY SXY (-α) (-β) = ccaVariationalObj SX SY SXY α β := by
  rw [ccaVariationalObj_neg_left, ccaVariationalObj_neg_right, neg_neg]

private lemma dotProduct_fromBlocks_mulVec {p q : Type*} [Fintype p] [Fintype q]
    (SX : Matrix p p ℝ) (SY : Matrix q q ℝ) (SXY : Matrix p q ℝ) (u : p → ℝ) (v : q → ℝ) :
    Sum.elim u v ⬝ᵥ Matrix.fromBlocks SX SXY SXYᵀ SY *ᵥ Sum.elim u v =
      u ⬝ᵥ SX *ᵥ u + 2 * (u ⬝ᵥ SXY *ᵥ v) + v ⬝ᵥ SY *ᵥ v := by
  rw [Matrix.fromBlocks_mulVec, dotProduct_block]
  have hcross : v ⬝ᵥ (SXYᵀ *ᵥ u) = u ⬝ᵥ (SXY *ᵥ v) := by
    rw [dotProduct_comm, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  change (u ⬝ᵥ (SX *ᵥ u + SXY *ᵥ v)) + (v ⬝ᵥ (SXYᵀ *ᵥ u + SY *ᵥ v)) = _
  rw [dotProduct_add, dotProduct_add, hcross]
  ring

/-- Marginal left quadratic form nonnegativity from a block PSD matrix. -/
theorem PosSemidef.dotProduct_mulVec_fromBlocks_left_nonneg {p q : Type*} [Fintype p] [Finite q]
    {SX : Matrix p p ℝ} {SY : Matrix q q ℝ} {SXY : Matrix p q ℝ}
    (hS : (Matrix.fromBlocks SX SXY SXYᵀ SY).PosSemidef) (α : p → ℝ) :
    0 ≤ α ⬝ᵥ SX *ᵥ α := by
  have := Fintype.ofFinite q
  have h := hS.dotProduct_mulVec_nonneg (Sum.elim α 0)
  rw [star_trivial, dotProduct_fromBlocks_mulVec] at h
  simpa only [mulVec_zero, dotProduct_zero, mul_zero, add_zero] using h

/-- Marginal right quadratic form nonnegativity from a block PSD matrix. -/
theorem PosSemidef.dotProduct_mulVec_fromBlocks_right_nonneg {p q : Type*} [Finite p] [Fintype q]
    {SX : Matrix p p ℝ} {SY : Matrix q q ℝ} {SXY : Matrix p q ℝ}
    (hS : (Matrix.fromBlocks SX SXY SXYᵀ SY).PosSemidef) (β : q → ℝ) :
    0 ≤ β ⬝ᵥ SY *ᵥ β := by
  have := Fintype.ofFinite p
  have h := hS.dotProduct_mulVec_nonneg (Sum.elim 0 β)
  rw [star_trivial, dotProduct_fromBlocks_mulVec] at h
  simpa only [mulVec_zero, zero_dotProduct, mul_zero, zero_add] using h

/-- **Block PSD Cauchy–Schwarz inequality**: for any block positive semidefinite matrix
`fromBlocks SX SXY SXYᵀ SY`, `(α ⬝ᵥ SXY *ᵥ β) ^ 2 ≤ (α ⬝ᵥ SX *ᵥ α) * (β ⬝ᵥ SY *ᵥ β)`. -/
theorem PosSemidef.dotProduct_mulVec_offDiag_sq_le {p q : Type*} [Fintype p] [Fintype q]
    {SX : Matrix p p ℝ} {SY : Matrix q q ℝ} {SXY : Matrix p q ℝ}
    (hS : (Matrix.fromBlocks SX SXY SXYᵀ SY).PosSemidef) (α : p → ℝ) (β : q → ℝ) :
    (α ⬝ᵥ SXY *ᵥ β) ^ 2 ≤ (α ⬝ᵥ SX *ᵥ α) * (β ⬝ᵥ SY *ᵥ β) := by
  set a := α ⬝ᵥ SX *ᵥ α
  set b := α ⬝ᵥ SXY *ᵥ β
  set c := β ⬝ᵥ SY *ᵥ β
  have ha : 0 ≤ a := hS.dotProduct_mulVec_fromBlocks_left_nonneg α
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := fun t ↦ by
    have hq := hS.dotProduct_mulVec_nonneg (Sum.elim (t • α) β)
    rw [star_trivial, dotProduct_fromBlocks_mulVec, smul_dotProduct, mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hq
    linarith
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hb
      have hbad := hquad (-(c + 1) / (2 * b))
      have hval : (-(c + 1) / (2 * b)) ^ 2 * a + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
        rw [ha0]
        field_simp [hb]
        ring
      linarith
    rw [ha0, hb0]
    norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmin := hquad (-b / a)
    rw [show (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a by
      field_simp [ha0]; ring, div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Square-root form of block PSD Cauchy–Schwarz. -/
theorem PosSemidef.abs_dotProduct_mulVec_offDiag_le_sqrt_mul {p q : Type*} [Fintype p] [Fintype q]
    {SX : Matrix p p ℝ} {SY : Matrix q q ℝ} {SXY : Matrix p q ℝ}
    (hS : (Matrix.fromBlocks SX SXY SXYᵀ SY).PosSemidef) (α : p → ℝ) (β : q → ℝ) :
    |α ⬝ᵥ SXY *ᵥ β| ≤ Real.sqrt (α ⬝ᵥ SX *ᵥ α) * Real.sqrt (β ⬝ᵥ SY *ᵥ β) := by
  have ha : 0 ≤ α ⬝ᵥ SX *ᵥ α := hS.dotProduct_mulVec_fromBlocks_left_nonneg α
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hS.dotProduct_mulVec_offDiag_sq_le α β)

/-- Any variational CCA correlation quotient formed from a block PSD matrix is bounded in
absolute value by `1` (including totalized `0 / 0 = 0` boundary cases). -/
theorem PosSemidef.abs_ccaVariationalObj_le_one {p q : Type*} [Fintype p] [Fintype q]
    {SX : Matrix p p ℝ} {SY : Matrix q q ℝ} {SXY : Matrix p q ℝ}
    (hS : (Matrix.fromBlocks SX SXY SXYᵀ SY).PosSemidef) (α : p → ℝ) (β : q → ℝ) :
    |ccaVariationalObj SX SY SXY α β| ≤ 1 := by
  rw [ccaVariationalObj_def, abs_div]
  set d := Real.sqrt (α ⬝ᵥ SX *ᵥ α) * Real.sqrt (β ⬝ᵥ SY *ᵥ β)
  have hd : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hd]
  by_cases hd0 : d = 0
  · simp [hd0]
  · exact (div_le_one (lt_of_le_of_ne hd (Ne.symm hd0))).mpr
      (hS.abs_dotProduct_mulVec_offDiag_le_sqrt_mul α β)

end BlockCauchySchwarz

/-! ### 2. Canonical Correlations, Rank-`r` CCA Decomposition, and Leading Eigengap -/

section CCADefs

/-- The `k`-th canonical correlation of `(SX, SY, SXY)` (zero-indexed), defined as the `k`-th
singular value of the whitened cross-covariance matrix `SX⁻¹/² * SXY * SY⁻¹/²`. -/
def ccaCorrelation {p q : ℕ} (SX : Matrix (Fin p) (Fin p) ℝ)
    (SY : Matrix (Fin q) (Fin q) ℝ) (SXY : Matrix (Fin p) (Fin q) ℝ) (k : ℕ) : ℝ :=
  (posDefInvSqrt SX * SXY * posDefInvSqrt SY).singularValue k

/-- Definitional expansion of `Matrix.ccaCorrelation`. -/
theorem ccaCorrelation_def {p q : ℕ} (SX : Matrix (Fin p) (Fin p) ℝ)
    (SY : Matrix (Fin q) (Fin q) ℝ) (SXY : Matrix (Fin p) (Fin q) ℝ) (k : ℕ) :
    ccaCorrelation SX SY SXY k =
      (posDefInvSqrt SX * SXY * posDefInvSqrt SY).singularValue k := rfl

theorem ccaCorrelation_nonneg {p q : ℕ} (SX : Matrix (Fin p) (Fin p) ℝ)
    (SY : Matrix (Fin q) (Fin q) ℝ) (SXY : Matrix (Fin p) (Fin q) ℝ) (k : ℕ) :
    0 ≤ ccaCorrelation SX SY SXY k :=
  Matrix.singularValue_nonneg _ k

theorem ccaCorrelation_antitone {p q : ℕ} (SX : Matrix (Fin p) (Fin p) ℝ)
    (SY : Matrix (Fin q) (Fin q) ℝ) (SXY : Matrix (Fin p) (Fin q) ℝ) :
    Antitone (ccaCorrelation SX SY SXY) :=
  Matrix.singularValue_antitone _

theorem ccaCorrelation_zero_eq_spectralNorm {p q : ℕ} (SX : Matrix (Fin p) (Fin p) ℝ)
    (SY : Matrix (Fin q) (Fin q) ℝ) (SXY : Matrix (Fin p) (Fin q) ℝ) :
    ccaCorrelation SX SY SXY 0 =
      Matrix.spectralNorm (posDefInvSqrt SX * SXY * posDefInvSqrt SY) :=
  Matrix.singularValue_zero_eq_spectralNorm _

/-- Rank-`r` Canonical Correlation Analysis decomposition `SXY = SX * U * diagonal Λ * Vᵀ * SY`,
where `Uᵀ * SX * U = 1`, `Vᵀ * SY * V = 1`, and `Λ` is positive and nonincreasing. -/
def IsCCADecomp {p q r : ℕ} (SX : Matrix (Fin p) (Fin p) ℝ) (SY : Matrix (Fin q) (Fin q) ℝ)
    (SXY : Matrix (Fin p) (Fin q) ℝ) (U : Matrix (Fin p) (Fin r) ℝ) (Λ : Fin r → ℝ)
    (V : Matrix (Fin q) (Fin r) ℝ) : Prop :=
  Uᵀ * SX * U = 1 ∧ Vᵀ * SY * V = 1 ∧ (∀ k, 0 < Λ k) ∧ Antitone Λ ∧
    SXY = SX * U * Matrix.diagonal Λ * Vᵀ * SY

/-- Definitional expansion of `Matrix.IsCCADecomp`. -/
theorem isCCADecomp_def {p q r : ℕ} (SX : Matrix (Fin p) (Fin p) ℝ)
    (SY : Matrix (Fin q) (Fin q) ℝ) (SXY : Matrix (Fin p) (Fin q) ℝ)
    (U : Matrix (Fin p) (Fin r) ℝ) (Λ : Fin r → ℝ) (V : Matrix (Fin q) (Fin r) ℝ) :
    IsCCADecomp SX SY SXY U Λ V ↔
      Uᵀ * SX * U = 1 ∧ Vᵀ * SY * V = 1 ∧ (∀ k, 0 < Λ k) ∧ Antitone Λ ∧
        SXY = SX * U * Matrix.diagonal Λ * Vᵀ * SY :=
  Iff.rfl

/-- Characterization of `Matrix.IsCCADecomp`. -/
theorem isCCADecomp_iff {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ} :
    IsCCADecomp SX SY SXY U Λ V ↔
      Uᵀ * SX * U = 1 ∧ Vᵀ * SY * V = 1 ∧ (∀ k, 0 < Λ k) ∧ Antitone Λ ∧
        SXY = SX * U * Matrix.diagonal Λ * Vᵀ * SY :=
  Iff.rfl

/-- Leading canonical correlation spectral gap of size `ε`: `False` when `r = 0`, `ε < Λ 0`
when `r = 1`, and `ε < Λ 0 - Λ 1` when `r ≥ 2`. -/
def HasLeadingCCAGap {r : ℕ} (Λ : Fin r → ℝ) (ε : ℝ) : Prop :=
  match r with
  | 0 => False
  | 1 => ε < Λ 0
  | _ + 2 => ε < Λ 0 - Λ 1

@[simp]
theorem hasLeadingCCAGap_zero (Λ : Fin 0 → ℝ) (ε : ℝ) :
    HasLeadingCCAGap Λ ε ↔ False := Iff.rfl

@[simp]
theorem hasLeadingCCAGap_one (Λ : Fin 1 → ℝ) (ε : ℝ) :
    HasLeadingCCAGap Λ ε ↔ ε < Λ 0 := Iff.rfl

@[simp]
theorem hasLeadingCCAGap_add_two {m : ℕ} (Λ : Fin (m + 2) → ℝ) (ε : ℝ) :
    HasLeadingCCAGap Λ ε ↔ ε < Λ 0 - Λ 1 := Iff.rfl

theorem HasLeadingCCAGap.rank_pos {r : ℕ} {Λ : Fin r → ℝ} {ε : ℝ}
    (hgap : HasLeadingCCAGap Λ ε) : 0 < r := by
  cases r with
  | zero => exact False.elim hgap
  | succ _ => exact Nat.succ_pos _

theorem HasLeadingCCAGap.mono {r : ℕ} {Λ : Fin r → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hgap : HasLeadingCCAGap Λ ε₂) : HasLeadingCCAGap Λ ε₁ := by
  rcases r with _ | (_ | m)
  · exact hgap
  · exact lt_of_le_of_lt hε hgap
  · exact lt_of_le_of_lt hε hgap

theorem HasLeadingCCAGap.leading_gt {r : ℕ} {Λ : Fin r → ℝ} {ε : ℝ}
    (hgap : HasLeadingCCAGap Λ ε) (hΛ : ∀ k, 0 < Λ k) : ε < Λ ⟨0, hgap.rank_pos⟩ := by
  rcases r with _ | (_ | m)
  · exact False.elim hgap
  · simpa using hgap
  · have h1 : 0 < Λ 1 := hΛ 1
    have hgap' : ε < Λ 0 - Λ 1 := hgap
    change ε < Λ 0
    linarith

theorem HasLeadingCCAGap.sub_lt {m : ℕ} {Λ : Fin (m + 2) → ℝ} {ε : ℝ}
    (hgap : HasLeadingCCAGap Λ ε) : Λ 1 < Λ 0 - ε := by
  have hgap' : ε < Λ 0 - Λ 1 := hgap
  linarith

end CCADefs

/-! ### 3. Whitening Equivalence, Existence, Variational Optimality, and Uniqueness -/

section WhiteningAndSpectral

private lemma isOrthonormalCols_append {m r k : ℕ} (hk : r ≤ k)
    {A : Matrix (Fin m) (Fin r) ℝ} {B : Matrix (Fin m) (Fin (m - r)) ℝ}
    (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) (hAB : Aᵀ * B = 0)
    (hkm : k ≤ m) :
    (Matrix.of (fun (i : Fin m) (j : Fin k) ↦
      if hj : j.1 < r then A i ⟨j.1, hj⟩ else B i ⟨j.1 - r, by omega⟩)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hAA : ∀ u v : Fin r, ∑ i : Fin m, A i u * A i v = if u = v then 1 else 0 := by
    intro u v
    have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hA) u) v
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hBB : ∀ u v : Fin (m - r), ∑ i : Fin m, B i u * B i v = if u = v then 1 else 0 := by
    intro u v
    have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hB) u) v
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hAB' : ∀ u : Fin r, ∀ v : Fin (m - r), ∑ i : Fin m, A i u * B i v = 0 := by
    intro u v
    have h := congrFun (congrFun hAB u) v
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using h
  by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
  · simp only [Matrix.transpose_apply, Matrix.of_apply, ha, ↓reduceDIte, hb]
    rw [hAA ⟨a.1, ha⟩ ⟨b.1, hb⟩]
    simp only [Fin.ext_iff]
  · simp only [Matrix.transpose_apply, Matrix.of_apply, ha, ↓reduceDIte, hb]
    have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
    simp only [hne, ↓reduceIte]
    exact hAB' ⟨a.1, ha⟩ ⟨b.1 - r, by omega⟩
  · simp only [Matrix.transpose_apply, Matrix.of_apply, ha, ↓reduceDIte, hb]
    have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
    simp only [hne, ↓reduceIte]
    have hsum : ∑ i : Fin m, B i ⟨a.1 - r, by omega⟩ * A i ⟨b.1, hb⟩ =
        ∑ i : Fin m, A i ⟨b.1, hb⟩ * B i ⟨a.1 - r, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum]
    exact hAB' ⟨b.1, hb⟩ ⟨a.1 - r, by omega⟩
  · simp only [Matrix.transpose_apply, Matrix.of_apply, ha, ↓reduceDIte, hb]
    rw [hBB ⟨a.1 - r, by omega⟩ ⟨b.1 - r, by omega⟩]
    have heq : (⟨a.1 - r, by omega⟩ : Fin (m - r)) = ⟨b.1 - r, by omega⟩ ↔ a = b := by
      simp only [Fin.ext_iff]
      omega
    simp only [heq]

private lemma posDefInvSqrt_mul_self_left {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) : posDefInvSqrt S * S = covSqrt S := by
  calc posDefInvSqrt S * S
      = posDefInvSqrt S * (covSqrt S * covSqrt S) := by rw [hS.posSemidef.covSqrt_mul_self]
    _ = (posDefInvSqrt S * covSqrt S) * covSqrt S := by rw [Matrix.mul_assoc]
    _ = covSqrt S := by rw [hS.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]

private lemma self_mul_posDefInvSqrt_right {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) : S * posDefInvSqrt S = covSqrt S := by
  calc S * posDefInvSqrt S
      = (covSqrt S * covSqrt S) * posDefInvSqrt S := by rw [hS.posSemidef.covSqrt_mul_self]
    _ = covSqrt S * (covSqrt S * posDefInvSqrt S) := by rw [Matrix.mul_assoc]
    _ = covSqrt S := by rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]

private lemma posDefInvSqrt_mul_self_mul_posDefInvSqrt {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) : posDefInvSqrt S * S * posDefInvSqrt S = 1 := by
  rw [posDefInvSqrt_mul_self_left hS, hS.covSqrt_mul_posDefInvSqrt]

/-- The whitened left singular matrix `covSqrt SX * U` has orthonormal columns. -/
theorem IsCCADecomp.isOrthonormalCols_covSqrt_mul_left {p q r : ℕ}
    {SX : Matrix (Fin p) (Fin p) ℝ} {SY : Matrix (Fin q) (Fin q) ℝ}
    {SXY : Matrix (Fin p) (Fin q) ℝ} {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ}
    {V : Matrix (Fin q) (Fin r) ℝ} (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) :
    (covSqrt SX * U).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, (isSymm_covSqrt SX).eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (covSqrt SX), hSX.posSemidef.covSqrt_mul_self,
    ← Matrix.mul_assoc Uᵀ]
  exact h.1

/-- The whitened right singular matrix `covSqrt SY * V` has orthonormal columns. -/
theorem IsCCADecomp.isOrthonormalCols_covSqrt_mul_right {p q r : ℕ}
    {SX : Matrix (Fin p) (Fin p) ℝ} {SY : Matrix (Fin q) (Fin q) ℝ}
    {SXY : Matrix (Fin p) (Fin q) ℝ} {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ}
    {V : Matrix (Fin q) (Fin r) ℝ} (h : IsCCADecomp SX SY SXY U Λ V) (hSY : SY.PosDef) :
    (covSqrt SY * V).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, (isSymm_covSqrt SY).eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (covSqrt SY), hSY.posSemidef.covSqrt_mul_self,
    ← Matrix.mul_assoc Vᵀ]
  exact h.2.1

/-- Rank `r` cannot exceed `p` when `SX` is positive definite. -/
theorem IsCCADecomp.le_height {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) : r ≤ p :=
  (h.isOrthonormalCols_covSqrt_mul_left hSX).le_of_fin

/-- Rank `r` cannot exceed `q` when `SY` is positive definite. -/
theorem IsCCADecomp.le_width {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSY : SY.PosDef) : r ≤ q :=
  (h.isOrthonormalCols_covSqrt_mul_right hSY).le_of_fin

/-- Rank `r` cannot exceed `min p q` when `SX` and `SY` are positive definite. -/
theorem IsCCADecomp.le_min {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) (hSY : SY.PosDef) : r ≤ min p q :=
  _root_.le_min (h.le_height hSX) (h.le_width hSY)

/-- Factorization of the whitened cross-covariance matrix `SX⁻¹/² * SXY * SY⁻¹/²`. -/
theorem IsCCADecomp.whiten_eq_eval {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) (hSY : SY.PosDef) :
    posDefInvSqrt SX * SXY * posDefInvSqrt SY =
      (covSqrt SX * U) * Matrix.diagonal Λ * (covSqrt SY * V)ᵀ := by
  have hSXY : SXY = SX * U * Matrix.diagonal Λ * Vᵀ * SY := h.2.2.2.2
  rw [hSXY]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (posDefInvSqrt SX) SX, posDefInvSqrt_mul_self_left hSX,
    Matrix.transpose_mul, (isSymm_covSqrt SY).eq, self_mul_posDefInvSqrt_right hSY]

/-- The whitened decomposition `(covSqrt SX * U, Λ, covSqrt SY * V)` is a compact SVD of the
whitened cross-covariance matrix. -/
theorem IsCCADecomp.whiten_isCompactSVD {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) (hSY : SY.PosDef) :
    (⟨covSqrt SX * U, Λ, covSqrt SY * V⟩ : CompactSVD p q r).IsCompactSVD
      (posDefInvSqrt SX * SXY * posDefInvSqrt SY) :=
  ⟨h.isOrthonormalCols_covSqrt_mul_left hSX, h.isOrthonormalCols_covSqrt_mul_right hSY,
    fun k ↦ (h.2.2.1 k).le, h.whiten_eq_eval hSX hSY⟩

/-- Padding a rank-`r` CCA decomposition with zero singular values and orthogonal complements
produces an ordered thin SVD `D : CompactSVD p q (min p q)` of the whitened cross-covariance
matrix extending `covSqrt SX * U`, `Λ`, and `covSqrt SY * V`. -/
theorem IsCCADecomp.exists_isOrderedThinSVD_whiten {p q r : ℕ}
    {SX : Matrix (Fin p) (Fin p) ℝ} {SY : Matrix (Fin q) (Fin q) ℝ}
    {SXY : Matrix (Fin p) (Fin q) ℝ} {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ}
    {V : Matrix (Fin q) (Fin r) ℝ} (h : IsCCADecomp SX SY SXY U Λ V)
    (hSX : SX.PosDef) (hSY : SY.PosDef) :
    ∃ D : CompactSVD p q (min p q),
      D.IsOrderedThinSVD (posDefInvSqrt SX * SXY * posDefInvSqrt SY) ∧
        (∀ i (k : Fin (min p q)) (hk : k.1 < r), D.U i k = (covSqrt SX * U) i ⟨k.1, hk⟩) ∧
        (∀ j (k : Fin (min p q)) (hk : k.1 < r), D.V j k = (covSqrt SY * V) j ⟨k.1, hk⟩) ∧
        (∀ k : Fin (min p q), D.s k = if hk : k.1 < r then Λ ⟨k.1, hk⟩ else 0) := by
  have hU := h.isOrthonormalCols_covSqrt_mul_left hSX
  have hV := h.isOrthonormalCols_covSqrt_mul_right hSY
  have hrp : r ≤ p := hU.le_of_fin
  have hrq : r ≤ q := hV.le_of_fin
  have hr : r ≤ min p q := _root_.le_min hrp hrq
  obtain ⟨Up, hUp, hUUp, _⟩ := Matrix.exists_isOrthonormalCols_compl hU
  obtain ⟨Vp, hVp, hVVp, _⟩ := Matrix.exists_isOrthonormalCols_compl hV
  let U_pad : Matrix (Fin p) (Fin (min p q)) ℝ := Matrix.of fun i k ↦
    if hk : k.1 < r then (covSqrt SX * U) i ⟨k.1, hk⟩ else Up i ⟨k.1 - r, by omega⟩
  let V_pad : Matrix (Fin q) (Fin (min p q)) ℝ := Matrix.of fun j k ↦
    if hk : k.1 < r then (covSqrt SY * V) j ⟨k.1, hk⟩ else Vp j ⟨k.1 - r, by omega⟩
  let s_pad : Fin (min p q) → ℝ := fun k ↦ if hk : k.1 < r then Λ ⟨k.1, hk⟩ else 0
  let D : CompactSVD p q (min p q) := ⟨U_pad, s_pad, V_pad⟩
  have hU_pad : U_pad.IsOrthonormalCols :=
    isOrthonormalCols_append hr hU hUp hUUp (min_le_left p q)
  have hV_pad : V_pad.IsOrthonormalCols :=
    isOrthonormalCols_append hr hV hVp hVVp (min_le_right p q)
  have hs_nonneg : ∀ k, 0 ≤ s_pad k := fun k ↦ by
    by_cases hk : k.1 < r
    · simp only [s_pad, hk, ↓reduceDIte]
      exact (h.2.2.1 _).le
    · simp only [s_pad, hk, ↓reduceDIte, le_refl]
  have hs_anti : Antitone s_pad := by
    intro a b hab
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [s_pad, ha, ↓reduceDIte, hb]
      exact h.2.2.2.1 hab
    · simp only [s_pad, ha, ↓reduceDIte, hb]
      exact (h.2.2.1 _).le
    · have hle : a.1 ≤ b.1 := hab
      omega
    · simp only [s_pad, ha, ↓reduceDIte, hb, le_refl]
  have heval : posDefInvSqrt SX * SXY * posDefInvSqrt SY = D.eval := by
    rw [h.whiten_eq_eval hSX hSY]
    ext i j
    rw [CompactSVD.eval_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    symm
    let S_lt : Finset (Fin (min p q)) := Finset.univ.filter fun k : Fin (min p q) ↦ k.1 < r
    rw [← Finset.sum_subset (Finset.subset_univ S_lt)]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val (n := r)) hab))
        (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
        fun k hk ↦ ?_
      have hkr : k.1 < r := (Finset.mem_filter.mp hk).2
      simp only [D, U_pad, V_pad, s_pad, Matrix.of_apply, hkr, ↓reduceDIte]
    · intro k _ hk
      have hkr : ¬ k.1 < r := by simpa [S_lt] using hk
      simp [D, s_pad, hkr]
  refine ⟨D, ⟨⟨hU_pad, hV_pad, hs_nonneg, heval⟩, hs_anti⟩, ?_, ?_, fun _ ↦ rfl⟩
  · intro i k hk; simp [D, U_pad, hk]
  · intro j k hk; simp [D, V_pad, hk]

private lemma rank_mul_left_eq_of_mul_eq_one {m n : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hAB : A * B = 1) (M : Matrix (Fin m) (Fin n) ℝ) : (B * M).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_right B M
  · have hM : A * (B * M) = M := by rw [← Matrix.mul_assoc, hAB, Matrix.one_mul]
    calc M.rank = (A * (B * M)).rank := by rw [hM]
      _ ≤ (B * M).rank := Matrix.rank_mul_le_right A (B * M)

private lemma rank_mul_right_eq_of_mul_eq_one {m n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : A * B = 1) (M : Matrix (Fin m) (Fin n) ℝ) : (M * A).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_left M A
  · have hM : (M * A) * B = M := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
    calc M.rank = ((M * A) * B).rank := by rw [hM]
      _ ≤ (M * A).rank := Matrix.rank_mul_le_left (M * A) B

/-- In any CCA decomposition with `SX.PosDef` and `SY.PosDef`, `SXY.rank = r`. -/
theorem IsCCADecomp.rank_eq {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) (hSY : SY.PosDef) : SXY.rank = r := by
  obtain ⟨D, hD, _, _, hs⟩ := h.exists_isOrderedThinSVD_whiten hSX hSY
  have hrW : (posDefInvSqrt SX * SXY * posDefInvSqrt SY).rank = r := by
    rw [← hD.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun k : Fin (min p q) ↦ 0 < D.s k) =
        Finset.univ.filter fun k : Fin (min p q) ↦ k.1 < r := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]
      by_cases hk : k.1 < r
      · simp [hk, h.2.2.1 _]
      · simp [hk]
    rw [hfilt, Fin.card_filter_val_lt, min_eq_right (h.le_min hSX hSY)]
  rw [Matrix.mul_assoc, rank_mul_left_eq_of_mul_eq_one hSX.covSqrt_mul_posDefInvSqrt,
    rank_mul_right_eq_of_mul_eq_one hSY.posDefInvSqrt_mul_covSqrt] at hrW
  exact hrW

/-- The CCA values `Λ k` coincide with the singular values `ccaCorrelation SX SY SXY k`. -/
theorem IsCCADecomp.singularValues_eq {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) (hSY : SY.PosDef) (k : Fin r) :
    Λ k = ccaCorrelation SX SY SXY k := by
  obtain ⟨D, hD, _, _, hs⟩ := h.exists_isOrderedThinSVD_whiten hSX hSY
  have hr : r ≤ min p q := h.le_min hSX hSY
  let k' : Fin (min p q) := Fin.castLE hr k
  have hk' : k'.1 < r := k.2
  have h1 := hD.singularValues_eq k'
  simp only [hs k', hk', ↓reduceDIte] at h1
  simpa only [ccaCorrelation_def, Matrix.singularValue_def, k', Fin.val_castLE] using h1

/-- Any two CCA decompositions of the same `(SX, SY, SXY)` and rank `r` have identical
canonical correlation vectors `Λ₁ = Λ₂`. -/
theorem IsCCADecomp.singularValues_unique {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U₁ U₂ : Matrix (Fin p) (Fin r) ℝ} {Λ₁ Λ₂ : Fin r → ℝ}
    {V₁ V₂ : Matrix (Fin q) (Fin r) ℝ}
    (h₁ : IsCCADecomp SX SY SXY U₁ Λ₁ V₁) (h₂ : IsCCADecomp SX SY SXY U₂ Λ₂ V₂)
    (hSX : SX.PosDef) (hSY : SY.PosDef) : Λ₁ = Λ₂ := by
  funext k
  rw [h₁.singularValues_eq hSX hSY k, h₂.singularValues_eq hSX hSY k]

/-- **Unconditional existence of a rank-`r` CCA decomposition** whenever `SX.PosDef`,
`SY.PosDef`, and `SXY.rank = r`. -/
theorem exists_isCCADecomp_of_rank {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    (hSX : SX.PosDef) (hSY : SY.PosDef) (hr : SXY.rank = r) :
    ∃ (U : Matrix (Fin p) (Fin r) ℝ) (Λ : Fin r → ℝ) (V : Matrix (Fin q) (Fin r) ℝ),
      IsCCADecomp SX SY SXY U Λ V := by
  let W := posDefInvSqrt SX * SXY * posDefInvSqrt SY
  have hrW : W.rank = r := by
    dsimp [W]
    rw [Matrix.mul_assoc, rank_mul_left_eq_of_mul_eq_one hSX.covSqrt_mul_posDefInvSqrt,
      rank_mul_right_eq_of_mul_eq_one hSY.posDefInvSqrt_mul_covSqrt, hr]
  have hr_min : r ≤ min p q := by
    rw [← hrW]
    exact _root_.le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  let D := Matrix.canonicalThinSVD W
  have hD : D.IsOrderedThinSVD W := Matrix.isOrderedThinSVD_canonicalThinSVD W
  let Ur := D.U.submatrix id (Fin.castLE hr_min)
  let Vr := D.V.submatrix id (Fin.castLE hr_min)
  let U := posDefInvSqrt SX * Ur
  let Λ : Fin r → ℝ := fun k ↦ D.s (Fin.castLE hr_min k)
  let V := posDefInvSqrt SY * Vr
  have hsub_ortho : ∀ {m : ℕ} {Q : Matrix (Fin m) (Fin (min p q)) ℝ},
      Q.IsOrthonormalCols → (Q.submatrix id (Fin.castLE hr_min)).IsOrthonormalCols := by
    intro m Q hQ
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ)
      (Fin.castLE hr_min a)) (Fin.castLE hr_min b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hr_min).eq_iff] using hab
  have hUr : Ur.IsOrthonormalCols := hsub_ortho hD.1.1
  have hVr : Vr.IsOrthonormalCols := hsub_ortho hD.1.2.1
  have hUgram : Uᵀ * SX * U = 1 := by
    dsimp [U]
    rw [Matrix.transpose_mul, hSX.isSymm_posDefInvSqrt.eq]
    calc Urᵀ * posDefInvSqrt SX * SX * (posDefInvSqrt SX * Ur)
        = Urᵀ * (posDefInvSqrt SX * SX * posDefInvSqrt SX) * Ur := by
            simp only [Matrix.mul_assoc]
      _ = Urᵀ * Ur := by rw [posDefInvSqrt_mul_self_mul_posDefInvSqrt hSX, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hUr
  have hVgram : Vᵀ * SY * V = 1 := by
    dsimp [V]
    rw [Matrix.transpose_mul, hSY.isSymm_posDefInvSqrt.eq]
    calc Vrᵀ * posDefInvSqrt SY * SY * (posDefInvSqrt SY * Vr)
        = Vrᵀ * (posDefInvSqrt SY * SY * posDefInvSqrt SY) * Vr := by
            simp only [Matrix.mul_assoc]
      _ = Vrᵀ * Vr := by rw [posDefInvSqrt_mul_self_mul_posDefInvSqrt hSY, Matrix.mul_one]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hVr
  have hΛpos : ∀ k, 0 < Λ k := fun k ↦ by
    dsimp [Λ]
    exact (hD.singularValues_pos_iff_lt_rank (Fin.castLE hr_min k)).mpr (hrW.symm ▸ k.2)
  have hΛanti : Antitone Λ := fun a b hab ↦
    hD.2 (show Fin.castLE hr_min a ≤ Fin.castLE hr_min b from hab)
  have hW_sub : W = Ur * Matrix.diagonal Λ * Vrᵀ := by
    rw [hD.1.2.2.2]
    ext i j
    rw [CompactSVD.eval_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Ur, Vr, Matrix.submatrix_apply,
      id_eq, Λ]
    let S_lt : Finset (Fin (min p q)) := Finset.univ.filter fun k : Fin (min p q) ↦ k.1 < r
    rw [← Finset.sum_subset (Finset.subset_univ S_lt)]
    · symm
      refine Finset.sum_bij (fun k _ ↦ Fin.castLE hr_min k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hr_min h)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun _ _ ↦ rfl
    · intro k _ hk
      have hk_ge : W.rank ≤ k.1 := by
        have hnk : ¬ k.1 < r := by simpa [S_lt] using hk
        omega
      have hk0 : D.s k = 0 := by
        have hle := hD.1.2.2.1 k
        have hn : ¬ 0 < D.s k := by
          rw [hD.singularValues_pos_iff_lt_rank]
          exact not_lt.mpr hk_ge
        linarith
      simp [hk0]
  have hSXY : SXY = SX * U * Matrix.diagonal Λ * Vᵀ * SY := by
    have hc : SXY = covSqrt SX * W * covSqrt SY := by
      dsimp [W]
      calc SXY
          = (1 : Matrix (Fin p) (Fin p) ℝ) * SXY * (1 : Matrix (Fin q) (Fin q) ℝ) := by
              rw [Matrix.one_mul, Matrix.mul_one]
        _ = (covSqrt SX * posDefInvSqrt SX) * SXY * (posDefInvSqrt SY * covSqrt SY) := by
              rw [hSX.covSqrt_mul_posDefInvSqrt, hSY.posDefInvSqrt_mul_covSqrt]
        _ = covSqrt SX * (posDefInvSqrt SX * SXY * posDefInvSqrt SY) * covSqrt SY := by
              simp only [Matrix.mul_assoc]
    rw [hc, hW_sub]
    have hcovU : covSqrt SX * Ur = SX * U := by
      dsimp [U]
      rw [← Matrix.mul_assoc, ← self_mul_posDefInvSqrt_right hSX]
    have hVcov : Vrᵀ * covSqrt SY = Vᵀ * SY := by
      dsimp [V]
      rw [Matrix.transpose_mul, hSY.isSymm_posDefInvSqrt.eq, Matrix.mul_assoc,
        posDefInvSqrt_mul_self_left hSY]
    calc covSqrt SX * (Ur * Matrix.diagonal Λ * Vrᵀ) * covSqrt SY
        = (covSqrt SX * Ur) * Matrix.diagonal Λ * (Vrᵀ * covSqrt SY) := by
            simp only [Matrix.mul_assoc]
      _ = (SX * U) * Matrix.diagonal Λ * (Vᵀ * SY) := by rw [hcovU, hVcov]
      _ = SX * U * Matrix.diagonal Λ * Vᵀ * SY := by simp only [Matrix.mul_assoc]
  exact ⟨U, Λ, V, hUgram, hVgram, hΛpos, hΛanti, hSXY⟩

/-- General variational upper bound: for any `α : Fin p → ℝ` and `β : Fin q → ℝ`,
`|α ⬝ᵥ SXY *ᵥ β| ≤ Λ 0 * √(α ⬝ᵥ SX *ᵥ α) * √(β ⬝ᵥ SY *ᵥ β)`. -/
theorem IsCCADecomp.abs_dotProduct_mulVec_le {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) (hSY : SY.PosDef)
    (hr : 0 < r) (α : Fin p → ℝ) (β : Fin q → ℝ) :
    |α ⬝ᵥ SXY *ᵥ β| ≤
      Λ ⟨0, hr⟩ * Real.sqrt (α ⬝ᵥ SX *ᵥ α) * Real.sqrt (β ⬝ᵥ SY *ᵥ β) := by
  let W := posDefInvSqrt SX * SXY * posDefInvSqrt SY
  let a : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (covSqrt SX *ᵥ α)
  let b : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (covSqrt SY *ᵥ β)
  have hnorm_a : ‖a‖ = Real.sqrt (α ⬝ᵥ SX *ᵥ α) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    have hsq : ∑ i : Fin p, ‖a i‖ ^ 2 = (covSqrt SX *ᵥ α) ⬝ᵥ (covSqrt SX *ᵥ α) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [a, sq]
    rw [hsq, dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_covSqrt SX).eq,
      Matrix.mulVec_mulVec, hSX.posSemidef.covSqrt_mul_self, dotProduct_comm]
  have hnorm_b : ‖b‖ = Real.sqrt (β ⬝ᵥ SY *ᵥ β) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    have hsq : ∑ j : Fin q, ‖b j‖ ^ 2 = (covSqrt SY *ᵥ β) ⬝ᵥ (covSqrt SY *ᵥ β) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [b, sq]
    rw [hsq, dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_covSqrt SY).eq,
      Matrix.mulVec_mulVec, hSY.posSemidef.covSqrt_mul_self, dotProduct_comm]
  have hinner : α ⬝ᵥ SXY *ᵥ β = ⟪a, W.toEuclideanLin b⟫_ℝ := by
    have hWcov : covSqrt SX * W * covSqrt SY = SXY := by
      dsimp [W]
      calc covSqrt SX * (posDefInvSqrt SX * SXY * posDefInvSqrt SY) * covSqrt SY
          = (covSqrt SX * posDefInvSqrt SX) * SXY * (posDefInvSqrt SY * covSqrt SY) := by
              simp only [Matrix.mul_assoc]
        _ = SXY := by
              rw [hSX.covSqrt_mul_posDefInvSqrt, hSY.posDefInvSqrt_mul_covSqrt,
                Matrix.one_mul, Matrix.mul_one]
    calc α ⬝ᵥ SXY *ᵥ β
        = α ⬝ᵥ (covSqrt SX * W * covSqrt SY) *ᵥ β := by rw [hWcov]
      _ = α ⬝ᵥ covSqrt SX *ᵥ (W *ᵥ (covSqrt SY *ᵥ β)) := by
            simp only [← Matrix.mulVec_mulVec]
      _ = (covSqrt SX *ᵥ α) ⬝ᵥ (W *ᵥ (covSqrt SY *ᵥ β)) := by
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_covSqrt SX).eq]
      _ = ⟪a, W.toEuclideanLin b⟫_ℝ := by
            rw [PiLp.inner_apply]
            simp only [RCLike.inner_apply, conj_trivial, a, b, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hspec : ‖W.toEuclideanLin.toContinuousLinearMap‖ = Λ ⟨0, hr⟩ := by
    have hW_sv := h.singularValues_eq hSX hSY ⟨0, hr⟩
    rw [ccaCorrelation_def, Matrix.singularValue_zero_eq_spectralNorm,
      Matrix.spectralNorm_def] at hW_sv
    exact hW_sv.symm
  have hcs := abs_real_inner_le_norm a (W.toEuclideanLin b)
  have hnorm_Wb : ‖W.toEuclideanLin b‖ ≤
      ‖W.toEuclideanLin.toContinuousLinearMap‖ * ‖b‖ :=
    W.toEuclideanLin.toContinuousLinearMap.le_opNorm b
  rw [← hinner] at hcs
  rw [hspec, hnorm_b] at hnorm_Wb
  calc |α ⬝ᵥ SXY *ᵥ β| ≤ ‖a‖ * ‖W.toEuclideanLin b‖ := hcs
    _ ≤ ‖a‖ * (Λ ⟨0, hr⟩ * Real.sqrt (β ⬝ᵥ SY *ᵥ β)) :=
        mul_le_mul_of_nonneg_left hnorm_Wb (norm_nonneg a)
    _ = Λ ⟨0, hr⟩ * Real.sqrt (α ⬝ᵥ SX *ᵥ α) * Real.sqrt (β ⬝ᵥ SY *ᵥ β) := by
        rw [hnorm_a]; ring

/-- Variational correlation bound `|ccaVariationalObj SX SY SXY α β| ≤ Λ 0`. -/
theorem IsCCADecomp.abs_ccaVariationalObj_le {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hSX : SX.PosDef) (hSY : SY.PosDef)
    (hr : 0 < r) (α : Fin p → ℝ) (β : Fin q → ℝ) :
    |ccaVariationalObj SX SY SXY α β| ≤ Λ ⟨0, hr⟩ := by
  rw [ccaVariationalObj_def, abs_div]
  set d := Real.sqrt (α ⬝ᵥ SX *ᵥ α) * Real.sqrt (β ⬝ᵥ SY *ᵥ β)
  have hd : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hd]
  by_cases hd0 : d = 0
  · simp only [hd0, div_zero]
    exact (h.2.2.1 ⟨0, hr⟩).le
  · rw [div_le_iff₀ (lt_of_le_of_ne hd (Ne.symm hd0))]
    simpa [d, mul_assoc] using h.abs_dotProduct_mulVec_le hSX hSY hr α β

/-- `SX`-orthonormality of the columns of `U`: `(U · i) ⬝ᵥ SX *ᵥ (U · j) = δ_{ij}`. -/
theorem IsCCADecomp.dotProduct_col_U {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (i j : Fin r) :
    (fun k ↦ U k i) ⬝ᵥ SX *ᵥ (fun k ↦ U k j) = if i = j then 1 else 0 := by
  have hij := congrFun (congrFun (Matrix.mul_assoc Uᵀ SX U ▸ h.1) i) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.one_apply] using hij

/-- `SY`-orthonormality of the columns of `V`: `(V · i) ⬝ᵥ SY *ᵥ (V · j) = δ_{ij}`. -/
theorem IsCCADecomp.dotProduct_col_V {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (i j : Fin r) :
    (fun k ↦ V k i) ⬝ᵥ SY *ᵥ (fun k ↦ V k j) = if i = j then 1 else 0 := by
  have hij := congrFun (congrFun (Matrix.mul_assoc Vᵀ SY V ▸ h.2.1) i) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.one_apply] using hij

/-- Canonical correlation pairing `(U · i) ⬝ᵥ SXY *ᵥ (V · j) = δ_{ij} Λ i`. -/
theorem IsCCADecomp.dotProduct_col_U_cross_col_V {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (i j : Fin r) :
    (fun k ↦ U k i) ⬝ᵥ SXY *ᵥ (fun k ↦ V k j) = if i = j then Λ i else 0 := by
  have hM : Uᵀ * (SXY * V) = Matrix.diagonal Λ := by
    rw [h.2.2.2.2]
    calc Uᵀ * (SX * U * Matrix.diagonal Λ * Vᵀ * SY * V)
        = (Uᵀ * SX * U) * Matrix.diagonal Λ * (Vᵀ * SY * V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal Λ := by rw [h.1, h.2.1, Matrix.one_mul, Matrix.mul_one]
  have hij := congrFun (congrFun hM i) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply] using hij

/-- The leading canonical direction pair `(U · 0, V · 0)` attains `ccaVariationalObj = Λ 0`. -/
theorem IsCCADecomp.ccaVariationalObj_leading {p q r : ℕ} {SX : Matrix (Fin p) (Fin p) ℝ}
    {SY : Matrix (Fin q) (Fin q) ℝ} {SXY : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {Λ : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    (h : IsCCADecomp SX SY SXY U Λ V) (hr : 0 < r) :
    ccaVariationalObj SX SY SXY (fun i ↦ U i ⟨0, hr⟩) (fun j ↦ V j ⟨0, hr⟩) = Λ ⟨0, hr⟩ := by
  rw [ccaVariationalObj_def, h.dotProduct_col_U_cross_col_V, h.dotProduct_col_U,
    h.dotProduct_col_V]
  simp

/-- **Simultaneous sign-flip uniqueness of the leading canonical direction pair**: under a strict
leading gap `HasLeadingCCAGap Λ₁ 0` (so `r = 1` or `Λ₁ 1 < Λ₁ 0`), any two CCA decompositions
of `(SX, SY, SXY)` agree in their leading canonical directions `(U · 0, V · 0)` up to a shared
sign `w ∈ {1, -1}`. -/
theorem IsCCADecomp.exists_sign_leading_eq_of_gap {p q r : ℕ}
    {SX : Matrix (Fin p) (Fin p) ℝ} {SY : Matrix (Fin q) (Fin q) ℝ}
    {SXY : Matrix (Fin p) (Fin q) ℝ} {U₁ U₂ : Matrix (Fin p) (Fin r) ℝ} {Λ₁ Λ₂ : Fin r → ℝ}
    {V₁ V₂ : Matrix (Fin q) (Fin r) ℝ}
    (h₁ : IsCCADecomp SX SY SXY U₁ Λ₁ V₁) (h₂ : IsCCADecomp SX SY SXY U₂ Λ₂ V₂)
    (hSX : SX.PosDef) (hSY : SY.PosDef) (hgap : HasLeadingCCAGap Λ₁ 0) :
    ∃ w : ℝ, (w = 1 ∨ w = -1) ∧
      (fun i ↦ U₂ i ⟨0, hgap.rank_pos⟩) = w • (fun i ↦ U₁ i ⟨0, hgap.rank_pos⟩) ∧
      (fun j ↦ V₂ j ⟨0, hgap.rank_pos⟩) = w • (fun j ↦ V₁ j ⟨0, hgap.rank_pos⟩) := by
  have hr : 0 < r := hgap.rank_pos
  have hr_min : r ≤ min p q := h₁.le_min hSX hSY
  obtain ⟨D₁, hD₁, hU₁, hV₁, hs₁⟩ := h₁.exists_isOrderedThinSVD_whiten hSX hSY
  obtain ⟨D₂, hD₂, hU₂, hV₂, hs₂⟩ := h₂.exists_isOrderedThinSVD_whiten hSX hSY
  let k0 : Fin (min p q) := ⟨0, lt_of_lt_of_le hr hr_min⟩
  have hpos : 0 < D₁.s k0 := by
    simp only [hs₁ k0, k0, hr, ↓reduceDIte]
    exact h₁.2.2.1 ⟨0, hr⟩
  have hsimple : ∀ j ≠ k0, D₁.s j ≠ D₁.s k0 := by
    intro j hj
    simp only [hs₁ j, hs₁ k0, k0, hr, ↓reduceDIte]
    by_cases hjr : j.1 < r
    · simp only [hjr, ↓reduceDIte]
      rcases r with _ | (_ | m)
      · exact False.elim hgap
      · exfalso
        apply hj
        ext
        dsimp [k0]
        omega
      · have hjpos : 1 ≤ j.1 := by
          by_contra hlt
          apply hj
          ext
          dsimp [k0]
          omega
        have hΛj : Λ₁ ⟨j.1, hjr⟩ ≤ Λ₁ 1 :=
          h₁.2.2.2.1 (show (1 : Fin (m + 2)) ≤ ⟨j.1, hjr⟩ from hjpos)
        have hgap' : 0 < Λ₁ 0 - Λ₁ 1 := hgap
        change Λ₁ ⟨j.1, hjr⟩ ≠ Λ₁ 0
        linarith
    · simp only [hjr, ↓reduceDIte]
      exact (h₁.2.2.1 ⟨0, hr⟩).ne
  obtain ⟨w, hw, hwU, hwV⟩ :=
    hD₁.1.exists_sign_col_eq_of_simple_pos hD₂.1 k0 hpos (hD₁.singularValues_unique hD₂) hsimple
  have hUeq : (covSqrt SX * U₂).col ⟨0, hr⟩ = w • (covSqrt SX * U₁).col ⟨0, hr⟩ := by
    ext i
    have hi1 := hU₁ i k0 hr
    have hi2 := hU₂ i k0 hr
    have hiw := congrFun hwU i
    simpa only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hi1, hi2] using hiw
  have hVeq : (covSqrt SY * V₂).col ⟨0, hr⟩ = w • (covSqrt SY * V₁).col ⟨0, hr⟩ := by
    ext j
    have hj1 := hV₁ j k0 hr
    have hj2 := hV₂ j k0 hr
    have hjw := congrFun hwV j
    simpa only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hj1, hj2] using hjw
  have hU_sol : (fun i ↦ U₂ i ⟨0, hr⟩) = w • (fun i ↦ U₁ i ⟨0, hr⟩) := by
    have hmul : covSqrt SX *ᵥ (fun i ↦ U₂ i ⟨0, hr⟩) =
        covSqrt SX *ᵥ (w • (fun i ↦ U₁ i ⟨0, hr⟩)) := by
      ext i
      have hi := congrFun hUeq i
      simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, Finset.mul_sum,
        mul_left_comm w] using hi
    have hinv := congrArg (posDefInvSqrt SX *ᵥ ·) hmul
    simpa only [Matrix.mulVec_mulVec, hSX.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec] using hinv
  have hV_sol : (fun j ↦ V₂ j ⟨0, hr⟩) = w • (fun j ↦ V₁ j ⟨0, hr⟩) := by
    have hmul : covSqrt SY *ᵥ (fun j ↦ V₂ j ⟨0, hr⟩) =
        covSqrt SY *ᵥ (w • (fun j ↦ V₁ j ⟨0, hr⟩)) := by
      ext j
      have hj := congrFun hVeq j
      simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, Finset.mul_sum,
        mul_left_comm w] using hj
    have hinv := congrArg (posDefInvSqrt SY *ᵥ ·) hmul
    simpa only [Matrix.mulVec_mulVec, hSY.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec] using hinv
  exact ⟨w, hw, hU_sol, hV_sol⟩

/-- Outer-product invariance `α₂ ⊗ β₂ = α₁ ⊗ β₁` of the leading canonical pair under a strict
leading gap. -/
theorem IsCCADecomp.vecMulVec_leading_eq_of_gap {p q r : ℕ}
    {SX : Matrix (Fin p) (Fin p) ℝ} {SY : Matrix (Fin q) (Fin q) ℝ}
    {SXY : Matrix (Fin p) (Fin q) ℝ} {U₁ U₂ : Matrix (Fin p) (Fin r) ℝ} {Λ₁ Λ₂ : Fin r → ℝ}
    {V₁ V₂ : Matrix (Fin q) (Fin r) ℝ}
    (h₁ : IsCCADecomp SX SY SXY U₁ Λ₁ V₁) (h₂ : IsCCADecomp SX SY SXY U₂ Λ₂ V₂)
    (hSX : SX.PosDef) (hSY : SY.PosDef) (hgap : HasLeadingCCAGap Λ₁ 0) :
    Matrix.vecMulVec (fun i ↦ U₂ i ⟨0, hgap.rank_pos⟩) (fun j ↦ V₂ j ⟨0, hgap.rank_pos⟩) =
      Matrix.vecMulVec (fun i ↦ U₁ i ⟨0, hgap.rank_pos⟩) (fun j ↦ V₁ j ⟨0, hgap.rank_pos⟩) := by
  obtain ⟨w, hw, hU, hV⟩ := h₁.exists_sign_leading_eq_of_gap h₂ hSX hSY hgap
  ext i j
  simp only [Matrix.vecMulVec_apply, hU, hV, Pi.smul_apply, smul_eq_mul]
  rcases hw with rfl | rfl <;> ring

end WhiteningAndSpectral

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

/-- Positive non-vacuity witness: a strictly gapped `2 × 2` rank-`2` CCA model with block
positive-definite joint covariance matrix and leading gap `1 / 4 < 2 / 3 - 1 / 3`. -/
theorem exists_isCCADecomp_fin_two_witness :
    ∃ (SX SY SXY U V : Matrix (Fin 2) (Fin 2) ℝ) (Λ : Fin 2 → ℝ),
      SX.PosDef ∧ SY.PosDef ∧
      (Matrix.fromBlocks SX SXY SXYᵀ SY).PosDef ∧
      IsCCADecomp SX SY SXY U Λ V ∧
      HasLeadingCCAGap Λ (1 / 4) := by
  let SX : Matrix (Fin 2) (Fin 2) ℝ := 1
  let SY : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Λ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let SXY : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal Λ
  have hΛpos : ∀ k : Fin 2, 0 < Λ k := fun k ↦ by fin_cases k <;> norm_num [Λ]
  have hΛanti : Antitone Λ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Λ]; norm_num
  have hpd : (Matrix.fromBlocks SX SXY SXYᵀ SY).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose]
      simp [SX, SY, SXY]
    · simp only [star_trivial]
      let u : Fin 2 → ℝ := x ∘ Sum.inl
      let v : Fin 2 → ℝ := x ∘ Sum.inr
      have hquad : x ⬝ᵥ Matrix.fromBlocks SX SXY SXYᵀ SY *ᵥ x =
          (u 0 ^ 2 + (4 / 3 : ℝ) * u 0 * v 0 + v 0 ^ 2) +
          (u 1 ^ 2 + (2 / 3 : ℝ) * u 1 * v 1 + v 1 ^ 2) := by
        have hxelim : x = Sum.elim u v := by ext (i | i) <;> rfl
        rw [hxelim, dotProduct_fromBlocks_mulVec]
        simp only [SX, SY, SXY, Λ, Matrix.one_mulVec, Matrix.mulVec_diagonal, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hquad]
      have hsq0 : (u 0 + (2 / 3 : ℝ) * v 0) ^ 2 + (5 / 9 : ℝ) * v 0 ^ 2 =
          u 0 ^ 2 + (4 / 3 : ℝ) * u 0 * v 0 + v 0 ^ 2 := by ring
      have hsq1 : (u 1 + (1 / 3 : ℝ) * v 1) ^ 2 + (8 / 9 : ℝ) * v 1 ^ 2 =
          u 1 ^ 2 + (2 / 3 : ℝ) * u 1 * v 1 + v 1 ^ 2 := by ring
      rw [← hsq0, ← hsq1]
      have hne : u 0 ≠ 0 ∨ v 0 ≠ 0 ∨ u 1 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hx
        ext (i | i)
        · fin_cases i <;> [exact h0.1; exact h0.2.2.1]
        · fin_cases i <;> [exact h0.2.1; exact h0.2.2.2]
      rcases hne with hu0 | hv0 | hu1 | hv1
      · by_cases hv : v 0 = 0
        · have : 0 < (u 0 + (2 / 3 : ℝ) * v 0) ^ 2 := sq_pos_of_ne_zero (by simpa [hv] using hu0)
          nlinarith [sq_nonneg (v 0), sq_nonneg (u 1 + (1 / 3 : ℝ) * v 1), sq_nonneg (v 1)]
        · have : 0 < (5 / 9 : ℝ) * v 0 ^ 2 := by positivity
          nlinarith [sq_nonneg (u 0 + (2 / 3 : ℝ) * v 0),
            sq_nonneg (u 1 + (1 / 3 : ℝ) * v 1), sq_nonneg (v 1)]
      · have : 0 < (5 / 9 : ℝ) * v 0 ^ 2 := by positivity
        nlinarith [sq_nonneg (u 0 + (2 / 3 : ℝ) * v 0),
          sq_nonneg (u 1 + (1 / 3 : ℝ) * v 1), sq_nonneg (v 1)]
      · by_cases hv : v 1 = 0
        · have : 0 < (u 1 + (1 / 3 : ℝ) * v 1) ^ 2 := sq_pos_of_ne_zero (by simpa [hv] using hu1)
          nlinarith [sq_nonneg (v 0), sq_nonneg (u 0 + (2 / 3 : ℝ) * v 0), sq_nonneg (v 1)]
        · have : 0 < (8 / 9 : ℝ) * v 1 ^ 2 := by positivity
          nlinarith [sq_nonneg (u 0 + (2 / 3 : ℝ) * v 0), sq_nonneg (v 0),
            sq_nonneg (u 1 + (1 / 3 : ℝ) * v 1)]
      · have : 0 < (8 / 9 : ℝ) * v 1 ^ 2 := by positivity
        nlinarith [sq_nonneg (u 0 + (2 / 3 : ℝ) * v 0), sq_nonneg (v 0),
          sq_nonneg (u 1 + (1 / 3 : ℝ) * v 1)]
  refine ⟨SX, SY, SXY, 1, 1, Λ, Matrix.PosDef.one, Matrix.PosDef.one, hpd, ?_, ?_⟩
  · refine ⟨by simp [SX], by simp [SY], hΛpos, hΛanti, by simp [SX, SY, SXY]⟩
  · simp only [hasLeadingCCAGap_add_two, Λ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Sharpness witness for leading-eigengap uniqueness: when `Λ = ![1 / 2, 1 / 2]` has zero gap,
both `1` and `Matrix.givensFinTwo` yield valid CCA decompositions of `(1, 1, (1 / 2) • 1)` whose
leading canonical vectors are not scalar multiples of each other. -/
theorem exists_distinct_leading_isCCADecomp_of_tied_fin_two :
    ∃ (SX SY SXY U₁ U₂ V₁ V₂ : Matrix (Fin 2) (Fin 2) ℝ) (Λ : Fin 2 → ℝ),
      SX.PosDef ∧ SY.PosDef ∧
      IsCCADecomp SX SY SXY U₁ Λ V₁ ∧
      IsCCADecomp SX SY SXY U₂ Λ V₂ ∧
      ¬ HasLeadingCCAGap Λ 0 ∧
      ∀ w : ℝ, (fun i ↦ U₂ i 0) ≠ w • (fun i ↦ U₁ i 0) := by
  let SX : Matrix (Fin 2) (Fin 2) ℝ := 1
  let SY : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Λ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let SXY : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let G := Matrix.givensFinTwo
  have hG : Gᵀ * G = 1 := Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo
  have hGGt : G * Gᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hG)
  have hdiag : Matrix.diagonal Λ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Λ]
  have hdecomp₁ : IsCCADecomp SX SY SXY 1 Λ 1 := by
    refine ⟨by simp [SX], by simp [SY], fun _ ↦ by norm_num [Λ], antitone_const, ?_⟩
    simp [SX, SY, SXY, hdiag]
  have hdecomp₂ : IsCCADecomp SX SY SXY G Λ G := by
    refine ⟨?_, ?_, fun _ ↦ by norm_num [Λ], antitone_const, ?_⟩
    · simpa [SX] using hG
    · simpa [SY] using hG
    · rw [hdiag]
      simp only [SX, SY, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hGGt]
      rfl
  have hnot_gap : ¬ HasLeadingCCAGap Λ 0 := by
    simp [hasLeadingCCAGap_add_two, Λ]
  have hnot_smul : ∀ w : ℝ, (fun i ↦ G i 0) ≠ w • (fun i ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0) := by
    intro w hw
    have h1 := congrFun hw 1
    simp only [G, Matrix.givensFinTwo_def, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h1
    norm_num at h1
  exact ⟨SX, SY, SXY, 1, G, 1, G, Λ, Matrix.PosDef.one, Matrix.PosDef.one,
    hdecomp₁, hdecomp₂, hnot_gap, hnot_smul⟩

end Witnesses

end Matrix
