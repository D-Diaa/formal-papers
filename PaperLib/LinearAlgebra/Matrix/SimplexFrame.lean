module

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Simplex Equiangular Frames and Tall Polar Factorizations

Theory of centered real $K$-simplex equiangular frames embedded in finite-dimensional Euclidean
spaces $\mathbb{R}^\iota$ of ambient dimension $|\iota| \ge K - 1$, including their isometric
consensus-projection and Gram-matrix characterizations, geometric and tight-frame identities,
existence and dimension obstructions, orthogonal rotational equivalence up to the orthogonal group,
concrete low-dimensional witnesses, and tall polar square-root factorizations.

## Main declarations

* **Simplex frame predicate and Gram characterization**:
  `Matrix.IsSimplexFrame`, `Matrix.isSimplexFrame_def`,
  `Matrix.isSimplexFrame_iff_transpose_mul_self`, `Matrix.isSimplexFrame_fin_iff`.
* **Geometric, tight-frame, and rotational equivalence properties**:
  `Matrix.IsSimplexFrame.card_ge_two`, `Matrix.IsSimplexFrame.card_sub_one_le`,
  `Matrix.IsSimplexFrame.dotProduct_col_self`, `Matrix.IsSimplexFrame.norm_col`,
  `Matrix.IsSimplexFrame.dotProduct_col_ne`, `Matrix.IsSimplexFrame.sum_cols_eq_zero`,
  `Matrix.IsSimplexFrame.mul_transpose_mul`,
  `Matrix.IsSimplexFrame.mul_transpose_of_card_eq_sub_one`,
  `Matrix.IsSimplexFrame.exists_orthogonal_mul_eq`.
* **Existence, obstructions, and concrete witnesses**:
  `Matrix.exists_isSimplexFrame`, `Matrix.exists_isSimplexFrame_fin`,
  `Matrix.not_isSimplexFrame_of_card_lt`, `Matrix.not_isSimplexFrame_zero`,
  `Matrix.isSimplexFrame_fin_two_one`, `Matrix.isSimplexFrame_fin_four_six_signs`.
* **Polar square-root factorization**:
  `Matrix.exists_isometry_mul_cfcSqrt_eq`.
-/

public section

noncomputable section

namespace Matrix

open scoped BigOperators InnerProductSpace

section DefAndGram

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A real `ι × κ` matrix `M` forms a centered `(Fintype.card κ)`-simplex equiangular frame in
`ℝ^ι` when `2 ≤ Fintype.card κ`, `Fintype.card κ - 1 ≤ Fintype.card ι`, and
`M = √(K / (K - 1)) • (P * consensusProjMatrix κ)` where either `K ≤ Fintype.card ι` with
`Pᵀ * P = 1`, or `Fintype.card ι + 1 = K` with `[Pᵀ, consensusUnitVec κ]` orthogonal. -/
def IsSimplexFrame (M : Matrix ι κ ℝ) : Prop :=
  2 ≤ Fintype.card κ ∧ Fintype.card κ - 1 ≤ Fintype.card ι ∧
    ∃ P : Matrix ι κ ℝ,
      M = Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
        (P * consensusProjMatrix κ) ∧
      ((Fintype.card κ ≤ Fintype.card ι ∧ Pᵀ * P = 1) ∨
        (Fintype.card ι + 1 = Fintype.card κ ∧
          let U : Matrix (Option ι) κ ℝ :=
            Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j)
          Uᵀ * U = 1 ∧ U * Uᵀ = 1))

/-- Definitional unfolding of `Matrix.IsSimplexFrame`. -/
theorem isSimplexFrame_def (M : Matrix ι κ ℝ) :
    IsSimplexFrame M ↔
      2 ≤ Fintype.card κ ∧ Fintype.card κ - 1 ≤ Fintype.card ι ∧
        ∃ P : Matrix ι κ ℝ,
          M = Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
            (P * consensusProjMatrix κ) ∧
          ((Fintype.card κ ≤ Fintype.card ι ∧ Pᵀ * P = 1) ∨
            (Fintype.card ι + 1 = Fintype.card κ ∧
              let U : Matrix (Option ι) κ ℝ :=
                Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j)
              Uᵀ * U = 1 ∧ U * Uᵀ = 1)) :=
  Iff.rfl

private lemma transpose_mul_self_eq_zero_iff {α β : Type*} [Fintype α]
    (D : Matrix α β ℝ) : Dᵀ * D = 0 ↔ D = 0 := by
  refine ⟨fun hD ↦ ?_, fun hD ↦ by rw [hD, transpose_zero, Matrix.zero_mul]⟩
  ext i j
  have hjj : ∑ a : α, D a j * D a j = 0 := by
    simpa [Matrix.mul_apply, transpose_apply] using congrFun (congrFun hD j) j
  have hsq : D i j * D i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_self_nonneg (D a j)).mp hjj i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hsq

omit [DecidableEq ι] [DecidableEq κ] in
private lemma option_block_transpose_mul_self (P : Matrix ι κ ℝ) :
    (Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j))ᵀ *
      (Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j)) =
      Pᵀ * P + vecMulVec (consensusUnitVec κ) (consensusUnitVec κ) := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, Fintype.sum_option,
    Option.elim_none, Option.elim_some, Matrix.add_apply, vecMulVec_apply, add_comm]

omit [Fintype ι] [DecidableEq κ] in
private lemma option_block_mul_transpose (P : Matrix ι κ ℝ) [Nonempty κ] :
    let U : Matrix (Option ι) κ ℝ :=
      Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j)
    (U * Uᵀ = 1) ↔
      (P * Pᵀ = 1 ∧ P *ᵥ consensusUnitVec κ = 0) := by
  intro U
  constructor
  · intro hU
    refine ⟨?_, ?_⟩
    · ext i₁ i₂
      have h12 := congrFun (congrFun hU (some i₁)) (some i₂)
      simpa [U, Function.swap, Matrix.mul_apply, Matrix.one_apply] using h12
    · ext i
      have hi0 := congrFun (congrFun hU (some i)) none
      simpa [U, Function.swap, Matrix.mul_apply, mulVec, dotProduct] using hi0
  · rintro ⟨hPP, hPr⟩
    ext x₁ x₂
    rcases x₁ with _ | i₁ <;> rcases x₂ with _ | i₂
    · simpa [U, Function.swap, Matrix.mul_apply, dotProduct] using
        (consensusUnitVec_dotProduct_self (ι := κ))
    · have hi2 := congrFun hPr i₂
      simpa [U, Function.swap, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using hi2
    · have hi1 := congrFun hPr i₁
      simpa [U, Function.swap, Matrix.mul_apply, mulVec, dotProduct] using hi1
    · have h12 := congrFun (congrFun hPP i₁) i₂
      simpa [U, Function.swap, Matrix.mul_apply, Matrix.one_apply] using h12

private lemma exists_nontrivial_mulVec_eq_zero_of_card_lt
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix β α ℝ)
    (hlt : Fintype.card β < Fintype.card α) :
    ∃ v : α → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  let T : (α → ℝ) →ₗ[ℝ] (β → ℝ) := A.mulVecLin
  have hrk : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) =
      Fintype.card α := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank ℝ (LinearMap.range T) ≤ Fintype.card β := by
    simpa [Module.finrank_pi] using (Submodule.finrank_le (LinearMap.range T))
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

private lemma exists_unit_dotProduct_mulVec_eq_zero_of_card_lt
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix β α ℝ)
    (hlt : Fintype.card β < Fintype.card α) :
    ∃ q : α → ℝ, q ⬝ᵥ q = 1 ∧ A *ᵥ q = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_nontrivial_mulVec_eq_zero_of_card_lt A hlt
  have hvv_pos : 0 < v ⬝ᵥ v := by
    have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hv_ne ?_)
    ext i
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0 i
        (Finset.mem_univ i))
  let s : ℝ := Real.sqrt (v ⬝ᵥ v)
  refine ⟨s⁻¹ • v, ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hvv_pos.le, inv_mul_cancel₀ hvv_pos.ne']
  · rw [mulVec_smul, hv_ker, smul_zero]

/-- Gram-matrix characterization of a simplex frame: `M : Matrix ι κ ℝ` satisfies `IsSimplexFrame M`
if and only if `2 ≤ Fintype.card κ` and `Mᵀ * M = (K / (K - 1)) • consensusProjMatrix κ`. -/
@[simp, grind =]
theorem isSimplexFrame_iff_transpose_mul_self (M : Matrix ι κ ℝ) :
    IsSimplexFrame M ↔
      2 ≤ Fintype.card κ ∧
        Mᵀ * M = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • consensusProjMatrix κ := by
  set K : ℕ := Fintype.card κ
  constructor
  · rintro ⟨hK, -, P, rfl, hcase⟩
    refine ⟨hK, ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) / (K - 1) := by
      have h1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
      positivity
    have hPP_proj : consensusProjMatrix κ * (Pᵀ * (P * consensusProjMatrix κ)) =
        consensusProjMatrix κ := by
      rcases hcase with ⟨-, hPP⟩ | ⟨-, hUU, -⟩
      · rw [← Matrix.mul_assoc Pᵀ P, hPP, Matrix.one_mul, consensusProjMatrix_mul_self]
      · have hP_eq : Pᵀ * P =
            1 - vecMulVec (consensusUnitVec κ) (consensusUnitVec κ) := by
          have hblock := option_block_transpose_mul_self P
          rw [hUU] at hblock
          exact eq_sub_of_add_eq hblock.symm
        rw [← consensusProjMatrix_eq_one_sub_vecMulVec] at hP_eq
        rw [← Matrix.mul_assoc Pᵀ P, hP_eq, consensusProjMatrix_mul_self,
          consensusProjMatrix_mul_self]
    rw [transpose_smul, transpose_mul, transpose_consensusProjMatrix, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hK_pos.le, Matrix.mul_assoc]
    exact congrArg (((K : ℝ) / (K - 1)) • ·) hPP_proj
  · rintro ⟨hK, hMtM⟩
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have hK_pos : (0 : ℝ) < (K : ℝ) / (K - 1) := by
      have h1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
      positivity
    have hK_inv_pos : (0 : ℝ) < ((K : ℝ) - 1) / K := by
      have h1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
      positivity
    obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := κ)
    let Q : Matrix ι (Fin (K - 1)) ℝ :=
      Real.sqrt (((K : ℝ) - 1) / K) • (M * R)
    have hQtQ : Qᵀ * Q = 1 := by
      have hscale : Real.sqrt (((K : ℝ) - 1) / K) * Real.sqrt (((K : ℝ) - 1) / K) *
          ((K : ℝ) / (K - 1)) = 1 := by
        rw [Real.mul_self_sqrt hK_inv_pos.le]
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hKm1 : (K : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr (by omega)).ne'
        field_simp
      calc Qᵀ * Q = (Real.sqrt (((K : ℝ) - 1) / K) * Real.sqrt (((K : ℝ) - 1) / K)) •
              (Rᵀ * (Mᵀ * M) * R) := by
            simp only [Q, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, Matrix.mul_assoc]
        _ = (Real.sqrt (((K : ℝ) - 1) / K) * Real.sqrt (((K : ℝ) - 1) / K) *
              ((K : ℝ) / (K - 1))) • (Rᵀ * consensusProjMatrix κ * R) := by
            rw [hMtM, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        _ = (Rᵀ * R) * (Rᵀ * R) := by
            rw [hscale, one_smul, ← hR.mul_transpose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR.transpose_mul_self, Matrix.mul_one]
    have hM_eq : M = Real.sqrt ((K : ℝ) / (K - 1)) • (Q * Rᵀ) := by
      have hscale : Real.sqrt ((K : ℝ) / (K - 1)) * Real.sqrt (((K : ℝ) - 1) / K) = 1 := by
        rw [← Real.sqrt_mul hK_pos.le]
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hKm1 : (K : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr (by omega)).ne'
        have h1 : ((K : ℝ) / (K - 1)) * (((K : ℝ) - 1) / K) = 1 := by field_simp
        rw [h1, Real.sqrt_one]
      let C := consensusProjMatrix κ
      let D : Matrix ι κ ℝ := M * (1 - C)
      have hD_zero : D = 0 := by
        rw [← transpose_mul_self_eq_zero_iff]
        have h1P : (1 - C) * C * (1 - C) = 0 := by
          simp only [C, sub_mul, mul_sub, one_mul, mul_one, consensusProjMatrix_mul_self, sub_self,
            zero_mul]
        calc Dᵀ * D = (1 - C)ᵀ * (Mᵀ * M) * (1 - C) := by
              simp only [D, transpose_mul, Matrix.mul_assoc]
          _ = ((K : ℝ) / (K - 1)) • ((1 - C) * C * (1 - C)) := by
              have hsymm : (1 - C)ᵀ = 1 - C := by
                simp only [C, transpose_sub, transpose_one, transpose_consensusProjMatrix]
              rw [hMtM, hsymm, Matrix.mul_smul, Matrix.smul_mul]
          _ = 0 := by rw [h1P, smul_zero]
      have hMP : M * C = M := by
        have hsub : M - M * C = 0 := by simpa [D, Matrix.mul_sub, Matrix.mul_one] using hD_zero
        exact (sub_eq_zero.mp hsub).symm
      calc M = M * C := hMP.symm
        _ = (Real.sqrt ((K : ℝ) / (K - 1)) * Real.sqrt (((K : ℝ) - 1) / K)) •
              (M * (R * Rᵀ)) := by
            rw [hscale, one_smul, hR.mul_transpose]
        _ = Real.sqrt ((K : ℝ) / (K - 1)) • (Q * Rᵀ) := by
            simp only [Q, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    have hcard_le : K - 1 ≤ Fintype.card ι := by
      have hinj : Function.Injective Q.mulVec := fun x y hxy ↦ by
        have h1 := congrArg (Qᵀ *ᵥ ·) hxy
        simpa [mulVec_mulVec, hQtQ, one_mulVec] using h1
      have hfin := LinearMap.finrank_le_finrank_of_injective
        (f := Q.mulVecLin) hinj
      simpa [Module.finrank_pi, Fintype.card_fin] using hfin
    refine ⟨hK, hcard_le, ?_⟩
    rcases lt_or_eq_of_le hcard_le with hlt | heq
    · have hK_le : K ≤ Fintype.card ι := by omega
      have hlt' : Fintype.card (Fin (K - 1)) < Fintype.card ι := by
        simpa only [Fintype.card_fin] using hlt
      obtain ⟨q₀, hq₀_unit, hq₀_orth⟩ := exists_unit_dotProduct_mulVec_eq_zero_of_card_lt Qᵀ hlt'
      let r : κ → ℝ := consensusUnitVec κ
      let P : Matrix ι κ ℝ := Q * Rᵀ + vecMulVec q₀ r
      have hP_proj : P * consensusProjMatrix κ = Q * Rᵀ := by
        have hRP : Rᵀ * consensusProjMatrix κ = Rᵀ := by
          rw [← hR.mul_transpose, ← Matrix.mul_assoc, hR.transpose_mul_self, Matrix.one_mul]
        have hqP : vecMulVec q₀ r * consensusProjMatrix κ = 0 := by
          ext i j
          have hrj : (consensusProjMatrix κ *ᵥ r) j = 0 := by
            rw [consensusProjMatrix_mulVec_consensusUnitVec, Pi.zero_apply]
          calc (vecMulVec q₀ r * consensusProjMatrix κ) i j
              = ∑ k, q₀ i * r k * consensusProjMatrix κ k j := by
                simp [Matrix.mul_apply, vecMulVec_apply]
            _ = q₀ i * ((consensusProjMatrix κ)ᵀ *ᵥ r) j := by
                simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = q₀ i * (consensusProjMatrix κ *ᵥ r) j := by
                rw [transpose_consensusProjMatrix]
            _ = 0 := by rw [hrj, mul_zero]
        rw [Matrix.add_mul, Matrix.mul_assoc, hRP, hqP, add_zero]
      have hPtP : Pᵀ * P = 1 := by
        have hcross₁ : (R * Qᵀ) * vecMulVec q₀ r = 0 := by
          ext j₁ j₂
          have hqj (j : Fin (K - 1)) : ∑ i, Q i j * q₀ i = 0 := by
            simpa [mulVec, dotProduct, transpose_apply] using congrFun hq₀_orth j
          calc ((R * Qᵀ) * vecMulVec q₀ r) j₁ j₂
              = ∑ i, (∑ j, R j₁ j * Q i j) * (q₀ i * r j₂) := by
                simp [Matrix.mul_apply, transpose_apply, vecMulVec_apply]
            _ = ∑ j, R j₁ j * (∑ i, Q i j * q₀ i) * r j₂ := by
                simp only [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
            _ = 0 := by simp [hqj]
        have hcross₂ : vecMulVec r q₀ * (Q * Rᵀ) = 0 := by
          have ht : ((R * Qᵀ) * vecMulVec q₀ r)ᵀ = vecMulVec r q₀ * (Q * Rᵀ) := by
            simp only [transpose_mul, transpose_transpose, transpose_vecMulVec, Matrix.mul_assoc]
          rw [← ht, hcross₁, transpose_zero]
        have hrr : vecMulVec r q₀ * vecMulVec q₀ r = vecMulVec r r := by
          rw [vecMulVec_mul_vecMulVec, hq₀_unit, one_smul]
        calc Pᵀ * P = (R * Qᵀ + vecMulVec r q₀) * (Q * Rᵀ + vecMulVec q₀ r) := by
              simp only [P, transpose_add, transpose_mul, transpose_transpose, transpose_vecMulVec]
          _ = R * (Qᵀ * Q) * Rᵀ + ((R * Qᵀ) * vecMulVec q₀ r +
                vecMulVec r q₀ * (Q * Rᵀ)) + vecMulVec r q₀ * vecMulVec q₀ r := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
              abel
          _ = R * Rᵀ + vecMulVec r r := by
              rw [hQtQ, Matrix.mul_one, hcross₁, hcross₂, hrr, add_zero, add_zero]
          _ = consensusProjMatrix κ + vecMulVec r r := by rw [hR.mul_transpose]
          _ = 1 := by rw [consensusProjMatrix_eq_one_sub_vecMulVec, sub_add_cancel]
      exact ⟨P, by rw [hP_proj, hM_eq], Or.inl ⟨hK_le, hPtP⟩⟩
    · have hcard_succ : Fintype.card ι + 1 = K := by omega
      let P : Matrix ι κ ℝ := Q * Rᵀ
      have hP_proj : P * consensusProjMatrix κ = Q * Rᵀ := by
        calc P * consensusProjMatrix κ = Q * Rᵀ * (R * Rᵀ) := by rw [hR.mul_transpose]
          _ = Q * (Rᵀ * R) * Rᵀ := by simp only [Matrix.mul_assoc]
          _ = Q * Rᵀ := by rw [hR.transpose_mul_self, Matrix.mul_one]
      have hQQt : Q * Qᵀ = 1 := by
        let e : ι ≃ Fin (K - 1) := Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
        let Q' : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ := Q.submatrix e.symm id
        have hQ'tQ' : Q'ᵀ * Q' = 1 := by
          ext a b
          have hab := congrFun (congrFun hQtQ a) b
          simp only [Q', Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
            Matrix.one_apply] at hab ⊢
          exact (e.symm.sum_comp fun i ↦ Q i a * Q i b).trans hab
        have hQ'Q't : Q' * Q'ᵀ = 1 := mul_eq_one_comm.mp hQ'tQ'
        ext i₁ i₂
        have h12 := congrFun (congrFun hQ'Q't (e i₁)) (e i₂)
        simpa [Q', Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
          e.apply_eq_iff_eq] using h12
      have hPPt : P * Pᵀ = 1 := by
        calc P * Pᵀ = Q * (Rᵀ * R) * Qᵀ := by
              simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
          _ = 1 := by rw [hR.transpose_mul_self, Matrix.mul_one, hQQt]
      have hPr : P *ᵥ consensusUnitVec κ = 0 := by
        rw [← mulVec_mulVec, hR.transpose_mulVec_consensusUnitVec, mulVec_zero]
      have hUU : (Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j))ᵀ *
          (Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j)) = 1 := by
        rw [option_block_transpose_mul_self P]
        have hPtP : Pᵀ * P = consensusProjMatrix κ := by
          calc Pᵀ * P = R * (Qᵀ * Q) * Rᵀ := by
                simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
            _ = consensusProjMatrix κ := by rw [hQtQ, Matrix.mul_one, hR.mul_transpose]
        rw [hPtP, consensusProjMatrix_eq_one_sub_vecMulVec, sub_add_cancel]
      have hUUt : (Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j)) *
          (Matrix.of fun x j ↦ Option.elim x (consensusUnitVec κ j) (fun i ↦ P i j))ᵀ = 1 :=
        (option_block_mul_transpose P).mpr ⟨hPPt, hPr⟩
      exact ⟨P, by rw [hP_proj, hM_eq], Or.inr ⟨hcard_succ, hUU, hUUt⟩⟩

/-- On `Fin p × Fin K`, `IsSimplexFrame M` holds if and only if `2 ≤ K`, `K - 1 ≤ p`, and either
`K ≤ p` with `M = √(K / (K - 1)) • (P * consensusProjMatrix (Fin K))` for some `P` with
`Pᵀ * P = 1`, or `p + 1 = K` with `[Pᵀ, consensusUnitVec (Fin K)]` in `Matrix.orthogonalGroup`. -/
theorem isSimplexFrame_fin_iff {p K : ℕ} (M : Matrix (Fin p) (Fin K) ℝ) :
    IsSimplexFrame M ↔
      2 ≤ K ∧ K - 1 ≤ p ∧
        ∃ P : Matrix (Fin p) (Fin K) ℝ,
          M = Real.sqrt ((K : ℝ) / (K - 1)) • (P * consensusProjMatrix (Fin K)) ∧
          ((K ≤ p ∧ Pᵀ * P = 1) ∨
            (∃ hpK : p + 1 = K,
              (Matrix.of fun j i : Fin (p + 1) ↦
                if h : i.1 < p then P ⟨i.1, h⟩ (Fin.cast hpK j)
                else consensusUnitVec (Fin K) (Fin.cast hpK j)) ∈
                Matrix.orthogonalGroup (Fin (p + 1)) ℝ)) := by
  classical
  simp only [isSimplexFrame_def, Fintype.card_fin]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun P ↦
    and_congr_right fun _ ↦ or_congr_right ?_
  constructor
  · rintro ⟨hpK, hUU, _hUUt⟩
    refine ⟨hpK, ?_⟩
    let Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun j i : Fin (p + 1) ↦
        if h : i.1 < p then P ⟨i.1, h⟩ (Fin.cast hpK j)
        else consensusUnitVec (Fin K) (Fin.cast hpK j)
    let U : Matrix (Option (Fin p)) (Fin K) ℝ :=
      Matrix.of fun x j ↦ Option.elim x (consensusUnitVec (Fin K) j) (fun i ↦ P i j)
    let e : Fin (p + 1) ≃ Option (Fin p) :=
      { toFun := fun i ↦ if h : i.1 < p then some ⟨i.1, h⟩ else none
        invFun := fun x ↦
          Option.elim x ⟨p, Nat.lt_succ_self p⟩ (fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        left_inv := fun i ↦ by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with h | h
          · simp [h]
          · have hi : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext h
            simp [hi]
        right_inv := fun x ↦ by
          rcases x with _ | i
          · simp
          · simp [i.2] }
    have hQ_eq : Q = (U.submatrix e (Fin.cast hpK))ᵀ := by
      ext j i
      by_cases h : i.1 < p
      · simp [Q, U, e, h]
      · simp [Q, U, e, h]
    change Q ∈ Matrix.orthogonalGroup (Fin (p + 1)) ℝ
    rw [hQ_eq, Matrix.mem_orthogonalGroup_iff]
    ext a b
    have hab := congrFun (congrFun hUU (Fin.cast hpK a)) (Fin.cast hpK b)
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.one_apply,
      Fin.ext_iff, Fin.val_cast] at hab ⊢
    exact (e.sum_comp fun x ↦ U x (Fin.cast hpK a) * U x (Fin.cast hpK b)).trans hab
  · rintro ⟨hpK, hQ⟩
    refine ⟨hpK, ?_⟩
    let U : Matrix (Option (Fin p)) (Fin K) ℝ :=
      Matrix.of fun x j ↦ Option.elim x (consensusUnitVec (Fin K) j) (fun i ↦ P i j)
    let Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun j i : Fin (p + 1) ↦
        if h : i.1 < p then P ⟨i.1, h⟩ (Fin.cast hpK j)
        else consensusUnitVec (Fin K) (Fin.cast hpK j)
    let e : Fin (p + 1) ≃ Option (Fin p) :=
      { toFun := fun i ↦ if h : i.1 < p then some ⟨i.1, h⟩ else none
        invFun := fun x ↦
          Option.elim x ⟨p, Nat.lt_succ_self p⟩ (fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        left_inv := fun i ↦ by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with h | h
          · simp [h]
          · have hi : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext h
            simp [hi]
        right_inv := fun x ↦ by
          rcases x with _ | i
          · simp
          · simp [i.2] }
    have hQ_eq : Q = (U.submatrix e (Fin.cast hpK))ᵀ := by
      ext j i
      by_cases h : i.1 < p
      · simp [Q, U, e, h]
      · simp [Q, U, e, h]
    have hQ_mem : (U.submatrix e (Fin.cast hpK))ᵀ ∈ Matrix.orthogonalGroup (Fin (p + 1)) ℝ := by
      rw [← hQ_eq]
      exact hQ
    have hQQt : (U.submatrix e (Fin.cast hpK))ᵀ * ((U.submatrix e (Fin.cast hpK))ᵀ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin (p + 1)) ℝ).mp hQ_mem
    have hQtQ : ((U.submatrix e (Fin.cast hpK))ᵀ)ᵀ * (U.submatrix e (Fin.cast hpK))ᵀ = 1 :=
      mul_eq_one_comm.mp hQQt
    refine ⟨?_, ?_⟩
    · ext a b
      have hab := congrFun (congrFun hQQt (Fin.cast hpK.symm a)) (Fin.cast hpK.symm b)
      simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.one_apply,
        Fin.cast_cast, Fin.cast_eq_self, Fin.ext_iff, Fin.val_cast] at hab ⊢
      exact (e.sum_comp fun x ↦ U x a * U x b).symm.trans hab
    · ext x y
      have hxy := congrFun (congrFun hQtQ (e.symm x)) (e.symm y)
      simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.one_apply,
        e.apply_symm_apply, e.symm.apply_eq_iff_eq] at hxy ⊢
      exact ((Fin.castOrderIso hpK).toEquiv.sum_comp fun j ↦ U x j * U y j).symm.trans hxy

end DefAndGram

section GeometricProps

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A `κ`-simplex frame requires at least `2` frame vectors (`2 ≤ Fintype.card κ`). -/
theorem IsSimplexFrame.card_ge_two {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M) :
    2 ≤ Fintype.card κ :=
  hM.1

/-- A `κ`-simplex frame in `ℝ^ι` requires ambient dimension
`Fintype.card κ - 1 ≤ Fintype.card ι`. -/
theorem IsSimplexFrame.card_sub_one_le {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M) :
    Fintype.card κ - 1 ≤ Fintype.card ι :=
  hM.2.1

/-- Every column of a simplex frame has unit Euclidean squared norm: `col k ⬝ᵥ col k = 1`. -/
theorem IsSimplexFrame.dotProduct_col_self {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M) (k : κ) :
    (fun i ↦ M i k) ⬝ᵥ (fun i ↦ M i k) = 1 := by
  obtain ⟨hK, hGram⟩ := (isSimplexFrame_iff_transpose_mul_self M).mp hM
  have hkk : (Mᵀ * M) k k =
      ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) * consensusProjMatrix κ k k := by
    rw [hGram, Matrix.smul_apply, smul_eq_mul]
  have hdot : (fun i ↦ M i k) ⬝ᵥ (fun i ↦ M i k) = (Mᵀ * M) k k := by
    simp [dotProduct, Matrix.mul_apply]
  have hKm1 : (Fintype.card κ : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Nat.one_lt_cast.mpr (by omega)).ne'
  have hK0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdot, hkk, consensusProjMatrix_apply, ite_eq_left rfl]
  field_simp

/-- Every column of a simplex frame has unit Euclidean norm:
`‖WithLp.toLp 2 (fun i ↦ M i k)‖ = 1`. -/
theorem IsSimplexFrame.norm_col {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M) (k : κ) :
    ‖WithLp.toLp 2 (fun i ↦ M i k)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
  simpa [dotProduct, sq] using hM.dotProduct_col_self k

/-- Distinct columns `k₁ ≠ k₂` of a `κ`-simplex frame have inner product
`-((card κ : ℝ) - 1)⁻¹`. -/
theorem IsSimplexFrame.dotProduct_col_ne {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M)
    {k₁ k₂ : κ} (hne : k₁ ≠ k₂) :
    (fun i ↦ M i k₁) ⬝ᵥ (fun i ↦ M i k₂) = -((Fintype.card κ : ℝ) - 1)⁻¹ := by
  obtain ⟨hK, hGram⟩ := (isSimplexFrame_iff_transpose_mul_self M).mp hM
  have h12 : (Mᵀ * M) k₁ k₂ =
      ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) * consensusProjMatrix κ k₁ k₂ := by
    rw [hGram, Matrix.smul_apply, smul_eq_mul]
  have hdot : (fun i ↦ M i k₁) ⬝ᵥ (fun i ↦ M i k₂) = (Mᵀ * M) k₁ k₂ := by
    simp [dotProduct, Matrix.mul_apply]
  have hK0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdot, h12, consensusProjMatrix_apply, ite_eq_right hne, zero_sub,
    mul_neg, div_eq_mul_inv, mul_assoc, mul_comm ((Fintype.card κ : ℝ) - 1)⁻¹,
    ← mul_assoc, mul_inv_cancel₀ hK0, one_mul]

/-- The columns of a simplex frame sum to zero: `∑ k : κ, M i k = 0` for every coordinate `i`. -/
theorem IsSimplexFrame.sum_cols_eq_zero {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M) (i : ι) :
    ∑ k : κ, M i k = 0 := by
  obtain ⟨hK, -, P, rfl, -⟩ := hM
  have hcol : ((P * consensusProjMatrix κ) *ᵥ fun _ ↦ (1 : ℝ)) i = 0 := by
    rw [← mulVec_mulVec, consensusProjMatrix_mulVec_const, mulVec_zero, Pi.zero_apply]
  have hsqrt := congrArg (Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) * ·) hcol
  simpa only [Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_one, Finset.mul_sum,
    mul_zero] using hsqrt

/-- Tight-frame identity on column space: `M * Mᵀ * M = (card κ / (card κ - 1)) • M`. -/
theorem IsSimplexFrame.mul_transpose_mul {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M) :
    M * Mᵀ * M = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • M := by
  obtain ⟨hK, hle, P, rfl, hcase⟩ := hM
  have hGram := ((isSimplexFrame_iff_transpose_mul_self _).mp
    ⟨hK, hle, P, rfl, hcase⟩).2
  have hMP : (P * consensusProjMatrix κ) * consensusProjMatrix κ = P * consensusProjMatrix κ := by
    rw [Matrix.mul_assoc, consensusProjMatrix_mul_self]
  calc (Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • (P * consensusProjMatrix κ)) *
        (Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • (P * consensusProjMatrix κ))ᵀ *
        (Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • (P * consensusProjMatrix κ))
      = Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
          (P * consensusProjMatrix κ) *
          ((Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
              (P * consensusProjMatrix κ))ᵀ *
            (Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
              (P * consensusProjMatrix κ))) := by
        simp only [Matrix.mul_assoc]
    _ = Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
          (P * consensusProjMatrix κ) *
          (((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • consensusProjMatrix κ) := by
        rw [hGram]
    _ = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
          (Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
            (P * consensusProjMatrix κ * consensusProjMatrix κ)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm]
    _ = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
          (Real.sqrt ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
            (P * consensusProjMatrix κ)) := by
        rw [hMP]

/-- Full tight-frame identity in minimal ambient dimension `card ι + 1 = card κ`:
`M * Mᵀ = (card κ / (card κ - 1)) • 1`. -/
theorem IsSimplexFrame.mul_transpose_of_card_eq_sub_one {M : Matrix ι κ ℝ} (hM : IsSimplexFrame M)
    (hdim : Fintype.card ι + 1 = Fintype.card κ) :
    M * Mᵀ = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • 1 := by
  have hK : 2 ≤ Fintype.card κ := hM.card_ge_two
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := κ)
  let Q : Matrix ι (Fin (Fintype.card κ - 1)) ℝ :=
    Real.sqrt (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) • (M * R)
  have hMtM := ((isSimplexFrame_iff_transpose_mul_self M).mp hM).2
  have hQtQ : Qᵀ * Q = 1 := by
    have hinv : (0 : ℝ) < ((Fintype.card κ : ℝ) - 1) / Fintype.card κ := by
      have h1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
      positivity
    have hscale : Real.sqrt (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) *
        Real.sqrt (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) *
        ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) = 1 := by
      rw [Real.mul_self_sqrt hinv.le]
      have hK0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hKm1 : (Fintype.card κ : ℝ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Nat.one_lt_cast.mpr (by omega)).ne'
      field_simp
    calc Qᵀ * Q = (Real.sqrt (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) *
            Real.sqrt (((Fintype.card κ : ℝ) - 1) / Fintype.card κ)) •
            (Rᵀ * (Mᵀ * M) * R) := by
          simp only [Q, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc]
      _ = (Real.sqrt (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) *
            Real.sqrt (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) *
            ((Fintype.card κ : ℝ) / (Fintype.card κ - 1))) •
            (Rᵀ * consensusProjMatrix κ * R) := by
          rw [hMtM, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = (Rᵀ * R) * (Rᵀ * R) := by
          rw [hscale, one_smul, ← hR.mul_transpose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR.transpose_mul_self, Matrix.mul_one]
  let e : ι ≃ Fin (Fintype.card κ - 1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  let Q' : Matrix (Fin (Fintype.card κ - 1)) (Fin (Fintype.card κ - 1)) ℝ :=
    Q.submatrix e.symm id
  have hQ'Q't : Q' * Q'ᵀ = 1 := by
    refine mul_eq_one_comm.mp ?_
    ext a b
    have hab := congrFun (congrFun hQtQ a) b
    simp only [Q', Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
      at hab ⊢
    exact (e.symm.sum_comp fun i ↦ Q i a * Q i b).trans hab
  have hM_mul_R_mul_Rt : M * (R * Rᵀ) = M := by
    rw [hR.mul_transpose]
    have hsub : (M - M * consensusProjMatrix κ)ᵀ * (M - M * consensusProjMatrix κ) = 0 := by
      have h1P : (1 - consensusProjMatrix κ) * consensusProjMatrix κ *
          (1 - consensusProjMatrix κ) = 0 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, consensusProjMatrix_mul_self, sub_self,
          zero_mul]
      calc (M - M * consensusProjMatrix κ)ᵀ * (M - M * consensusProjMatrix κ)
          = (M * (1 : Matrix κ κ ℝ) - M * consensusProjMatrix κ)ᵀ *
              (M * (1 : Matrix κ κ ℝ) - M * consensusProjMatrix κ) := by
            rw [Matrix.mul_one]
        _ = (M * (1 - consensusProjMatrix κ))ᵀ * (M * (1 - consensusProjMatrix κ)) := by
            rw [← Matrix.mul_sub]
        _ = (1 - consensusProjMatrix κ)ᵀ * (Mᵀ * M) * (1 - consensusProjMatrix κ) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) •
              ((1 - consensusProjMatrix κ) * consensusProjMatrix κ *
                (1 - consensusProjMatrix κ)) := by
            rw [hMtM, transpose_sub, transpose_one, transpose_consensusProjMatrix,
              Matrix.mul_smul, Matrix.smul_mul]
        _ = 0 := by rw [h1P, smul_zero]
    exact (sub_eq_zero.mp ((transpose_mul_self_eq_zero_iff _).mp hsub)).symm
  have hQQt_scale : Q * Qᵀ = 1 := by
    ext i₁ i₂
    have h12 := congrFun (congrFun hQ'Q't (e i₁)) (e i₂)
    simpa [Q', Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      e.apply_eq_iff_eq] using h12
  have hQ_sq : (M * R) * (M * R)ᵀ = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • 1 := by
    have hinv_pos : (0 : ℝ) < ((Fintype.card κ : ℝ) - 1) / Fintype.card κ := by
      have h1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
      positivity
    have hinv_ne : (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) ≠ 0 := hinv_pos.ne'
    have hQQ : (((Fintype.card κ : ℝ) - 1) / Fintype.card κ) • ((M * R) * (M * R)ᵀ) = 1 := by
      have h1 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 :=
        (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))).le
      have hsq : Real.sqrt ((Fintype.card κ : ℝ) - 1) / Real.sqrt (Fintype.card κ) *
          (Real.sqrt ((Fintype.card κ : ℝ) - 1) / Real.sqrt (Fintype.card κ)) =
          ((Fintype.card κ : ℝ) - 1) / Fintype.card κ := by
        rw [← Real.sqrt_div h1, Real.mul_self_sqrt hinv_pos.le]
      simpa [Q, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq] using hQQt_scale
    have hinv_eq : (((Fintype.card κ : ℝ) - 1) / Fintype.card κ)⁻¹ =
        (Fintype.card κ : ℝ) / (Fintype.card κ - 1) := by
      have hK0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hKm1 : (Fintype.card κ : ℝ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Nat.one_lt_cast.mpr (by omega)).ne'
      field_simp
    calc (M * R) * (M * R)ᵀ
        = (((Fintype.card κ : ℝ) - 1) / Fintype.card κ)⁻¹ •
            ((((Fintype.card κ : ℝ) - 1) / Fintype.card κ) • ((M * R) * (M * R)ᵀ)) := by
          rw [smul_smul, inv_mul_cancel₀ hinv_ne, one_smul]
      _ = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • 1 := by rw [hQQ, hinv_eq]
  calc M * Mᵀ = (M * (R * Rᵀ)) * (M * (R * Rᵀ))ᵀ := by rw [hM_mul_R_mul_Rt]
    _ = (M * R) * (Rᵀ * R) * (M * R)ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = (M * R) * (M * R)ᵀ := by rw [hR.transpose_mul_self, Matrix.mul_one]
    _ = ((Fintype.card κ : ℝ) / (Fintype.card κ - 1)) • 1 := hQ_sq

end GeometricProps

section ExistenceAndWitnesses

/-- Existence of a `K`-simplex frame in `ℝ^p` for all `2 ≤ K` and `K - 1 ≤ p`. -/
theorem exists_isSimplexFrame_fin (p K : ℕ) (hK : 2 ≤ K) (hp : K - 1 ≤ p) :
    ∃ M : Matrix (Fin p) (Fin K) ℝ, IsSimplexFrame M := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have : NeZero K := ⟨by omega⟩
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis_fin K
  let B : Matrix (Fin ((K - 1) + n)) (Fin K) ℝ :=
    Matrix.of fun i j ↦ if h : i.1 < K - 1 then R j ⟨i.1, h⟩ else 0
  let M : Matrix (Fin ((K - 1) + n)) (Fin K) ℝ :=
    Real.sqrt ((K : ℝ) / (K - 1)) • B
  refine ⟨M, (isSimplexFrame_iff_transpose_mul_self M).mpr ⟨by simp [hK], ?_⟩⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) / (K - 1) := by
    have h1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
    positivity
  have hGram : Bᵀ * B = consensusProjMatrix (Fin K) := by
    rw [← hR.mul_transpose]
    ext j₁ j₂
    simp only [B, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Fin.sum_univ_add]
    have h1 : (∑ i : Fin (K - 1),
        (if h : (Fin.castAdd n i).1 < K - 1 then R j₁ ⟨(Fin.castAdd n i).1, h⟩ else 0) *
          (if h : (Fin.castAdd n i).1 < K - 1 then R j₂ ⟨(Fin.castAdd n i).1, h⟩ else 0)) =
        ∑ i : Fin (K - 1), R j₁ i * R j₂ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.2]
    have h2 : (∑ i : Fin n,
        (if h : (Fin.natAdd (K - 1) i).1 < K - 1 then
          R j₁ ⟨(Fin.natAdd (K - 1) i).1, h⟩ else 0) *
          (if h : (Fin.natAdd (K - 1) i).1 < K - 1 then
            R j₂ ⟨(Fin.natAdd (K - 1) i).1, h⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp
    rw [h1, h2, add_zero]
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hK_pos.le,
    hGram, Fintype.card_fin]

/-- Existence of a `κ`-simplex frame in `ℝ^ι` whenever `2 ≤ Fintype.card κ` and
`Fintype.card κ - 1 ≤ Fintype.card ι`. -/
theorem exists_isSimplexFrame (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (hK : 2 ≤ Fintype.card κ) (hp : Fintype.card κ - 1 ≤ Fintype.card ι) :
    ∃ M : Matrix ι κ ℝ, IsSimplexFrame M := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_isSimplexFrame_fin (Fintype.card ι) (Fintype.card κ) hK hp
  let e₁ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e₂ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let M : Matrix ι κ ℝ := M₀.submatrix e₁ e₂
  refine ⟨M, (isSimplexFrame_iff_transpose_mul_self M).mpr ⟨hK, ?_⟩⟩
  have hGram := ((isSimplexFrame_iff_transpose_mul_self M₀).mp hM₀).2
  ext j₁ j₂
  have h12 := congrFun (congrFun hGram (e₂ j₁)) (e₂ j₂)
  simp only [Matrix.smul_apply, smul_eq_mul, consensusProjMatrix_apply, Fintype.card_fin,
    e₂.apply_eq_iff_eq] at h12
  simp only [M, Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    consensusProjMatrix_apply]
  exact (e₁.sum_comp fun a ↦ M₀ a (e₂ j₁) * M₀ a (e₂ j₂)).trans h12

/-- Obstruction: no `κ`-simplex frame can exist in `ℝ^ι` when
`Fintype.card ι < Fintype.card κ - 1`. -/
theorem not_isSimplexFrame_of_card_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ)
    (hlt : Fintype.card ι < Fintype.card κ - 1) : ¬ IsSimplexFrame M :=
  fun hM ↦ Nat.not_lt_of_ge hM.card_sub_one_le hlt

/-- The zero matrix is never a simplex frame. -/
theorem not_isSimplexFrame_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : ¬ IsSimplexFrame (0 : Matrix ι κ ℝ) := by
  rintro h0
  have hK : 2 ≤ Fintype.card κ := h0.card_ge_two
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hdot := h0.dotProduct_col_self (Classical.arbitrary κ)
  simp at hdot

/-- Concrete witness: `Matrix.of ![![1, -1]]` is a `2`-simplex frame in `ℝ^1`. -/
theorem isSimplexFrame_fin_two_one :
    IsSimplexFrame (Matrix.of ![![(1 : ℝ), -1]]) := by
  rw [isSimplexFrame_iff_transpose_mul_self]
  refine ⟨by decide, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, consensusProjMatrix_apply] <;> norm_num

/-- Concrete witness: the `6 × 4` matrix of balanced `{±1/√6}` sign columns is a `4`-simplex frame
in `ℝ^6`. -/
theorem isSimplexFrame_fin_four_six_signs :
    let V : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of
      ![![ 1,  1, -1, -1],
        ![ 1, -1,  1, -1],
        ![ 1, -1, -1,  1],
        ![-1,  1,  1, -1],
        ![-1,  1, -1,  1],
        ![-1, -1,  1,  1]]
    IsSimplexFrame ((Real.sqrt 6)⁻¹ • V) := by
  intro V
  rw [isSimplexFrame_iff_transpose_mul_self]
  refine ⟨by decide, ?_⟩
  have hVtV : Vᵀ * V = Matrix.of
      ![![ 6, -2, -2, -2],
        ![-2,  6, -2, -2],
        ![-2, -2,  6, -2],
        ![-2, -2, -2,  6]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num), hVtV]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [consensusProjMatrix_apply] <;> norm_num

end ExistenceAndWitnesses

section PolarAndRotation

open scoped MatrixOrder

private lemma exists_orthonormal_extend {m p : ℕ} (hmp : m ≤ p) (s : Finset (Fin m))
    (u₀ : s → EuclideanSpace ℝ (Fin p)) (hu₀ : Orthonormal ℝ u₀) :
    ∃ u : Fin m → EuclideanSpace ℝ (Fin p),
      Orthonormal ℝ u ∧ ∀ i (hi : i ∈ s), u i = u₀ ⟨i, hi⟩ := by
  classical
  have hinj₀ : Function.Injective u₀ := hu₀.linearIndependent.injective
  have hrange_ortho : Orthonormal ℝ ((↑) : Set.range u₀ → EuclideanSpace ℝ (Fin p)) :=
    (orthonormal_subtype_range hinj₀).mpr hu₀
  obtain ⟨U, b, hSub, hb⟩ := hrange_ortho.exists_orthonormalBasis_extension
  have hcardU : U.card = p := by
    have hfin := Module.finrank_eq_card_finset_basis b.toBasis
    simpa [finrank_euclideanSpace_fin] using hfin.symm
  let emb₀ : s ↪ U :=
    ⟨fun i ↦ ⟨u₀ i, hSub (Set.mem_range_self i)⟩, fun i j hij ↦
      hinj₀ (Subtype.ext_iff.mp hij)⟩
  let S_U : Finset U := Finset.univ.image emb₀
  have hcard_SU : S_U.card = s.card := by
    simpa [S_U] using Finset.card_image_of_injective Finset.univ emb₀.injective
  let rem_m : Finset (Fin m) := Finset.univ \ s
  let rem_U : Finset U := Finset.univ \ S_U
  have hcard_rem_m : rem_m.card = m - s.card := by
    simp [rem_m, Finset.card_sdiff]
  have hcard_rem_U : rem_U.card = p - s.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hcardU, hcard_SU]
  have hle_rem : Fintype.card rem_m ≤ Fintype.card rem_U := by
    simp only [Fintype.card_coe, hcard_rem_m, hcard_rem_U]
    omega
  obtain ⟨emb_rem⟩ := Function.Embedding.nonempty_of_card_le hle_rem
  let f : Fin m → U := fun i ↦
    if hi : i ∈ s then emb₀ ⟨i, hi⟩
    else (emb_rem ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp only [f, dite_eq_left hi, dite_eq_left hj] at hij
      exact congrArg Subtype.val (emb₀.injective hij)
    · exfalso
      have hmem : f j ∈ S_U := by
        rw [← hij]
        simp only [f, dite_eq_left hi]
        exact Finset.mem_image_of_mem emb₀ (Finset.mem_univ _)
      have hnot : f j ∉ S_U := by
        simp only [f, dite_eq_right hj]
        exact (Finset.mem_sdiff.mp
          (emb_rem ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
      exact hnot hmem
    · exfalso
      have hmem : f i ∈ S_U := by
        rw [hij]
        simp only [f, dite_eq_left hj]
        exact Finset.mem_image_of_mem emb₀ (Finset.mem_univ _)
      have hnot : f i ∉ S_U := by
        simp only [f, dite_eq_right hi]
        exact (Finset.mem_sdiff.mp
          (emb_rem ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
      exact hnot hmem
    · simp only [f, dite_eq_right hi, dite_eq_right hj] at hij
      exact congrArg Subtype.val (emb_rem.injective (Subtype.ext hij))
  refine ⟨fun i ↦ b (f i), b.orthonormal.comp f hf_inj, fun i hi ↦ ?_⟩
  dsimp only [f]
  rw [dite_eq_left hi, hb]
  rfl

private lemma exists_orthogonal_mul_of_transpose_mul_self_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {p m : ℕ}
    (eι : ι ≃ Fin p) (Q : Matrix ι (Fin m) ℝ) (hQ : Qᵀ * Q = 1) :
    ∃ U ∈ Matrix.orthogonalGroup ι ℝ,
      Q = U * Matrix.of (fun x (j : Fin m) ↦ if (eι x).1 = j.1 then (1 : ℝ) else 0) := by
  classical
  have hp_eq : Fintype.card ι = p := (Fintype.card_eq.mpr ⟨eι⟩).trans (Fintype.card_fin p)
  have hmp : m ≤ p := by
    have hinj : Function.Injective Q.mulVecLin := fun x y hxy ↦ by
      have h1 := congrArg (Qᵀ *ᵥ ·) hxy
      simpa [mulVecLin_apply, mulVec_mulVec, hQ, one_mulVec] using h1
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi_fintype, hp_eq] using hfin
  let s : Finset (Fin p) := Finset.univ.filter (fun r : Fin p ↦ r.1 < m)
  let u₀ : s → EuclideanSpace ℝ (Fin p) := fun r ↦
    WithLp.toLp 2 (fun c ↦ Q (eι.symm c) ⟨r.1, (Finset.mem_filter.mp r.2).2⟩)
  have hu₀ : Orthonormal ℝ u₀ := by
    rw [orthonormal_iff_ite]
    intro r₁ r₂
    let j₁ : Fin m := ⟨r₁.1, (Finset.mem_filter.mp r₁.2).2⟩
    let j₂ : Fin m := ⟨r₂.1, (Finset.mem_filter.mp r₂.2).2⟩
    have h12 := congrFun (congrFun hQ j₁) j₂
    have hsum : ⟪u₀ r₁, u₀ r₂⟫_ℝ = ∑ i : ι, Q i j₁ * Q i j₂ := by
      rw [PiLp.inner_apply]
      simp only [u₀, RCLike.inner_apply, conj_trivial, mul_comm]
      exact eι.symm.sum_comp fun i ↦ Q i j₁ * Q i j₂
    rw [hsum]
    have hj_eq : (j₁ = j₂) ↔ (r₁ = r₂) := by
      simp only [j₁, j₂, Fin.ext_iff, Subtype.ext_iff]
    simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply, hj_eq] using h12
  obtain ⟨u, hu_ortho, hu_eq⟩ := exists_orthonormal_extend (le_refl p) s u₀ hu₀
  let U : Matrix ι ι ℝ := Matrix.of fun i x ↦ u (eι x) (eι i)
  have hUtU : Uᵀ * U = 1 := by
    ext x₁ x₂
    have h12 := orthonormal_iff_ite.mp hu_ortho (eι x₁) (eι x₂)
    have hsum : (∑ i : ι, u (eι x₁) (eι i) * u (eι x₂) (eι i)) = ⟪u (eι x₁), u (eι x₂)⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      exact eι.sum_comp fun r ↦ u (eι x₁) r * u (eι x₂) r
    simpa [U, Matrix.mul_apply, transpose_apply, Matrix.one_apply, eι.apply_eq_iff_eq, hsum]
      using h12
  have hU_mem : U ∈ Matrix.orthogonalGroup ι ℝ :=
    (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr (mul_eq_one_comm.mp hUtU)
  refine ⟨U, hU_mem, ?_⟩
  ext i j
  have hj_lt : j.1 < p := Nat.lt_of_lt_of_le j.2 hmp
  let r₀ : Fin p := ⟨j.1, hj_lt⟩
  let x₀ : ι := eι.symm r₀
  have hr₀_mem : r₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, j.2⟩
  have hu_r₀ := congrFun (congrArg WithLp.ofLp (hu_eq r₀ hr₀_mem)) (eι i)
  have hsum_single : (∑ x : ι, U i x * (if (eι x).1 = j.1 then (1 : ℝ) else 0)) =
      U i x₀ := by
    rw [Finset.sum_eq_single x₀]
    · simp [x₀, r₀]
    · intro x _ hx
      have hne : (eι x).1 ≠ j.1 := fun heq ↦
        hx (eι.injective (by simp [x₀, r₀, Fin.ext_iff, heq]))
      rw [ite_eq_right hne, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ x₀)).elim
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [hsum_single]
  simpa [U, x₀, r₀, u₀] using hu_r₀.symm

/-- Rotational equivalence of simplex frames: any two `κ`-simplex frames `M₁, M₂ : Matrix ι κ ℝ`
differ by left multiplication by an ambient orthogonal matrix `U ∈ Matrix.orthogonalGroup ι ℝ`
(`M₂ = U * M₁`). -/
theorem IsSimplexFrame.exists_orthogonal_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M₁ M₂ : Matrix ι κ ℝ}
    (hM₁ : IsSimplexFrame M₁) (hM₂ : IsSimplexFrame M₂) :
    ∃ U ∈ Matrix.orthogonalGroup ι ℝ, M₂ = U * M₁ := by
  set K : ℕ := Fintype.card κ
  have hK : 2 ≤ K := hM₁.card_ge_two
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := κ)
  have hGram₁ := ((isSimplexFrame_iff_transpose_mul_self M₁).mp hM₁).2
  have hGram₂ := ((isSimplexFrame_iff_transpose_mul_self M₂).mp hM₂).2
  let s_inv : ℝ := Real.sqrt (((K : ℝ) - 1) / K)
  let s_fwd : ℝ := Real.sqrt ((K : ℝ) / (K - 1))
  have hpos_fwd : (0 : ℝ) < (K : ℝ) / (K - 1) := by
    have h1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
    positivity
  have hpos_inv : (0 : ℝ) < ((K : ℝ) - 1) / K := by
    have h1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
    positivity
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKm1 : (K : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr (by omega)).ne'
  have hfactor (M : Matrix ι κ ℝ)
      (hGram : Mᵀ * M = ((K : ℝ) / (K - 1)) • consensusProjMatrix κ) :
      (s_inv • (M * R))ᵀ * (s_inv • (M * R)) = 1 ∧ M = s_fwd • ((s_inv • (M * R)) * Rᵀ) := by
    refine ⟨?_, ?_⟩
    · have hsc : s_inv * s_inv * ((K : ℝ) / (K - 1)) = 1 := by
        rw [Real.mul_self_sqrt hpos_inv.le]; field_simp
      calc (s_inv • (M * R))ᵀ * (s_inv • (M * R))
          = (s_inv * s_inv) • (Rᵀ * (Mᵀ * M) * R) := by
            simp only [transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, Matrix.mul_assoc]
        _ = (s_inv * s_inv * ((K : ℝ) / (K - 1))) • (Rᵀ * consensusProjMatrix κ * R) := by
            rw [hGram, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        _ = (Rᵀ * R) * (Rᵀ * R) := by
            rw [hsc, one_smul, ← hR.mul_transpose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR.transpose_mul_self, Matrix.mul_one]
    · have hsc : s_fwd * s_inv = 1 := by
        dsimp only [s_fwd, s_inv]
        rw [← Real.sqrt_mul hpos_fwd.le]
        have h1 : ((K : ℝ) / (K - 1)) * (((K : ℝ) - 1) / K) = 1 := by field_simp
        rw [h1, Real.sqrt_one]
      let C := consensusProjMatrix κ
      have hD : (M * (1 - C))ᵀ * (M * (1 - C)) = 0 := by
        have h1P : (1 - C) * C * (1 - C) = 0 := by
          simp only [C, sub_mul, mul_sub, one_mul, mul_one, consensusProjMatrix_mul_self, sub_self,
            zero_mul]
        calc (M * (1 - C))ᵀ * (M * (1 - C))
            = (1 - C)ᵀ * (Mᵀ * M) * (1 - C) := by simp only [transpose_mul, Matrix.mul_assoc]
          _ = ((K : ℝ) / (K - 1)) • ((1 - C) * C * (1 - C)) := by
              rw [hGram, transpose_sub, transpose_one, transpose_consensusProjMatrix,
                Matrix.mul_smul, Matrix.smul_mul]
          _ = 0 := by rw [h1P, smul_zero]
      have hMC : M * C = M := by
        have h0 := (transpose_mul_self_eq_zero_iff _).mp hD
        exact (sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_one] using h0)).symm
      calc M = M * C := hMC.symm
        _ = (s_fwd * s_inv) • (M * (R * Rᵀ)) := by rw [hsc, one_smul, hR.mul_transpose]
        _ = s_fwd • ((s_inv • (M * R)) * Rᵀ) := by
            simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  obtain ⟨hQ₁, hM₁_eq⟩ := hfactor M₁ hGram₁
  obtain ⟨hQ₂, hM₂_eq⟩ := hfactor M₂ hGram₂
  set Q₁ := s_inv • (M₁ * R)
  set Q₂ := s_inv • (M₂ * R)
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨U₁, hU₁_mem, hQ₁E⟩ :=
    exists_orthogonal_mul_of_transpose_mul_self_one eι Q₁ hQ₁
  obtain ⟨U₂, hU₂_mem, hQ₂E⟩ :=
    exists_orthogonal_mul_of_transpose_mul_self_one eι Q₂ hQ₂
  have hU₁t_mem : U₁ᵀ ∈ Matrix.orthogonalGroup ι ℝ := by
    have h1 := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hU₁_mem
    exact (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr (by simpa using mul_eq_one_comm.mp h1)
  let U : Matrix ι ι ℝ := U₂ * U₁ᵀ
  have hU_mem : U ∈ Matrix.orthogonalGroup ι ℝ :=
    Submonoid.mul_mem _ hU₂_mem hU₁t_mem
  have hU₁tU₁ : U₁ᵀ * U₁ = 1 :=
    mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff ι ℝ).mp hU₁_mem)
  have hUQ₁ : U * Q₁ = Q₂ := by
    dsimp only [U]
    rw [hQ₁E, hQ₂E, Matrix.mul_assoc U₂ U₁ᵀ, ← Matrix.mul_assoc U₁ᵀ U₁, hU₁tU₁, Matrix.one_mul]
  refine ⟨U, hU_mem, ?_⟩
  rw [hM₁_eq, hM₂_eq, Matrix.mul_smul, ← Matrix.mul_assoc U Q₁ Rᵀ, hUQ₁]

/-- Polar square-root factorization for tall real matrices: for any `M : Matrix ι κ ℝ` with
`Fintype.card κ ≤ Fintype.card ι`, there exists `P : Matrix ι κ ℝ` with `Pᵀ * P = 1` and
`M = P * CFC.sqrt (Mᵀ * M)`. -/
theorem exists_isometry_mul_cfcSqrt_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ)
    (hcard : Fintype.card κ ≤ Fintype.card ι) :
    ∃ P : Matrix ι κ ℝ, Pᵀ * P = 1 ∧ M = P * CFC.sqrt (Mᵀ * M) := by
  classical
  let m : ℕ := Fintype.card κ
  let p : ℕ := Fintype.card ι
  let X : Matrix κ κ ℝ := Mᵀ * M
  have hX_psd : X.PosSemidef := by
    simpa [X, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  let S : Matrix κ κ ℝ := CFC.sqrt X
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hS_symm : Sᵀ = S := hS_herm.eq
  have hS_sq : S * S = X := CFC.sqrt_mul_sqrt_self X hX_psd.nonneg
  let W : Matrix κ κ ℝ := (hS_herm.eigenvectorUnitary : Matrix κ κ ℝ)
  let d : κ → ℝ := hS_herm.eigenvalues
  have hW_mem : W ∈ Matrix.orthogonalGroup κ ℝ := hS_herm.eigenvectorUnitary.2
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff κ ℝ).mp hW_mem
  have hWtW : Wᵀ * W = 1 := mul_eq_one_comm.mp hWWt
  have hS_spec : S = W * diagonal d * Wᵀ := by
    have hspec := hS_herm.spectral_theorem
    have hstar : star (hS_herm.eigenvectorUnitary : Matrix κ κ ℝ) = Wᵀ := by
      simp [W, Matrix.star_eq_conjTranspose]
    rw [Unitary.conjStarAlgAut_apply, hstar] at hspec
    exact hspec
  let e : κ → EuclideanSpace ℝ κ := fun j ↦ WithLp.toLp 2 (fun i ↦ W i j)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have h12 := congrFun (congrFun hWtW j₁) j₂
    simpa [e, PiLp.inner_apply, Matrix.mul_apply, transpose_apply, Matrix.one_apply, mul_comm]
      using h12
  have hS_mul_e (j : κ) : S *ᵥ (e j : κ → ℝ) = d j • (e j : κ → ℝ) := by
    have hWe : Wᵀ *ᵥ (e j : κ → ℝ) = Pi.single j (1 : ℝ) := by
      ext k
      have hkj := congrFun (congrFun hWtW k) j
      simpa [e, mulVec, dotProduct, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hkj
    have hde : diagonal d *ᵥ Pi.single j (1 : ℝ) = d j • Pi.single j (1 : ℝ) := by
      ext k
      simp only [mulVec, dotProduct, diagonal_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with h <;> simp [h]
    rw [hS_spec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hWe, hde, mulVec_smul]
    ext i
    simp [e]
  let eι : ι ≃ Fin p := Fintype.equivFin ι
  let eκ : κ ≃ Fin m := Fintype.equivFin κ
  have hinner_M (v₁ v₂ : κ → ℝ) :
      ⟪WithLp.toLp 2 (fun r ↦ (M *ᵥ v₁) (eι.symm r)),
        WithLp.toLp 2 (fun r ↦ (M *ᵥ v₂) (eι.symm r))⟫_ℝ =
        v₁ ⬝ᵥ (X *ᵥ v₂) := by
    rw [PiLp.inner_apply]
    have hsum : (∑ r : Fin p, ⟪(M *ᵥ v₁) (eι.symm r), (M *ᵥ v₂) (eι.symm r)⟫_ℝ) =
        (M *ᵥ v₁) ⬝ᵥ (M *ᵥ v₂) := by
      simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
      exact eι.symm.sum_comp fun i ↦ (M *ᵥ v₁) i * (M *ᵥ v₂) i
    rw [hsum]
    calc (M *ᵥ v₁) ⬝ᵥ (M *ᵥ v₂)
        = ∑ i, (∑ k₁, M i k₁ * v₁ k₁) * (∑ k₂, M i k₂ * v₂ k₂) := by simp [dotProduct, mulVec]
      _ = ∑ k₁, v₁ k₁ * ∑ k₂, (∑ i, M i k₁ * M i k₂) * v₂ k₂ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = v₁ ⬝ᵥ (X *ᵥ v₂) := by
          simp [X, dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  have hinner_S (v₁ v₂ : κ → ℝ) : v₁ ⬝ᵥ (X *ᵥ v₂) = (S *ᵥ v₁) ⬝ᵥ (S *ᵥ v₂) := by
    calc v₁ ⬝ᵥ (X *ᵥ v₂)
        = ∑ k₁, ∑ a, ∑ k₂, v₁ k₁ * (S k₁ a * (S a k₂ * v₂ k₂)) := by
          simp only [X, ← hS_sq, dotProduct, mulVec, Matrix.mul_apply, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
      _ = ∑ a, ∑ k₁, ∑ k₂, (S a k₁ * v₁ k₁) * (S a k₂ * v₂ k₂) := by
          refine Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k₁ _ ↦
            Finset.sum_congr rfl fun k₂ _ ↦ ?_
          have ha1 : S k₁ a = S a k₁ := by
            simpa [transpose_apply] using congrFun (congrFun hS_symm a) k₁
          rw [ha1]
          ring
      _ = (S *ᵥ v₁) ⬝ᵥ (S *ᵥ v₂) := by
          simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  let s : Finset (Fin m) := Finset.univ.filter (fun j ↦ d (eκ.symm j) ≠ 0)
  let u₀ : s → EuclideanSpace ℝ (Fin p) := fun j ↦
    (d (eκ.symm j.1))⁻¹ • WithLp.toLp 2 (fun r ↦ (M *ᵥ (e (eκ.symm j.1) : κ → ℝ)) (eι.symm r))
  have hu₀_ortho : Orthonormal ℝ u₀ := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hj₁ : d (eκ.symm j₁.1) ≠ 0 := (Finset.mem_filter.mp j₁.2).2
    have hj₂ : d (eκ.symm j₂.1) ≠ 0 := (Finset.mem_filter.mp j₂.2).2
    have hinner : ⟪WithLp.toLp 2 (fun r ↦ (M *ᵥ (e (eκ.symm j₁.1) : κ → ℝ)) (eι.symm r)),
        WithLp.toLp 2 (fun r ↦ (M *ᵥ (e (eκ.symm j₂.1) : κ → ℝ)) (eι.symm r))⟫_ℝ =
        d (eκ.symm j₁.1) * d (eκ.symm j₂.1) * ⟪e (eκ.symm j₁.1), e (eκ.symm j₂.1)⟫_ℝ := by
      rw [hinner_M, hinner_S, hS_mul_e, hS_mul_e, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
      ring
    change ⟪(d (eκ.symm j₁.1))⁻¹ •
        WithLp.toLp 2 (fun r ↦ (M *ᵥ (e (eκ.symm j₁.1) : κ → ℝ)) (eι.symm r)),
      (d (eκ.symm j₂.1))⁻¹ •
        WithLp.toLp 2 (fun r ↦ (M *ᵥ (e (eκ.symm j₂.1) : κ → ℝ)) (eι.symm r))⟫_ℝ =
      if j₁ = j₂ then 1 else 0
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hinner]
    by_cases h12 : j₁ = j₂
    · subst h12
      rw [ite_eq_left rfl, (orthonormal_iff_ite.mp he_ortho _ _), ite_eq_left rfl]
      field_simp
    · have hne : eκ.symm j₁.1 ≠ eκ.symm j₂.1 := fun h ↦
        h12 (Subtype.ext (eκ.symm.injective h))
      rw [ite_eq_right h12, (orthonormal_iff_ite.mp he_ortho _ _), ite_eq_right hne, mul_zero,
        mul_zero, mul_zero]
  obtain ⟨u, hu_ortho, hu_eq⟩ := exists_orthonormal_extend hcard s u₀ hu₀_ortho
  let Q : Matrix ι κ ℝ := Matrix.of fun i j ↦ u (eκ j) (eι i)
  have hQtQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    have h12 := orthonormal_iff_ite.mp hu_ortho (eκ j₁) (eκ j₂)
    have hite : (if eκ j₁ = eκ j₂ then (1 : ℝ) else 0) = if j₁ = j₂ then 1 else 0 := by
      split_ifs with h1 h2 <;> simp_all
    simp only [Q, Matrix.mul_apply, transpose_apply, Matrix.one_apply, Matrix.of_apply]
    have hsum : (∑ x : ι, u (eκ j₁) (eι x) * u (eκ j₂) (eι x)) = ⟪u (eκ j₁), u (eκ j₂)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      exact eι.sum_comp fun r ↦ u (eκ j₁) r * u (eκ j₂) r
    rw [hsum, h12, hite]
  have hM_mul_e (j : κ) : M *ᵥ (e j : κ → ℝ) = d j • (fun i ↦ Q i j) := by
    by_cases hj : d j = 0
    · have hnorm0 : (M *ᵥ (e j : κ → ℝ)) ⬝ᵥ (M *ᵥ (e j : κ → ℝ)) = 0 := by
        have h1 : (M *ᵥ (e j : κ → ℝ)) ⬝ᵥ (M *ᵥ (e j : κ → ℝ)) =
            ⟪WithLp.toLp 2 (fun r ↦ (M *ᵥ (e j : κ → ℝ)) (eι.symm r)),
              WithLp.toLp 2 (fun r ↦ (M *ᵥ (e j : κ → ℝ)) (eι.symm r))⟫_ℝ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
          exact (eι.symm.sum_comp fun i ↦ (M *ᵥ (e j : κ → ℝ)) i * (M *ᵥ (e j : κ → ℝ)) i).symm
        rw [h1, hinner_M, hinner_S, hS_mul_e j, hj, zero_smul, zero_dotProduct]
      have hvec0 : M *ᵥ (e j : κ → ℝ) = 0 := by
        ext i
        exact mul_self_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).mp hnorm0 i
            (Finset.mem_univ i))
      rw [hvec0, hj, zero_smul]
    · have hj' : d (eκ.symm (eκ j)) ≠ 0 := by simpa using hj
      have hj_mem : eκ j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ (eκ j), hj'⟩
      have hu_j := hu_eq (eκ j) hj_mem
      ext i
      have hu_ji := congrFun (congrArg WithLp.ofLp hu_j) (eι i)
      simp only [u₀, eκ.symm_apply_apply, PiLp.smul_apply, smul_eq_mul,
        eι.symm_apply_apply] at hu_ji
      simp only [Q, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hu_ji, ← mul_assoc,
        mul_inv_cancel₀ hj, one_mul]
  have hQd_eq : Q * diagonal d = M * W := by
    ext i j
    have hij := congrFun (hM_mul_e j) i
    rw [Matrix.mul_diagonal]
    simpa [Q, Matrix.mul_apply, mulVec, dotProduct, e, mul_comm] using hij.symm
  let P : Matrix ι κ ℝ := Q * Wᵀ
  have hPtP : Pᵀ * P = 1 := by
    calc Pᵀ * P = W * (Qᵀ * Q) * Wᵀ := by
          simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hQtQ, Matrix.mul_one, hWWt]
  have hPS : P * S = M := by
    calc P * S = Q * Wᵀ * (W * diagonal d * Wᵀ) := by rw [hS_spec]
      _ = Q * (Wᵀ * W) * diagonal d * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = (Q * diagonal d) * Wᵀ := by rw [hWtW, Matrix.mul_one]
      _ = M * (W * Wᵀ) := by rw [hQd_eq, Matrix.mul_assoc]
      _ = M := by rw [hWWt, Matrix.mul_one]
  exact ⟨P, hPtP, hPS.symm⟩

end PolarAndRotation

end Matrix

end
