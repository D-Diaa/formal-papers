/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Optimization.Conic.ComplexSLemma
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import PaperLib.Optimization.Conic.HermitianRankOne
import PaperLib.Optimization.Conic.SeparableHermitianSDP
import TauCeti.Analysis.Matrix.PosDef

/-!
# Complex Inhomogeneous Two-Constraint $\mathcal{S}$-Lemma

Combining conic strong duality for homogenized Hermitian semidefinite programs with the
Barvinok–Pataki three-constraint positive semidefinite rank-1 reduction yields an exact
inhomogeneous two-constraint $\mathcal{S}$-lemma over `ℂ` in arbitrary finite complex dimension
under a positive definite pencil hypothesis and joint Slater strict feasibility, in both matrix
(using `Matrix.complexInhomogQuad` and `Matrix.complexHomogQuadMatrix` from
`PaperLib.Optimization.Conic.ComplexSLemma`) and Hilbert space forms, together with `Fin 2`
non-vacuity and Slater-sharpness witnesses under standard Lean axioms.

## Main declarations

- `Matrix.complex_sLemma_two_iff`: matrix two-constraint inhomogeneous $\mathcal{S}$-lemma on
  `Matrix.complexInhomogQuad`.
- `Optimization.hermQuad`, `Optimization.complex_sLemma_two_iff`: Hilbert-space inhomogeneous
  Hermitian quadratic form and finite-dimensional two-constraint $\mathcal{S}$-lemma.
- `Optimization.exists_complex_sLemma_two_witness_fin_two`,
  `Optimization.exists_complex_sLemma_slater_sharpness_fin_two`: `Fin 2` non-vacuity and joint
  Slater-sharpness witnesses.
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProduct InnerProductSpace Matrix

namespace Matrix

section MatrixSLemma

private lemma isHermitian_ofReal_smul {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  congr 1; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j

private lemma sumElim_dotProduct_sumElim' {α β : Type*} [Fintype α] [Fintype β]
    (x₁ y₁ : α → ℂ) (x₂ y₂ : β → ℂ) : (x₁ ⊕ᵥ x₂) ⬝ᵥ (y₁ ⊕ᵥ y₂) = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma hermTraceInner_complexHomogQuadMatrix_one_vecMulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (b : n → ℂ) (α : ℝ) (x : n → ℂ) :
    hermTraceInner (complexHomogQuadMatrix A b α)
        (Matrix.vecMulVec (x ⊕ᵥ fun _ : Unit ↦ (1 : ℂ)) (star (x ⊕ᵥ fun _ : Unit ↦ (1 : ℂ)))) =
      complexInhomogQuad A b α x := by
  rw [hermTraceInner_vecMulVec_self_star, sumElim_one_complexHomogQuadMatrix_mulVec]

private lemma hermTraceInner_complexHomogQuadMatrix_unit_vecMulVec {n : Type*} [Fintype n]
    (v : n ⊕ Unit → ℂ) :
    hermTraceInner (complexHomogQuadMatrix (0 : Matrix n n ℂ) 0 1)
        (Matrix.vecMulVec v (star v)) =
      Complex.normSq (v (Sum.inr ())) := by
  rw [hermTraceInner_vecMulVec_self_star,
    show v = (v ∘ Sum.inl) ⊕ᵥ fun _ : Unit ↦ v (Sum.inr ()) from by ext (i | ⟨⟩) <;> rfl,
    sumElim_complexHomogQuadMatrix_mulVec]
  simp

private lemma hermTraceInner_complexHomogQuadMatrix_normalized {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (b : n → ℂ) (α : ℝ) (v : n ⊕ Unit → ℂ)
    (hw : Complex.normSq (v (Sum.inr ())) = 1) :
    hermTraceInner (complexHomogQuadMatrix A b α) (Matrix.vecMulVec v (star v)) =
      complexInhomogQuad A b α ((v (Sum.inr ()))⁻¹ • (v ∘ Sum.inl)) := by
  have hw0 : v (Sum.inr ()) ≠ 0 := fun h0 ↦ by simp [h0] at hw
  rw [hermTraceInner_vecMulVec_self_star]
  conv_lhs => rw [show v = (v ∘ Sum.inl) ⊕ᵥ fun _ : Unit ↦ v (Sum.inr ()) from by
    ext (i | ⟨⟩) <;> rfl]
  rw [sumElim_complexHomogQuadMatrix_mulVec_eq_normSq_mul A b α (v ∘ Sum.inl) hw0, hw, one_mul]

private lemma dotProduct_mulVec_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) (x : m ⊕ n → ℂ) :
    star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
  conv_lhs => rw [show x = (x ∘ Sum.inl) ⊕ᵥ (x ∘ Sum.inr) from by ext (i | j) <;> rfl]
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    show star ((x ∘ Sum.inl) ⊕ᵥ (x ∘ Sum.inr)) = star (x ∘ Sum.inl) ⊕ᵥ star (x ∘ Sum.inr) from by
      ext (i | j) <;> rfl, sumElim_dotProduct_sumElim']; rfl

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {D : Matrix n n ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.fromBlocks
    hA.isHermitian Matrix.conjTranspose_zero hD.isHermitian) fun x ↦ by
    rw [dotProduct_mulVec_fromBlocks_diag]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {D : Matrix n n ℂ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.fromBlocks
    hA.isHermitian Matrix.conjTranspose_zero hD.isHermitian) fun x hx ↦ ?_
  rw [dotProduct_mulVec_fromBlocks_diag]
  by_cases hl : x ∘ Sum.inl = 0
  · simpa [hl] using hD.dotProduct_mulVec_pos fun hr0 ↦
      hx (by ext (i | j); exacts [congrFun hl i, congrFun hr0 j])
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks₁₁_unit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (B : Matrix n Unit ℂ) (D : Matrix Unit Unit ℂ)
    (hS : (D - Bᴴ * A⁻¹ * B).PosDef) : (Matrix.fromBlocks A B Bᴴ D).PosDef := by
  let _ : Invertible A := hA.isUnit.invertible
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks₁₁ B D hA.isHermitian |>.mpr hS.isHermitian) fun w hw ↦ ?_
  rw [Matrix.dotProduct_mulVec, ← Sum.elim_comp_inl_inr w,
    Matrix.schur_complement_eq₁₁ B D (w ∘ Sum.inl) (w ∘ Sum.inr) hA.isHermitian]
  by_cases hy : w ∘ Sum.inr = 0
  · rw [hy, Matrix.mulVec_zero, add_zero, star_zero, Matrix.zero_vecMul, zero_dotProduct, add_zero,
      ← Matrix.dotProduct_mulVec]
    exact hA.dotProduct_mulVec_pos fun hx0 ↦
      hw (by ext (i | j); exacts [congrFun hx0 i, congrFun hy j])
  · exact add_pos_of_nonneg_of_pos
      (by rw [← Matrix.dotProduct_mulVec]; exact hA.posSemidef.dotProduct_mulVec_nonneg _)
      (by rw [← Matrix.dotProduct_mulVec]; exact hS.dotProduct_mulVec_pos hy)

private lemma exists_interior_posDef_combo {n : Type*} [Finite n]
    {A₁ A₂ : Matrix n n ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1, (((1 - τ : ℝ) : ℂ) • A₁ + (τ : ℂ) • A₂).PosDef) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, (((1 - s : ℝ) : ℂ) • A₁ + (s : ℂ) • A₂).PosDef := by
  obtain ⟨τ, hτ, hτ_pd⟩ := hPos
  have hg : Continuous (fun t : ℝ ↦ (⟨((1 - t : ℝ) : ℂ) • A₁ + (t : ℂ) • A₂,
      Matrix.isHermitian_iff_isSelfAdjoint.mp <| (isHermitian_ofReal_smul hA₁ (1 - t)).add
        (isHermitian_ofReal_smul hA₂ t)⟩ : selfAdjoint (Matrix n n ℂ))) :=
    Continuous.subtype_mk (((Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_id)).smul continuous_const).add
      (Complex.continuous_ofReal.smul continuous_const)) _
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hg) τ hτ_pd
  let δ := min (1 / 2) (r / 2); have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (by linarith)
  by_cases h0 : τ ≤ 0
  · exact ⟨δ, ⟨hδ_pos, (min_le_left (1 / 2) (r / 2)).trans_lt (by norm_num)⟩, hball (by
      rwa [Metric.mem_ball, Real.dist_eq, le_antisymm h0 hτ.1, sub_zero, abs_of_pos hδ_pos])⟩
  · by_cases h1 : 1 ≤ τ
    · exact ⟨1 - δ, ⟨by linarith [min_le_left (1 / 2) (r / 2)], by linarith⟩, hball (by
        rwa [Metric.mem_ball, Real.dist_eq, le_antisymm hτ.2 h1, sub_sub_cancel_left,
          abs_neg, abs_of_pos hδ_pos])⟩
    · exact ⟨τ, ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩, hτ_pd⟩

private lemma exists_pos_smul_sub_posDef {n : Type*} [Finite n]
    {A_s A₀ : Matrix n n ℂ} (hAs : A_s.PosDef) (hA₀ : A₀.IsHermitian) :
    ∃ M : ℝ, 0 < M ∧ (M • A_s - A₀).PosDef := by
  have hg : Continuous (fun t : ℝ ↦ (⟨A_s - (t : ℂ) • A₀,
      Matrix.isHermitian_iff_isSelfAdjoint.mp
        (hAs.isHermitian.sub (isHermitian_ofReal_smul hA₀ t))⟩ : selfAdjoint (Matrix n n ℂ))) :=
    Continuous.subtype_mk (continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)) _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hg) 0 (by simpa using hAs)
  let t₀ := r / 2; have ht₀ : 0 < t₀ := by positivity
  exact ⟨t₀⁻¹, inv_pos.mpr ht₀, by
    rw [show t₀⁻¹ • A_s - A₀ = t₀⁻¹ • (A_s - (t₀ : ℂ) • A₀) by
      rw [smul_sub, show t₀⁻¹ • ((t₀ : ℂ) • A₀) = A₀ by
        ext i j; simp [Complex.real_smul, ht₀.ne']]]
    exact (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀]; exact half_lt_self hr)).smul
      (inv_pos.mpr ht₀)⟩

private lemma hermTraceInner_fromBlocks_diag_left {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (D : Matrix β β ℂ) (W : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    hermTraceInner (Matrix.fromBlocks A 0 0 D) W =
      hermTraceInner A (W.submatrix Sum.inl Sum.inl) +
        hermTraceInner D (W.submatrix Sum.inr Sum.inr) := by
  rw [hermTraceInner_def, hermTraceInner_def, hermTraceInner_def, Matrix.trace, Matrix.trace,
    Matrix.trace, Fintype.sum_sum_type, Complex.add_re]
  congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma hermTraceInner_diag_fin2 (a b : ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    hermTraceInner (Matrix.diagonal ![a, b]) W = (a * W 0 0 + b * W 1 1).re := by
  simp [hermTraceInner_def, Matrix.trace, Fin.sum_univ_two]

private lemma add_min_div_mul_lt {q tr δ : ℝ} (hq : q < 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ -q / (2 * (|tr| + 1))) : q + δ * tr < 0 := by
  linarith [((mul_le_mul_of_nonneg_right hδ1 (by positivity)).trans_eq (by field_simp) :
      δ * (|tr| + 1) ≤ -q / 2),
    mul_le_mul_of_nonneg_left (le_abs_self tr) hδ0.le]

private lemma costHerm_toMatrix_eq {L N : Type*} (P : HermitianSDP L N) (hP : P.IsHermitian) :
    (P.costHerm hP).toMatrix = P.cost := rfl

private lemma rhsVec_ofLp_eq {L N : Type*} (P : HermitianSDP L N) (l : L) :
    P.rhsVec.ofLp l = P.rhs l := rfl

/-- **Complex inhomogeneous two-constraint $\mathcal{S}$-lemma (matrix form)**: under a positive
definite convex combination `(1 - τ) A₁ + τ A₂` and joint Slater strict feasibility, the
two-constraint quadratic implication on `Matrix.complexInhomogQuad` is equivalent to nonnegative
multiplier domination. -/
theorem complex_sLemma_two_iff {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℂ} (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) {b₀ b₁ b₂ : n → ℂ} {α₀ α₁ α₂ : ℝ}
    (hPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1, (((1 - τ : ℝ) : ℂ) • A₁ + (τ : ℂ) • A₂).PosDef)
    (hSlater : ∃ f₀ : n → ℂ,
      complexInhomogQuad A₁ b₁ α₁ f₀ < 0 ∧ complexInhomogQuad A₂ b₂ α₂ f₀ < 0) :
    (∀ f : n → ℂ, complexInhomogQuad A₁ b₁ α₁ f ≤ 0 → complexInhomogQuad A₂ b₂ α₂ f ≤ 0 →
        complexInhomogQuad A₀ b₀ α₀ f ≤ 0) ↔
      ∃ c ≥ 0, ∃ d ≥ 0, ∀ f : n → ℂ,
        complexInhomogQuad A₀ b₀ α₀ f ≤ c * complexInhomogQuad A₁ b₁ α₁ f +
          d * complexInhomogQuad A₂ b₂ α₂ f := by
  classical
  refine ⟨fun himp ↦ ?_, fun ⟨c, hc, d, hd, hle⟩ f hf₁ hf₂ ↦ ?_⟩
  · let Q₀ := complexHomogQuadMatrix A₀ b₀ α₀; let Q₁ := complexHomogQuadMatrix A₁ b₁ α₁
    let Q₂ := complexHomogQuadMatrix A₂ b₂ α₂
    let E₃ := complexHomogQuadMatrix (0 : Matrix n n ℂ) 0 1
    let D₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let D₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let P : HermitianSDP (Fin 3) ((n ⊕ Unit) ⊕ Fin 2) :=
      { cost := Matrix.fromBlocks (-Q₀) 0 0 0, rhs := ![0, 0, 1]
        constraint := ![Matrix.fromBlocks Q₁ 0 0 D₀, Matrix.fromBlocks Q₂ 0 0 D₁,
          Matrix.fromBlocks E₃ 0 0 0] }
    have hP : P.IsHermitian := by
      refine ⟨Matrix.IsHermitian.fromBlocks (hA₀.complexHomogQuadMatrix b₀ α₀).neg
        Matrix.conjTranspose_zero Matrix.isHermitian_zero, fun l ↦ ?_⟩
      fin_cases l <;> refine Matrix.IsHermitian.fromBlocks ?_ Matrix.conjTranspose_zero ?_
      exacts [hA₁.complexHomogQuadMatrix b₁ α₁,
        Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp),
        hA₂.complexHomogQuadMatrix b₂ α₂,
        Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp),
        Matrix.isHermitian_zero.complexHomogQuadMatrix 0 1, Matrix.isHermitian_zero]
    have hP_slater : (ProperCone.hermPsdCone _).HasPrimalSlater P.primalMap P.rhsVec := by
      obtain ⟨f₀, hf₀₁, hf₀₂⟩ := hSlater
      let v₀ : n ⊕ Unit → ℂ := f₀ ⊕ᵥ fun _ : Unit ↦ (1 : ℂ)
      let δ := min (-complexInhomogQuad A₁ b₁ α₁ f₀ / (2 * (|(Q₁.trace).re| + 1)))
        (-complexInhomogQuad A₂ b₂ α₂ f₀ / (2 * (|(Q₂.trace).re| + 1)))
      have hδ_pos : 0 < δ :=
        lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity))
      let X₁₁ := (1 + δ)⁻¹ • (Matrix.vecMulVec v₀ (star v₀) + δ • 1)
      have htr_form (A : Matrix n n ℂ) (b : n → ℂ) (α : ℝ) :
          hermTraceInner (complexHomogQuadMatrix A b α) X₁₁ =
            (1 + δ)⁻¹ *
              (complexInhomogQuad A b α f₀ + δ * ((complexHomogQuadMatrix A b α).trace).re) := by
        rw [show X₁₁ = (1 + δ)⁻¹ • (Matrix.vecMulVec v₀ (star v₀) + δ • 1) from rfl,
          hermTraceInner_smul_right, hermTraceInner_add_right, hermTraceInner_smul_right,
          hermTraceInner_complexHomogQuadMatrix_one_vecMulVec, hermTraceInner_def, Matrix.mul_one]
      let s₁ := -hermTraceInner Q₁ X₁₁; let s₂ := -hermTraceInner Q₂ X₁₁
      have hs₁ : 0 < s₁ := neg_pos.mpr ((htr_form A₁ b₁ α₁) ▸
        mul_neg_of_pos_of_neg (by positivity) (add_min_div_mul_lt hf₀₁ hδ_pos (min_le_left _ _)))
      have hs₂ : 0 < s₂ := neg_pos.mpr ((htr_form A₂ b₂ α₂) ▸
        mul_neg_of_pos_of_neg (by positivity) (add_min_div_mul_lt hf₀₂ hδ_pos (min_le_right _ _)))
      let X₀ := Matrix.fromBlocks X₁₁ 0 0 (Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)])
      have hX₀_pd : X₀.PosDef := posDef_fromBlocks_diag (((Matrix.PosDef.one.smul
        hδ_pos).posSemidef_add (Matrix.posSemidef_vecMulVec_self_star v₀)).smul
        (inv_pos.mpr (by linarith)))
        (Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [hs₁, hs₂])
      refine ⟨HermFrobenius.ofIsHermitian X₀ hX₀_pd.isHermitian,
        ProperCone.mem_interior_hermPsdCone_iff.mpr hX₀_pd, ?_⟩
      ext l; rw [HermitianSDP.primalMap_apply, HermFrobenius.toMatrix_ofIsHermitian, rhsVec_ofLp_eq]
      fin_cases l <;> dsimp [P] <;> rw [hermTraceInner_fromBlocks_diag_left,
        show X₀.submatrix Sum.inl Sum.inl = X₁₁ from rfl]
      · rw [show X₀.submatrix Sum.inr Sum.inr = Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] from rfl,
          hermTraceInner_diag_fin2]; simp [s₁]
      · rw [show X₀.submatrix Sum.inr Sum.inr = Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] from rfl,
          hermTraceInner_diag_fin2]; simp [s₂]
      · rw [hermTraceInner_zero_left, add_zero,
          show X₁₁ = (1 + δ)⁻¹ • (Matrix.vecMulVec v₀ (star v₀) + δ • 1) from rfl,
          hermTraceInner_smul_right, hermTraceInner_add_right, hermTraceInner_smul_right,
          show hermTraceInner E₃ (Matrix.vecMulVec v₀ (star v₀)) = 1 by
            dsimp only [E₃, v₀]
            rw [hermTraceInner_complexHomogQuadMatrix_unit_vecMulVec]; simp,
          show hermTraceInner E₃ 1 = 1 by
            rw [hermTraceInner_def, Matrix.mul_one, Matrix.trace]; simp [E₃, Fintype.sum_sum_type]]
        field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]
    have hD_slater : (ProperCone.hermPsdCone _).HasDualSlater P.primalMap (P.costHerm hP) := by
      obtain ⟨s, hs_mem, hAs_pd⟩ := exists_interior_posDef_combo hA₁ hA₂ hPos
      let A_s := ((1 - s : ℝ) : ℂ) • A₁ + (s : ℂ) • A₂
      obtain ⟨M, hM_pos, hB₁₁_pd⟩ := exists_pos_smul_sub_posDef hAs_pd hA₀
      let B₁₁ := M • A_s - A₀
      let vc := Matrix.replicateCol Unit (M • ((1 - s) • b₁ + s • b₂) - b₀)
      let K := α₀ - M * ((1 - s) * α₁ + s * α₂) + ((vcᴴ * B₁₁⁻¹ * vc) () ()).re + 1
      let B₂₂ : Matrix Unit Unit ℂ :=
        Matrix.of fun _ _ ↦ ((K - α₀ + M * ((1 - s) * α₁ + s * α₂) : ℝ) : ℂ)
      have hSchur_im : ((vcᴴ * B₁₁⁻¹ * vc) () ()).im = 0 := by
        have h := (Complex.ext_iff.mp (congrFun (congrFun
          (Matrix.isHermitian_conjTranspose_mul_mul vc hB₁₁_pd.inv.isHermitian) ()) ())).2
        have hc : ((vcᴴ * B₁₁⁻¹ * vc)ᴴ () ()).im = -((vcᴴ * B₁₁⁻¹ * vc) () ()).im := by
          simp [Matrix.conjTranspose_apply]
        linarith
      let y₀ : Fin 3 → ℝ := ![-(M * (1 - s)), -(M * s), -K]
      let S_diag := Matrix.diagonal ![(M * (1 - s) : ℂ), (M * s : ℂ)]
      have hSlack_eq : P.dualSlack y₀ =
          Matrix.fromBlocks (Matrix.fromBlocks B₁₁ vc vcᴴ B₂₂) 0 0 S_diag := by
        rw [HermitianSDP.dualSlack_def]; ext ((i | ⟨⟩) | k) ((j | ⟨⟩) | l) <;> first
          | (simp [P, y₀, Fin.sum_univ_three]; done)
          | (fin_cases k <;> fin_cases l <;>
              simp [P, y₀, D₀, D₁, S_diag, Fin.sum_univ_three, Complex.real_smul])
          | (simp [P, y₀, B₁₁, A_s, vc, B₂₂, Q₀, Q₁, Q₂, E₃, Fin.sum_univ_three,
              Complex.real_smul]; ring)
      have hSlack_pd : (P.dualSlack y₀).PosDef := hSlack_eq ▸ posDef_fromBlocks_diag
        (posDef_fromBlocks₁₁_unit hB₁₁_pd vc B₂₂ (by
          rw [show B₂₂ - vcᴴ * B₁₁⁻¹ * vc = 1 by
            ext ⟨⟩ ⟨⟩; exact Complex.ext (by simp [B₂₂, K]; ring) (by simp [B₂₂, hSchur_im])]
          exact Matrix.PosDef.one))
        (Matrix.posDef_diagonal_iff.mpr fun i ↦ by
          fin_cases i <;> exact RCLike.pos_iff.mpr
            ⟨by simp [mul_pos hM_pos, sub_pos.mpr hs_mem.2, hs_mem.1], by simp⟩)
      refine ⟨WithLp.toLp 2 y₀, ?_⟩
      rwa [ProperCone.innerDual_hermPsdCone, ProperCone.mem_interior_hermPsdCone_iff,
        P.primalMap_adjoint_eq_dualAdjoint hP, map_sub, P.toMatrix_dualAdjoint,
        costHerm_toMatrix_eq, ← HermitianSDP.dualSlack_def]
    obtain ⟨_, _, _, X_opt, y_opt, hX_opt, hy_opt, hcompl⟩ :=
      ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP_slater hD_slater
    let X₁₁ := X_opt.toMatrix.submatrix Sum.inl Sum.inl
    have hX_opt_tr (l : Fin 3) : hermTraceInner (P.constraint l) X_opt.toMatrix = P.rhs l := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp l) hX_opt.1.2
      rwa [HermitianSDP.primalMap_apply, rhsVec_ofLp_eq] at h
    have hX_diag (i : Fin 2) : 0 ≤ (X_opt.toMatrix (Sum.inr i) (Sum.inr i)).re := by
      simpa [RCLike.re_to_complex] using
        (RCLike.nonneg_iff.mp (hX_opt.1.1.diag_nonneg (i := Sum.inr i))).1
    have hX₁₁_12 : hermTraceInner Q₁ X₁₁ ≤ 0 ∧ hermTraceInner Q₂ X₁₁ ≤ 0 := by
      have h0 := hX_opt_tr 0; have h1 := hX_opt_tr 1; dsimp [P] at h0 h1
      rw [hermTraceInner_fromBlocks_diag_left, hermTraceInner_diag_fin2] at h0 h1
      simp only [Matrix.submatrix_apply, one_mul, zero_mul, add_zero, zero_add] at h0 h1
      exact ⟨by linarith [hX_diag 0], by linarith [hX_diag 1]⟩
    have hX₁₁_max : ∀ Y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ, Y.PosSemidef →
        hermTraceInner Q₁ Y ≤ 0 → hermTraceInner Q₂ Y ≤ 0 → hermTraceInner E₃ Y = 1 →
          hermTraceInner Q₀ Y ≤ hermTraceInner Q₀ X₁₁ := by
      intro Y hY hY1 hY2 hY3
      let SY := Matrix.diagonal ![(-hermTraceInner Q₁ Y : ℂ), (-hermTraceInner Q₂ Y : ℂ)]
      have hSY_psd : SY.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
        fin_cases i <;> exact RCLike.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
      have hmin := hX_opt.2 (HermFrobenius.ofIsHermitian (Matrix.fromBlocks Y 0 0 SY)
        (posSemidef_fromBlocks_diag hY hSY_psd).isHermitian)
        ⟨posSemidef_fromBlocks_diag hY hSY_psd, by
        ext l; rw [HermitianSDP.primalMap_apply, HermFrobenius.toMatrix_ofIsHermitian,
          rhsVec_ofLp_eq]
        fin_cases l <;> dsimp [P] <;> rw [hermTraceInner_fromBlocks_diag_left,
          show (Matrix.fromBlocks Y 0 0 SY).submatrix Sum.inl Sum.inl = Y from rfl]
        · rw [show (Matrix.fromBlocks Y 0 0 SY).submatrix Sum.inr Sum.inr = SY from rfl,
            hermTraceInner_diag_fin2]; simp [SY]
        · rw [show (Matrix.fromBlocks Y 0 0 SY).submatrix Sum.inr Sum.inr = SY from rfl,
            hermTraceInner_diag_fin2]; simp [SY]
        · rw [hermTraceInner_zero_left, add_zero]; exact hY3⟩
      rw [HermFrobenius.inner_eq_re_trace_mul, HermFrobenius.inner_eq_re_trace_mul,
        ← hermTraceInner_def, ← hermTraceInner_def, costHerm_toMatrix_eq,
        HermFrobenius.toMatrix_ofIsHermitian] at hmin
      simp only [P, hermTraceInner_fromBlocks_diag_left, hermTraceInner_neg_left,
        hermTraceInner_zero_left, add_zero,
        show (Matrix.fromBlocks Y 0 0 SY).submatrix Sum.inl Sum.inl = Y from rfl] at hmin
      change -hermTraceInner Q₀ X₁₁ ≤ -hermTraceInner Q₀ Y at hmin; linarith
    have hX₁₁_tr2 : hermTraceInner E₃ X₁₁ = 1 := by
      simpa [P, hermTraceInner_fromBlocks_diag_left] using hX_opt_tr 2
    obtain ⟨v, hv_eq, _⟩ :=
      PaperLib.Optimization.Conic.exists_vecMulVec_of_isMax_hermTraceInner
        (A₀ := Q₀) (A := ![Q₁, Q₂, E₃]) (by simp) (hX_opt.1.1.submatrix Sum.inl)
        fun Y hY hYeq ↦ hX₁₁_max Y hY
          (by simpa using (hYeq 0).trans_le hX₁₁_12.1)
          (by simpa using (hYeq 1).trans_le hX₁₁_12.2)
          (by simpa using (hYeq 2).trans hX₁₁_tr2)
    have hv₁ : hermTraceInner Q₁ (Matrix.vecMulVec v (star v)) ≤ 0 := by
      simpa using (hv_eq 0).trans_le hX₁₁_12.1
    have hv₂ : hermTraceInner Q₂ (Matrix.vecMulVec v (star v)) ≤ 0 := by
      simpa using (hv_eq 1).trans_le hX₁₁_12.2
    have hv₃ : hermTraceInner E₃ (Matrix.vecMulVec v (star v)) = 1 := by
      simpa using (hv_eq 2).trans hX₁₁_tr2
    have hv_norm : Complex.normSq (v (Sum.inr ())) = 1 := by
      dsimp only [E₃] at hv₃; rwa [hermTraceInner_complexHomogQuadMatrix_unit_vecMulVec] at hv₃
    have hf₀_le : hermTraceInner Q₀ X₁₁ ≤ 0 := (by
      rwa [← hermTraceInner_complexHomogQuadMatrix_normalized A₀ b₀ α₀ v hv_norm] :
        hermTraceInner Q₀ X₁₁ ≤ _).trans <| himp _
        (by rwa [← hermTraceInner_complexHomogQuadMatrix_normalized A₁ b₁ α₁ v hv_norm])
        (by rwa [← hermTraceInner_complexHomogQuadMatrix_normalized A₂ b₂ α₂ v hv_norm])
    have hy2_nonneg : 0 ≤ y_opt.ofLp 2 := by
      have hval_eq : inner ℝ (P.costHerm hP) X_opt = inner ℝ P.rhsVec y_opt := by
        calc inner ℝ (P.costHerm hP) X_opt = inner ℝ X_opt (P.costHerm hP) := real_inner_comm _ _
          _ = inner ℝ X_opt (P.primalMap.adjoint y_opt) :=
            sub_eq_zero.mp (by rwa [← inner_sub_right])
          _ = inner ℝ (P.primalMap X_opt) y_opt := ContinuousLinearMap.adjoint_inner_right _ _ _
          _ = inner ℝ P.rhsVec y_opt := by rw [hX_opt.1.2]
      have hc1 : inner ℝ (P.costHerm hP) X_opt = -hermTraceInner Q₀ X₁₁ := by
        rw [HermFrobenius.inner_eq_re_trace_mul, ← hermTraceInner_def, costHerm_toMatrix_eq]
        simp [P, hermTraceInner_fromBlocks_diag_left, X₁₁]
      have hc2 : inner ℝ P.rhsVec y_opt = y_opt.ofLp 2 := by
        simp [PiLp.inner_apply, rhsVec_ofLp_eq, P, Fin.sum_univ_three]
      linarith
    have hy_feas : (P.dualSlack y_opt.ofLp).PosSemidef := by
      have hy_mem := hy_opt.1
      rwa [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_hermPsdCone,
        ProperCone.mem_hermPsdCone_iff, P.primalMap_adjoint_eq_dualAdjoint hP, map_sub,
        P.toMatrix_dualAdjoint, costHerm_toMatrix_eq, ← HermitianSDP.dualSlack_def] at hy_mem
    let c : ℝ := -(y_opt.ofLp 0); let d : ℝ := -(y_opt.ofLp 1)
    have hSlack_diag (k : Fin 2) : 0 ≤ ((P.dualSlack y_opt.ofLp) (Sum.inr k) (Sum.inr k)).re := by
      simpa [RCLike.re_to_complex] using
        (RCLike.nonneg_iff.mp (hy_feas.diag_nonneg (i := Sum.inr k))).1
    refine ⟨c, by linarith [hSlack_diag 0, show ((P.dualSlack y_opt.ofLp) (Sum.inr 0)
        (Sum.inr 0)).re = c by simp [HermitianSDP.dualSlack_def, P, D₀, D₁, Fin.sum_univ_three,
          Complex.real_smul, c]],
      d, by linarith [hSlack_diag 1, show ((P.dualSlack y_opt.ofLp) (Sum.inr 1)
        (Sum.inr 1)).re = d by simp [HermitianSDP.dualSlack_def, P, D₀, D₁, Fin.sum_univ_three,
          Complex.real_smul, d]],
      fun f ↦ ?_⟩
    let vf : n ⊕ Unit → ℂ := f ⊕ᵥ fun _ : Unit ↦ (1 : ℂ)
    have htr_nonneg :=
      (hy_feas.submatrix Sum.inl).hermTraceInner_nonneg (Matrix.posSemidef_vecMulVec_self_star vf)
    rw [show (P.dualSlack y_opt.ofLp).submatrix Sum.inl Sum.inl =
        -Q₀ + c • Q₁ + d • Q₂ - (y_opt.ofLp 2) • E₃ by
        ext i j; simp [HermitianSDP.dualSlack_def, P, Fin.sum_univ_three, Complex.real_smul, c, d]
        ring,
      hermTraceInner_sub_left, hermTraceInner_add_left, hermTraceInner_add_left,
      hermTraceInner_neg_left, hermTraceInner_smul_left, hermTraceInner_smul_left,
      hermTraceInner_smul_left, hermTraceInner_complexHomogQuadMatrix_one_vecMulVec,
      hermTraceInner_complexHomogQuadMatrix_one_vecMulVec,
      hermTraceInner_complexHomogQuadMatrix_one_vecMulVec,
      show hermTraceInner E₃ (Matrix.vecMulVec vf (star vf)) = 1 by
        dsimp only [E₃, vf]
        rw [hermTraceInner_complexHomogQuadMatrix_unit_vecMulVec]; simp] at htr_nonneg
    linarith
  · have h0 := hle f; have hc1 := mul_nonpos_of_nonneg_of_nonpos hc hf₁
    have hd2 := mul_nonpos_of_nonneg_of_nonpos hd hf₂; linarith

end MatrixSLemma

end Matrix

namespace Optimization

section HilbertSLemma

/-- Complex inhomogeneous Hermitian quadratic form `(⟪f, A f⟫_ℂ).re - 2 * (⟪b, f⟫_ℂ).re + α` on a
complex inner product space `H`. -/
def hermQuad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (b : H) (α : ℝ) (f : H) : ℝ := (⟪f, A f⟫_ℂ).re - 2 * (⟪b, f⟫_ℂ).re + α

/-- Unapplied expansion of `Optimization.hermQuad`. -/
lemma hermQuad_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (b : H) (α : ℝ) :
    hermQuad A b α = fun f ↦ (⟪f, A f⟫_ℂ).re - 2 * (⟪b, f⟫_ℂ).re + α := by rfl

@[simp, grind =] lemma hermQuad_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (b : H) (α : ℝ) (f : H) :
    hermQuad A b α f = (⟪f, A f⟫_ℂ).re - 2 * (⟪b, f⟫_ℂ).re + α := by rfl

/-- Evaluating `Optimization.hermQuad A b α` at `0` recovers `α`. -/
lemma hermQuad_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (b : H) (α : ℝ) : hermQuad A b α 0 = α := by simp

private lemma toMatrixOrthonormal_mulVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
    (A : H →L[ℂ] H) (f : H) :
    LinearMap.toMatrixOrthonormal b (A : H →ₗ[ℂ] H) *ᵥ (b.repr f).ofLp = (b.repr (A f)).ofLp := by
  ext i; rw [Matrix.mulVec, dotProduct, show ∑ j, LinearMap.toMatrixOrthonormal b (A : H →ₗ[ℂ] H)
      i j * (b.repr f).ofLp j = ∑ j, ⟪b i, A (b j)⟫_ℂ * ⟪b j, f⟫_ℂ from Finset.sum_congr rfl
      fun j _ ↦ by rw [LinearMap.toMatrixOrthonormal_apply_apply, b.repr_apply_apply]; rfl,
    show ∑ j, ⟪b i, A (b j)⟫_ℂ * ⟪b j, f⟫_ℂ = ⟪b i, A (∑ j, ⟪b j, f⟫_ℂ • b j)⟫_ℂ by
      simp [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm],
    b.sum_repr', ← b.repr_apply_apply]

private lemma toMatrixOrthonormal_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
    (A : H →L[ℂ] H) (v : H) (α : ℝ) (f : H) :
    Matrix.complexInhomogQuad (LinearMap.toMatrixOrthonormal b (A : H →ₗ[ℂ] H))
      (-(b.repr v).ofLp) α (b.repr f).ofLp = hermQuad A v α f := by
  simp only [Matrix.complexInhomogQuad_apply, hermQuad_apply, star_neg, neg_dotProduct,
    Complex.neg_re]
  rw [toMatrixOrthonormal_mulVec, dotProduct_comm (star (b.repr f).ofLp),
    dotProduct_comm (star (b.repr v).ofLp),
    ← EuclideanSpace.inner_eq_star_dotProduct (b.repr f) (b.repr (A f)),
    ← EuclideanSpace.inner_eq_star_dotProduct (b.repr v) (b.repr f),
    b.repr.inner_map_map, b.repr.inner_map_map]
  ring

/-- **Complex inhomogeneous two-constraint $\mathcal{S}$-lemma (Hilbert space form)**: on any
finite-dimensional complex Hilbert space `H`, under a strictly positive convex combination of `A₁`
and `A₂` and joint Slater strict feasibility, the two-constraint quadratic implication holds if and
only if nonnegative Lagrangian multipliers `c, d ≥ 0` exist. -/
theorem complex_sLemma_two_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] {A₀ A₁ A₂ : H →L[ℂ] H} (hA₀ : IsSelfAdjoint A₀)
    (hA₁ : IsSelfAdjoint A₁) (hA₂ : IsSelfAdjoint A₂) {b₀ b₁ b₂ : H} {α₀ α₁ α₂ : ℝ}
    (hPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1, IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • A₁ + (τ : ℂ) • A₂))
    (hSlater : ∃ f₀ : H, hermQuad A₁ b₁ α₁ f₀ < 0 ∧ hermQuad A₂ b₂ α₂ f₀ < 0) :
    (∀ f : H, hermQuad A₁ b₁ α₁ f ≤ 0 → hermQuad A₂ b₂ α₂ f ≤ 0 → hermQuad A₀ b₀ α₀ f ≤ 0) ↔
      ∃ c ≥ 0, ∃ d ≥ 0, ∀ f : H,
        hermQuad A₀ b₀ α₀ f ≤ c * hermQuad A₁ b₁ α₁ f + d * hermQuad A₂ b₂ α₂ f := by
  let b := stdOrthonormalBasis ℂ H
  let M₀ := LinearMap.toMatrixOrthonormal b (A₀ : H →ₗ[ℂ] H)
  let M₁ := LinearMap.toMatrixOrthonormal b (A₁ : H →ₗ[ℂ] H)
  let M₂ := LinearMap.toMatrixOrthonormal b (A₂ : H →ₗ[ℂ] H)
  have hM (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
      (LinearMap.toMatrixOrthonormal b (A : H →ₗ[ℂ] H)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (((ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff A).mpr hA).map
        (LinearMap.toMatrixOrthonormal b))
  have hMPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1, (((1 - τ : ℝ) : ℂ) • M₁ + (τ : ℂ) • M₂).PosDef := by
    obtain ⟨τ, hτ, hsp⟩ := hPos
    obtain ⟨hTsa, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
    have hcomb : (((1 - τ : ℝ) : ℂ) • M₁ + (τ : ℂ) • M₂) = LinearMap.toMatrixOrthonormal b
        ((((1 - τ : ℝ) : ℂ) • A₁ + (τ : ℂ) • A₂ : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      simp [M₁, M₂, map_add, map_smul]
    have hcomb_herm : (((1 - τ : ℝ) : ℂ) • M₁ + (τ : ℂ) • M₂).IsHermitian := hcomb ▸ hM _ hTsa
    refine ⟨τ, hτ, Matrix.PosDef.of_dotProduct_mulVec_pos hcomb_herm fun x hx ↦ ?_⟩
    let f : H := b.repr.symm (WithLp.toLp 2 x)
    have hf0 : f ≠ 0 :=
      fun hf ↦ hx (congrArg WithLp.ofLp (b.repr.symm.injective (by simpa [f] using hf)))
    exact RCLike.pos_iff.mpr ⟨by
      rw [RCLike.re_to_complex, hcomb, show x = (b.repr f).ofLp by simp [f],
        toMatrixOrthonormal_mulVec, dotProduct_comm (star (b.repr f).ofLp),
        ← EuclideanSpace.inner_eq_star_dotProduct (b.repr f) (b.repr _), b.repr.inner_map_map]
      exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hf0))).trans_le (hcoer f),
      hcomb_herm.im_star_dotProduct_mulVec_self x⟩
  have hequiv := Matrix.complex_sLemma_two_iff (hM A₀ hA₀) (hM A₁ hA₁) (hM A₂ hA₂)
    (b₀ := -(b.repr b₀).ofLp) (b₁ := -(b.repr b₁).ofLp) (b₂ := -(b.repr b₂).ofLp)
    (α₀ := α₀) (α₁ := α₁) (α₂ := α₂) hMPos (let ⟨f₀, h1, h2⟩ := hSlater; ⟨(b.repr f₀).ofLp,
      by rwa [toMatrixOrthonormal_quad b A₁ b₁ α₁ f₀],
      by rwa [toMatrixOrthonormal_quad b A₂ b₂ α₂ f₀]⟩)
  have hL : (∀ f : H, hermQuad A₁ b₁ α₁ f ≤ 0 → hermQuad A₂ b₂ α₂ f ≤ 0 →
        hermQuad A₀ b₀ α₀ f ≤ 0) ↔
      (∀ x, Matrix.complexInhomogQuad M₁ (-(b.repr b₁).ofLp) α₁ x ≤ 0 →
        Matrix.complexInhomogQuad M₂ (-(b.repr b₂).ofLp) α₂ x ≤ 0 →
        Matrix.complexInhomogQuad M₀ (-(b.repr b₀).ofLp) α₀ x ≤ 0) :=
    ⟨fun h x h1 h2 ↦ by
      let f := b.repr.symm (WithLp.toLp 2 x); rw [show x = (b.repr f).ofLp by simp [f]] at h1 h2 ⊢
      dsimp only [M₀, M₁, M₂] at h1 h2 ⊢; rw [toMatrixOrthonormal_quad] at h1 h2 ⊢; exact h f h1 h2,
    fun h f h1 h2 ↦ by
      rw [← toMatrixOrthonormal_quad b A₀ b₀ α₀ f]; exact h (b.repr f).ofLp
        (by dsimp only [M₁]; rwa [toMatrixOrthonormal_quad b A₁ b₁ α₁ f])
        (by dsimp only [M₂]; rwa [toMatrixOrthonormal_quad b A₂ b₂ α₂ f])⟩
  have hR : (∃ c ≥ 0, ∃ d ≥ 0, ∀ x, Matrix.complexInhomogQuad M₀ (-(b.repr b₀).ofLp) α₀ x ≤
        c * Matrix.complexInhomogQuad M₁ (-(b.repr b₁).ofLp) α₁ x +
          d * Matrix.complexInhomogQuad M₂ (-(b.repr b₂).ofLp) α₂ x) ↔
      (∃ c ≥ 0, ∃ d ≥ 0, ∀ f : H,
        hermQuad A₀ b₀ α₀ f ≤ c * hermQuad A₁ b₁ α₁ f + d * hermQuad A₂ b₂ α₂ f) :=
    exists_congr fun c ↦ and_congr_right fun _ ↦ exists_congr fun d ↦ and_congr_right fun _ ↦
      ⟨fun h f ↦ by simpa only [M₀, M₁, M₂, toMatrixOrthonormal_quad] using h (b.repr f).ofLp,
       fun h x ↦ by
        let f := b.repr.symm (WithLp.toLp 2 x); rw [show x = (b.repr f).ofLp by simp [f]]
        simpa only [M₀, M₁, M₂, toMatrixOrthonormal_quad] using h f⟩
  exact hL.trans (hequiv.trans hR)

end HilbertSLemma

section Witnesses

private lemma isStrictlyPositive_id_combo_fin2 :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, IsStrictlyPositive (((1 - τ : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      (τ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
  rw [sub_zero, Complex.ofReal_one, one_smul, show ((0 : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 by ext; simp, add_zero]
  exact ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨IsSelfAdjoint.one _, 1, zero_lt_one, fun x ↦ by
      rw [one_mul, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; exact le_refl _⟩

/-- Nontrivial `Fin 2` complex witness for `Optimization.complex_sLemma_two_iff` with strictly
positive Lagrangian multipliers `c > 0` and `d > 0`. -/
theorem exists_complex_sLemma_two_witness_fin_two :
    ∃ (A₀ A₁ A₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (b₀ b₁ b₂ : EuclideanSpace ℂ (Fin 2)) (α₀ α₁ α₂ : ℝ),
      IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint A₂ ∧
      (∃ τ ∈ Set.Icc (0 : ℝ) 1, IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • A₁ + (τ : ℂ) • A₂)) ∧
      (∃ f₀, hermQuad A₁ b₁ α₁ f₀ < 0 ∧ hermQuad A₂ b₂ α₂ f₀ < 0) ∧
      (¬ ∀ f, hermQuad A₁ b₁ α₁ f ≤ 0 → hermQuad A₀ b₀ α₀ f ≤ 0) ∧
      (¬ ∀ f, hermQuad A₂ b₂ α₂ f ≤ 0 → hermQuad A₀ b₀ α₀ f ≤ 0) ∧
      (∀ f, hermQuad A₁ b₁ α₁ f ≤ 0 → hermQuad A₂ b₂ α₂ f ≤ 0 → hermQuad A₀ b₀ α₀ f ≤ 0) ∧
      ∃ c > 0, ∃ d > 0, ∀ f,
        hermQuad A₀ b₀ α₀ f ≤ c * hermQuad A₁ b₁ α₁ f + d * hermQuad A₂ b₂ α₂ f := by
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
  have hb_norm : (⟪b, b⟫_ℂ).re = 2 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [b]; norm_num
  have himp : ∀ f : EuclideanSpace ℂ (Fin 2), hermQuad 1 b (-1) f ≤ 0 →
      hermQuad 1 (-b) (-1) f ≤ 0 → hermQuad 1 0 (-1) f ≤ 0 := fun f h1 h2 ↦ by
    simp only [hermQuad_apply, one_apply_eq_self, inner_neg_left, inner_zero_left,
      Complex.neg_re, Complex.zero_re] at h1 h2 ⊢; linarith
  have hSlater : ∃ f₀ : EuclideanSpace ℂ (Fin 2),
      hermQuad 1 b (-1) f₀ < 0 ∧ hermQuad 1 (-b) (-1) f₀ < 0 := ⟨0, by simp, by simp⟩
  obtain ⟨c, _, d, _, hle⟩ := (complex_sLemma_two_iff (IsSelfAdjoint.one _) (IsSelfAdjoint.one _)
    (IsSelfAdjoint.one _) isStrictlyPositive_id_combo_fin2 hSlater).mp himp
  refine ⟨1, 1, 1, 0, b, -b, -1, -1, -1, IsSelfAdjoint.one _, IsSelfAdjoint.one _,
    IsSelfAdjoint.one _, isStrictlyPositive_id_combo_fin2, hSlater,
    fun h ↦ by
      have h1 := h b (by rw [hermQuad_apply, one_apply_eq_self, hb_norm]; norm_num)
      rw [hermQuad_apply, one_apply_eq_self, inner_zero_left, Complex.zero_re, hb_norm] at h1
      linarith,
    fun h ↦ by
      have h2 := h (-b) (by
        rw [hermQuad_apply, one_apply_eq_self, inner_neg_left, inner_neg_right, neg_neg, hb_norm]
        norm_num)
      rw [hermQuad_apply, one_apply_eq_self, inner_neg_left, inner_neg_right, neg_neg,
        inner_zero_left, Complex.zero_re, hb_norm] at h2; linarith,
    himp,
    c, by
      have h := hle (-b); simp only [hermQuad_apply, one_apply_eq_self, inner_neg_left,
        inner_neg_right, neg_neg, inner_zero_left, Complex.zero_re, Complex.neg_re, hb_norm] at h
      linarith,
    d, by
      have h := hle b; simp only [hermQuad_apply, one_apply_eq_self, inner_neg_left,
        inner_zero_left, Complex.zero_re, Complex.neg_re, hb_norm] at h; linarith,
    hle⟩

/-- Sharpness of joint Slater strict feasibility for `Optimization.complex_sLemma_two_iff` on
`EuclideanSpace ℂ (Fin 2)` when both constraints are individually strictly feasible. -/
theorem exists_complex_sLemma_slater_sharpness_fin_two :
    ∃ (A₀ A₁ A₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (b₀ b₁ b₂ : EuclideanSpace ℂ (Fin 2)) (α₀ α₁ α₂ : ℝ),
      IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint A₂ ∧
      (∃ τ ∈ Set.Icc (0 : ℝ) 1, IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • A₁ + (τ : ℂ) • A₂)) ∧
      (∃ f₁, hermQuad A₁ b₁ α₁ f₁ < 0) ∧ (∃ f₂, hermQuad A₂ b₂ α₂ f₂ < 0) ∧
      (¬ ∃ f₀, hermQuad A₁ b₁ α₁ f₀ < 0 ∧ hermQuad A₂ b₂ α₂ f₀ < 0) ∧
      (∀ f, hermQuad A₁ b₁ α₁ f ≤ 0 → hermQuad A₂ b₂ α₂ f ≤ 0 → hermQuad A₀ b₀ α₀ f ≤ 0) ∧
      ¬ ∃ c ≥ 0, ∃ d ≥ 0, ∀ f,
        hermQuad A₀ b₀ α₀ f ≤ c * hermQuad A₁ b₁ α₁ f + d * hermQuad A₂ b₂ α₂ f := by
  let b₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-(Complex.I * ((1 / 2 : ℝ) : ℂ)), 0]
  let b₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hq₁ (f : EuclideanSpace ℂ (Fin 2)) : hermQuad 1 b₁ 0 f = ‖f‖ ^ 2 - 2 * (f.ofLp 0).re := by
    simp [hermQuad_apply, b₁, PiLp.inner_apply, Fin.sum_univ_two,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hq₂ (f : EuclideanSpace ℂ (Fin 2)) : hermQuad 1 b₂ 0 f = ‖f‖ ^ 2 + 2 * (f.ofLp 0).re := by
    simp [hermQuad_apply, b₂, PiLp.inner_apply, Fin.sum_univ_two,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hq₀ (f : EuclideanSpace ℂ (Fin 2)) : hermQuad 0 b₀ 0 f = (f.ofLp 0).im := by
    rw [hermQuad_apply, zero_apply, inner_zero_right, Complex.zero_re, zero_sub,
      add_zero, PiLp.inner_apply, Fin.sum_univ_two]; simp [b₀]; ring
  refine ⟨0, 1, 1, b₀, b₁, b₂, 0, 0, 0, IsSelfAdjoint.zero _, IsSelfAdjoint.one _,
    IsSelfAdjoint.one _, isStrictlyPositive_id_combo_fin2,
    ⟨b₁, by rw [hq₁, show ‖b₁‖ ^ 2 = 1 by simp [b₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
            simp [b₁]⟩,
    ⟨b₂, by rw [hq₂, show ‖b₂‖ ^ 2 = 1 by simp [b₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
            simp [b₂]⟩,
    by rintro ⟨f₀, h1, h2⟩; rw [hq₁] at h1; rw [hq₂] at h2; linarith [sq_nonneg ‖f₀‖],
    fun f h1 h2 ↦ by
      rw [hq₁] at h1; rw [hq₂] at h2
      rw [hq₀, norm_eq_zero.mp (by nlinarith [sq_nonneg ‖f‖] : ‖f‖ = 0)]; simp,
    by rintro ⟨c, hc, d, hd, hle⟩
       let t := 1 / (2 * (c + d + 1)); have ht : 0 < t := by positivity
       let f : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![t * Complex.I, 0]
       have htest := hle f; rw [hq₀, hq₁, hq₂, show ‖f‖ ^ 2 = t ^ 2 by
         simp [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_of_nonneg ht.le],
         show (f.ofLp 0).re = 0 by simp [f], show (f.ofLp 0).im = t by simp [f]] at htest
       nlinarith [show t * (c + d + 1) = 1 / 2 by dsimp [t]; field_simp]⟩

end Witnesses

end Optimization
