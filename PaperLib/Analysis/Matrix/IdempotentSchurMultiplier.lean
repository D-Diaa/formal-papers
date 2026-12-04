module

public import PaperLib.Analysis.Matrix.Blocky
public import PaperLib.Analysis.Matrix.SchurMultiplier

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Idempotent Schur Multipliers, Livshits's Theorem, and the Quantitative Conjecture

For finite `{0, 1}`-valued (boolean / idempotent under the Hadamard product) matrices over
`[RCLike 𝕜]`, this module formalizes Livshits's characterization of contractive idempotent Schur
multipliers (`A.schurMultiplierNorm ≤ 1 ↔ A.IsBlocky`), proves the universal lower bound
`‖A‖_m ≤ A.blockComplexity` for integer matrices, and states the canonical open quantitative
Idempotent Schur Multiplier Conjecture (`Matrix.IdempotentSchurMultiplierConjectureAt` and
`Matrix.IdempotentSchurMultiplierConjecture`) following the (under standard Lean axioms)
`RiemannHypothesis` pattern.

## Main declarations

- **Livshits's corner matrix and contractive idempotents**: `Matrix.livshitsCornerMatrix`,
  `Matrix.livshitsCornerMatrix_def`, `Matrix.livshitsCornerMatrix_apply`,
  `Matrix.livshitsCornerMatrix_map`,
  `Matrix.two_div_sqrt_three_le_schurMultiplierNorm_livshitsCornerMatrix`,
  `Matrix.one_lt_schurMultiplierNorm_livshitsCornerMatrix`,
  `Matrix.isBlocky_of_schurMultiplierNorm_le_one`,
  `Matrix.schurMultiplierNorm_of_isBlocky_le_one`,
  `Matrix.schurMultiplierNorm_of_isBlocky_eq_one`,
  `Matrix.isBlocky_iff_schurMultiplierNorm_le_one`.
- **Block complexity lower bound**: `Matrix.schurMultiplierNorm_sum_le`,
  `Matrix.schurMultiplierNorm_le_blockComplexity`,
  `Matrix.schurMultiplierNorm_submatrix_of_surjective`.
- **Idempotent Schur Multiplier Conjecture**: `Matrix.IdempotentSchurMultiplierConjectureAt`,
  `Matrix.IdempotentSchurMultiplierConjecture`, `Matrix.idempotentSchurMultiplierConjectureAt_def`,
  `Matrix.idempotentSchurMultiplierConjecture_def`,
  `Matrix.blockComplexity_le_of_idempotentSchurMultiplierConjectureAt`,
  `Matrix.idempotentSchurMultiplierConjectureAt_iff_forall_fintype`,
  `Matrix.idempotentSchurMultiplierConjectureAt_mono`,
  `Matrix.idempotentSchurMultiplierConjectureAt_of_le_one`,
  `Matrix.idempotentSchurMultiplierConjectureAt_one`.
- **Witnesses**: `Matrix.exists_contractive_isBlocky_and_noncontractive_zero_one`,
  `Matrix.blockComplexity_livshitsCornerMatrix_int`,
  `Matrix.livshitsCornerMatrix_witness_sharpness`, `Matrix.not_exists_le_one_bound_for_two`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Livshits's Corner Matrix and Contractive Idempotent Characterization -/

section Livshits

/-- Livshits's $2 \times 2$ corner matrix `!![1, 0; 1, 1]` over an arbitrary type equipped with
`0` and `1`. -/
def livshitsCornerMatrix (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 1, 1]

/-- Definitional expansion of `Matrix.livshitsCornerMatrix`. -/
theorem livshitsCornerMatrix_def (R : Type*) [Zero R] [One R] :
    livshitsCornerMatrix R = !![1, 0; 1, 1] :=
  rfl

/-- Entrywise evaluation of `Matrix.livshitsCornerMatrix`. -/
@[simp, grind =] theorem livshitsCornerMatrix_apply {R : Type*} [Zero R] [One R]
    (i j : Fin 2) : livshitsCornerMatrix R i j = if i = 0 ∧ j = 1 then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise maps preserving `0` and `1` send `livshitsCornerMatrix R` to
`livshitsCornerMatrix S`. -/
theorem livshitsCornerMatrix_map {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (livshitsCornerMatrix R).map f = livshitsCornerMatrix S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1]

private lemma l2_opNorm_le_of_forall_local {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c :=
  l2_opNorm_def A ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

/-- Livshits's sharp lower bound: the $2 \times 2$ corner matrix `livshitsCornerMatrix 𝕜` has
Schur multiplier norm at least `2 / Real.sqrt 3`. -/
theorem two_div_sqrt_three_le_schurMultiplierNorm_livshitsCornerMatrix {𝕜 : Type*} [RCLike 𝕜] :
    2 / Real.sqrt 3 ≤ (livshitsCornerMatrix 𝕜).schurMultiplierNorm := by
  let a : ℝ := Real.sqrt (2 / 3)
  let b : ℝ := Real.sqrt (1 / 3)
  have ha_sq : a ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hb_sq : b ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (a : 𝕜)
      | 0, 1 => (b : 𝕜)
      | 1, 0 => (b : 𝕜)
      | 1, 1 => -(a : 𝕜)
  have hB_orth : Bᴴ * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [Matrix.one_apply_eq]
      simp only [B, of_apply, RCLike.conj_ofReal]
      calc
        (a : 𝕜) * (a : 𝕜) + (b : 𝕜) * (b : 𝕜)
          = ((a ^ 2 + b ^ 2 : ℝ) : 𝕜) := by push_cast; ring
        _ = ((1 : ℝ) : 𝕜) := by rw [ha_sq, hb_sq]; norm_num
        _ = 1 := RCLike.ofReal_one
    · rw [Matrix.one_apply_ne (by decide)]
      simp only [B, of_apply, RCLike.conj_ofReal]
      ring
    · rw [Matrix.one_apply_ne (by decide)]
      simp only [B, of_apply, map_neg, RCLike.conj_ofReal]
      ring
    · rw [Matrix.one_apply_eq]
      simp only [B, of_apply, map_neg, RCLike.conj_ofReal]
      calc
        (b : 𝕜) * (b : 𝕜) + -(a : 𝕜) * -(a : 𝕜)
          = ((a ^ 2 + b ^ 2 : ℝ) : 𝕜) := by push_cast; ring
        _ = ((1 : ℝ) : 𝕜) := by rw [ha_sq, hb_sq]; norm_num
        _ = 1 := RCLike.ofReal_one
  have hB_le : ‖B‖ ≤ 1 := by
    have hsq : ‖B‖ * ‖B‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hB_orth]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg B]
  let x : EuclideanSpace 𝕜 (Fin 2) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (Real.sqrt 2 : 𝕜) else (-1 : 𝕜)
  have hx_sq : ‖x‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x, ↓reduceIte, Fin.isValue, Fin.reduceEq, RCLike.norm_ofReal, norm_neg, norm_one,
      one_pow]
    rw [sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  have hx_norm : ‖x‖ = Real.sqrt 3 := by
    rw [← hx_sq, Real.sqrt_sq (norm_nonneg x)]
  have hM_sq : ‖((livshitsCornerMatrix 𝕜) ⊙ B).toEuclideanLin x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : (((livshitsCornerMatrix 𝕜) ⊙ B).toEuclideanLin x).ofLp 0 =
        ((a * Real.sqrt 2 : ℝ) : 𝕜) := by
      simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, hadamard_apply,
        livshitsCornerMatrix_apply, Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte, one_mul,
        and_self, zero_mul, B, of_apply, x, WithLp.ofLp_toLp, add_zero]
      push_cast; rfl
    have h1 : (((livshitsCornerMatrix 𝕜) ⊙ B).toEuclideanLin x).ofLp 1 =
        ((b * Real.sqrt 2 + a : ℝ) : 𝕜) := by
      simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, hadamard_apply,
        livshitsCornerMatrix_apply, Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte, one_mul, B,
        of_apply, x, WithLp.ofLp_toLp]
      push_cast; ring
    rw [h0, h1, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs]
    have h1_sq : (a * Real.sqrt 2) ^ 2 = 4 / 3 := by
      rw [mul_pow, ha_sq, Real.sq_sqrt (by norm_num)]
      norm_num
    have hab : a * b = Real.sqrt 2 / 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      have h29 : (2 : ℝ) / 3 * (1 / 3) = 2 / 3 ^ 2 := by norm_num
      rw [h29, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2_sq : (b * Real.sqrt 2 + a) ^ 2 = 8 / 3 := by
      calc
        (b * Real.sqrt 2 + a) ^ 2
          = b ^ 2 * (Real.sqrt 2) ^ 2 + 2 * (a * b) * Real.sqrt 2 + a ^ 2 := by ring
        _ = (1 / 3) * 2 + 2 * (Real.sqrt 2 / 3) * Real.sqrt 2 + 2 / 3 := by
            rw [ha_sq, hb_sq, hab, Real.sq_sqrt (by norm_num)]
        _ = (1 / 3) * 2 + 2 / 3 * (Real.sqrt 2) ^ 2 + 2 / 3 := by ring
        _ = 8 / 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [h1_sq, h2_sq]
    norm_num
  have hM_norm : ‖((livshitsCornerMatrix 𝕜) ⊙ B).toEuclideanLin x‖ = 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hM_sq, h4, Real.sqrt_sq (by norm_num)]
  have hx_pos : 0 < ‖x‖ := by
    rw [hx_norm]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hle_op : 2 ≤ ‖(livshitsCornerMatrix 𝕜) ⊙ B‖ * Real.sqrt 3 := by
    calc
      2 = ‖((livshitsCornerMatrix 𝕜) ⊙ B).toEuclideanLin x‖ := hM_norm.symm
      _ ≤ ‖(livshitsCornerMatrix 𝕜) ⊙ B‖ * ‖x‖ := l2_opNorm_mulVec _ x
      _ = ‖(livshitsCornerMatrix 𝕜) ⊙ B‖ * Real.sqrt 3 := by rw [hx_norm]
  exact ((div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hle_op).trans
    (l2_opNorm_hadamard_le_schurMultiplierNorm hB_le)

/-- Strict non-contractivity of Livshits's corner matrix:
`1 < (livshitsCornerMatrix 𝕜).schurMultiplierNorm`. -/
theorem one_lt_schurMultiplierNorm_livshitsCornerMatrix {𝕜 : Type*} [RCLike 𝕜] :
    1 < (livshitsCornerMatrix 𝕜).schurMultiplierNorm := by
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : (1 : ℝ) < 2 / Real.sqrt 3 :=
    (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt3
  exact h1.trans_le two_div_sqrt_three_le_schurMultiplierNorm_livshitsCornerMatrix

/-- **Livshits's contractive idempotent theorem (necessity)**: any `{0, 1}`-valued finite matrix
with Schur multiplier norm at most `1` is blocky. -/
theorem isBlocky_of_schurMultiplierNorm_le_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hnorm : A.schurMultiplierNorm ≤ 1) : A.IsBlocky := by
  refine (isBlocky_iff_not_exists_corner (one_ne_zero : (1 : 𝕜) ≠ 0) A).mpr ⟨h01, ?_⟩
  rintro ⟨i₁, i₂, j₁, j₂, h₁₁, h₁₂, h₂₁, h₂₂⟩
  let f : Fin 2 → m := ![i₂, i₁]
  let g : Fin 2 → n := ![j₁, j₂]
  have hsub : A.submatrix f g = livshitsCornerMatrix 𝕜 := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [f, g, h₁₁, h₁₂, h₂₁, h₂₂]
  have hle : (livshitsCornerMatrix 𝕜).schurMultiplierNorm ≤ 1 := by
    calc
      (livshitsCornerMatrix 𝕜).schurMultiplierNorm = (A.submatrix f g).schurMultiplierNorm := by
        rw [hsub]
      _ ≤ A.schurMultiplierNorm := schurMultiplierNorm_submatrix_le A f g
      _ ≤ 1 := hnorm
  linarith [one_lt_schurMultiplierNorm_livshitsCornerMatrix (𝕜 := 𝕜)]

/-- Every blocky matrix over `[RCLike 𝕜]` is a Schur multiplier contraction
(`B.schurMultiplierNorm ≤ 1`). -/
theorem schurMultiplierNorm_of_isBlocky_le_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n 𝕜} (hB : B.IsBlocky) : B.schurMultiplierNorm ≤ 1 := by
  classical
  obtain ⟨k, R_set, C_set, hR, hC, hB_eq⟩ :=
    (isBlocky_iff_exists_disjoint_rectangles (one_ne_zero : (1 : 𝕜) ≠ 0) B).mp hB
  refine (schurMultiplierNorm_le_iff B).mpr fun M hM ↦ ?_
  refine l2_opNorm_le_of_forall_local zero_le_one fun y ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let S_R : Finset m := Finset.univ.biUnion R_set
  let S_C : Finset n := Finset.univ.biUnion C_set
  have hzero_out : ∀ i ∈ Finset.univ, i ∉ S_R →
      ‖((B ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2 = 0 := by
    intro i _ hi
    have hno : ∀ a : Fin k, i ∉ R_set a := fun a ha ↦
      hi (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ha⟩)
    have hrow : ((B ⊙ M).toEuclideanLin y).ofLp i = 0 := by
      simp only [toLpLin_apply, mulVec, dotProduct, hadamard_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnex : ¬ ∃ a, i ∈ R_set a ∧ j ∈ C_set a := fun ⟨a, ha, _⟩ ↦ hno a ha
      rw [hB_eq i j]
      simp [hnex]
    simp [hrow]
  have hsum_R :
      (∑ i : m, ‖((B ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2) =
        ∑ a : Fin k, ∑ i ∈ R_set a, ‖((B ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S_R) hzero_out]
    exact Finset.sum_biUnion fun a _ b _ hab ↦ hR hab
  have hblock_le (a : Fin k) :
      (∑ i ∈ R_set a, ‖((B ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2) ≤
        ∑ j ∈ C_set a, ‖y.ofLp j‖ ^ 2 := by
    let y_a : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ if j ∈ C_set a then y.ofLp j else 0
    have hy_a_sq : ‖y_a‖ ^ 2 = ∑ j ∈ C_set a, ‖y.ofLp j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (j : n) : ‖y_a.ofLp j‖ ^ 2 = if j ∈ C_set a then ‖y.ofLp j‖ ^ 2 else 0 := by
        by_cases hj : j ∈ C_set a <;> simp [y_a, hj]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    have hagree : ∀ i ∈ R_set a,
        ((B ⊙ M).toEuclideanLin y).ofLp i = (M.toEuclideanLin y_a).ofLp i := by
      intro i hiR
      simp only [toLpLin_apply, mulVec, dotProduct, hadamard_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjC : j ∈ C_set a
      · have hex : ∃ a', i ∈ R_set a' ∧ j ∈ C_set a' := ⟨a, hiR, hjC⟩
        rw [hB_eq i j]
        simp [hex, y_a, hjC]
      · have hnex : ¬ ∃ a', i ∈ R_set a' ∧ j ∈ C_set a' := by
          rintro ⟨a', ha'R, ha'C⟩
          have ha' : a = a' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hR hne) hiR ha'R
          exact hjC (ha' ▸ ha'C)
        rw [hB_eq i j]
        simp [hnex, y_a, hjC]
    calc
      ∑ i ∈ R_set a, ‖((B ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2
        = ∑ i ∈ R_set a, ‖(M.toEuclideanLin y_a).ofLp i‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hagree i hi]
      _ ≤ ∑ i : m, ‖(M.toEuclideanLin y_a).ofLp i‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ‖M.toEuclideanLin y_a‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      _ ≤ (‖M‖ * ‖y_a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec y_a) 2
      _ ≤ (1 * ‖y_a‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hM (norm_nonneg y_a)) 2
      _ = ∑ j ∈ C_set a, ‖y.ofLp j‖ ^ 2 := by rw [one_mul, hy_a_sq]
  have hsum_C :
      (∑ a : Fin k, ∑ j ∈ C_set a, ‖y.ofLp j‖ ^ 2) ≤ ∑ j : n, ‖y.ofLp j‖ ^ 2 := by
    rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ hC hab)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  calc
    ∑ i : m, ‖((B ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2
      = ∑ a : Fin k, ∑ i ∈ R_set a, ‖((B ⊙ M).toEuclideanLin y).ofLp i‖ ^ 2 := hsum_R
    _ ≤ ∑ a : Fin k, ∑ j ∈ C_set a, ‖y.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ hblock_le a
    _ ≤ ∑ j : n, ‖y.ofLp j‖ ^ 2 := hsum_C

/-- Every nonzero blocky matrix over `[RCLike 𝕜]` has Schur multiplier norm equal to `1`. -/
theorem schurMultiplierNorm_of_isBlocky_eq_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n 𝕜} (hB : B.IsBlocky) (hne : B ≠ 0) :
    B.schurMultiplierNorm = 1 := by
  refine le_antisymm (schurMultiplierNorm_of_isBlocky_le_one hB) ?_
  have hex : ∃ i j, B i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have h1 : B i₀ j₀ = 1 := (hB.zero_or_one i₀ j₀).resolve_left hij₀
  simpa [h1] using norm_entry_le_schurMultiplierNorm B i₀ j₀

/-- **Livshits's contractive idempotent characterization**: a `{0, 1}`-valued matrix over
`[RCLike 𝕜]` is blocky if and only if its Schur multiplier norm is at most `1`. -/
theorem isBlocky_iff_schurMultiplierNorm_le_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.IsBlocky ↔ A.schurMultiplierNorm ≤ 1 :=
  ⟨schurMultiplierNorm_of_isBlocky_le_one, isBlocky_of_schurMultiplierNorm_le_one h01⟩

end Livshits

/-! ### 2. Block Complexity Upper Bound and Surjective Submatrix Invariance -/

section BlockBound

/-- Finite-sum triangle inequality for `Matrix.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_sum_le {𝕜 m n ι : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (s : Finset ι) (f : ι → Matrix m n 𝕜) :
    (∑ i ∈ s, f i).schurMultiplierNorm ≤ ∑ i ∈ s, (f i).schurMultiplierNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := schurMultiplierNorm_add_le (f a) (∑ i ∈ s, f i)
    linarith

/-- Universal lower bound on block complexity via the Schur multiplier norm:
`(A.map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm ≤ A.blockComplexity` for every finite integer
matrix `A`. -/
theorem schurMultiplierNorm_le_blockComplexity {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm ≤ A.blockComplexity := by
  obtain ⟨B, σ, hB, hA⟩ := exists_signed_sum_isBlocky_eq_blockComplexity A
  have hA_map : A.map (Int.cast : ℤ → 𝕜) =
      ∑ k : Fin A.blockComplexity, (σ k : 𝕜) • (B k).map (Int.cast : ℤ → 𝕜) := by
    conv_lhs => rw [hA]
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul]
  rw [hA_map]
  calc
    (∑ k : Fin A.blockComplexity, (σ k : 𝕜) • (B k).map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm
      ≤ ∑ k : Fin A.blockComplexity,
          ((σ k : 𝕜) • (B k).map (Int.cast : ℤ → 𝕜)).schurMultiplierNorm :=
        schurMultiplierNorm_sum_le Finset.univ _
    _ ≤ ∑ _k : Fin A.blockComplexity, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [schurMultiplierNorm_smul]
        have hσ : ‖(σ k : 𝕜)‖ = 1 := by
          rcases (hB k).2 with h | h <;> simp [h]
        have hBk : ((B k).map (Int.cast : ℤ → 𝕜)).IsBlocky :=
          (hB k).1.map Int.cast Int.cast_zero Int.cast_one
        rw [hσ, one_mul]
        exact schurMultiplierNorm_of_isBlocky_le_one hBk
    _ = A.blockComplexity := by simp

/-- Surjective row and column reindexing preserves `Matrix.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_submatrix_of_surjective {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n 𝕜) {f : m' → m} {g : n' → n}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (A.submatrix f g).schurMultiplierNorm = A.schurMultiplierNorm := by
  refine le_antisymm (schurMultiplierNorm_submatrix_le A f g) ?_
  let fInv : m → m' := Function.surjInv hf
  let gInv : n → n' := Function.surjInv hg
  have hcomp : (A.submatrix f g).submatrix fInv gInv = A := by
    ext i j
    simp [fInv, gInv, Function.surjInv_eq hf, Function.surjInv_eq hg]
  calc
    A.schurMultiplierNorm = ((A.submatrix f g).submatrix fInv gInv).schurMultiplierNorm := by
      rw [hcomp]
    _ ≤ (A.submatrix f g).schurMultiplierNorm := schurMultiplierNorm_submatrix_le _ fInv gInv

end BlockBound

/-! ### 3. Canonical Open Quantitative Idempotent Schur Multiplier Conjecture -/

section Conjecture

/-- The quantitative Idempotent Schur Multiplier Conjecture at threshold `γ : ℝ`: there exists a
uniform bound `L : ℕ` (depending only on `γ`) such that every finite `{0, 1}`-valued matrix `A`
with `(A.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ` has `A.blockComplexity ≤ L`. -/
def IdempotentSchurMultiplierConjectureAt (γ : ℝ) : Prop :=
  ∃ L : ℕ, ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (A.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ → A.blockComplexity ≤ L

/-- The global quantitative Idempotent Schur Multiplier Conjecture:
`IdempotentSchurMultiplierConjectureAt γ` holds for every `0 ≤ γ`. -/
def IdempotentSchurMultiplierConjecture : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → IdempotentSchurMultiplierConjectureAt γ

/-- Definitional unfolding of `Matrix.IdempotentSchurMultiplierConjectureAt`. -/
theorem idempotentSchurMultiplierConjectureAt_def (γ : ℝ) :
    IdempotentSchurMultiplierConjectureAt γ ↔
      ∃ L : ℕ, ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
        (∀ i j, A i j = 0 ∨ A i j = 1) →
        (A.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ → A.blockComplexity ≤ L :=
  Iff.rfl

/-- Definitional unfolding of `Matrix.IdempotentSchurMultiplierConjecture`. -/
theorem idempotentSchurMultiplierConjecture_def :
    IdempotentSchurMultiplierConjecture ↔
      ∀ γ : ℝ, 0 ≤ γ → IdempotentSchurMultiplierConjectureAt γ :=
  Iff.rfl

/-- Under standard Lean axioms, conditional extraction of a uniform block-complexity bound over
arbitrary finite index
types `[Fintype m] [Fintype n]` from `IdempotentSchurMultiplierConjectureAt γ`. -/
theorem blockComplexity_le_of_idempotentSchurMultiplierConjectureAt {γ : ℝ}
    (hconj : IdempotentSchurMultiplierConjectureAt γ) :
    ∃ L : ℕ, ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      (A.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ → A.blockComplexity ≤ L := by
  obtain ⟨L, hL⟩ := hconj
  refine ⟨L, fun {m n} _ _ _ A h01 hnorm ↦ ?_⟩
  let e₁ : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let e₂ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let A' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℤ := A.submatrix e₁ e₂
  have h01' : ∀ i j, A' i j = 0 ∨ A' i j = 1 := fun i j ↦ h01 (e₁ i) (e₂ j)
  have hnorm' : (A'.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ := by
    have hmap : A'.map (Int.cast : ℤ → ℝ) = (A.map (Int.cast : ℤ → ℝ)).submatrix e₁ e₂ := rfl
    rw [hmap, schurMultiplierNorm_submatrix_of_surjective _ e₁.surjective e₂.surjective]
    exact hnorm
  have hblock_eq : A'.blockComplexity = A.blockComplexity :=
    blockComplexity_submatrix_of_surjective A e₁.surjective e₂.surjective
  exact hblock_eq ▸ hL (Fintype.card m) (Fintype.card n) A' h01' hnorm'

/-- Under standard Lean axioms, equivalence between `IdempotentSchurMultiplierConjectureAt γ` on
`Fin m × Fin n`
and the uniform bound over arbitrary finite types in any pair of universes. -/
theorem idempotentSchurMultiplierConjectureAt_iff_forall_fintype.{u, v} (γ : ℝ) :
    IdempotentSchurMultiplierConjectureAt γ ↔
      ∃ L : ℕ, ∀ (m : Type u) (n : Type v) [Fintype m] [Fintype n] [DecidableEq n]
        (A : Matrix m n ℤ), (∀ i j, A i j = 0 ∨ A i j = 1) →
        (A.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ → A.blockComplexity ≤ L := by
  constructor
  · intro hconj
    obtain ⟨L, hL⟩ := blockComplexity_le_of_idempotentSchurMultiplierConjectureAt hconj
    exact ⟨L, fun m n _ _ _ A h01 hnorm ↦ hL A h01 hnorm⟩
  · rintro ⟨L, hL⟩
    refine ⟨L, fun m n A h01 hnorm ↦ ?_⟩
    let e₁ : ULift.{u} (Fin m) ≃ Fin m := Equiv.ulift
    let e₂ : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
    let A' : Matrix (ULift.{u} (Fin m)) (ULift.{v} (Fin n)) ℤ := A.submatrix e₁ e₂
    have h01' : ∀ i j, A' i j = 0 ∨ A' i j = 1 := fun i j ↦ h01 (e₁ i) (e₂ j)
    have hnorm' : (A'.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ γ := by
      have hmap : A'.map (Int.cast : ℤ → ℝ) = (A.map (Int.cast : ℤ → ℝ)).submatrix e₁ e₂ := rfl
      rw [hmap, schurMultiplierNorm_submatrix_of_surjective _ e₁.surjective e₂.surjective]
      exact hnorm
    have hblock_eq : A'.blockComplexity = A.blockComplexity :=
      blockComplexity_submatrix_of_surjective A e₁.surjective e₂.surjective
    exact hblock_eq ▸ hL (ULift.{u} (Fin m)) (ULift.{v} (Fin n)) A' h01' hnorm'

/-- Antitonicity of `IdempotentSchurMultiplierConjectureAt` in the norm threshold `γ`:
if `γ₁ ≤ γ₂`, then `IdempotentSchurMultiplierConjectureAt γ₂` implies
`IdempotentSchurMultiplierConjectureAt γ₁`. -/
theorem idempotentSchurMultiplierConjectureAt_mono {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (hconj : IdempotentSchurMultiplierConjectureAt γ₂) :
    IdempotentSchurMultiplierConjectureAt γ₁ := by
  obtain ⟨L, hL⟩ := hconj
  exact ⟨L, fun m n A h01 hnorm ↦ hL m n A h01 (hnorm.trans hγ)⟩

private lemma isBlocky_of_map_injective {m n R S : Type*} [Zero R] [One R] [Zero S] [One S]
    {B : Matrix m n R} (f : R → S) (hf : Function.Injective f) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hmap : (B.map f).IsBlocky) : B.IsBlocky := by
  refine IsBlocky.of_eq_zero_or_one (fun i j ↦ ?_) (fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_)
  · rcases hmap.zero_or_one i j with h0 | h1
    · exact Or.inl (hf (by simpa [hf0] using h0))
    · exact Or.inr (hf (by simpa [hf1] using h1))
  · have hc := hmap.corner (i₁ := i₁) (i₂ := i₂) (j₁ := j₁) (j₂ := j₂)
      (by simp only [map_apply, h₁₁, hf1])
      (by simp only [map_apply, h₁₂, hf1])
      (by simp only [map_apply, h₂₁, hf1])
    exact hf (by simpa only [map_apply, hf1] using hc)

/-- Unconditional base case under standard Lean axioms: for every `γ ≤ 1`,
`IdempotentSchurMultiplierConjectureAt γ` holds with `L = 1` by Livshits's theorem. -/
theorem idempotentSchurMultiplierConjectureAt_of_le_one {γ : ℝ} (hγ : γ ≤ 1) :
    IdempotentSchurMultiplierConjectureAt γ := by
  refine ⟨1, fun m n A h01 hnorm ↦ ?_⟩
  have h01_real : ∀ i j, A.map (Int.cast : ℤ → ℝ) i j = 0 ∨ A.map (Int.cast : ℤ → ℝ) i j = 1 := by
    intro i j
    rcases h01 i j with h | h <;> simp [h]
  have hblocky_real : (A.map (Int.cast : ℤ → ℝ)).IsBlocky :=
    isBlocky_of_schurMultiplierNorm_le_one h01_real (hnorm.trans hγ)
  have hblocky_int : A.IsBlocky :=
    isBlocky_of_map_injective (Int.cast : ℤ → ℝ) Int.cast_injective Int.cast_zero Int.cast_one
      hblocky_real
  exact blockComplexity_of_isBlocky_le_one hblocky_int

/-- Unconditional base case under standard Lean axioms at threshold `γ = 1`. -/
theorem idempotentSchurMultiplierConjectureAt_one :
    IdempotentSchurMultiplierConjectureAt 1 :=
  idempotentSchurMultiplierConjectureAt_of_le_one le_rfl

end Conjecture

/-! ### 4. Non-Vacuity and Sharpness `[Nontrivial]` Witnesses -/

section Witnesses

/-- Non-vacuity and separation witness on arbitrary `[Nontrivial m] [Nontrivial n]` index sets:
there exist both a nonzero `{0, 1}`-valued blocky matrix with Schur multiplier norm `1` and a
`{0, 1}`-valued non-blocky matrix with Schur multiplier norm at least `2 / Real.sqrt 3 > 1`. -/
theorem exists_contractive_isBlocky_and_noncontractive_zero_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Nontrivial m] [Nontrivial n] :
    (∃ B : Matrix m n 𝕜,
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B ≠ 0 ∧ B.IsBlocky ∧ B.schurMultiplierNorm = 1) ∧
    (∃ C : Matrix m n 𝕜,
      (∀ i j, C i j = 0 ∨ C i j = 1) ∧ ¬ C.IsBlocky ∧
        2 / Real.sqrt 3 ≤ C.schurMultiplierNorm ∧ 1 < C.schurMultiplierNorm) := by
  classical
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne m
  obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne n
  let B : Matrix m n 𝕜 := Matrix.of fun _ _ ↦ 1
  have hBne : B ≠ 0 := by
    intro h0
    have h00 : B i₁ j₁ = 0 := congrFun (congrFun h0 i₁) j₁
    simp [B] at h00
  have hB_pos : (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B ≠ 0 ∧ B.IsBlocky ∧ B.schurMultiplierNorm = 1 :=
    ⟨fun _ _ ↦ Or.inr rfl, hBne, isBlocky_of_const_one, schurMultiplierNorm_of_const_one⟩
  let C : Matrix m n 𝕜 :=
    Matrix.of fun i j ↦
      if (i = i₁ ∧ j = j₁) ∨ (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁) then 1 else 0
  have hC01 : ∀ i j, C i j = 0 ∨ C i j = 1 := fun i j ↦ by
    by_cases h : (i = i₁ ∧ j = j₁) ∨ (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁)
    · exact Or.inr (by simp [C, h])
    · exact Or.inl (by simp [C, h])
  let f : Fin 2 → m := ![i₂, i₁]
  let g : Fin 2 → n := ![j₁, j₂]
  have hC_sub : C.submatrix f g = livshitsCornerMatrix 𝕜 := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [C, f, g, hi.symm, hj.symm]
  have hC_lower : 2 / Real.sqrt 3 ≤ C.schurMultiplierNorm := by
    calc
      2 / Real.sqrt 3 ≤ (livshitsCornerMatrix 𝕜).schurMultiplierNorm :=
        two_div_sqrt_three_le_schurMultiplierNorm_livshitsCornerMatrix
      _ = (C.submatrix f g).schurMultiplierNorm := by rw [hC_sub]
      _ ≤ C.schurMultiplierNorm := schurMultiplierNorm_submatrix_le C f g
  have hC_gt_one : 1 < C.schurMultiplierNorm := by
    calc
      (1 : ℝ) < (livshitsCornerMatrix 𝕜).schurMultiplierNorm :=
        one_lt_schurMultiplierNorm_livshitsCornerMatrix
      _ = (C.submatrix f g).schurMultiplierNorm := by rw [hC_sub]
      _ ≤ C.schurMultiplierNorm := schurMultiplierNorm_submatrix_le C f g
  have hC_not_blocky : ¬ C.IsBlocky :=
    fun hC ↦ absurd ((isBlocky_iff_schurMultiplierNorm_le_one hC01).mp hC) (not_le.mpr hC_gt_one)
  exact ⟨⟨B, hB_pos⟩, ⟨C, hC01, hC_not_blocky, hC_lower, hC_gt_one⟩⟩

/-- Livshits's corner matrix over `ℤ` has block complexity `2`. -/
theorem blockComplexity_livshitsCornerMatrix_int :
    (livshitsCornerMatrix ℤ).blockComplexity = 2 := by
  rw [livshitsCornerMatrix_def]
  exact blockComplexity_corner_finTwo

/-- Sharpness witness for `livshitsCornerMatrix ℤ`: its real Schur multiplier norm lies in
`(1, 2]` while its block complexity equals `2`. -/
theorem livshitsCornerMatrix_witness_sharpness :
    ((livshitsCornerMatrix ℤ).map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ 2 ∧
    1 < ((livshitsCornerMatrix ℤ).map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ∧
    (livshitsCornerMatrix ℤ).blockComplexity = 2 := by
  have hmap : (livshitsCornerMatrix ℤ).map (Int.cast : ℤ → ℝ) = livshitsCornerMatrix ℝ :=
    livshitsCornerMatrix_map Int.cast Int.cast_zero Int.cast_one
  have hle : ((livshitsCornerMatrix ℤ).map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ 2 := by
    calc
      ((livshitsCornerMatrix ℤ).map (Int.cast : ℤ → ℝ)).schurMultiplierNorm
        ≤ (livshitsCornerMatrix ℤ).blockComplexity := schurMultiplierNorm_le_blockComplexity _
      _ = 2 := by rw [blockComplexity_livshitsCornerMatrix_int]; norm_num
  have hgt : 1 < ((livshitsCornerMatrix ℤ).map (Int.cast : ℤ → ℝ)).schurMultiplierNorm := by
    rw [hmap]
    exact one_lt_schurMultiplierNorm_livshitsCornerMatrix
  exact ⟨hle, hgt, blockComplexity_livshitsCornerMatrix_int⟩

/-- Non-tautology sharpness at threshold `γ = 2`: no bound `L ≤ 1` can witness
`IdempotentSchurMultiplierConjectureAt 2` (showing `L = 1` is tight at `γ = 1`). -/
theorem not_exists_le_one_bound_for_two :
    ¬ ∃ L ≤ 1, ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      (A.map (Int.cast : ℤ → ℝ)).schurMultiplierNorm ≤ 2 → A.blockComplexity ≤ L := by
  rintro ⟨L, hL1, hbound⟩
  have h01 : ∀ i j, livshitsCornerMatrix ℤ i j = 0 ∨ livshitsCornerMatrix ℤ i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hle2 := livshitsCornerMatrix_witness_sharpness.1
  have h2 := livshitsCornerMatrix_witness_sharpness.2.2
  have hleL := hbound 2 2 (livshitsCornerMatrix ℤ) h01 hle2
  omega

end Witnesses

end Matrix
