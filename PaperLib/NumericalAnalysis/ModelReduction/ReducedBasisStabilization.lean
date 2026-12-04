module

public import PaperLib.NumericalAnalysis.SaddlePoint.Malkus
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

/-!
# Saddle-Point Reduced-Basis Congruence and Matrix Supremizer Stabilization

Domain-agnostic algebraic infrastructure for projection-based reduced-basis (RB) stabilization of
$2 \times 2$ saddle-point linear systems `[[A, Bᵀ], [B, 0]]` over `ℝ`:

1. **Block-diagonal saddle-point congruence and reduced nonsingularity**:
   - $2 \times 2$ saddle-point matrices (`PaperLib.ReducedBasis.saddleMatrix`) and block-diagonal
     reduced bases (`PaperLib.ReducedBasis.twoBlockBasis`) with symmetry, Schur-complement
     invertibility and unique solvability, column-injectivity and orthonormality characterizations,
     column count, and exact Galerkin congruence
     `(twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq =
     saddleMatrix (Qxᵀ * A * Qx) (Qqᵀ * B * Qx)`.
   - Positivity of reduced `Matrix.algInfSup` implies full row rank of `Qqᵀ * B * Qx` and
     invertibility of the reduced Galerkin saddle-point matrix.

2. **Algebraic exact and approximate supremizer stabilization**:
   - Exact supremizer matrix `PaperLib.ReducedBasis.exactSupremizerMatrix A B L := A⁻¹ * Bᵀ * L`,
     linear supremizer equation `A * R = Bᵀ * L`, Rayleigh quotient maximization and attainment of
     `√(q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q))`, and quadratic Gram identity
     `Rᵀ * A * R = Lᵀ * (B * A⁻¹ * Bᵀ) * L`.
   - Exact supremizer inf–sup preservation in subspace form (on `range [Y, R]` without
     column-independence on `Y` or `[Y, R]`) and reduced-matrix `Matrix.algInfSup` form (for
     full-column-rank `Qx`, `Qq` with `range (exactSupremizerMatrix A B Qq) ≤ range Qx`), yielding
     invertibility of the reduced Galerkin saddle-point system.
   - Offline approximate supremizer matrix
     `PaperLib.ReducedBasis.approxSupremizerMatrix A B_fam lam` with columnwise linear equation
     and exact specialization when `B_fam` is parameter-independent.

3. **Concrete `Fin 2` sharpness example**:
   - Explicit `Fin 2` / `Fin 1` example showing an unenriched homogeneous-constraint snapshot
     where `Qqᵀ * B * Qx = 0`, `Matrix.algInfSup = 0`, and the unstabilized Galerkin saddle-point
     matrix is singular, while supremizer enrichment restores inf–sup preservation and
     invertibility of the reduced saddle-point system.

## Main declarations

- `PaperLib.ReducedBasis.saddleMatrix`, `PaperLib.ReducedBasis.saddleMatrix_def`,
  `PaperLib.ReducedBasis.saddleMatrix_eq_stabilizedSaddleMatrix_zero`,
  `PaperLib.ReducedBasis.isSymm_saddleMatrix`, `PaperLib.ReducedBasis.isUnit_saddleMatrix`,
  `PaperLib.ReducedBasis.existsUnique_saddleMatrix_mulVec`.
- `PaperLib.ReducedBasis.twoBlockBasis`, `PaperLib.ReducedBasis.twoBlockBasis_def`,
  `PaperLib.ReducedBasis.injective_twoBlockBasis_mulVec_iff`,
  `PaperLib.ReducedBasis.twoBlockBasis_transpose_mul_self_eq_one_iff`,
  `PaperLib.ReducedBasis.twoBlockBasis_colCard`,
  `PaperLib.ReducedBasis.twoBlockBasis_galerkin_saddleMatrix`,
  `PaperLib.ReducedBasis.hasFullRowRank_of_algInfSup_pos`,
  `PaperLib.ReducedBasis.hasFullRowRank_reduced_of_algInfSup_pos`,
  `PaperLib.ReducedBasis.isUnit_twoBlockBasis_galerkin_of_algInfSup_pos`.
- `PaperLib.ReducedBasis.exactSupremizerMatrix`,
  `PaperLib.ReducedBasis.exactSupremizerMatrix_def`,
  `PaperLib.ReducedBasis.mul_exactSupremizerMatrix`,
  `PaperLib.ReducedBasis.supremizerVec_rayleigh_le`,
  `PaperLib.ReducedBasis.supremizerVec_rayleigh_eq`,
  `PaperLib.ReducedBasis.exactSupremizerMatrix_transpose_mul_mul`,
  `PaperLib.ReducedBasis.exists_mem_range_fromCols_exactSupremizerMatrix_infSup`,
  `PaperLib.ReducedBasis.algInfSup_le_reduced_of_range_exactSupremizerMatrix_le`,
  `PaperLib.ReducedBasis.isUnit_twoBlockBasis_galerkin_of_range_exactSupremizerMatrix_le`.
- `PaperLib.ReducedBasis.approxSupremizerMatrix`,
  `PaperLib.ReducedBasis.approxSupremizerMatrix_def`,
  `PaperLib.ReducedBasis.approxSupremizerMatrix_apply`,
  `PaperLib.ReducedBasis.mul_approxSupremizerMatrix`,
  `PaperLib.ReducedBasis.approxSupremizerMatrix_const_eq_exactSupremizerMatrix`.
- `PaperLib.ReducedBasis.exists_twoBlock_exactSupremizer_fin_two_witness_and_counterexample`.
-/

public section

open scoped Matrix MatrixOrder

namespace PaperLib.ReducedBasis

/-! ### Private Linear-Algebraic and Quadratic-Form Helpers -/

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (T *ᵥ x) := by
  simpa only [star_trivial] using hT.dotProduct_mulVec_nonneg x

private lemma posDef_quad_pos {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (T *ᵥ x) := by
  simpa only [star_trivial] using hT.dotProduct_mulVec_pos hx

private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℝ}
    (hT : T.PosDef) : T * T⁻¹ = 1 :=
  Matrix.mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit)

private lemma posDef_transpose_mul_mul_of_injective {n r : Type*} [Fintype n] [Fintype r]
    {A : Matrix n n ℝ} (hA : A.PosDef) {Q : Matrix n r ℝ} (hQ : Function.Injective Q.mulVec) :
    (Qᵀ * A * Q).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hQ

private lemma dotProduct_transpose_mul_mul_mulVec {m n r k : Type*} [Fintype m] [Fintype n]
    [Fintype r] [Fintype k] (P : Matrix m r ℝ) (M : Matrix m n ℝ) (Q : Matrix n k ℝ)
    (u : r → ℝ) (v : k → ℝ) :
    u ⬝ᵥ ((Pᵀ * M * Q) *ᵥ v) = (P *ᵥ u) ⬝ᵥ (M *ᵥ (Q *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec]

private lemma posSemidef_cauchy_schwarz {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (x y : n → ℝ) :
    (x ⬝ᵥ (T *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (T *ᵥ x)) * (y ⬝ᵥ (T *ᵥ y)) := by
  have hsym : Tᵀ = T := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.isHermitian.eq
  have hxy_sym : y ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ (T *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  set a : ℝ := x ⬝ᵥ (T *ᵥ x)
  set b : ℝ := x ⬝ᵥ (T *ᵥ y)
  set c : ℝ := y ⬝ᵥ (T *ᵥ y)
  have hexp : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have hnn := posSemidef_quad_nonneg hT (x + t • y)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hxy_sym] at hnn
    dsimp only [a, b, c] at *
    linarith [show t * (x ⬝ᵥ T *ᵥ y) + (t * (x ⬝ᵥ T *ᵥ y) + t * (t * (y ⬝ᵥ T *ᵥ y))) =
      2 * t * (x ⬝ᵥ T *ᵥ y) + t ^ 2 * (y ⬝ᵥ T *ᵥ y) by ring]
  by_cases hc : c = 0
  · have hb0 : b = 0 := by
      by_contra hbne
      have h2 := hexp (-(a + 1) * b⁻¹)
      rw [hc, mul_zero, add_zero, show 2 * (-(a + 1) * b⁻¹) * b = -2 * (a + 1) by
        field_simp [hbne]] at h2
      linarith [show 0 ≤ a from posSemidef_quad_nonneg hT x]
    rw [hb0, hc]; norm_num
  · have hcpos : 0 < c := lt_of_le_of_ne (posSemidef_quad_nonneg hT y) (Ne.symm hc)
    have hmul := mul_nonneg hcpos.le (hexp (-(b / c)))
    have heq : c * (a + 2 * -(b / c) * b + (-(b / c)) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp [hcpos.ne']; ring
    linarith

private lemma posSemidef_dotProduct_mulVec_le_sqrt {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (x y : n → ℝ) :
    x ⬝ᵥ (T *ᵥ y) ≤ Real.sqrt (x ⬝ᵥ (T *ᵥ x)) * Real.sqrt (y ⬝ᵥ (T *ᵥ y)) := by
  rw [← Real.sqrt_mul (posSemidef_quad_nonneg hT x)]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸
    Real.sqrt_le_sqrt (posSemidef_cauchy_schwarz hT x y))

private lemma existsUnique_mulVec_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {G : Matrix m m ℝ} (hG : IsUnit G) (rhs : m → ℝ) : ∃! v : m → ℝ, G *ᵥ v = rhs := by
  obtain ⟨u, rfl⟩ := hG
  refine ⟨(↑u⁻¹ : Matrix m m ℝ) *ᵥ rhs, ?_, fun v hv ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · rw [← hv, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

private lemma outer_quotient_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) (T : Matrix n n ℝ) (W : Matrix m m ℝ) (ν : {ν : m → ℝ // ν ≠ 0}) :
    0 ≤ sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
      (v.1 ⬝ᵥ (Cᵀ *ᵥ ν.1)) /
        (Real.sqrt (v.1 ⬝ᵥ (T *ᵥ v.1)) * Real.sqrt (ν.1 ⬝ᵥ (W *ᵥ ν.1)))) := by
  let f : {v : n → ℝ // v ≠ 0} → ℝ := fun v ↦
    (v.1 ⬝ᵥ (Cᵀ *ᵥ ν.1)) / (Real.sqrt (v.1 ⬝ᵥ (T *ᵥ v.1)) * Real.sqrt (ν.1 ⬝ᵥ (W *ᵥ ν.1)))
  change 0 ≤ sSup (Set.range f)
  by_cases hn : Nonempty {v : n → ℝ // v ≠ 0}
  · obtain ⟨⟨v₀, hv₀⟩⟩ := hn
    by_cases hbdd : BddAbove (Set.range f)
    · have hsum : f ⟨v₀, hv₀⟩ + f ⟨-v₀, neg_ne_zero.mpr hv₀⟩ = 0 := by
        simp only [f, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg, neg_div]; ring
      rcases le_total 0 (f ⟨v₀, hv₀⟩) with hpos | hneg
      · exact hpos.trans (le_csSup hbdd ⟨⟨v₀, hv₀⟩, rfl⟩)
      · exact (show 0 ≤ f ⟨-v₀, neg_ne_zero.mpr hv₀⟩ by linarith).trans
          (le_csSup hbdd ⟨⟨-v₀, neg_ne_zero.mpr hv₀⟩, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · have hemp : Set.range f = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨v, _⟩ ↦ hn ⟨v⟩
    rw [hemp, Real.sSup_empty]

private lemma bddBelow_algInfSup_outer {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) (T : Matrix n n ℝ) (W : Matrix m m ℝ) :
    BddBelow (Set.range fun ν : {ν : m → ℝ // ν ≠ 0} ↦
      sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
        (v.1 ⬝ᵥ (Cᵀ *ᵥ ν.1)) /
          (Real.sqrt (v.1 ⬝ᵥ (T *ᵥ v.1)) * Real.sqrt (ν.1 ⬝ᵥ (W *ᵥ ν.1))))) :=
  ⟨0, by rintro _ ⟨ν, rfl⟩; exact outer_quotient_nonneg C T W ν⟩

private lemma algInfSup_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) (T : Matrix n n ℝ) (W : Matrix m m ℝ) :
    0 ≤ Matrix.algInfSup C T W := by
  rw [Matrix.algInfSup_def]
  let S := Set.range fun ν : {ν : m → ℝ // ν ≠ 0} ↦
    sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
      (v.1 ⬝ᵥ (Cᵀ *ᵥ ν.1)) / (Real.sqrt (v.1 ⬝ᵥ (T *ᵥ v.1)) * Real.sqrt (ν.1 ⬝ᵥ (W *ᵥ ν.1))))
  change 0 ≤ sInf S
  by_cases hS : S.Nonempty
  · refine le_csInf hS ?_; rintro _ ⟨ν, rfl⟩; exact outer_quotient_nonneg C T W ν
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sInf_empty]

private lemma algInfSup_le_zero_of_transpose_mulVec_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {C : Matrix m n ℝ} (T : Matrix n n ℝ) (W : Matrix m m ℝ) {μ : m → ℝ} (hμ : μ ≠ 0)
    (hCμ : Cᵀ *ᵥ μ = 0) :
    Matrix.algInfSup C T W ≤ 0 := by
  rw [Matrix.algInfSup_def]
  have hsup0 : sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
      (v.1 ⬝ᵥ (Cᵀ *ᵥ μ)) /
        (Real.sqrt (v.1 ⬝ᵥ (T *ᵥ v.1)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)))) = 0 := by
    by_cases hn : Nonempty {v : n → ℝ // v ≠ 0}
    · have hconst : (fun v : {v : n → ℝ // v ≠ 0} ↦
          (v.1 ⬝ᵥ (Cᵀ *ᵥ μ)) /
            (Real.sqrt (v.1 ⬝ᵥ (T *ᵥ v.1)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)))) = fun _ ↦ 0 := by
        ext v; rw [hCμ, dotProduct_zero, zero_div]
      rw [hconst, @Set.range_const _ _ hn, csSup_singleton]
    · have hemp : (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
          (v.1 ⬝ᵥ (Cᵀ *ᵥ μ)) /
            (Real.sqrt (v.1 ⬝ᵥ (T *ᵥ v.1)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)))) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨v, _⟩ ↦ hn ⟨v⟩
      rw [hemp, Real.sSup_empty]
  exact csInf_le (bddBelow_algInfSup_outer C T W) ⟨⟨μ, hμ⟩, hsup0⟩

private lemma dotProduct_inv_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (q : m → ℝ) :
    (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q))) = q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) := by
  have hAr : A *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) = Bᵀ *ᵥ q := by
    rw [Matrix.mulVec_mulVec, posDef_mul_inv hA, Matrix.one_mulVec]
  calc (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)))
      = (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by rw [hAr, dotProduct_comm]
    _ = (q ᵥ* B) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by rw [Matrix.mulVec_transpose]
    _ = q ⬝ᵥ (B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q))) := (Matrix.dotProduct_mulVec q B _).symm
    _ = q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma algInfSup_mul_sqrt_le_sqrt_schur {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [DecidableEq n] {C : Matrix m n ℝ} {T : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) (hW : W.PosDef) (q : m → ℝ) :
    Matrix.algInfSup C T W * Real.sqrt (q ⬝ᵥ (W *ᵥ q)) ≤
      Real.sqrt (q ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ q)) := by
  classical
  have hsq : (Matrix.algInfSup C T W) ^ 2 * (q ⬝ᵥ (W *ᵥ q)) ≤ q ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ q) := by
    have hNorm := hW.posDef_invSqrt_mul_mul_invSqrt (hC.posDef_mul_inv_mul_transpose hT)
    rw [Matrix.algInfSup_sq_eq_minEigenvalue hC hT hW]
    have hsym : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq
    have hW_eq : (CFC.sqrt W *ᵥ q) ⬝ᵥ (CFC.sqrt W *ᵥ q) = q ⬝ᵥ (W *ᵥ q) := by
      calc (CFC.sqrt W *ᵥ q) ⬝ᵥ (CFC.sqrt W *ᵥ q)
          = (CFC.sqrt W *ᵥ q) ⬝ᵥ ((1 : Matrix m m ℝ) *ᵥ (CFC.sqrt W *ᵥ q)) := by
            rw [Matrix.one_mulVec]
        _ = q ⬝ᵥ (((CFC.sqrt W)ᵀ * (1 : Matrix m m ℝ) * CFC.sqrt W) *ᵥ q) :=
            (dotProduct_transpose_mul_mul_mulVec (CFC.sqrt W) (1 : Matrix m m ℝ)
              (CFC.sqrt W) q q).symm
        _ = q ⬝ᵥ (W *ᵥ q) := by
            rw [Matrix.mul_one, hsym, CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
    have hS_eq : (CFC.sqrt W *ᵥ q) ⬝ᵥ
        ((hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) *ᵥ (CFC.sqrt W *ᵥ q)) =
          q ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ q) := by
      rw [← dotProduct_transpose_mul_mul_mulVec, hsym, Matrix.mul_assoc _ _ (CFC.sqrt W),
        Matrix.mul_assoc _ hW.invSqrt, hW.invSqrt_mul_sqrt, Matrix.mul_one, ← Matrix.mul_assoc,
        hW.sqrt_mul_invSqrt, Matrix.one_mul]
    have hray := hNorm.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (CFC.sqrt W *ᵥ q)
    rwa [hW_eq, hS_eq] at hray
  rw [show Matrix.algInfSup C T W * Real.sqrt (q ⬝ᵥ (W *ᵥ q)) =
      Real.sqrt ((Matrix.algInfSup C T W) ^ 2 * (q ⬝ᵥ (W *ᵥ q))) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Matrix.algInfSup_pos hC hT hW).le]]
  exact Real.sqrt_le_sqrt hsq

/-! ### 1. Block-Diagonal Saddle-Point Congruence and Reduced Nonsingularity -/

section TwoBlockSaddle

variable {nX nQ rX rQ : Type*}

/-- Standard symmetric-form $2 \times 2$ saddle-point matrix `[[A, Bᵀ], [B, 0]]` on `nX ⊕ nQ`. -/
def saddleMatrix (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) : Matrix (nX ⊕ nQ) (nX ⊕ nQ) ℝ :=
  Matrix.fromBlocks A Bᵀ B 0

/-- Definitional unfolding of `PaperLib.ReducedBasis.saddleMatrix`. -/
theorem saddleMatrix_def (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) :
    saddleMatrix A B = Matrix.fromBlocks A Bᵀ B 0 := by rfl

@[simp, grind =] theorem saddleMatrix_apply₁₁ (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ)
    (i j : nX) : saddleMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp, grind =] theorem saddleMatrix_apply₁₂ (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ)
    (i : nX) (j : nQ) : saddleMatrix A B (Sum.inl i) (Sum.inr j) = B j i := by rfl

@[simp, grind =] theorem saddleMatrix_apply₂₁ (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ)
    (i : nQ) (j : nX) : saddleMatrix A B (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =] theorem saddleMatrix_apply₂₂ (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ)
    (i j : nQ) : saddleMatrix A B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Identification of `saddleMatrix A B` with the unstabilized (`S = 0`) specialization of
`Matrix.stabilizedSaddleMatrix`. -/
theorem saddleMatrix_eq_stabilizedSaddleMatrix_zero (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) :
    saddleMatrix A B = Matrix.stabilizedSaddleMatrix A B 0 := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_def, neg_zero]

/-- The transpose of `saddleMatrix A B` is `saddleMatrix Aᵀ B`. -/
theorem saddleMatrix_transpose (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) :
    (saddleMatrix A B)ᵀ = saddleMatrix Aᵀ B := by
  ext (i | i) (j | j) <;> rfl

/-- If the primal block `A` is symmetric, then `saddleMatrix A B` is symmetric. -/
theorem isSymm_saddleMatrix {A : Matrix nX nX ℝ} (hA : A.IsSymm) (B : Matrix nQ nX ℝ) :
    (saddleMatrix A B).IsSymm := by
  rw [Matrix.IsSymm, saddleMatrix_transpose, hA.eq]

/-- Block matrix-vector product of `saddleMatrix A B` with `Sum.elim x q`. -/
theorem saddleMatrix_mulVec_sumElim [Fintype nX] [Fintype nQ] (A : Matrix nX nX ℝ)
    (B : Matrix nQ nX ℝ) (x : nX → ℝ) (q : nQ → ℝ) :
    saddleMatrix A B *ᵥ Sum.elim x q = Sum.elim (A *ᵥ x + Bᵀ *ᵥ q) (B *ᵥ x) := by
  rw [saddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- When `A` is positive definite and `B` has full row rank, `saddleMatrix A B` is invertible via
its positive-definite Schur complement `B * A⁻¹ * Bᵀ`. -/
theorem isUnit_saddleMatrix [Fintype nX] [Fintype nQ] [DecidableEq nX] [DecidableEq nQ]
    {A : Matrix nX nX ℝ} {B : Matrix nQ nX ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) :
    IsUnit (saddleMatrix A B) := by
  rw [saddleMatrix_eq_stabilizedSaddleMatrix_zero,
    Matrix.isUnit_stabilizedSaddleMatrix_iff B 0 hA.isUnit, Matrix.stabilizedSchur_zero_right]
  exact hA.isUnit_schurComplement1 hB

/-- When `A` is positive definite and `B` has full row rank, every saddle-point linear system
`saddleMatrix A B *ᵥ v = rhs` admits a unique solution. -/
theorem existsUnique_saddleMatrix_mulVec [Fintype nX] [Fintype nQ] {A : Matrix nX nX ℝ}
    {B : Matrix nQ nX ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) (rhs : nX ⊕ nQ → ℝ) :
    ∃! v : nX ⊕ nQ → ℝ, saddleMatrix A B *ᵥ v = rhs := by
  classical exact existsUnique_mulVec_of_isUnit (isUnit_saddleMatrix hA hB) rhs

/-- Two-block reduced basis matrix `[[Qx, 0], [0, Qq]] : Matrix (nX ⊕ nQ) (rX ⊕ rQ) ℝ`. -/
def twoBlockBasis (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ) :
    Matrix (nX ⊕ nQ) (rX ⊕ rQ) ℝ :=
  Matrix.fromBlocks Qx 0 0 Qq

/-- Definitional unfolding of `PaperLib.ReducedBasis.twoBlockBasis`. -/
theorem twoBlockBasis_def (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ) :
    twoBlockBasis Qx Qq = Matrix.fromBlocks Qx 0 0 Qq := by rfl

@[simp, grind =] theorem twoBlockBasis_apply₁₁ (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ)
    (i : nX) (j : rX) : twoBlockBasis Qx Qq (Sum.inl i) (Sum.inl j) = Qx i j := by rfl

@[simp, grind =] theorem twoBlockBasis_apply₁₂ (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ)
    (i : nX) (j : rQ) : twoBlockBasis Qx Qq (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem twoBlockBasis_apply₂₁ (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ)
    (i : nQ) (j : rX) : twoBlockBasis Qx Qq (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem twoBlockBasis_apply₂₂ (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ)
    (i : nQ) (j : rQ) : twoBlockBasis Qx Qq (Sum.inr i) (Sum.inr j) = Qq i j := by rfl

/-- The transpose of `twoBlockBasis Qx Qq` is `fromBlocks Qxᵀ 0 0 Qqᵀ`. -/
theorem twoBlockBasis_transpose (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ) :
    (twoBlockBasis Qx Qq)ᵀ = Matrix.fromBlocks Qxᵀ 0 0 Qqᵀ := by
  rw [twoBlockBasis_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero]

/-- Block matrix-vector product of `twoBlockBasis Qx Qq` with `Sum.elim x q`. -/
theorem twoBlockBasis_mulVec_sumElim [Fintype rX] [Fintype rQ] (Qx : Matrix nX rX ℝ)
    (Qq : Matrix nQ rQ ℝ) (x : rX → ℝ) (q : rQ → ℝ) :
    twoBlockBasis Qx Qq *ᵥ Sum.elim x q = Sum.elim (Qx *ᵥ x) (Qq *ᵥ q) := by
  rw [twoBlockBasis_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Column-injectivity characterization: `(twoBlockBasis Qx Qq).mulVec` is injective if and only if
both `Qx.mulVec` and `Qq.mulVec` are injective. -/
@[simp, grind =]
theorem injective_twoBlockBasis_mulVec_iff [Fintype rX] [Fintype rQ] (Qx : Matrix nX rX ℝ)
    (Qq : Matrix nQ rQ ℝ) :
    Function.Injective (twoBlockBasis Qx Qq).mulVec ↔
      Function.Injective Qx.mulVec ∧ Function.Injective Qq.mulVec := by
  refine ⟨fun h ↦ ⟨fun x₁ x₂ hx ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩, fun ⟨hx, hq⟩ u v huv ↦ ?_⟩
  · have heq := h (show twoBlockBasis Qx Qq *ᵥ Sum.elim x₁ 0 =
        twoBlockBasis Qx Qq *ᵥ Sum.elim x₂ 0 by
      rw [twoBlockBasis_mulVec_sumElim, twoBlockBasis_mulVec_sumElim, hx])
    ext i; exact congrFun heq (Sum.inl i)
  · have heq := h (show twoBlockBasis Qx Qq *ᵥ Sum.elim 0 q₁ =
        twoBlockBasis Qx Qq *ᵥ Sum.elim 0 q₂ by
      rw [twoBlockBasis_mulVec_sumElim, twoBlockBasis_mulVec_sumElim, hq])
    ext j; exact congrFun heq (Sum.inr j)
  · rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr v] at huv ⊢
    rw [twoBlockBasis_mulVec_sumElim, twoBlockBasis_mulVec_sumElim] at huv
    rw [hx (funext fun i ↦ congrFun huv (Sum.inl i)), hq (funext fun j ↦ congrFun huv (Sum.inr j))]

/-- Orthonormality characterization: `(twoBlockBasis Qx Qq)ᵀ * twoBlockBasis Qx Qq = 1` if and only
if `Qxᵀ * Qx = 1` and `Qqᵀ * Qq = 1`. -/
@[simp, grind =]
theorem twoBlockBasis_transpose_mul_self_eq_one_iff [Fintype nX] [Fintype nQ] [DecidableEq rX]
    [DecidableEq rQ] (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ) :
    (twoBlockBasis Qx Qq)ᵀ * twoBlockBasis Qx Qq = 1 ↔ Qxᵀ * Qx = 1 ∧ Qqᵀ * Qq = 1 := by
  rw [twoBlockBasis_transpose, twoBlockBasis_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, true_and]

/-- Total column count of `twoBlockBasis Qx Qq`: `card (rX ⊕ rQ) = card rX + card rQ`. -/
theorem twoBlockBasis_colCard [Fintype rX] [Fintype rQ] :
    Fintype.card (rX ⊕ rQ) = Fintype.card rX + Fintype.card rQ :=
  Fintype.card_sum

/-- **Exact Two-Block Galerkin Saddle-Point Congruence**: projecting `saddleMatrix A B` onto
`twoBlockBasis Qx Qq` yields `saddleMatrix (Qxᵀ * A * Qx) (Qqᵀ * B * Qx)`. -/
theorem twoBlockBasis_galerkin_saddleMatrix [Fintype nX] [Fintype nQ]
    (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) (Qx : Matrix nX rX ℝ) (Qq : Matrix nQ rQ ℝ) :
    (twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq =
      saddleMatrix (Qxᵀ * A * Qx) (Qqᵀ * B * Qx) := by
  rw [twoBlockBasis_transpose, saddleMatrix_def, twoBlockBasis_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, saddleMatrix_def]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- If the algebraic inf–sup constant `Matrix.algInfSup C T W` is strictly positive for any primal
metric `T` and dual metric `W`, then the constraint matrix `C` has full row rank. -/
theorem hasFullRowRank_of_algInfSup_pos [Fintype nX] [Fintype nQ]
    {C : Matrix nQ nX ℝ} {T : Matrix nX nX ℝ} {W : Matrix nQ nQ ℝ}
    (hβ : 0 < Matrix.algInfSup C T W) :
    C.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro q₁ q₂ hq; by_contra hne
  linarith [algInfSup_le_zero_of_transpose_mulVec_eq_zero T W
    (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hq, sub_self])]

/-- If the reduced algebraic inf–sup constant `Matrix.algInfSup (Qqᵀ * B * Qx) T_red W_red` is
strictly positive for any reduced primal metric `T_red` and dual metric `W_red`, then the reduced
constraint matrix `Qqᵀ * B * Qx` has full row rank. -/
theorem hasFullRowRank_reduced_of_algInfSup_pos [Fintype nX] [Fintype nQ] [Fintype rX] [Fintype rQ]
    {B : Matrix nQ nX ℝ} {T_red : Matrix rX rX ℝ} {W_red : Matrix rQ rQ ℝ}
    {Qx : Matrix nX rX ℝ} {Qq : Matrix nQ rQ ℝ}
    (hβ : 0 < Matrix.algInfSup (Qqᵀ * B * Qx) T_red W_red) :
    (Qqᵀ * B * Qx).HasFullRowRank :=
  hasFullRowRank_of_algInfSup_pos hβ

/-- If `A` is positive definite, `Qx` has linearly independent columns, and the reduced algebraic
inf–sup constant `Matrix.algInfSup (Qqᵀ * B * Qx) (Qxᵀ * A * Qx) (Qqᵀ * W * Qq)` is strictly
positive, then `(twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq` is invertible. -/
theorem isUnit_twoBlockBasis_galerkin_of_algInfSup_pos [Fintype nX] [Fintype nQ] [Fintype rX]
    [Fintype rQ] [DecidableEq rX] [DecidableEq rQ]
    {A : Matrix nX nX ℝ} {B : Matrix nQ nX ℝ} {W : Matrix nQ nQ ℝ}
    {Qx : Matrix nX rX ℝ} {Qq : Matrix nQ rQ ℝ}
    (hA : A.PosDef) (hQx : Function.Injective Qx.mulVec)
    (hβ : 0 < Matrix.algInfSup (Qqᵀ * B * Qx) (Qxᵀ * A * Qx) (Qqᵀ * W * Qq)) :
    IsUnit ((twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq) := by
  rw [twoBlockBasis_galerkin_saddleMatrix]
  exact isUnit_saddleMatrix (posDef_transpose_mul_mul_of_injective hA hQx)
    (hasFullRowRank_reduced_of_algInfSup_pos hβ)

end TwoBlockSaddle

/-! ### 2. Algebraic Exact and Approximate Supremizer Stabilization -/

section Supremizer

variable {nX nQ rY rQ : Type*}

/-- Exact algebraic supremizer matrix `R = A⁻¹ * Bᵀ * L : Matrix nX rQ ℝ` solving `A * R = Bᵀ * L`
for multiplier basis columns `L : Matrix nQ rQ ℝ`. -/
noncomputable def exactSupremizerMatrix [Fintype nX] [DecidableEq nX] [Fintype nQ]
    (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) (L : Matrix nQ rQ ℝ) : Matrix nX rQ ℝ :=
  A⁻¹ * Bᵀ * L

/-- Definitional unfolding of `PaperLib.ReducedBasis.exactSupremizerMatrix`. -/
theorem exactSupremizerMatrix_def [Fintype nX] [DecidableEq nX] [Fintype nQ]
    (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) (L : Matrix nQ rQ ℝ) :
    exactSupremizerMatrix A B L = A⁻¹ * Bᵀ * L := by rfl

/-- Fundamental linear supremizer equation: when `A` is positive definite,
`A * exactSupremizerMatrix A B L = Bᵀ * L`. -/
theorem mul_exactSupremizerMatrix [Fintype nX] [DecidableEq nX] [Fintype nQ]
    {A : Matrix nX nX ℝ} (hA : A.PosDef) (B : Matrix nQ nX ℝ) (L : Matrix nQ rQ ℝ) :
    A * exactSupremizerMatrix A B L = Bᵀ * L := by
  rw [exactSupremizerMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, posDef_mul_inv hA,
    Matrix.one_mul]

/-- Rayleigh quotient upper bound for the exact supremizer vector `r = A⁻¹ *ᵥ (Bᵀ *ᵥ q)`: for
every `w : nX → ℝ`, `(w ⬝ᵥ (Bᵀ *ᵥ q)) / √(w ⬝ᵥ (A *ᵥ w)) ≤ √(q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q))`. -/
theorem supremizerVec_rayleigh_le [Fintype nX] [DecidableEq nX] [Fintype nQ]
    {A : Matrix nX nX ℝ} (hA : A.PosDef) (B : Matrix nQ nX ℝ) (q : nQ → ℝ) (w : nX → ℝ) :
    (w ⬝ᵥ (Bᵀ *ᵥ q)) / Real.sqrt (w ⬝ᵥ (A *ᵥ w)) ≤
      Real.sqrt (q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q)) := by
  by_cases hw : w = 0
  · rw [hw, zero_dotProduct, zero_div]; exact Real.sqrt_nonneg _
  set r : nX → ℝ := A⁻¹ *ᵥ (Bᵀ *ᵥ q)
  have hAr : A *ᵥ r = Bᵀ *ᵥ q := by rw [Matrix.mulVec_mulVec, posDef_mul_inv hA, Matrix.one_mulVec]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (posDef_quad_pos hA hw)), ← hAr,
    ← dotProduct_inv_schur hA B q, mul_comm (Real.sqrt _)]
  exact posSemidef_dotProduct_mulVec_le_sqrt hA.posSemidef w r

/-- Rayleigh quotient attainment: for any `q : nQ → ℝ` with `Bᵀ *ᵥ q ≠ 0`, the supremizer vector
`r = A⁻¹ *ᵥ (Bᵀ *ᵥ q)` is nonzero and attains `√(q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q))`, maximizing the
Rayleigh quotient over all `w : nX → ℝ`. -/
theorem supremizerVec_rayleigh_eq [Fintype nX] [DecidableEq nX] [Fintype nQ]
    {A : Matrix nX nX ℝ} (hA : A.PosDef) (B : Matrix nQ nX ℝ) {q : nQ → ℝ} (hq : Bᵀ *ᵥ q ≠ 0) :
    let r := A⁻¹ *ᵥ (Bᵀ *ᵥ q)
    r ≠ 0 ∧
      (r ⬝ᵥ (Bᵀ *ᵥ q)) / Real.sqrt (r ⬝ᵥ (A *ᵥ r)) =
        Real.sqrt (q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q)) ∧
      ∀ w : nX → ℝ,
        (w ⬝ᵥ (Bᵀ *ᵥ q)) / Real.sqrt (w ⬝ᵥ (A *ᵥ w)) ≤
          (r ⬝ᵥ (Bᵀ *ᵥ q)) / Real.sqrt (r ⬝ᵥ (A *ᵥ r)) := by
  intro r
  have hAr : A *ᵥ r = Bᵀ *ᵥ q := by rw [Matrix.mulVec_mulVec, posDef_mul_inv hA, Matrix.one_mulVec]
  have hr_ne : r ≠ 0 := fun hr0 ↦ hq (by rw [← hAr, hr0, Matrix.mulVec_zero])
  have hpos : 0 < r ⬝ᵥ (A *ᵥ r) := posDef_quad_pos hA hr_ne
  have hatt : (r ⬝ᵥ (Bᵀ *ᵥ q)) / Real.sqrt (r ⬝ᵥ (A *ᵥ r)) =
      Real.sqrt (q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q)) := by
    rw [← hAr, div_eq_iff (Real.sqrt_pos.mpr hpos).ne', ← dotProduct_inv_schur hA B q,
      Real.mul_self_sqrt hpos.le]
  exact ⟨hr_ne, hatt, fun w ↦ hatt.symm ▸ supremizerVec_rayleigh_le hA B q w⟩

/-- Quadratic Gram identity for `exactSupremizerMatrix`:
`(exactSupremizerMatrix A B L)ᵀ * A * exactSupremizerMatrix A B L = Lᵀ * (B * A⁻¹ * Bᵀ) * L`. -/
theorem exactSupremizerMatrix_transpose_mul_mul [Fintype nX] [DecidableEq nX] [Fintype nQ]
    {A : Matrix nX nX ℝ} (hA : A.PosDef) (B : Matrix nQ nX ℝ) (L : Matrix nQ rQ ℝ) :
    (exactSupremizerMatrix A B L)ᵀ * A * exactSupremizerMatrix A B L =
      Lᵀ * (B * A⁻¹ * Bᵀ) * L := by
  rw [Matrix.mul_assoc, mul_exactSupremizerMatrix hA, exactSupremizerMatrix_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hA.isHermitian.isSymm.eq]
  simp only [Matrix.mul_assoc]

/-- **Exact Supremizer Inf–Sup Preservation (Subspace Form)**: without any column-independence
assumptions on `Y` or `fromCols Y R`, for every nonzero multiplier `q ∈ range L.mulVecLin`, choosing
`w = R *ᵥ α ∈ range (fromCols Y R).mulVecLin` (where `R = exactSupremizerMatrix A B L` and
`L *ᵥ α = q`) yields `w ≠ 0` and
`algInfSup B A W * √(w ⬝ᵥ (A *ᵥ w)) * √(q ⬝ᵥ (W *ᵥ q)) ≤ w ⬝ᵥ (Bᵀ *ᵥ q)`. -/
theorem exists_mem_range_fromCols_exactSupremizerMatrix_infSup [Fintype nX] [DecidableEq nX]
    [Fintype nQ] [Nonempty nQ] [Fintype rY] [Fintype rQ]
    {A : Matrix nX nX ℝ} {B : Matrix nQ nX ℝ} {W : Matrix nQ nQ ℝ}
    (hA : A.PosDef) (hW : W.PosDef) (hB : B.HasFullRowRank)
    (Y : Matrix nX rY ℝ) (L : Matrix nQ rQ ℝ)
    {q : nQ → ℝ} (hq_mem : q ∈ LinearMap.range L.mulVecLin) (hq_ne : q ≠ 0) :
    ∃ w ∈ LinearMap.range (Matrix.fromCols Y (exactSupremizerMatrix A B L)).mulVecLin,
      w ≠ 0 ∧
        Matrix.algInfSup B A W * Real.sqrt (w ⬝ᵥ (A *ᵥ w)) * Real.sqrt (q ⬝ᵥ (W *ᵥ q)) ≤
          w ⬝ᵥ (Bᵀ *ᵥ q) := by
  obtain ⟨α, hα⟩ := hq_mem; change L *ᵥ α = q at hα
  let R := exactSupremizerMatrix A B L; let w : nX → ℝ := R *ᵥ α
  have hw_mem : w ∈ LinearMap.range (Matrix.fromCols Y R).mulVecLin :=
    ⟨Sum.elim 0 α, by
      change Matrix.fromCols Y R *ᵥ Sum.elim 0 α = R *ᵥ α
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add]⟩
  have hAw : A *ᵥ w = Bᵀ *ᵥ q := by
    rw [Matrix.mulVec_mulVec α A R, mul_exactSupremizerMatrix hA, ← Matrix.mulVec_mulVec α Bᵀ L, hα]
  have hw_ne : w ≠ 0 := fun hw0 ↦
    hq_ne (hB.transpose_mulVec_eq_zero_iff.mp (by rw [← hAw, hw0, Matrix.mulVec_zero]))
  have hwAw : w ⬝ᵥ (A *ᵥ w) = q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) := by
    rw [← dotProduct_transpose_mul_mul_mulVec R A R α α,
      exactSupremizerMatrix_transpose_mul_mul hA, dotProduct_transpose_mul_mul_mulVec, hα]
  refine ⟨w, hw_mem, hw_ne, ?_⟩
  calc Matrix.algInfSup B A W * Real.sqrt (w ⬝ᵥ (A *ᵥ w)) * Real.sqrt (q ⬝ᵥ (W *ᵥ q))
      = (Matrix.algInfSup B A W * Real.sqrt (q ⬝ᵥ (W *ᵥ q))) * Real.sqrt (w ⬝ᵥ (A *ᵥ w)) := by ring
    _ ≤ Real.sqrt (q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q)) * Real.sqrt (w ⬝ᵥ (A *ᵥ w)) :=
      mul_le_mul_of_nonneg_right (algInfSup_mul_sqrt_le_sqrt_schur hB hA hW q) (Real.sqrt_nonneg _)
    _ = w ⬝ᵥ (Bᵀ *ᵥ q) := by
      rw [← hwAw, Real.mul_self_sqrt (posSemidef_quad_nonneg hA.posSemidef w), hAw]

/-- **Exact Supremizer Inf–Sup Preservation (Reduced Matrix Form)**: if `Qx` and `Qq` have linearly
independent columns on a nonempty reduced multiplier index `rQ` and `range (exactSupremizerMatrix A
B Qq) ≤ range Qx`, then the reduced algebraic inf–sup constant is at least the full-order constant:
`Matrix.algInfSup B A W ≤ Matrix.algInfSup (Qqᵀ * B * Qx) (Qxᵀ * A * Qx) (Qqᵀ * W * Qq)`. -/
theorem algInfSup_le_reduced_of_range_exactSupremizerMatrix_le [Fintype nX] [DecidableEq nX]
    [Fintype nQ] [Nonempty nQ] {rX : Type*} [Fintype rX] [Fintype rQ] [Nonempty rQ]
    {A : Matrix nX nX ℝ} {B : Matrix nQ nX ℝ} {W : Matrix nQ nQ ℝ}
    {Qx : Matrix nX rX ℝ} {Qq : Matrix nQ rQ ℝ}
    (hA : A.PosDef) (hW : W.PosDef) (hB : B.HasFullRowRank)
    (hQx : Function.Injective Qx.mulVec) (hQq : Function.Injective Qq.mulVec)
    (hrange : LinearMap.range (exactSupremizerMatrix A B Qq).mulVecLin ≤
      LinearMap.range Qx.mulVecLin) :
    Matrix.algInfSup B A W ≤
      Matrix.algInfSup (Qqᵀ * B * Qx) (Qxᵀ * A * Qx) (Qqᵀ * W * Qq) := by
  refine Matrix.le_algInfSup_of_forall_exists
    (posDef_transpose_mul_mul_of_injective hA hQx)
    (posDef_transpose_mul_mul_of_injective hW hQq) fun α hα ↦ ?_
  set q : nQ → ℝ := Qq *ᵥ α
  have hq_ne : q ≠ 0 := fun hq0 ↦ hα (hQq (by simpa only [Matrix.mulVec_zero] using hq0))
  let r : nX → ℝ := exactSupremizerMatrix A B Qq *ᵥ α
  obtain ⟨ξ, hξ⟩ := hrange ⟨α, rfl⟩; change Qx *ᵥ ξ = r at hξ
  have hAr : A *ᵥ r = Bᵀ *ᵥ q := by
    rw [Matrix.mulVec_mulVec α A _, mul_exactSupremizerMatrix hA, ← Matrix.mulVec_mulVec α Bᵀ Qq]
  have hr_ne : r ≠ 0 := fun hr0 ↦
    hq_ne (hB.transpose_mulVec_eq_zero_iff.mp (by rw [← hAr, hr0, Matrix.mulVec_zero]))
  refine ⟨ξ, fun hξ0 ↦ hr_ne (by rw [← hξ, hξ0, Matrix.mulVec_zero]), ?_⟩
  have hquadA : ξ ⬝ᵥ ((Qxᵀ * A * Qx) *ᵥ ξ) = q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) := by
    rw [dotProduct_transpose_mul_mul_mulVec, hξ,
      ← dotProduct_transpose_mul_mul_mulVec (exactSupremizerMatrix A B Qq) A,
      exactSupremizerMatrix_transpose_mul_mul hA, dotProduct_transpose_mul_mul_mulVec]
  have hbilin : ξ ⬝ᵥ ((Qqᵀ * B * Qx)ᵀ *ᵥ α) = q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) := by
    rw [show (Qqᵀ * B * Qx)ᵀ = Qxᵀ * Bᵀ * Qq by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      dotProduct_transpose_mul_mul_mulVec, hξ, ← hAr, ← hquadA,
      dotProduct_transpose_mul_mul_mulVec, hξ]
  rw [hquadA, dotProduct_transpose_mul_mul_mulVec Qq W Qq α α, hbilin]
  set S := q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q)
  calc Matrix.algInfSup B A W * Real.sqrt S * Real.sqrt (q ⬝ᵥ (W *ᵥ q))
      = (Matrix.algInfSup B A W * Real.sqrt (q ⬝ᵥ (W *ᵥ q))) * Real.sqrt S := by ring
    _ ≤ Real.sqrt S * Real.sqrt S := mul_le_mul_of_nonneg_right
        (algInfSup_mul_sqrt_le_sqrt_schur hB hA hW q) (Real.sqrt_nonneg _)
    _ = S := Real.mul_self_sqrt
        (posSemidef_quad_nonneg (hB.posDef_mul_inv_mul_transpose hA).posSemidef q)

/-- Exact supremizer enrichment guarantees invertibility of the reduced Galerkin saddle-point
matrix `(twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq` whenever `rQ` is nonempty
(and also trivially when `rQ` is empty). -/
theorem isUnit_twoBlockBasis_galerkin_of_range_exactSupremizerMatrix_le [Fintype nX]
    [DecidableEq nX] [Fintype nQ] [Nonempty nQ] {rX : Type*} [Fintype rX] [Fintype rQ]
    [DecidableEq rX] [DecidableEq rQ]
    {A : Matrix nX nX ℝ} {B : Matrix nQ nX ℝ} {Qx : Matrix nX rX ℝ} {Qq : Matrix nQ rQ ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank)
    (hQx : Function.Injective Qx.mulVec) (hQq : Function.Injective Qq.mulVec)
    (hrange : LinearMap.range (exactSupremizerMatrix A B Qq).mulVecLin ≤
      LinearMap.range Qx.mulVecLin) :
    IsUnit ((twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq) := by
  by_cases hrQ : Nonempty rQ
  · classical
    have hpos :
        0 < Matrix.algInfSup (Qqᵀ * B * Qx) (Qxᵀ * A * Qx) (Qqᵀ * (1 : Matrix nQ nQ ℝ) * Qq) :=
      lt_of_lt_of_le (Matrix.algInfSup_pos hB hA Matrix.PosDef.one)
        (algInfSup_le_reduced_of_range_exactSupremizerMatrix_le hA Matrix.PosDef.one hB hQx hQq
          hrange)
    exact isUnit_twoBlockBasis_galerkin_of_algInfSup_pos hA hQx hpos
  · rw [twoBlockBasis_galerkin_saddleMatrix]
    have hfull : (Qqᵀ * B * Qx).HasFullRowRank := by
      rw [Matrix.hasFullRowRank_def]
      exact fun y ↦ ⟨0, by ext j; exact False.elim (hrQ ⟨j⟩)⟩
    exact isUnit_saddleMatrix (posDef_transpose_mul_mul_of_injective hA hQx) hfull

/-- Offline approximate supremizer matrix associated with a parameter-indexed family of constraint
matrices `B_fam : rQ → Matrix nQ nX ℝ` and multiplier snapshots `lam : rQ → (nQ → ℝ)`, whose `j`-th
column is `A⁻¹ *ᵥ ((B_fam j)ᵀ *ᵥ lam j)`. -/
noncomputable def approxSupremizerMatrix [Fintype nX] [DecidableEq nX] [Fintype nQ]
    (A : Matrix nX nX ℝ) (B_fam : rQ → Matrix nQ nX ℝ) (lam : rQ → nQ → ℝ) : Matrix nX rQ ℝ :=
  Matrix.of fun i j ↦ (A⁻¹ *ᵥ ((B_fam j)ᵀ *ᵥ lam j)) i

/-- Definitional unfolding of `PaperLib.ReducedBasis.approxSupremizerMatrix`. -/
theorem approxSupremizerMatrix_def [Fintype nX] [DecidableEq nX] [Fintype nQ]
    (A : Matrix nX nX ℝ) (B_fam : rQ → Matrix nQ nX ℝ) (lam : rQ → nQ → ℝ) :
    approxSupremizerMatrix A B_fam lam =
      Matrix.of fun i j ↦ (A⁻¹ *ᵥ ((B_fam j)ᵀ *ᵥ lam j)) i := by rfl

@[simp, grind =]
theorem approxSupremizerMatrix_apply [Fintype nX] [DecidableEq nX] [Fintype nQ]
    (A : Matrix nX nX ℝ) (B_fam : rQ → Matrix nQ nX ℝ) (lam : rQ → nQ → ℝ) (i : nX) (j : rQ) :
    approxSupremizerMatrix A B_fam lam i j = (A⁻¹ *ᵥ ((B_fam j)ᵀ *ᵥ lam j)) i := by rfl

/-- Columnwise linear equation satisfied by the approximate supremizer matrix: when `A` is positive
definite, `A * approxSupremizerMatrix A B_fam lam` has `j`-th column `(B_fam j)ᵀ *ᵥ lam j`. -/
theorem mul_approxSupremizerMatrix [Fintype nX] [DecidableEq nX] [Fintype nQ]
    {A : Matrix nX nX ℝ} (hA : A.PosDef) (B_fam : rQ → Matrix nQ nX ℝ) (lam : rQ → nQ → ℝ) :
    A * approxSupremizerMatrix A B_fam lam = Matrix.of fun i j ↦ ((B_fam j)ᵀ *ᵥ lam j) i := by
  ext i j
  have hcol : (A * approxSupremizerMatrix A B_fam lam) i j =
      (A *ᵥ (A⁻¹ *ᵥ ((B_fam j)ᵀ *ᵥ lam j))) i := by
    simp only [Matrix.mul_apply, approxSupremizerMatrix_apply, Matrix.mulVec, dotProduct]
  rw [hcol, Matrix.mulVec_mulVec, posDef_mul_inv hA, Matrix.one_mulVec, Matrix.of_apply]

/-- When the constraint family is parameter-independent (`∀ j, B_fam j = B`), the offline
approximate supremizer matrix coincides identically with the exact supremizer matrix
`exactSupremizerMatrix A B (Matrix.of fun k j ↦ lam j k)`. -/
theorem approxSupremizerMatrix_const_eq_exactSupremizerMatrix [Fintype nX] [DecidableEq nX]
    [Fintype nQ] (A : Matrix nX nX ℝ) (B : Matrix nQ nX ℝ) (B_fam : rQ → Matrix nQ nX ℝ)
    (lam : rQ → nQ → ℝ) (hB_const : ∀ j, B_fam j = B) :
    approxSupremizerMatrix A B_fam lam =
      exactSupremizerMatrix A B (Matrix.of fun k j ↦ lam j k) := by
  ext i j
  rw [approxSupremizerMatrix_apply, hB_const j, exactSupremizerMatrix_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]

end Supremizer

/-! ### 3. Concrete `Fin 2` Sharpness Example -/

section Witnesses

/-- **Concrete `Fin 2` Saddle-Point Supremizer Sharpness Example**:
for `A = I₂`, `B = [1, 0]`, `W = I₁`, unenriched primal snapshot `Qx = [0, 1]ᵀ` (which satisfies
`B *ᵥ Qx.col 0 = 0`), and multiplier basis `Qq = [1]`:
1. The unenriched Galerkin reduced coupling vanishes (`Qqᵀ * B * Qx = 0`), the reduced algebraic
   inf–sup constant collapses to `0`, and `(twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B *
   twoBlockBasis Qx Qq` is singular (`¬ IsUnit`);
2. Enriching `Qx` with `R = exactSupremizerMatrix A B Qq = [1, 0]ᵀ` to `Qx_enr = fromCols Qx R`
   restores `Matrix.algInfSup B A W ≤ Matrix.algInfSup (Qqᵀ * B * Qx_enr) ...` and renders the
   supremizer-enriched Galerkin saddle-point matrix invertible (`IsUnit`). -/
theorem exists_twoBlock_exactSupremizer_fin_two_witness_and_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (B : Matrix (Fin 1) (Fin 2) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ)
      (Qx : Matrix (Fin 2) (Fin 1) ℝ)
      (Qq : Matrix (Fin 1) (Fin 1) ℝ),
      A.PosDef ∧ B.HasFullRowRank ∧ W.PosDef ∧
      Function.Injective Qx.mulVec ∧ Function.Injective Qq.mulVec ∧
      Qqᵀ * B * Qx = 0 ∧
      Matrix.algInfSup (Qqᵀ * B * Qx) (Qxᵀ * A * Qx) (Qqᵀ * W * Qq) = 0 ∧
      ¬ IsUnit ((twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq) ∧
      let Qx_enr := Matrix.fromCols Qx (exactSupremizerMatrix A B Qq)
      Function.Injective Qx_enr.mulVec ∧
      Matrix.algInfSup B A W ≤
        Matrix.algInfSup (Qqᵀ * B * Qx_enr) (Qx_enrᵀ * A * Qx_enr) (Qqᵀ * W * Qq) ∧
      IsUnit ((twoBlockBasis Qx_enr Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx_enr Qq) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Qx : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let Qq : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : A.PosDef := Matrix.PosDef.one
  have hW : W.PosDef := Matrix.PosDef.one
  have hB : B.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
    ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
    simp [B, Matrix.mulVec, dotProduct]
  have hQx : Function.Injective Qx.mulVec := fun x y hxy ↦ by
    ext j; have hj : j = 0 := Fin.eq_zero j; subst hj
    simpa [Qx, Matrix.mulVec, dotProduct] using congrFun hxy 1
  have hQq : Function.Injective Qq.mulVec := fun x y hxy ↦ by
    ext j; have hj : j = 0 := Fin.eq_zero j; subst hj
    simpa [Qq] using congrFun hxy 0
  have hBred0 : Qqᵀ * B * Qx = 0 := by
    ext i j; have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi hj
    simp [Qq, B, Qx, Matrix.mul_apply]
  have hinf0 : Matrix.algInfSup (Qqᵀ * B * Qx) (Qxᵀ * A * Qx) (Qqᵀ * W * Qq) = 0 := by
    refine le_antisymm
      (algInfSup_le_zero_of_transpose_mulVec_eq_zero _ _
        (show (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 from fun h0 ↦ zero_ne_one (congrFun h0 0).symm) ?_)
      (algInfSup_nonneg _ _ _)
    rw [hBred0, Matrix.transpose_zero, Matrix.zero_mulVec]
  have hnot_unit :
      ¬ IsUnit ((twoBlockBasis Qx Qq)ᵀ * saddleMatrix A B * twoBlockBasis Qx Qq) := by
    rw [twoBlockBasis_galerkin_saddleMatrix, hBred0, saddleMatrix_def, Matrix.transpose_zero]
    intro hu; obtain ⟨u, heq⟩ := hu
    let T2 := Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ
    let z : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 0 (fun _ ↦ 1)
    have hz0 : (u : T2) *ᵥ z = 0 := by rw [heq, Matrix.fromBlocks_mulVec]; simp [z]
    have hz_eq : z = 0 := by
      calc z = ((↑u⁻¹ : T2) * (u : T2)) *ᵥ z := by rw [Units.inv_mul, Matrix.one_mulVec]
        _ = (↑u⁻¹ : T2) *ᵥ ((u : T2) *ᵥ z) := (Matrix.mulVec_mulVec z (↑u⁻¹ : T2) (u : T2)).symm
        _ = 0 := by rw [hz0, Matrix.mulVec_zero]
    exact zero_ne_one (congrFun hz_eq (Sum.inr 0)).symm
  let Qx_enr := Matrix.fromCols Qx (exactSupremizerMatrix A B Qq)
  have hR_eq : exactSupremizerMatrix A B Qq =
      Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> (have hj : j = 0 := Fin.eq_zero j; subst hj) <;>
      simp [exactSupremizerMatrix_def, A, B, Qq, Matrix.mul_apply]
  have hQx_enr : Function.Injective Qx_enr.mulVec := fun x y hxy ↦ by
    ext (j | j) <;> (have hj : j = 0 := Fin.eq_zero j; subst hj)
    · have h1 := congrFun hxy 1
      simpa [Qx_enr, hR_eq, Qx, Matrix.fromCols, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using h1
    · have h0 := congrFun hxy 0
      simpa [Qx_enr, hR_eq, Qx, Matrix.fromCols, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using h0
  have hrange : LinearMap.range (exactSupremizerMatrix A B Qq).mulVecLin ≤
      LinearMap.range Qx_enr.mulVecLin := by
    rintro _ ⟨α, rfl⟩
    refine ⟨Sum.elim 0 α, ?_⟩
    change Matrix.fromCols Qx (exactSupremizerMatrix A B Qq) *ᵥ Sum.elim 0 α =
      exactSupremizerMatrix A B Qq *ᵥ α
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add]
  exact ⟨A, B, W, Qx, Qq, hA, hB, hW, hQx, hQq, hBred0, hinf0, hnot_unit, hQx_enr,
    algInfSup_le_reduced_of_range_exactSupremizerMatrix_le hA hW hB hQx_enr hQq hrange,
    isUnit_twoBlockBasis_galerkin_of_range_exactSupremizerMatrix_le hA hB hQx_enr hQq hrange⟩

end Witnesses

end PaperLib.ReducedBasis
