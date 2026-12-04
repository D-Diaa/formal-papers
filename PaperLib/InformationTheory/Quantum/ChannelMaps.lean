module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Quantum Channel Constructors, Trace-Distance Contraction, and Choi–Kraus–Stinespring Equivalence

This module extends the finite-dimensional quantum channel theory of
`PaperLib.InformationTheory.QuantumEntropy.QuantumChannels` and the quantum trace distance of
`PaperLib.InformationTheory.QuantumEntropy.Fidelity` with:

1. **Trace-distance invariance, block-diagonal, Kronecker, and contraction laws**:
   reindexing invariance (`Matrix.traceDist_submatrix_equiv`), diagonal and block-diagonal $\ell^1$
   identities (`Matrix.schattenNorm_one_diagonal`, `Matrix.traceDist_diagonal`,
   `Matrix.schattenNorm_one_sum_single_kronecker`, `Matrix.traceDist_sum_single_kronecker`,
   `Matrix.traceDist_sum_smul_single_kronecker`), Kronecker multiplicativity and tensor stability
   (`Matrix.schattenNorm_one_kronecker`, `Matrix.IsDensityMatrix.traceDist_kronecker_left`,
   `Matrix.IsDensityMatrix.traceDist_kronecker_right`), equality with the $\gamma = 1$
   hockey-stick divergence (`Matrix.IsHermitian.traceDist_eq_hockeyStickDiv_one`), and contractivity
   under quantum channels (`Matrix.IsQuantumChannel.traceDist_le`,
   `Matrix.IsQuantumChannel.traceDist_le_of_isDensityMatrix`).
2. **Canonical quantum maps and CPTP closure**:
   computational-basis dephasing (`Matrix.dephaseLinearMap`), right tensor amplification
   `ℰ ⊗ id_p` (`Matrix.amplifyRight`), Kronecker and partial-trace compatibility of
   `Matrix.idTensorMap` (`id_p ⊗ Φ`), partial-trace linear maps
   (`Matrix.partialTraceRightMap`, `Matrix.partialTraceLeftMap`), coherent classical
   copying (`Matrix.classicalCopyIsometry`, `Matrix.classicalCopyLinearMap`), quantum instruments
   (`Matrix.quantumInstrument`), and constant-state replacement channels (`Matrix.replaceChannel`).
3. **Choi–Kraus–Stinespring characterizations for `Matrix.IsQuantumChannel`**:
   lifting via `Matrix.cstarConj` to `CStarMatrix`, C⋆-algebraic complete positivity
   (`Matrix.isCompletelyPositiveMap_iff_cstar`), Choi-matrix positivity
   (`Matrix.isCompletelyPositiveMap_iff_choiMatrix_nonneg`), Kraus decompositions
   (`Matrix.isCompletelyPositiveMap_iff_exists_kraus_prod`,
   `Matrix.isQuantumChannel_iff_exists_kraus_prod`,
   `Matrix.isQuantumChannel_iff_exists_fin_kraus`), Stinespring isometric dilations
   (`Matrix.isQuantumChannel_iff_exists_stinespring`), and the four-way equivalence
   `Matrix.isQuantumChannel_tfae`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder

namespace Matrix

/-! ### Section 1: Trace-Distance Invariance, Block-Diagonal, Kronecker, and Contraction Laws -/

section TraceDistStructure

private lemma schattenNorm_one_eq_re_trace_abs {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) :
    schattenNorm 1 A = RCLike.re (CFC.abs A).trace := by
  rw [schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, CFC.abs, star_eq_conjTranspose]

section IsometryAndSubmatrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves `Matrix.traceDist`. -/
@[simp, grind =]
theorem traceDist_submatrix_equiv (e : n ≃ m) (ρ σ : Matrix m m 𝕜) :
    traceDist (ρ.submatrix e e) (σ.submatrix e e) = traceDist ρ σ := by
  let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk
      simp [show e k ≠ i from fun h ↦ hk (e.injective (by simpa using h))]
  have hsub (X : Matrix m m 𝕜) : X.submatrix e e = W * X * Wᴴ := by
    ext i j
    simp [W, Matrix.mul_apply, Matrix.one_apply]
  rw [hsub ρ, hsub σ]
  exact traceDist_conj_of_conjTranspose_mul_self hW ρ σ

end IsometryAndSubmatrix

section DiagonalAndBlocks

variable {𝕜 m n X : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype X] [DecidableEq X]

/-- The Schatten `1`-norm of a diagonal matrix equals the `ℓ¹` sum of the norms of its entries. -/
theorem schattenNorm_one_diagonal (d : m → 𝕜) :
    schattenNorm 1 (diagonal d) = ∑ i : m, ‖d i‖ := by
  let D : Matrix m m 𝕜 := diagonal fun i ↦ (‖d i‖ : 𝕜)
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦
    RCLike.ofReal_nonneg.mpr (norm_nonneg (d i))
  have hsq : (diagonal d)ᴴ * diagonal d = D * D := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, sq]
  have habs : CFC.abs (diagonal d) = D := by
    rw [CFC.abs, star_eq_conjTranspose, hsq]
    exact CFC.sqrt_mul_self D hD.nonneg
  rw [schattenNorm_one_eq_re_trace_abs, habs, trace_diagonal, map_sum]
  simp

/-- **Diagonal `ℓ¹` formula for trace distance**:
`traceDist (diagonal u) (diagonal v) = (∑ i, ‖u i - v i‖) / 2`. -/
@[simp, grind =]
theorem traceDist_diagonal (u v : m → 𝕜) :
    traceDist (diagonal u) (diagonal v) = (∑ i : m, ‖u i - v i‖) / 2 := by
  have hsub : diagonal u - diagonal v = diagonal fun i ↦ u i - v i := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [traceDist_def, hsub, schattenNorm_one_diagonal]

/-- **Real diagonal `ℓ¹` formula for trace distance**:
`traceDist (diagonal (ofReal ∘ u)) (diagonal (ofReal ∘ v)) = (∑ i, |u i - v i|) / 2`. -/
theorem traceDist_diagonal_ofReal (u v : m → ℝ) :
    traceDist (diagonal fun i ↦ (u i : 𝕜)) (diagonal fun i ↦ (v i : 𝕜)) =
      (∑ i : m, |u i - v i|) / 2 := by
  rw [traceDist_diagonal]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]

/-- **Block-diagonal Schatten `1`-norm sum formula**: for orthogonal diagonal tags
`single x x 1` on `X`, `‖∑ x, single x x 1 ⊗ₖ M x‖₁ = ∑ x, ‖M x‖₁`. -/
theorem schattenNorm_one_sum_single_kronecker (M : X → Matrix m m 𝕜) :
    schattenNorm 1 (∑ x : X, single x x (1 : 𝕜) ⊗ₖ M x) = ∑ x : X, schattenNorm 1 (M x) := by
  let S : Matrix (X × m) (X × m) 𝕜 := ∑ x : X, single x x (1 : 𝕜) ⊗ₖ M x
  let D : Matrix (X × m) (X × m) 𝕜 := ∑ x : X, single x x (1 : 𝕜) ⊗ₖ CFC.abs (M x)
  have hE_psd (x : X) : (single x x (1 : 𝕜)).PosSemidef :=
    (show (single x x (1 : 𝕜))ᴴ * single x x 1 = single x x 1 by
      rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]) ▸
      posSemidef_conjTranspose_mul_self _
  have hD_psd : D.PosSemidef :=
    posSemidef_sum Finset.univ fun x _ ↦ (hE_psd x).kronecker (posSemidef_abs (M x))
  have hmul (F G : X → Matrix m m 𝕜) :
      (∑ x : X, single x x (1 : 𝕜) ⊗ₖ F x) * (∑ y : X, single y y (1 : 𝕜) ⊗ₖ G y) =
        ∑ x : X, single x x (1 : 𝕜) ⊗ₖ (F x * G x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · rw [← mul_kronecker_mul, single_mul_single_same, mul_one]
    · intro y _ hyx
      have h0 : (single x x (1 : 𝕜) : Matrix X X 𝕜) * single y y 1 = 0 := by
        ext a b
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hxj : x = j
        · subst hxj; simp [single_apply, hyx]
        · simp [single_apply, hxj]
      rw [← mul_kronecker_mul, h0, zero_kronecker]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hS_adj : Sᴴ = ∑ x : X, single x x (1 : 𝕜) ⊗ₖ (M x)ᴴ := by
    dsimp only [S]
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [conjTranspose_kronecker, conjTranspose_single, star_one]
  have habs : CFC.abs S = D := by
    rw [CFC.abs, star_eq_conjTranspose, show Sᴴ * S = D * D by
      dsimp only [D]
      rw [hS_adj, hmul, hmul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_mul_self]]
    exact CFC.sqrt_mul_self D hD_psd.nonneg
  change schattenNorm 1 S = _
  rw [schattenNorm_one_eq_re_trace_abs, habs]
  dsimp only [D]
  rw [trace_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [trace_kronecker, trace_single_eq_same, one_mul, ← schattenNorm_one_eq_re_trace_abs]

/-- **Block-diagonal trace distance formula**:
`traceDist (∑ x, single x x 1 ⊗ₖ A x) (∑ x, single x x 1 ⊗ₖ B x) = (∑ x, ‖A x - B x‖₁) / 2`.
-/
theorem traceDist_sum_single_kronecker (A B : X → Matrix m m 𝕜) :
    traceDist (∑ x : X, single x x (1 : 𝕜) ⊗ₖ A x) (∑ x : X, single x x (1 : 𝕜) ⊗ₖ B x) =
      (∑ x : X, schattenNorm 1 (A x - B x)) / 2 := by
  have hsub : (∑ x : X, single x x (1 : 𝕜) ⊗ₖ A x) - (∑ x : X, single x x (1 : 𝕜) ⊗ₖ B x) =
      ∑ x : X, single x x (1 : 𝕜) ⊗ₖ (A x - B x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ext ij kl; simp [mul_sub]
  rw [traceDist_def, hsub, schattenNorm_one_sum_single_kronecker]

/-- **Classical–quantum weighted block-diagonal trace distance formula**: for `p : X → ℝ` with
`0 ≤ p x`, `traceDist (∑ x, (p x : 𝕜) • (single x x 1 ⊗ₖ ρ x))
(∑ x, (p x : 𝕜) • (single x x 1 ⊗ₖ σ x)) = ∑ x, p x * traceDist (ρ x) (σ x)`. -/
theorem traceDist_sum_smul_single_kronecker {p : X → ℝ} (hp : ∀ x : X, 0 ≤ p x)
    (ρ σ : X → Matrix m m 𝕜) :
    traceDist (∑ x : X, (p x : 𝕜) • (single x x (1 : 𝕜) ⊗ₖ ρ x))
        (∑ x : X, (p x : 𝕜) • (single x x (1 : 𝕜) ⊗ₖ σ x)) =
      ∑ x : X, p x * traceDist (ρ x) (σ x) := by
  have hpush (f : X → Matrix m m 𝕜) :
      (∑ x : X, (p x : 𝕜) • (single x x (1 : 𝕜) ⊗ₖ f x)) =
        ∑ x : X, single x x (1 : 𝕜) ⊗ₖ ((p x : 𝕜) • f x) :=
    Finset.sum_congr rfl fun x _ ↦ by
      ext ij kl
      simp only [Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, mul_left_comm]
  rw [hpush ρ, hpush σ, traceDist_sum_single_kronecker, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← smul_sub, schattenNorm_smul zero_lt_one, RCLike.norm_ofReal, abs_of_nonneg (hp x),
    traceDist_def]
  ring

/-- Multiplicativity of the Schatten `1`-norm under Kronecker products of square matrices. -/
theorem schattenNorm_one_kronecker (A : Matrix n n 𝕜) (B : Matrix m m 𝕜) :
    schattenNorm 1 (A ⊗ₖ B) = schattenNorm 1 A * schattenNorm 1 B := by
  let D : Matrix (n × m) (n × m) 𝕜 := CFC.abs A ⊗ₖ CFC.abs B
  have hD : D.PosSemidef := (posSemidef_abs A).kronecker (posSemidef_abs B)
  have habs : CFC.abs (A ⊗ₖ B) = D := by
    rw [CFC.abs, star_eq_conjTranspose, show (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = D * D by
      dsimp only [D]
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
        abs_mul_self, abs_mul_self]]
    exact CFC.sqrt_mul_self D hD.nonneg
  have htrA : (CFC.abs A).trace = ((RCLike.re (CFC.abs A).trace : ℝ) : 𝕜) := by
    have him := (RCLike.le_iff_re_im.mp (posSemidef_abs A).trace_nonneg).2
    exact RCLike.ext (by simp) (by simp [him.symm])
  have htrB : (CFC.abs B).trace = ((RCLike.re (CFC.abs B).trace : ℝ) : 𝕜) := by
    have him := (RCLike.le_iff_re_im.mp (posSemidef_abs B).trace_nonneg).2
    exact RCLike.ext (by simp) (by simp [him.symm])
  rw [schattenNorm_one_eq_re_trace_abs, schattenNorm_one_eq_re_trace_abs,
    schattenNorm_one_eq_re_trace_abs, habs]
  dsimp only [D]
  rw [trace_kronecker]
  conv_lhs => rw [htrA, htrB]
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Tensoring on the left with a density matrix `τ` preserves `Matrix.traceDist`. -/
theorem IsDensityMatrix.traceDist_kronecker_left {τ : Matrix n n 𝕜} (hτ : τ.IsDensityMatrix)
    (ρ σ : Matrix m m 𝕜) : traceDist (τ ⊗ₖ ρ) (τ ⊗ₖ σ) = traceDist ρ σ := by
  have hsub : τ ⊗ₖ ρ - τ ⊗ₖ σ = τ ⊗ₖ (ρ - σ) := by
    ext ij kl
    simp [mul_sub]
  rw [traceDist_def, traceDist_def, hsub, schattenNorm_one_kronecker, hτ.schattenNorm_one, one_mul]

/-- Tensoring on the right with a density matrix `τ` preserves `Matrix.traceDist`. -/
theorem IsDensityMatrix.traceDist_kronecker_right {τ : Matrix n n 𝕜} (hτ : τ.IsDensityMatrix)
    (ρ σ : Matrix m m 𝕜) : traceDist (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = traceDist ρ σ := by
  have hsub : ρ ⊗ₖ τ - σ ⊗ₖ τ = (ρ - σ) ⊗ₖ τ := by
    ext ij kl
    simp [sub_mul]
  rw [traceDist_def, traceDist_def, hsub, schattenNorm_one_kronecker, hτ.schattenNorm_one, mul_one]

end DiagonalAndBlocks

section HockeyStickContraction

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- For Hermitian matrices `ρ` and `σ` with equal real trace, `traceDist ρ σ` equals the
quantum hockey-stick divergence `hockeyStickDiv 1 ρ σ`. -/
theorem IsHermitian.traceDist_eq_hockeyStickDiv_one {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (htr : RCLike.re ρ.trace = RCLike.re σ.trace) :
    traceDist ρ σ = hockeyStickDiv 1 ρ σ := by
  set H : Matrix m m 𝕜 := ρ - σ
  have hH : H.IsHermitian := hρ.sub hσ
  set S : Matrix m m 𝕜 := hH.posSemidefPart + hH.neg.posSemidefPart
  have hS : S.PosSemidef := hH.posSemidef_posSemidefPart.add hH.neg.posSemidef_posSemidefPart
  have hH_sq : Hᴴ * H = S * S := by
    dsimp only [S]
    conv_lhs => rw [hH.eq, ← hH.posSemidefPart_sub_neg]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, hH.posSemidefPart_mul_neg, hH.neg_mul_posSemidefPart]
    abel
  have habs : CFC.abs H = S := by
    rw [CFC.abs, star_eq_conjTranspose, hH_sq]
    exact CFC.sqrt_mul_self S hS.nonneg
  have hnorm : schattenNorm 1 H =
      RCLike.re hH.posSemidefPart.trace + RCLike.re hH.neg.posSemidefPart.trace := by
    rw [schattenNorm_one_eq_re_trace_abs, habs]
    dsimp only [S]
    rw [trace_add, map_add]
  have hdiff : RCLike.re hH.posSemidefPart.trace - RCLike.re hH.neg.posSemidefPart.trace = 0 := by
    rw [← map_sub, ← trace_sub, hH.posSemidefPart_sub_neg]
    simp [H, htr]
  have hhs : hockeyStickDiv 1 ρ σ = RCLike.re hH.posSemidefPart.trace := by
    rw [hockeyStickDiv_def, RCLike.ofReal_one, one_smul]
    exact posPartTrace_eq hH
  rw [traceDist_def, hhs]
  change schattenNorm 1 H / 2 = RCLike.re hH.posSemidefPart.trace
  linarith

/-- **Trace-distance data processing inequality**: every quantum channel `Φ` contracts
`Matrix.traceDist` on Hermitian matrices of equal real trace. -/
theorem IsQuantumChannel.traceDist_le [Fintype n] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) :
    traceDist (Φ ρ) (Φ σ) ≤ traceDist ρ σ := by
  have hΦρ : (Φ ρ).IsHermitian := hΦ.isHermitian hρ
  have hΦσ : (Φ σ).IsHermitian := hΦ.isHermitian hσ
  have hΦtr : RCLike.re (Φ ρ).trace = RCLike.re (Φ σ).trace := by
    rw [hΦ.isTracePreservingMap ρ, hΦ.isTracePreservingMap σ, htr]
  rw [hΦρ.traceDist_eq_hockeyStickDiv_one hΦσ hΦtr, hρ.traceDist_eq_hockeyStickDiv_one hσ htr]
  exact hΦ.hockeyStickDiv_le 1 hρ hσ

/-- **Trace-distance contraction on density matrices**: every quantum channel `Φ` satisfies
`traceDist (Φ ρ) (Φ σ) ≤ traceDist ρ σ` for all density matrices `ρ, σ`. -/
theorem IsQuantumChannel.traceDist_le_of_isDensityMatrix [Fintype n] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    traceDist (Φ ρ) (Φ σ) ≤ traceDist ρ σ :=
  hΦ.traceDist_le hρ.isHermitian hσ.isHermitian (hρ.re_trace.trans hσ.re_trace.symm)

end HockeyStickContraction

end TraceDistStructure

/-! ### Section 2: Canonical Quantum Maps and CPTP Closure -/

section CanonicalMaps

section Dephase

/-- The **computational-basis dephasing (pinching) linear map** `X ↦ diagonal X.diag`. -/
def dephaseLinearMap (𝕜 m : Type*) [Semiring 𝕜] [DecidableEq m] :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜 where
  toFun X := diagonal X.diag
  map_add' _ _ := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' _ _ := by ext i j; by_cases h : i = j <;> simp [h]

/-- Definitional expansion of `Matrix.dephaseLinearMap`. -/
theorem dephaseLinearMap_def (𝕜 m : Type*) [Semiring 𝕜] [DecidableEq m] :
    dephaseLinearMap 𝕜 m =
      { toFun := fun X ↦ diagonal X.diag
        map_add' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h]
        map_smul' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h] } := by
  rfl

/-- Evaluation of `Matrix.dephaseLinearMap` on a matrix `X`. -/
@[simp, grind =]
theorem dephaseLinearMap_apply {𝕜 m : Type*} [Semiring 𝕜] [DecidableEq m] (X : Matrix m m 𝕜) :
    dephaseLinearMap 𝕜 m X = diagonal X.diag := by
  rfl

/-- Entrywise evaluation of `Matrix.dephaseLinearMap`. -/
theorem dephaseLinearMap_apply_entry {𝕜 m : Type*} [Semiring 𝕜] [DecidableEq m]
    (X : Matrix m m 𝕜) (i j : m) :
    dephaseLinearMap 𝕜 m X i j = if i = j then X i i else 0 :=
  diagonal_apply X.diag i j

/-- `Matrix.dephaseLinearMap` fixes diagonal matrices. -/
theorem dephaseLinearMap_diagonal {𝕜 m : Type*} [Semiring 𝕜] [DecidableEq m] (d : m → 𝕜) :
    dephaseLinearMap 𝕜 m (diagonal d) = diagonal d := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Computational-basis dephasing is trace-preserving. -/
theorem isTracePreservingMap_dephaseLinearMap {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    IsTracePreservingMap (dephaseLinearMap 𝕜 m) := fun X ↦ by
  simp [dephaseLinearMap_apply, trace]

/-- Computational-basis dephasing `dephaseLinearMap ℂ m` is a quantum channel. -/
theorem isQuantumChannel_dephaseLinearMap (m : Type*) [Fintype m] [DecidableEq m] :
    IsQuantumChannel (dephaseLinearMap ℂ m) := by
  let K : m → Matrix m m ℂ := fun r ↦ Matrix.single r r 1
  have hterm (X : Matrix m m ℂ) (i j r : m) :
      (K r * X * (K r)ᴴ) i j = if i = r ∧ j = r then X r r else 0 := by
    have h1 (k : m) : (K r * X) i k = if i = r then X r k else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single r]
      · by_cases hir : i = r
        · subst hir; simp [K]
        · simp [K, hir, Ne.symm hir]
      · intro l hl
        simp [K, hl.symm]
    rw [Matrix.mul_apply, Fintype.sum_eq_single r]
    · rw [h1 r, conjTranspose_apply]
      by_cases hir : i = r <;> by_cases hjr : j = r
      · subst hir hjr; simp [K]
      · simp [K, hir, hjr, Ne.symm hjr]
      · simp [K, hir, hjr]
      · simp [K, hir, hjr]
    · intro k hk
      rw [conjTranspose_apply]
      simp [K, hk.symm]
  have hdeph : dephaseLinearMap ℂ m = krausChannel K := by
    ext X i j
    simp only [dephaseLinearMap_apply, diagonal_apply, krausChannel_apply, Matrix.sum_apply, hterm]
    by_cases hij : i = j
    · subst hij
      rw [Fintype.sum_eq_single i]
      · simp
      · intro r hr
        simp [Ne.symm hr]
    · simp only [hij, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hir : i = r
      · subst hir; simp [Ne.symm hij]
      · simp [hir]
  have hK : ∑ r : m, (K r)ᴴ * K r = 1 := by
    have hprod (r : m) : (K r)ᴴ * K r = Matrix.single r r (1 : ℂ) := by
      dsimp only [K]
      rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]
    simp_rw [hprod]
    ext i j
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Fintype.sum_eq_single i]
      · simp
      · intro r hr
        simp [hr]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : r = i
      · subst hr; simp [hij]
      · simp [hr]
  rw [hdeph]
  exact isQuantumChannel_krausChannel hK

end Dephase

section AmplifyRight

section SemiringOps

variable {R m n : Type*} [Semiring R]

/-- Right tensor amplification `ℰ ⊗ id_p` of a linear map `ℰ : Matrix m m R →ₗ[R] Matrix n n R`
acting blockwise on the `p`-slices. -/
def amplifyRight (p : Type*) (ℰ : Matrix m m R →ₗ[R] Matrix n n R) :
    Matrix (m × p) (m × p) R →ₗ[R] Matrix (n × p) (n × p) R where
  toFun X := Matrix.of fun u v ↦ ℰ (Matrix.of fun a₁ a₂ ↦ X (a₁, u.2) (a₂, v.2)) u.1 v.1
  map_add' _ _ := by ext u v; exact congr_fun₂ (ℰ.map_add _ _) u.1 v.1
  map_smul' c _ := by ext u v; exact congr_fun₂ (ℰ.map_smul c _) u.1 v.1

/-- Definitional expansion of `Matrix.amplifyRight`. -/
theorem amplifyRight_def (p : Type*) (ℰ : Matrix m m R →ₗ[R] Matrix n n R) :
    amplifyRight p ℰ =
      { toFun := fun X ↦
          Matrix.of fun u v ↦ ℰ (Matrix.of fun a₁ a₂ ↦ X (a₁, u.2) (a₂, v.2)) u.1 v.1
        map_add' := fun _ _ ↦ by ext u v; exact congr_fun₂ (ℰ.map_add _ _) u.1 v.1
        map_smul' := fun c _ ↦ by ext u v; exact congr_fun₂ (ℰ.map_smul c _) u.1 v.1 } := by
  rfl

/-- Entrywise evaluation of `Matrix.amplifyRight`. -/
@[simp, grind =]
theorem amplifyRight_apply (p : Type*) (ℰ : Matrix m m R →ₗ[R] Matrix n n R)
    (X : Matrix (m × p) (m × p) R) (u v : n × p) :
    amplifyRight p ℰ X u v = ℰ (Matrix.of fun a₁ a₂ ↦ X (a₁, u.2) (a₂, v.2)) u.1 v.1 := by
  rfl

/-- Right tensor amplification sends the identity map to the identity map. -/
@[simp]
theorem amplifyRight_id (p : Type*) :
    amplifyRight p (LinearMap.id : Matrix m m R →ₗ[R] Matrix m m R) = LinearMap.id := by
  ext1 X
  ext ⟨a, c⟩ ⟨b, d⟩
  rfl

/-- Right tensor amplification is functorial under linear-map composition. -/
theorem amplifyRight_comp {q : Type*} (p : Type*)
    (ℱ : Matrix n n R →ₗ[R] Matrix q q R) (ℰ : Matrix m m R →ₗ[R] Matrix n n R) :
    amplifyRight p (ℱ.comp ℰ) = (amplifyRight p ℱ).comp (amplifyRight p ℰ) := by
  ext1 X
  ext ⟨a, c⟩ ⟨b, d⟩
  rfl

/-- `Tr_p ((ℰ ⊗ id_p)(X)) = ℰ (Tr_p X)` for any linear map `ℰ`. -/
@[simp, grind =]
theorem partialTraceRight_amplifyRight {p : Type*} [Fintype p]
    (ℰ : Matrix m m R →ₗ[R] Matrix n n R) (X : Matrix (m × p) (m × p) R) :
    (amplifyRight p ℰ X).partialTraceRight = ℰ X.partialTraceRight := by
  ext b₁ b₂
  rw [partialTraceRight_apply]
  have hpt : X.partialTraceRight = ∑ c : p, Matrix.of fun a₁ a₂ ↦ X (a₁, c) (a₂, c) := by
    ext a₁ a₂
    simp [partialTraceRight_apply, Matrix.sum_apply]
  rw [hpt, map_sum, Matrix.sum_apply]
  rfl

end SemiringOps

/-- Right amplification acts on Kronecker products as `(ℰ ⊗ id_p)(A ⊗ₖ B) = ℰ A ⊗ₖ B`. -/
@[simp, grind =]
theorem amplifyRight_kronecker {R m n : Type*} [CommSemiring R] (p : Type*)
    (ℰ : Matrix m m R →ₗ[R] Matrix n n R) (A : Matrix m m R) (B : Matrix p p R) :
    amplifyRight p ℰ (A ⊗ₖ B) = ℰ A ⊗ₖ B := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  rw [amplifyRight_apply]
  have hsub : (Matrix.of fun a₁ a₂ ↦ (A ⊗ₖ B) (a₁, c₁) (a₂, c₂)) = B c₁ c₂ • A := by
    ext a₁ a₂
    simp [mul_comm]
  rw [hsub, map_smul]
  simp [mul_comm]

/-- If `ℰ` is trace-preserving, tracing out `n` in `(ℰ ⊗ id_p)(X)` recovers `Tr_m X`. -/
theorem partialTraceLeft_amplifyRight {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {ℰ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hℰ : IsTracePreservingMap ℰ)
    (X : Matrix (m × p) (m × p) 𝕜) :
    (amplifyRight p ℰ X).partialTraceLeft = X.partialTraceLeft := by
  ext c₁ c₂
  rw [partialTraceLeft_apply, partialTraceLeft_apply]
  simpa only [Matrix.trace, diag_apply, amplifyRight_apply, Matrix.of_apply] using
    hℰ (Matrix.of fun a₁ a₂ ↦ X (a₁, c₁) (a₂, c₂))

/-- Right tensor amplification preserves trace-preservation. -/
theorem IsTracePreservingMap.amplifyRight {𝕜 m n : Type*} (p : Type*) [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype p] {ℰ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hℰ : IsTracePreservingMap ℰ) : IsTracePreservingMap (amplifyRight p ℰ) := fun X ↦ by
  rw [← trace_partialTraceRight, partialTraceRight_amplifyRight, hℰ, trace_partialTraceRight]

/-- Right tensor amplification preserves complete positivity. -/
theorem IsCompletelyPositiveMap.amplifyRight {𝕜 m n : Type*} (p : Type*) [RCLike 𝕜] [Finite p]
    {ℰ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hℰ : IsCompletelyPositiveMap ℰ) :
    IsCompletelyPositiveMap (Matrix.amplifyRight p ℰ) := by
  intro k X hX
  let eM : (Fin k × p) × m ≃ Fin k × (m × p) :=
    { toFun := fun ((a, c), i) ↦ (a, (i, c))
      invFun := fun (a, (i, c)) ↦ ((a, c), i)
      left_inv := fun ((_, _), _) ↦ rfl
      right_inv := fun (_, (_, _)) ↦ rfl }
  let eN : (Fin k × p) × n ≃ Fin k × (n × p) :=
    { toFun := fun ((a, c), j) ↦ (a, (j, c))
      invFun := fun (a, (j, c)) ↦ ((a, c), j)
      left_inv := fun ((_, _), _) ↦ rfl
      right_inv := fun (_, (_, _)) ↦ rfl }
  have hsub : (idTensorMap (Fin k) (Matrix.amplifyRight p ℰ) X).submatrix eN eN =
      idTensorMap (Fin k × p) ℰ (X.submatrix eM eM) := by
    ext ⟨⟨a, c⟩, j⟩ ⟨⟨b, d⟩, j'⟩
    rfl
  rw [← posSemidef_submatrix_equiv eN, hsub]
  exact hℰ.isPositiveMap_idTensorMap (Fin k × p) (hX.submatrix eM)

/-- Right tensor amplification `ℰ ⊗ id_p` of a quantum channel `ℰ` is a quantum channel. -/
theorem IsQuantumChannel.amplifyRight {m n : Type*} (p : Type*) [Fintype m] [Fintype n]
    [Fintype p] {ℰ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hℰ : IsQuantumChannel ℰ) :
    IsQuantumChannel (Matrix.amplifyRight p ℰ) :=
  ⟨hℰ.1.amplifyRight p, hℰ.2.amplifyRight p⟩

end AmplifyRight

section IdTensorMapProps

/-- Left amplification `id_p ⊗ Φ` acts on Kronecker products as
`idTensorMap p Φ (B ⊗ₖ A) = B ⊗ₖ Φ A`. -/
@[simp, grind =]
theorem idTensorMap_kronecker {𝕜 m n : Type*} [RCLike 𝕜] (p : Type*)
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) (B : Matrix p p 𝕜) (A : Matrix m m 𝕜) :
    idTensorMap p Φ (B ⊗ₖ A) = B ⊗ₖ Φ A := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  rw [idTensorMap_apply]
  have hsub : (B ⊗ₖ A).submatrix (c₁, ·) (c₂, ·) = B c₁ c₂ • A := by
    ext a₁ a₂
    simp
  rw [hsub, map_smul]
  simp

/-- If `Φ` is trace-preserving, tracing out `n` in `idTensorMap p Φ X` recovers
`X.partialTraceRight`. -/
theorem partialTraceRight_idTensorMap {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsTracePreservingMap Φ)
    (X : Matrix (p × m) (p × m) 𝕜) :
    (idTensorMap p Φ X).partialTraceRight = X.partialTraceRight := by
  ext c₁ c₂
  rw [partialTraceRight_apply, partialTraceRight_apply]
  simpa only [Matrix.trace, diag_apply, idTensorMap_apply, submatrix_apply] using
    hΦ (X.submatrix (c₁, ·) (c₂, ·))

/-- `Tr_p ((id_p ⊗ Φ)(X)) = Φ (Tr_p X)` for any linear map `Φ`. -/
@[simp, grind =]
theorem partialTraceLeft_idTensorMap {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype p]
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) (X : Matrix (p × m) (p × m) 𝕜) :
    (idTensorMap p Φ X).partialTraceLeft = Φ X.partialTraceLeft := by
  ext b₁ b₂
  rw [partialTraceLeft_apply]
  have hpt : X.partialTraceLeft = ∑ c : p, X.submatrix (c, ·) (c, ·) := by
    ext a₁ a₂
    simp [partialTraceLeft_apply, Matrix.sum_apply]
  rw [hpt, map_sum, Matrix.sum_apply]
  rfl

/-- Left tensor amplification `idTensorMap p` preserves complete positivity. -/
theorem IsCompletelyPositiveMap.idTensorMap {𝕜 m n : Type*} [RCLike 𝕜] (p : Type*) [Finite p]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsCompletelyPositiveMap Φ) :
    IsCompletelyPositiveMap (Matrix.idTensorMap p Φ) := by
  intro k X hX
  let eM : (Fin k × p) × m ≃ Fin k × (p × m) := Equiv.prodAssoc (Fin k) p m
  let eN : (Fin k × p) × n ≃ Fin k × (p × n) := Equiv.prodAssoc (Fin k) p n
  have hsub : (Matrix.idTensorMap (Fin k) (Matrix.idTensorMap p Φ) X).submatrix eN eN =
      Matrix.idTensorMap (Fin k × p) Φ (X.submatrix eM eM) := by
    ext ⟨⟨a, c⟩, j⟩ ⟨⟨b, d⟩, j'⟩
    rfl
  rw [← posSemidef_submatrix_equiv eN, hsub]
  exact hΦ.isPositiveMap_idTensorMap (Fin k × p) (hX.submatrix eM)

/-- Left tensor amplification `id_p ⊗ Φ` of a quantum channel `Φ` is a quantum channel. -/
theorem IsQuantumChannel.idTensorMap {m n : Type*} (p : Type*) [Fintype p] [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) :
    IsQuantumChannel (Matrix.idTensorMap p Φ) :=
  ⟨hΦ.1.idTensorMap p, hΦ.2.idTensorMap⟩

end IdTensorMapProps

section PartialTraceChannels

/-- Right partial trace `Tr_n : Matrix (m × n) (m × n) 𝕜 → Matrix m m 𝕜` as a `𝕜`-linear map. -/
def partialTraceRightMap (𝕜 m n : Type*) [Semiring 𝕜] [Fintype n] :
    Matrix (m × n) (m × n) 𝕜 →ₗ[𝕜] Matrix m m 𝕜 where
  toFun := partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' := partialTraceRight_smul

/-- Definitional expansion of `Matrix.partialTraceRightMap`. -/
theorem partialTraceRightMap_def (𝕜 m n : Type*) [Semiring 𝕜] [Fintype n] :
    partialTraceRightMap 𝕜 m n =
      { toFun := partialTraceRight
        map_add' := partialTraceRight_add
        map_smul' := partialTraceRight_smul } := by
  rfl

/-- Evaluation of `Matrix.partialTraceRightMap`. -/
@[simp, grind =]
theorem partialTraceRightMap_apply {𝕜 m n : Type*} [Semiring 𝕜] [Fintype n]
    (X : Matrix (m × n) (m × n) 𝕜) :
    partialTraceRightMap 𝕜 m n X = X.partialTraceRight := by
  rfl

/-- Left partial trace `Tr_m : Matrix (m × n) (m × n) 𝕜 → Matrix n n 𝕜` as a `𝕜`-linear map. -/
def partialTraceLeftMap (𝕜 m n : Type*) [Semiring 𝕜] [Fintype m] :
    Matrix (m × n) (m × n) 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun := partialTraceLeft
  map_add' := partialTraceLeft_add
  map_smul' := partialTraceLeft_smul

/-- Definitional expansion of `Matrix.partialTraceLeftMap`. -/
theorem partialTraceLeftMap_def (𝕜 m n : Type*) [Semiring 𝕜] [Fintype m] :
    partialTraceLeftMap 𝕜 m n =
      { toFun := partialTraceLeft
        map_add' := partialTraceLeft_add
        map_smul' := partialTraceLeft_smul } := by
  rfl

/-- Evaluation of `Matrix.partialTraceLeftMap`. -/
@[simp, grind =]
theorem partialTraceLeftMap_apply {𝕜 m n : Type*} [Semiring 𝕜] [Fintype m]
    (X : Matrix (m × n) (m × n) 𝕜) :
    partialTraceLeftMap 𝕜 m n X = X.partialTraceLeft := by
  rfl

/-- Right partial trace `partialTraceRightMap ℂ m E` is a quantum channel. -/
theorem isQuantumChannel_partialTraceRightMap (m E : Type*) [Fintype m] [Fintype E] :
    IsQuantumChannel (partialTraceRightMap ℂ m E) := by
  classical
  let K : E → Matrix m (m × E) ℂ :=
    fun e ↦ Matrix.of fun b p ↦ if b = p.1 ∧ e = p.2 then 1 else 0
  have hpt : partialTraceRightMap ℂ m E = krausChannel K := by
    ext X b₁ b₂
    simp only [partialTraceRightMap_apply, partialTraceRight_apply, krausChannel_apply,
      Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, K]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    symm
    rw [Fintype.sum_eq_single (b₂, e)]
    · rw [Fintype.sum_eq_single (b₁, e)]
      · simp
      · rintro ⟨a, f⟩ hne
        simp [show ¬(b₁ = a ∧ e = f) from fun h ↦ hne (Prod.ext h.1.symm h.2.symm)]
    · rintro ⟨a, f⟩ hne
      simp [show ¬(b₂ = a ∧ e = f) from fun h ↦ hne (Prod.ext h.1.symm h.2.symm)]
  have hK : ∑ e : E, (K e)ᴴ * K e = 1 := by
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, K]
    by_cases h : (a₁, e₁) = (a₂, e₂)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      rw [Matrix.one_apply_eq, Fintype.sum_eq_single e₁]
      · rw [Fintype.sum_eq_single a₁]
        · simp
        · intro b hb
          simp [hb]
      · intro e hne
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hne]
    · rw [Matrix.one_apply_ne h]
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : b = a₁ ∧ e = e₁ <;> by_cases h2 : b = a₂ ∧ e = e₂
      · exact absurd (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)) h
      · simp [h2]
      · simp [h1]
      · simp [h1]
  rw [hpt]
  exact isQuantumChannel_krausChannel hK

/-- Left partial trace `partialTraceLeftMap ℂ E n` is a quantum channel. -/
theorem isQuantumChannel_partialTraceLeftMap (E n : Type*) [Fintype E] [Fintype n] :
    IsQuantumChannel (partialTraceLeftMap ℂ E n) := by
  classical
  let W : Matrix (n × E) (E × n) ℂ := (1 : Matrix (E × n) (E × n) ℂ).submatrix Prod.swap id
  have hW : Wᴴ * W = 1 := by
    ext ⟨e₁, b₁⟩ ⟨e₂, b₂⟩
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (b₁, e₁)]
    · by_cases h : (e₁, b₁) = (e₂, b₂)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        simp
      · simp [Prod.swap, h]
    · rintro ⟨b, e⟩ hne
      simp [Prod.swap, show (e, b) ≠ (e₁, b₁) from fun h ↦
        hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
  have hcomp : partialTraceLeftMap ℂ E n =
      (partialTraceRightMap ℂ n E).comp (unitaryChannel W) := by
    ext X b₁ b₂
    have hconj (p q : n × E) : (W * X * Wᴴ) p q = X p.swap q.swap := by
      simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
        Matrix.one_apply]
      rw [Fintype.sum_eq_single q.swap]
      · rw [Fintype.sum_eq_single p.swap]
        · simp
        · rintro ⟨e, b⟩ hne
          simp [hne.symm]
      · rintro ⟨e, b⟩ hne
        simp [hne.symm]
    simp only [partialTraceLeftMap_apply, partialTraceLeft_apply, LinearMap.comp_apply,
      partialTraceRightMap_apply, partialTraceRight_apply, unitaryChannel_apply, hconj]
    rfl
  rw [hcomp]
  exact (isQuantumChannel_partialTraceRightMap n E).comp (isQuantumChannel_unitaryChannel hW)

end PartialTraceChannels

section ClassicalCopyAndInstrument

/-- The coherent classical-copying isometry `W : Matrix (c × c) c 𝕜` (`x ↦ (x, x)`). -/
def classicalCopyIsometry (𝕜 c : Type*) [Zero 𝕜] [One 𝕜] [DecidableEq c] :
    Matrix (c × c) c 𝕜 :=
  Matrix.of fun p x ↦ if p.1 = x ∧ p.2 = x then 1 else 0

/-- Definitional expansion of `Matrix.classicalCopyIsometry`. -/
theorem classicalCopyIsometry_def (𝕜 c : Type*) [Zero 𝕜] [One 𝕜] [DecidableEq c] :
    classicalCopyIsometry 𝕜 c = Matrix.of fun p x ↦ if p.1 = x ∧ p.2 = x then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.classicalCopyIsometry`. -/
@[simp, grind =]
theorem classicalCopyIsometry_apply {𝕜 c : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq c]
    (p : c × c) (x : c) :
    classicalCopyIsometry 𝕜 c p x = if p.1 = x ∧ p.2 = x then 1 else 0 := by
  rfl

/-- The coherent classical-copying matrix `classicalCopyIsometry 𝕜 c` satisfies `Wᴴ * W = 1`. -/
@[simp, grind =]
theorem conjTranspose_mul_self_classicalCopyIsometry (𝕜 c : Type*) [Semiring 𝕜] [StarRing 𝕜]
    [Fintype c] [DecidableEq c] :
    (classicalCopyIsometry 𝕜 c)ᴴ * classicalCopyIsometry 𝕜 c = 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, classicalCopyIsometry_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (x, x)]
  · by_cases hxy : x = y <;> simp [hxy]
  · rintro ⟨c₁, c₂⟩ hne
    simp [show ¬(c₁ = x ∧ c₂ = x) from fun ⟨h₁, h₂⟩ ↦ hne (Prod.ext h₁ h₂)]

/-- Coherent classical copying `X ↦ W * X * Wᴴ` induced by `classicalCopyIsometry 𝕜 c`. -/
def classicalCopyLinearMap (𝕜 c : Type*) [RCLike 𝕜] [Fintype c] [DecidableEq c] :
    Matrix c c 𝕜 →ₗ[𝕜] Matrix (c × c) (c × c) 𝕜 :=
  unitaryChannel (classicalCopyIsometry 𝕜 c)

/-- Definitional expansion of `Matrix.classicalCopyLinearMap`. -/
theorem classicalCopyLinearMap_def (𝕜 c : Type*) [RCLike 𝕜] [Fintype c] [DecidableEq c] :
    classicalCopyLinearMap 𝕜 c = unitaryChannel (classicalCopyIsometry 𝕜 c) := by
  rfl

/-- Entrywise evaluation of `Matrix.classicalCopyLinearMap`. -/
@[simp, grind =]
theorem classicalCopyLinearMap_apply {𝕜 c : Type*} [RCLike 𝕜] [Fintype c] [DecidableEq c]
    (X : Matrix c c 𝕜) (p q : c × c) :
    classicalCopyLinearMap 𝕜 c X p q = if p.1 = p.2 ∧ q.1 = q.2 then X p.1 q.1 else 0 := by
  change (classicalCopyIsometry 𝕜 c * X * (classicalCopyIsometry 𝕜 c)ᴴ) p q = _
  simp only [Matrix.mul_apply, conjTranspose_apply, classicalCopyIsometry_apply]
  rw [Fintype.sum_eq_single q.1]
  · rw [Fintype.sum_eq_single p.1]
    · by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq, eq_comm]
    · intro y hy
      simp [Ne.symm hy]
  · intro x hx
    simp [Ne.symm hx]

/-- Tracing out the right copy of `classicalCopyLinearMap 𝕜 c X` yields `diagonal X.diag`. -/
@[simp, grind =]
theorem partialTraceRight_classicalCopyLinearMap {𝕜 c : Type*} [RCLike 𝕜] [Fintype c]
    [DecidableEq c] (X : Matrix c c 𝕜) :
    (classicalCopyLinearMap 𝕜 c X).partialTraceRight = diagonal X.diag := by
  ext i j
  simp only [partialTraceRight_apply, classicalCopyLinearMap_apply, diagonal_apply, diag_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp [show ¬(i = k ∧ j = k) from fun ⟨h₁, h₂⟩ ↦ hij (h₁.trans h₂.symm)]

/-- Tracing out the left copy of `classicalCopyLinearMap 𝕜 c X` yields `diagonal X.diag`. -/
@[simp, grind =]
theorem partialTraceLeft_classicalCopyLinearMap {𝕜 c : Type*} [RCLike 𝕜] [Fintype c]
    [DecidableEq c] (X : Matrix c c 𝕜) :
    (classicalCopyLinearMap 𝕜 c X).partialTraceLeft = diagonal X.diag := by
  have h1 : (classicalCopyLinearMap 𝕜 c X).partialTraceLeft =
      ((classicalCopyLinearMap 𝕜 c X).submatrix (Equiv.prodComm c c)
        (Equiv.prodComm c c)).partialTraceRight := by
    ext; simp
  have h2 : (classicalCopyLinearMap 𝕜 c X).submatrix (Equiv.prodComm c c)
      (Equiv.prodComm c c) = classicalCopyLinearMap 𝕜 c X := by
    ext ⟨c₁, c₂⟩ ⟨d₁, d₂⟩
    by_cases h1 : c₁ = c₂ <;> by_cases h2 : d₁ = d₂ <;> simp [h1, h2, eq_comm]
  rw [h1, h2, partialTraceRight_classicalCopyLinearMap]

/-- Coherent classical copying `classicalCopyLinearMap ℂ c` is a quantum channel. -/
theorem isQuantumChannel_classicalCopyLinearMap (c : Type*) [Fintype c] [DecidableEq c] :
    IsQuantumChannel (classicalCopyLinearMap ℂ c) :=
  (classicalCopyLinearMap_def ℂ c) ▸
    isQuantumChannel_unitaryChannel (conjTranspose_mul_self_classicalCopyIsometry ℂ c)

/-- The **quantum instrument** `X ↦ ∑ c : ι, single c c 1 ⊗ₖ (N c * X * (N c)ᴴ)`. -/
def quantumInstrument {𝕜 ι m n : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Fintype ι] [Fintype m]
    [DecidableEq ι] (N : ι → Matrix n m 𝕜) :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix (ι × n) (ι × n) 𝕜 where
  toFun X := ∑ c : ι, Matrix.single c c (1 : 𝕜) ⊗ₖ (N c * X * (N c)ᴴ)
  map_add' _ _ := by
    simp only [Matrix.mul_add, Matrix.add_mul, kronecker_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, kronecker_smul, RingHom.id_apply, Finset.smul_sum]

/-- Definitional expansion of `Matrix.quantumInstrument`. -/
theorem quantumInstrument_def {𝕜 ι m n : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Fintype ι]
    [Fintype m] [DecidableEq ι] (N : ι → Matrix n m 𝕜) :
    quantumInstrument N =
      { toFun := fun X ↦ ∑ c : ι, Matrix.single c c (1 : 𝕜) ⊗ₖ (N c * X * (N c)ᴴ)
        map_add' := fun _ _ ↦ by
          simp only [Matrix.mul_add, Matrix.add_mul, kronecker_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, kronecker_smul, RingHom.id_apply,
            Finset.smul_sum] } := by
  rfl

/-- Evaluation of `Matrix.quantumInstrument`. -/
@[simp, grind =]
theorem quantumInstrument_apply {𝕜 ι m n : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Fintype ι]
    [Fintype m] [DecidableEq ι] (N : ι → Matrix n m 𝕜) (X : Matrix m m 𝕜) :
    quantumInstrument N X = ∑ c : ι, Matrix.single c c (1 : 𝕜) ⊗ₖ (N c * X * (N c)ᴴ) := by
  rfl

/-- Tracing out the classical outcome register `ι` in `quantumInstrument N X` yields
`krausChannel N X`. -/
@[grind =]
theorem partialTraceLeft_quantumInstrument {𝕜 ι m n : Type*} [RCLike 𝕜] [Fintype ι] [Fintype m]
    [DecidableEq ι] (N : ι → Matrix n m 𝕜) (X : Matrix m m 𝕜) :
    (quantumInstrument N X).partialTraceLeft = krausChannel N X := by
  rw [quantumInstrument_apply, ← partialTraceLeftMap_apply, map_sum, krausChannel_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [partialTraceLeftMap_apply, partialTraceLeft_kronecker,
    show (Matrix.single c c (1 : 𝕜)).trace = 1 by simp [Matrix.trace], one_smul]

/-- Every trace-normalized quantum instrument (`∑ c, (N c)ᴴ * N c = 1`) is a quantum channel. -/
theorem isQuantumChannel_quantumInstrument {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq ι] {N : ι → Matrix n m ℂ} (hN : ∑ c : ι, (N c)ᴴ * N c = 1) :
    IsQuantumChannel (quantumInstrument N) := by
  let L : ι → Matrix (ι × n) m ℂ :=
    fun c ↦ Matrix.of fun p a ↦ if p.1 = c then N c p.2 a else 0
  have hinst : quantumInstrument N = krausChannel L := by
    ext X ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    simp only [quantumInstrument_apply, krausChannel_apply, Matrix.sum_apply, kroneckerMap_apply,
      Matrix.single_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, L]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c <;> simp [h1, h2, eq_comm]
  have hL : ∑ c : ι, (L c)ᴴ * L c = 1 := by
    rw [← hN]
    ext a₁ a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, L]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · simp
    · intro d _ hdc
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hdc]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hinst]
  exact isQuantumChannel_krausChannel hL

/-- The **constant-state replacement channel** `X ↦ X.trace • σ` preparing a fixed matrix `σ`. -/
def replaceChannel {𝕜 m n : Type*} [Semiring 𝕜] [Fintype m] (σ : Matrix n n 𝕜) :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := X.trace • σ
  map_add' X Y := by rw [trace_add, add_smul]
  map_smul' c X := by rw [trace_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

/-- Definitional expansion of `Matrix.replaceChannel`. -/
theorem replaceChannel_def {𝕜 m n : Type*} [Semiring 𝕜] [Fintype m] (σ : Matrix n n 𝕜) :
    replaceChannel (m := m) σ =
      { toFun := fun X ↦ X.trace • σ
        map_add' := fun X Y ↦ by rw [trace_add, add_smul]
        map_smul' := fun c X ↦ by rw [trace_smul, smul_eq_mul, mul_smul, RingHom.id_apply] } := by
  rfl

/-- Evaluation of `Matrix.replaceChannel`. -/
@[simp, grind =]
theorem replaceChannel_apply {𝕜 m n : Type*} [Semiring 𝕜] [Fintype m]
    (σ : Matrix n n 𝕜) (X : Matrix m m 𝕜) :
    replaceChannel (m := m) σ X = X.trace • σ := by
  rfl

/-- Replacing any input state with a fixed density matrix `σ` is a quantum channel. -/
theorem isQuantumChannel_replaceChannel {m n : Type*} [Fintype m] [Fintype n]
    {σ : Matrix n n ℂ} (hσ : σ.IsDensityMatrix) :
    IsQuantumChannel (replaceChannel (m := m) σ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hkron : idTensorMap (Fin k) (replaceChannel (m := m) σ) X =
        X.partialTraceRight ⊗ₖ σ := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [idTensorMap_apply, replaceChannel_apply, Matrix.trace, partialTraceRight_apply,
        Finset.sum_mul]
    rw [hkron]
    exact hX.partialTraceRight.kronecker hσ.posSemidef
  · rw [replaceChannel_apply, trace_smul, hσ.trace, smul_eq_mul, mul_one]

end ClassicalCopyAndInstrument

end CanonicalMaps

/-! ### Section 3: Choi, Kraus, and Stinespring Characterizations for `Matrix.IsQuantumChannel` -/

section ChoiKrausStinespring

section CStarConj

variable {R m n : Type*} [Semiring R]

/-- Conjugate an `R`-linear map `Φ : Matrix m m R →ₗ[R] Matrix n n R` across
`CStarMatrix.ofMatrix` to a linear map `CStarMatrix m m R →ₗ[R] CStarMatrix n n R`. -/
def cstarConj (Φ : Matrix m m R →ₗ[R] Matrix n n R) :
    CStarMatrix m m R →ₗ[R] CStarMatrix n n R :=
  (CStarMatrix.ofMatrixₗ (R := R)).toLinearMap.comp
    (Φ.comp (CStarMatrix.ofMatrixₗ (R := R)).symm.toLinearMap)

/-- Definitional expansion of `Matrix.cstarConj`. -/
theorem cstarConj_def (Φ : Matrix m m R →ₗ[R] Matrix n n R) :
    cstarConj Φ = (CStarMatrix.ofMatrixₗ (R := R)).toLinearMap.comp
      (Φ.comp (CStarMatrix.ofMatrixₗ (R := R)).symm.toLinearMap) := by
  rfl

/-- Evaluation of `Matrix.cstarConj`. -/
@[simp, grind =]
theorem cstarConj_apply (Φ : Matrix m m R →ₗ[R] Matrix n n R) (M : CStarMatrix m m R) :
    cstarConj Φ M = CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm M)) := by
  rfl

end CStarConj

section KrausHelpers

private lemma blockFlatten_map_cstarConj {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)) :
    CStarMatrix.blockNonUnitalStarAlgEquiv (M.map (cstarConj Φ)) =
      CStarMatrix.ofMatrix (idTensorMap (Fin k) Φ
        (CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M))) := by
  apply CStarMatrix.ext
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩
  simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
    CStarMatrix.ofMatrix_apply, idTensorMap_apply]
  have hinner : (CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)).submatrix
      (i, ·) (j, ·) = CStarMatrix.ofMatrix.symm (M i j) := by
    ext a₁ a₂
    simp
  rw [hinner]
  rfl

private lemma kraus_entry_eq_cstar {m' n' : Type*} [Fintype m'] (A : Matrix n' m' ℂ)
    (X : Matrix m' m' ℂ) (b₁ b₂ : n') :
    (A * X * Aᴴ) b₁ b₂ =
      ((CStarMatrix.ofMatrix Aᴴ).conjTranspose * CStarMatrix.ofMatrix X *
        CStarMatrix.ofMatrix Aᴴ) b₁ b₂ := by
  simp only [Matrix.mul_apply, CStarMatrix.mul_apply, conjTranspose_apply,
    CStarMatrix.ofMatrix_apply,
    show ∀ (i : n') (j : m'), (CStarMatrix.ofMatrix Aᴴ).conjTranspose i j = A i j from
      fun i j ↦ star_star (A i j)]

private lemma trace_krausChannel {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (K : ι → Matrix n m ℂ) (X : Matrix m m ℂ) :
    (krausChannel K X).trace = ((∑ s : ι, (K s)ᴴ * K s) * X).trace := by
  rw [krausChannel_apply, trace_sum, Finset.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun s _ ↦ trace_mul_cycle (K s) X (K s)ᴴ

private lemma stinespring_conjTranspose_mul_self {ι m n : Type*} [Fintype ι] [Fintype n]
    (K : ι → Matrix n m ℂ) :
    let W : Matrix (n × ι) m ℂ := Matrix.of fun p a ↦ K p.2 p.1 a
    Wᴴ * W = ∑ s : ι, (K s)ᴴ * K s := by
  intro W
  ext a₁ a₂
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply, W]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma partialTraceRight_stinespring_conj {ι m n : Type*} [Fintype ι] [Fintype m]
    (K : ι → Matrix n m ℂ) (X : Matrix m m ℂ) :
    let W : Matrix (n × ι) m ℂ := Matrix.of fun p a ↦ K p.2 p.1 a
    (W * X * Wᴴ).partialTraceRight = krausChannel K X := by
  intro W
  ext b₁ b₂
  simp only [partialTraceRight_apply, krausChannel_apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply, W]

end KrausHelpers

section KrausAndChoiEquivalences

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **C⋆-algebraic characterization of complete positivity**: `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`
satisfies `IsCompletelyPositiveMap Φ` iff `M.map (cstarConj Φ) ≥ 0` for all `k` and `M ≥ 0` in
`CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)`. -/
theorem isCompletelyPositiveMap_iff_cstar (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)),
        0 ≤ M → 0 ≤ M.map (cstarConj Φ) := by
  constructor
  · intro hΦ k M hM
    let M' : Matrix (Fin k × m) (Fin k × m) ℂ :=
      CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)
    have hM' : M'.PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp
        ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, blockFlatten_map_cstarConj Φ k M]
    exact CStarMatrix.nonneg_iff_posSemidef.mpr (hΦ k hM')
  · intro hΦ k M' hM'
    let M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ) :=
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix M')
    have hM : 0 ≤ M :=
      (CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff (CStarMatrix.ofMatrix M')).mpr
        (CStarMatrix.nonneg_iff_posSemidef.mpr hM')
    have hpos : 0 ≤ CStarMatrix.ofMatrix (idTensorMap (Fin k) Φ M') := by
      have hflat := blockFlatten_map_cstarConj Φ k M
      have hM_eq : CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M) = M' := by
        ext p q; simp [M]
      rw [hM_eq] at hflat
      rw [← hflat, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
      exact hΦ k M hM
    have hpos' : (CStarMatrix.ofMatrix.symm
        (CStarMatrix.ofMatrix (idTensorMap (Fin k) Φ M'))).PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp hpos
    rwa [Equiv.symm_apply_apply] at hpos'

/-- **Choi's theorem** for `Matrix.IsCompletelyPositiveMap`: `Φ` is completely positive iff its
Choi matrix `CStarMatrix.choiMatrix (cstarConj Φ)` is positive in `CStarMatrix`. -/
theorem isCompletelyPositiveMap_iff_choiMatrix_nonneg [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔ 0 ≤ CStarMatrix.choiMatrix (cstarConj Φ) := by
  rw [isCompletelyPositiveMap_iff_cstar]
  exact CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg (cstarConj Φ)

end KrausAndChoiEquivalences

/-- Every finite Kraus operator-sum map `krausChannel K` is completely positive. -/
theorem isCompletelyPositiveMap_krausChannel_of_cstar {ι m n : Type*} [Fintype ι] [Fintype m]
    [Finite n] (K : ι → Matrix n m ℂ) :
    IsCompletelyPositiveMap (krausChannel K) := by
  have := Fintype.ofFinite n
  rw [isCompletelyPositiveMap_iff_cstar]
  intro k M hM
  let Kc : ι → CStarMatrix m n ℂ := fun s ↦ CStarMatrix.ofMatrix (K s)ᴴ
  have hmap : cstarConj (krausChannel K) = (CStarMatrix.krausMap Kc).toLinearMap := by
    ext N b₁ b₂
    simp only [cstarConj_apply, krausChannel_apply, CStarMatrix.toLinearMap_krausMap,
      CStarMatrix.krausLinearMap_apply, CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply,
      Matrix.sum_apply, Kc]
    exact Finset.sum_congr rfl fun s _ ↦
      kraus_entry_eq_cstar (K s) (CStarMatrix.ofMatrix.symm N) b₁ b₂
  rw [hmap]
  exact (CStarMatrix.krausMap Kc).map_cstarMatrix_nonneg M hM

section KrausStinespringTheorems

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Kraus representation theorem for completely positive maps**: `Φ` is completely positive iff
`Φ X = ∑ s : m × n, K s * X * (K s)ᴴ` for some `K : (m × n) → Matrix n m ℂ`. -/
theorem isCompletelyPositiveMap_iff_exists_kraus_prod (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔
      ∃ K : (m × n) → Matrix n m ℂ, ∀ X, Φ X = ∑ s : m × n, K s * X * (K s)ᴴ := by
  refine ⟨fun hcp ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
  · rw [isCompletelyPositiveMap_iff_cstar] at hcp
    obtain ⟨Kc, hKc⟩ :=
      (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus (cstarConj Φ)).mp hcp
    refine ⟨fun s ↦ (CStarMatrix.ofMatrix.symm (Kc s))ᴴ, fun X ↦ ?_⟩
    ext b₁ b₂
    have h1 := congr_fun₂ (hKc (CStarMatrix.ofMatrix X)) b₁ b₂
    simp only [cstarConj_apply, Equiv.symm_apply_apply, CStarMatrix.ofMatrix_apply,
      CStarMatrix.sum_apply, Matrix.sum_apply] at h1 ⊢
    refine h1.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    simpa only [conjTranspose_conjTranspose, Equiv.apply_symm_apply] using
      (kraus_entry_eq_cstar (CStarMatrix.ofMatrix.symm (Kc s))ᴴ X b₁ b₂).symm
  · have hΦ : Φ = krausChannel K := LinearMap.ext fun X ↦ (hK X).trans (krausChannel_apply K X).symm
    rw [hΦ]
    exact isCompletelyPositiveMap_krausChannel_of_cstar K

/-- A finite Kraus map `krausChannel K` is trace-preserving iff `∑ s, (K s)ᴴ * K s = 1`. -/
theorem isTracePreservingMap_krausChannel_iff_sum {ι : Type*} [Fintype ι] [DecidableEq m]
    (K : ι → Matrix n m ℂ) :
    IsTracePreservingMap (krausChannel K) ↔ ∑ s : ι, (K s)ᴴ * K s = 1 := by
  refine ⟨fun htp ↦ ?_, fun hK X ↦ by rw [trace_krausChannel, hK, Matrix.one_mul]⟩
  ext i j
  have hji := htp (Matrix.single j i (1 : ℂ))
  rw [trace_krausChannel] at hji
  have hlhs : ((∑ s : ι, (K s)ᴴ * K s) * Matrix.single j i (1 : ℂ)).trace =
      (∑ s : ι, (K s)ᴴ * K s) i j := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
      mul_zero]
    rw [Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single j]
      · simp
      · intro l hl; simp [Ne.symm hl]
    · intro k hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
  have hrhs : (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix m m ℂ) i j := by
    simp only [Matrix.trace, diag_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Fintype.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k hk; simp [Ne.symm hk]
  exact hlhs.symm.trans (hji.trans hrhs)

/-- `krausChannel K` is a quantum channel iff `∑ s, (K s)ᴴ * K s = 1`. -/
theorem isQuantumChannel_krausChannel_iff {ι : Type*} [Fintype ι] [DecidableEq m]
    (K : ι → Matrix n m ℂ) :
    IsQuantumChannel (krausChannel K) ↔ ∑ s : ι, (K s)ᴴ * K s = 1 :=
  ⟨fun h ↦ (isTracePreservingMap_krausChannel_iff_sum K).mp h.2, isQuantumChannel_krausChannel⟩

/-- **Kraus representation theorem for quantum channels** indexed by `m × n`. -/
theorem isQuantumChannel_iff_exists_kraus_prod [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQuantumChannel Φ ↔
      ∃ K : (m × n) → Matrix n m ℂ,
        ∑ s : m × n, (K s)ᴴ * K s = 1 ∧ ∀ X, Φ X = ∑ s : m × n, K s * X * (K s)ᴴ := by
  refine ⟨fun ⟨hcp, htp⟩ ↦ ?_, fun ⟨K, hK1, hK⟩ ↦ ?_⟩
  · obtain ⟨K, hK⟩ := (isCompletelyPositiveMap_iff_exists_kraus_prod Φ).mp hcp
    have hΦ : Φ = krausChannel K := LinearMap.ext fun X ↦ (hK X).trans (krausChannel_apply K X).symm
    exact ⟨K, (isTracePreservingMap_krausChannel_iff_sum K).mp (hΦ ▸ htp), hK⟩
  · have hΦ : Φ = krausChannel K := LinearMap.ext fun X ↦ (hK X).trans (krausChannel_apply K X).symm
    exact hΦ ▸ isQuantumChannel_krausChannel hK1

/-- **Finite-index Kraus characterization of quantum channels** over `Fin k` for some `k : ℕ`. -/
theorem isQuantumChannel_iff_exists_fin_kraus [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQuantumChannel Φ ↔
      ∃ (k : ℕ) (K : Fin k → Matrix n m ℂ),
        ∑ s : Fin k, (K s)ᴴ * K s = 1 ∧ ∀ X, Φ X = ∑ s : Fin k, K s * X * (K s)ᴴ := by
  rw [isQuantumChannel_iff_exists_kraus_prod]
  refine ⟨fun ⟨K, hK1, hK⟩ ↦ ?_, fun ⟨_, K, hK1, hK⟩ ↦ ?_⟩
  · let e := Fintype.equivFin (m × n)
    exact ⟨Fintype.card (m × n), fun s ↦ K (e.symm s),
      (Equiv.sum_comp e.symm fun t ↦ (K t)ᴴ * K t).trans hK1,
      fun X ↦ (hK X).trans (Equiv.sum_comp e.symm fun t ↦ K t * X * (K t)ᴴ).symm⟩
  · have hΦ : Φ = krausChannel K := LinearMap.ext fun X ↦ (hK X).trans (krausChannel_apply K X).symm
    exact (isQuantumChannel_iff_exists_kraus_prod Φ).mp (hΦ ▸ isQuantumChannel_krausChannel hK1)

/-- **Stinespring dilation theorem for quantum channels** with environment `m × n`. -/
theorem isQuantumChannel_iff_exists_stinespring [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQuantumChannel Φ ↔
      ∃ W : Matrix (n × (m × n)) m ℂ,
        Wᴴ * W = 1 ∧ ∀ X, Φ X = (W * X * Wᴴ).partialTraceRight := by
  rw [isQuantumChannel_iff_exists_kraus_prod]
  refine ⟨fun ⟨K, hK1, hK⟩ ↦ ⟨Matrix.of fun p a ↦ K p.2 p.1 a,
    (stinespring_conjTranspose_mul_self K).trans hK1, fun X ↦ (hK X).trans
      ((krausChannel_apply K X).symm.trans (partialTraceRight_stinespring_conj K X).symm)⟩,
    fun ⟨W, hW, hΦ⟩ ↦ ?_⟩
  have hcomp : Φ = (partialTraceRightMap ℂ n (m × n)).comp (unitaryChannel W) := by
    ext X i j
    exact congr_fun₂ (hΦ X) i j
  rw [← isQuantumChannel_iff_exists_kraus_prod, hcomp]
  exact (isQuantumChannel_partialTraceRightMap n (m × n)).comp
    (isQuantumChannel_unitaryChannel hW)

/-- **Four-way characterization (`List.TFAE`) of quantum channels** via CPTP, canonical Kraus sum
over `m × n`, finite Kraus sum over `Fin k`, and Stinespring isometric dilation. -/
theorem isQuantumChannel_tfae [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    List.TFAE [
      IsQuantumChannel Φ,
      ∃ K : (m × n) → Matrix n m ℂ,
        ∑ s, (K s)ᴴ * K s = 1 ∧ ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ,
      ∃ (k : ℕ) (K : Fin k → Matrix n m ℂ),
        ∑ s, (K s)ᴴ * K s = 1 ∧ ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ,
      ∃ W : Matrix (n × (m × n)) m ℂ,
        Wᴴ * W = 1 ∧ ∀ X, Φ X = (W * X * Wᴴ).partialTraceRight] := by
  tfae_have 1 ↔ 2 := isQuantumChannel_iff_exists_kraus_prod Φ
  tfae_have 1 ↔ 3 := isQuantumChannel_iff_exists_fin_kraus Φ
  tfae_have 1 ↔ 4 := isQuantumChannel_iff_exists_stinespring Φ
  tfae_finish

end KrausStinespringTheorems

end ChoiKrausStinespring

end Matrix
