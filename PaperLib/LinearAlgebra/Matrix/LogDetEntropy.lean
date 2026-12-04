module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Extended-Real Log-Determinants, Block Toeplitz Kernels, and Log-Determinant Entropy

This module develops the finite-dimensional linear-algebraic and matrix-analytic entropy toolkit
over $\mathbb{C}$:
1. Normalized traces, complex unit-ball volumes $v(d) = \pi^d / d!$, Stiefel orthonormal-frame sets
   $\mathrm{U}(k, n)$, full-column-rank sets $\mathrm{GL}(k, n)$, and closed/open matrix contraction
   balls $\Xi(k, n)$ and $\Xi^\circ(k, n)$.
2. Extended-real matrix log-determinants $\mathrm{ldet}(Q) \in [-\infty, +\infty)$ with
   unconditional multiplicativity $\mathrm{ldet}(A B) = \mathrm{ldet}(A) + \mathrm{ldet}(B)$,
   conjugate-transpose and reindexing invariance, and the nonsingular-pivot Schur-complement
   log-determinant identity.
3. Group-indexed block-Toeplitz matrices $\varphi[F]$, matrix-valued positive-definite maps, the
   regular positive-definite map $\chi_{\mathrm{reg}} \otimes I_k$, partial unital positive-definite
   spaces $\Sigma^{\mathrm{u}}_k(F)$ and $\Sigma^\circ_k(F)$, and principal block restrictions
   $Q[E]$.
4. Basis-free abstract operator determinant modulus $|\det T| = \sqrt{|\det(T^\ast T)|}$,
   log-determinant entropy $\mathrm{H}(T)$, conditional log-determinant entropy
   $\mathrm{H}(T \mid L) = \mathrm{H}(P_L^\perp T)$, subspace mutual information
   $\mathrm{I}(L\,;\,J)$, surjective multiplicativity, and orthogonal-sum complement projection
   factorization $P_{L + M}^\perp = P_M^\perp P_L^\perp$.

## Main declarations

- `Matrix.normTrace`, `Matrix.complexUnitBallVol`, `Matrix.stiefelSet`, `Matrix.fullColRankSet`,
  `Matrix.contractionSet`, `Matrix.strictContractionSet`: normalized matrix trace, complex unit-ball
  volume, Stiefel frames, full-column-rank matrices, and contraction balls.
- `Matrix.erealLogDet`, `Matrix.erealLogDet_lt_top`, `Matrix.erealLogDet_one`,
  `Matrix.erealLogDet_conjTranspose`, `Matrix.erealLogDet_mul`, `Matrix.erealLogDet_reindex`,
  `Matrix.erealLogDet_fromBlocks_schur`: extended-real log-determinant and unconditional / Schur
  additivity.
- `Matrix.groupBlockToeplitz`, `Matrix.IsPositiveDefiniteMap`, `Matrix.IsUnitalPDMap`,
  `Matrix.regularPDMap`, `Matrix.isUnitalPDMap_regularPDMap`, `Matrix.IsPartialUnitalPD`,
  `Matrix.IsNonsingularPartialPD`, `Matrix.restrictBlockMatrix`,
  `Matrix.IsPartialUnitalPD.restrictBlockMatrix`,
  `Matrix.IsNonsingularPartialPD.restrictBlockMatrix`: group-indexed block-Toeplitz kernels and
  partial unital positive-definite matrices.
- `LogDetEntropy.absDet`, `LogDetEntropy.absDet_sq`,
  `LogDetEntropy.absDet_eq_zero_iff_not_injective`, `LogDetEntropy.absDet_comp_of_surjective`,
  `LogDetEntropy.entropy`, `LogDetEntropy.condEntropy`, `LogDetEntropy.subspaceMutualInfo`,
  `LogDetEntropy.complProjection_sup_of_isOrtho`: basis-free operator determinant modulus,
  log-determinant entropy, conditional entropy, mutual information, and orthogonal-sum projection
  factorization.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

section FramesAndContractions

/-- Normalized matrix trace $\overline{\mathrm{tr}}_n(M) = |n|^{-1} \mathrm{tr}(M)$. -/
def normTrace {n : Type*} [Fintype n] (M : Matrix n n ℂ) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ * M.trace

theorem normTrace_def {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    normTrace M = (Fintype.card n : ℂ)⁻¹ * M.trace := rfl

@[simp, grind =]
theorem normTrace_zero (n : Type*) [Fintype n] : normTrace (0 : Matrix n n ℂ) = 0 := by
  simp [normTrace]

@[simp, grind =]
theorem normTrace_one (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    normTrace (1 : Matrix n n ℂ) = 1 := by
  simp [normTrace, Matrix.trace_one]

theorem normTrace_add {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    normTrace (A + B) = normTrace A + normTrace B := by
  simp [normTrace, Matrix.trace_add, mul_add]

theorem normTrace_smul {n : Type*} [Fintype n] (c : ℂ) (A : Matrix n n ℂ) :
    normTrace (c • A) = c * normTrace A := by
  simp [normTrace, Matrix.trace_smul, mul_left_comm]

/-- Euclidean volume $v(d) = \pi^d / d!$ of the closed unit ball in $\mathbb{C}^d \cong
\mathbb{R}^{2d}$. -/
def complexUnitBallVol (d : ℕ) : ℝ :=
  Real.pi ^ d / (d.factorial : ℝ)

theorem complexUnitBallVol_def (d : ℕ) :
    complexUnitBallVol d = Real.pi ^ d / (d.factorial : ℝ) := rfl

@[simp, grind =]
theorem complexUnitBallVol_zero : complexUnitBallVol 0 = 1 := by
  simp [complexUnitBallVol]

theorem complexUnitBallVol_pos (d : ℕ) : 0 < complexUnitBallVol d := by
  unfold complexUnitBallVol
  exact div_pos (pow_pos Real.pi_pos d) (Nat.cast_pos.mpr (Nat.factorial_pos d))

/-- Stiefel frame set $\mathrm{U}(k, n) = \{V \in M_{n,k}(\mathbb{C}) \mid V^\ast V = I_k\}$. -/
def stiefelSet (k n : Type*) [DecidableEq k] [Fintype n] : Set (Matrix n k ℂ) :=
  {V | Vᴴ * V = 1}

theorem stiefelSet_def (k n : Type*) [DecidableEq k] [Fintype n] :
    stiefelSet k n = {V : Matrix n k ℂ | Vᴴ * V = 1} := rfl

@[simp, grind =]
theorem mem_stiefelSet_iff {k n : Type*} [DecidableEq k] [Fintype n]
    {V : Matrix n k ℂ} : V ∈ stiefelSet k n ↔ Vᴴ * V = 1 := Iff.rfl

/-- Full-column-rank set $\mathrm{GL}(k, n) = \{V \in M_{n,k}(\mathbb{C}) \mid
\det(V^\ast V) \ne 0\}$. -/
def fullColRankSet (k n : Type*) [Fintype k] [DecidableEq k] [Fintype n] : Set (Matrix n k ℂ) :=
  {V | (Vᴴ * V).det ≠ 0}

theorem fullColRankSet_def (k n : Type*) [Fintype k] [DecidableEq k] [Fintype n] :
    fullColRankSet k n = {V : Matrix n k ℂ | (Vᴴ * V).det ≠ 0} := rfl

@[simp, grind =]
theorem mem_fullColRankSet_iff {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n]
    {V : Matrix n k ℂ} : V ∈ fullColRankSet k n ↔ (Vᴴ * V).det ≠ 0 := Iff.rfl

/-- Closed contraction ball
$\Xi(k, n) = \{C \in M_{n,k}(\mathbb{C}) \mid I_k - C^\ast C \ge 0\}$. -/
def contractionSet (k n : Type*) [DecidableEq k] [Fintype n] : Set (Matrix n k ℂ) :=
  {C | (1 - Cᴴ * C).PosSemidef}

theorem contractionSet_def (k n : Type*) [DecidableEq k] [Fintype n] :
    contractionSet k n = {C : Matrix n k ℂ | (1 - Cᴴ * C).PosSemidef} := rfl

@[simp, grind =]
theorem mem_contractionSet_iff {k n : Type*} [DecidableEq k] [Fintype n]
    {C : Matrix n k ℂ} : C ∈ contractionSet k n ↔ (1 - Cᴴ * C).PosSemidef := Iff.rfl

/-- Open strict contraction ball
$\Xi^\circ(k, n) = \{C \in M_{n,k}(\mathbb{C}) \mid I_k - C^\ast C > 0\}$. -/
def strictContractionSet (k n : Type*) [DecidableEq k] [Fintype n] :
    Set (Matrix n k ℂ) :=
  {C | (1 - Cᴴ * C).PosDef}

theorem strictContractionSet_def (k n : Type*) [DecidableEq k] [Fintype n] :
    strictContractionSet k n = {C : Matrix n k ℂ | (1 - Cᴴ * C).PosDef} := rfl

@[simp, grind =]
theorem mem_strictContractionSet_iff {k n : Type*} [DecidableEq k] [Fintype n]
    {C : Matrix n k ℂ} : C ∈ strictContractionSet k n ↔ (1 - Cᴴ * C).PosDef := Iff.rfl

theorem unitary_mul_mem_stiefelSet {k n : Type*} [DecidableEq k] [Fintype n]
    [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) {V : Matrix n k ℂ} (hV : V ∈ stiefelSet k n) :
    (U : Matrix n n ℂ) * V ∈ stiefelSet k n := by
  rw [mem_stiefelSet_iff] at hV ⊢
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    ((U : Matrix n n ℂ) * V)ᴴ * ((U : Matrix n n ℂ) * V)
        = Vᴴ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * V := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Vᴴ * V := by rw [hU, Matrix.mul_one]
    _ = 1 := hV

theorem stiefelSet_subset_fullColRankSet (k n : Type*) [Fintype k] [DecidableEq k] [Fintype n] :
    stiefelSet k n ⊆ fullColRankSet k n := by
  intro V hV
  rw [mem_fullColRankSet_iff, mem_stiefelSet_iff.mp hV, Matrix.det_one]
  exact one_ne_zero

theorem stiefelSet_subset_contractionSet (k n : Type*) [DecidableEq k] [Fintype n] :
    stiefelSet k n ⊆ contractionSet k n := by
  intro V hV
  rw [mem_contractionSet_iff, mem_stiefelSet_iff.mp hV, sub_self]
  exact Matrix.PosSemidef.zero

theorem strictContractionSet_subset_contractionSet (k n : Type*) [DecidableEq k]
    [Fintype n] : strictContractionSet k n ⊆ contractionSet k n :=
  fun _ hC ↦ hC.posSemidef

theorem zero_mem_strictContractionSet (k n : Type*) [DecidableEq k] [Fintype n] :
    (0 : Matrix n k ℂ) ∈ strictContractionSet k n := by
  rw [mem_strictContractionSet_iff]
  simpa using Matrix.PosDef.one

end FramesAndContractions

/-! ### Extended-real matrix log-determinant -/

section ERealLogDet

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Extended-real log-determinant $\mathrm{ldet}(Q) \in [-\infty, +\infty)$, equal to
$\bot = -\infty$ when $\det Q = 0$ and to $\log \|\det Q\|$ otherwise. -/
def erealLogDet (Q : Matrix m m ℂ) : EReal :=
  if Q.det = 0 then ⊥ else ((Real.log ‖Q.det‖ : ℝ) : EReal)

theorem erealLogDet_def (Q : Matrix m m ℂ) :
    erealLogDet Q = if Q.det = 0 then ⊥ else ((Real.log ‖Q.det‖ : ℝ) : EReal) := rfl

theorem erealLogDet_lt_top (Q : Matrix m m ℂ) : erealLogDet Q < ⊤ := by
  unfold erealLogDet
  split_ifs
  · exact bot_lt_top
  · exact EReal.coe_lt_top _

theorem erealLogDet_ne_top (Q : Matrix m m ℂ) : erealLogDet Q ≠ ⊤ :=
  (erealLogDet_lt_top Q).ne

@[simp, grind =]
theorem erealLogDet_eq_bot_iff {Q : Matrix m m ℂ} : erealLogDet Q = ⊥ ↔ Q.det = 0 := by
  unfold erealLogDet
  split_ifs with h
  · simp [h]
  · simp [h]

theorem erealLogDet_ne_bot_iff {Q : Matrix m m ℂ} : erealLogDet Q ≠ ⊥ ↔ Q.det ≠ 0 :=
  erealLogDet_eq_bot_iff.not

theorem bot_lt_erealLogDet_iff {Q : Matrix m m ℂ} : ⊥ < erealLogDet Q ↔ Q.det ≠ 0 := by
  rw [bot_lt_iff_ne_bot, erealLogDet_ne_bot_iff]

@[simp, grind =]
theorem erealLogDet_one : erealLogDet (1 : Matrix m m ℂ) = 0 := by
  simp [erealLogDet]

@[simp, grind =]
theorem erealLogDet_conjTranspose (Q : Matrix m m ℂ) : erealLogDet Qᴴ = erealLogDet Q := by
  have hdet : Qᴴ.det = star Q.det := Matrix.det_conjTranspose Q
  have hzero : Qᴴ.det = 0 ↔ Q.det = 0 := by rw [hdet, star_eq_zero]
  unfold erealLogDet
  by_cases h : Q.det = 0
  · simp [h, hzero.mpr h]
  · simp [h, hdet]

theorem erealLogDet_reindex {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m ≃ m')
    (Q : Matrix m m ℂ) : erealLogDet (Matrix.reindex e e Q) = erealLogDet Q := by
  simp [erealLogDet]

/-- Unconditional multiplicativity of the extended-real log-determinant:
$\mathrm{ldet}(A B) = \mathrm{ldet}(A) + \mathrm{ldet}(B)$ for all square matrices $A, B$
(singular or nonsingular). -/
theorem erealLogDet_mul (A B : Matrix m m ℂ) :
    erealLogDet (A * B) = erealLogDet A + erealLogDet B := by
  unfold erealLogDet
  rw [Matrix.det_mul]
  by_cases hA : A.det = 0
  · simp [hA]
  · by_cases hB : B.det = 0
    · simp [hA, hB]
    · have hAB : A.det * B.det ≠ 0 := mul_ne_zero hA hB
      have hnA : ‖A.det‖ ≠ 0 := norm_ne_zero_iff.mpr hA
      have hnB : ‖B.det‖ ≠ 0 := norm_ne_zero_iff.mpr hB
      simp [hA, hB, hAB, Real.log_mul hnA hnB, EReal.coe_add]

theorem erealLogDet_fromBlocks_zero₁₂ (A : Matrix m m ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    erealLogDet (Matrix.fromBlocks A 0 C D) = erealLogDet A + erealLogDet D := by
  unfold erealLogDet
  rw [Matrix.det_fromBlocks_zero₁₂]
  by_cases hA : A.det = 0
  · simp [hA]
  · by_cases hD : D.det = 0
    · simp [hA, hD]
    · have hAD : A.det * D.det ≠ 0 := mul_ne_zero hA hD
      simp [hA, hD, hAD,
        Real.log_mul (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hD), EReal.coe_add]

theorem erealLogDet_fromBlocks_zero₂₁ (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    erealLogDet (Matrix.fromBlocks A B 0 D) = erealLogDet A + erealLogDet D := by
  unfold erealLogDet
  rw [Matrix.det_fromBlocks_zero₂₁]
  by_cases hA : A.det = 0
  · simp [hA]
  · by_cases hD : D.det = 0
    · simp [hA, hD]
    · have hAD : A.det * D.det ≠ 0 := mul_ne_zero hA hD
      simp [hA, hD, hAD,
        Real.log_mul (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hD), EReal.coe_add]

/-- Schur-complement log-determinant formula: when $\det A \ne 0$,
$\mathrm{ldet}\begin{bsmallmatrix} A & B \\ C & D \end{bsmallmatrix} =
\mathrm{ldet}(A) + \mathrm{ldet}(D - C A^{-1} B)$, valid whether or not the Schur complement is
nonsingular. -/
theorem erealLogDet_fromBlocks_schur {A : Matrix m m ℂ} (hA : A.det ≠ 0) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    erealLogDet (Matrix.fromBlocks A B C D) =
      erealLogDet A + erealLogDet (D - C * A⁻¹ * B) := by
  have hunit : IsUnit A.det := Ne.isUnit hA
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hfact :
      Matrix.fromBlocks A B C D * Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 =
        Matrix.fromBlocks A 0 C (D - C * A⁻¹ * B) := by
    simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc, ← Matrix.mul_assoc A A⁻¹ B, hmul,
      sub_eq_add_neg, add_comm]
  have hshear : erealLogDet (Matrix.fromBlocks (1 : Matrix m m ℂ) (-(A⁻¹ * B)) 0 1) = 0 := by
    rw [erealLogDet_fromBlocks_zero₂₁, erealLogDet_one, erealLogDet_one, add_zero]
  have hlhs := erealLogDet_mul (Matrix.fromBlocks A B C D) (Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1)
  rw [hfact, hshear, add_zero, erealLogDet_fromBlocks_zero₁₂] at hlhs
  exact hlhs.symm

end ERealLogDet

/-! ### Group-indexed block-Toeplitz kernels and partial positive-definite matrices -/

section BlockToeplitz

/-- The $(F \times \{1, \dots, k\})$ group-indexed block-Toeplitz matrix $\varphi[F]$ associated to
$\varphi : G \to M_k(\mathbb{C})$ over a finite subset $F \subseteq G$, with entries
$\varphi(g^{-1} h)_{i, j}$. -/
def groupBlockToeplitz {G : Type*} [Group G] {k : ℕ} (φ : G → Matrix (Fin k) (Fin k) ℂ)
    (F : Finset G) : Matrix (F × Fin k) (F × Fin k) ℂ :=
  fun p q ↦ φ (p.1.1⁻¹ * q.1.1) p.2 q.2

theorem groupBlockToeplitz_def {G : Type*} [Group G] {k : ℕ} (φ : G → Matrix (Fin k) (Fin k) ℂ)
    (F : Finset G) :
    groupBlockToeplitz φ F = fun p q ↦ φ (p.1.1⁻¹ * q.1.1) p.2 q.2 := rfl

@[simp, grind =]
theorem groupBlockToeplitz_apply {G : Type*} [Group G] {k : ℕ} (φ : G → Matrix (Fin k) (Fin k) ℂ)
    (F : Finset G) (p q : F × Fin k) :
    groupBlockToeplitz φ F p q = φ (p.1.1⁻¹ * q.1.1) p.2 q.2 := rfl

/-- A matrix-valued map $\varphi : G \to M_k(\mathbb{C})$ is positive definite if $\varphi[F]$ is
positive semidefinite for every finite subset $F \subseteq G$. -/
def IsPositiveDefiniteMap {G : Type*} [Group G] {k : ℕ}
    (φ : G → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ F : Finset G, (groupBlockToeplitz φ F).PosSemidef

theorem isPositiveDefiniteMap_def {G : Type*} [Group G] {k : ℕ}
    (φ : G → Matrix (Fin k) (Fin k) ℂ) :
    IsPositiveDefiniteMap φ = ∀ F : Finset G, (groupBlockToeplitz φ F).PosSemidef := rfl

/-- A map $\varphi : G \to M_k(\mathbb{C})$ is unital positive definite if it is positive definite
and $\varphi(1) = I_k$. -/
def IsUnitalPDMap {G : Type*} [Group G] {k : ℕ} (φ : G → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  IsPositiveDefiniteMap φ ∧ φ 1 = 1

theorem isUnitalPDMap_def {G : Type*} [Group G] {k : ℕ} (φ : G → Matrix (Fin k) (Fin k) ℂ) :
    IsUnitalPDMap φ = (IsPositiveDefiniteMap φ ∧ φ 1 = 1) := rfl

/-- The regular $M_k(\mathbb{C})$-valued map $\chi_{\mathrm{reg}} \otimes I_k$ on $G$, equal to
$I_k$ at $1$ and $0$ elsewhere. -/
def regularPDMap (G : Type*) [One G] [DecidableEq G] (k : ℕ) : G → Matrix (Fin k) (Fin k) ℂ :=
  fun g ↦ if g = 1 then 1 else 0

theorem regularPDMap_def (G : Type*) [One G] [DecidableEq G] (k : ℕ) :
    regularPDMap G k = fun g ↦ if g = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem regularPDMap_one (G : Type*) [One G] [DecidableEq G] (k : ℕ) :
    regularPDMap G k 1 = 1 := by
  simp [regularPDMap]

theorem regularPDMap_of_ne_one {G : Type*} [One G] [DecidableEq G] (k : ℕ) {g : G} (hg : g ≠ 1) :
    regularPDMap G k g = 0 := by
  simp [regularPDMap, hg]

@[simp, grind =]
theorem groupBlockToeplitz_regularPDMap {G : Type*} [Group G] [DecidableEq G] (k : ℕ)
    (F : Finset G) :
    groupBlockToeplitz (regularPDMap G k) F = 1 := by
  ext ⟨⟨g, hg⟩, i⟩ ⟨⟨h, hh⟩, j⟩
  by_cases hgh : g = h
  · subst hgh
    simp [groupBlockToeplitz_apply, regularPDMap, Matrix.one_apply]
  · simp [groupBlockToeplitz_apply, regularPDMap, inv_mul_eq_one, hgh]

theorem isPositiveDefiniteMap_regularPDMap (G : Type*) [Group G] [DecidableEq G] (k : ℕ) :
    IsPositiveDefiniteMap (regularPDMap G k) := by
  intro F
  rw [groupBlockToeplitz_regularPDMap]
  exact Matrix.PosDef.one.posSemidef

theorem isUnitalPDMap_regularPDMap (G : Type*) [Group G] [DecidableEq G] (k : ℕ) :
    IsUnitalPDMap (regularPDMap G k) :=
  ⟨isPositiveDefiniteMap_regularPDMap G k, regularPDMap_one G k⟩

/-- Membership predicate for $\Sigma^{\mathrm{u}}_k(F)$, the set of partial unital
positive-definite block matrices over a finite subset $F \subseteq G$. -/
def IsPartialUnitalPD {G : Type*} [Group G] (F : Finset G) (k : ℕ)
    (Q : Matrix (F × Fin k) (F × Fin k) ℂ) : Prop :=
  Q.PosSemidef ∧
    (∀ g : F, ∀ i j : Fin k, Q (g, i) (g, j) = (1 : Matrix (Fin k) (Fin k) ℂ) i j) ∧
    (∀ g₁ h₁ g₂ h₂ : F, g₁.1⁻¹ * h₁.1 = g₂.1⁻¹ * h₂.1 →
      ∀ i j : Fin k, Q (g₁, i) (h₁, j) = Q (g₂, i) (h₂, j))

theorem isPartialUnitalPD_def {G : Type*} [Group G] (F : Finset G) (k : ℕ)
    (Q : Matrix (F × Fin k) (F × Fin k) ℂ) :
    IsPartialUnitalPD F k Q =
      (Q.PosSemidef ∧
        (∀ g : F, ∀ i j : Fin k, Q (g, i) (g, j) = (1 : Matrix (Fin k) (Fin k) ℂ) i j) ∧
        (∀ g₁ h₁ g₂ h₂ : F, g₁.1⁻¹ * h₁.1 = g₂.1⁻¹ * h₂.1 →
          ∀ i j : Fin k, Q (g₁, i) (h₁, j) = Q (g₂, i) (h₂, j))) := rfl

/-- Membership predicate for $\Sigma^\circ_k(F)$, the subset of nonsingular partial unital
positive-definite block matrices over $F$. -/
def IsNonsingularPartialPD {G : Type*} [Group G] [DecidableEq G] (F : Finset G) (k : ℕ)
    (Q : Matrix (F × Fin k) (F × Fin k) ℂ) : Prop :=
  IsPartialUnitalPD F k Q ∧ Q.det ≠ 0

theorem isNonsingularPartialPD_def {G : Type*} [Group G] [DecidableEq G] (F : Finset G) (k : ℕ)
    (Q : Matrix (F × Fin k) (F × Fin k) ℂ) :
    IsNonsingularPartialPD F k Q = (IsPartialUnitalPD F k Q ∧ Q.det ≠ 0) := rfl

theorem isPartialUnitalPD_groupBlockToeplitz {G : Type*} [Group G] {k : ℕ}
    {φ : G → Matrix (Fin k) (Fin k) ℂ} (hφ : IsUnitalPDMap φ) (F : Finset G) :
    IsPartialUnitalPD F k (groupBlockToeplitz φ F) := by
  refine ⟨hφ.1 F, fun g i j ↦ ?_, fun g₁ h₁ g₂ h₂ heq i j ↦ ?_⟩
  · simp [groupBlockToeplitz_apply, hφ.2]
  · simp [groupBlockToeplitz_apply, heq]

/-- Principal block restriction $Q[E]$ of a block matrix on $F \times \mathrm{Fin}\,k$ along an
inclusion $E \subseteq F$. -/
def restrictBlockMatrix {G : Type*} {E F : Finset G} (hEF : E ⊆ F) {k : ℕ}
    (Q : Matrix (F × Fin k) (F × Fin k) ℂ) : Matrix (E × Fin k) (E × Fin k) ℂ :=
  Q.submatrix (fun p ↦ (⟨p.1.1, hEF p.1.2⟩, p.2)) (fun p ↦ (⟨p.1.1, hEF p.1.2⟩, p.2))

theorem restrictBlockMatrix_def {G : Type*} {E F : Finset G} (hEF : E ⊆ F) {k : ℕ}
    (Q : Matrix (F × Fin k) (F × Fin k) ℂ) :
    restrictBlockMatrix hEF Q =
      Q.submatrix (fun p ↦ (⟨p.1.1, hEF p.1.2⟩, p.2)) (fun p ↦ (⟨p.1.1, hEF p.1.2⟩, p.2)) := rfl

@[simp, grind =]
theorem restrictBlockMatrix_apply {G : Type*} {E F : Finset G} (hEF : E ⊆ F) {k : ℕ}
    (Q : Matrix (F × Fin k) (F × Fin k) ℂ) (p q : E × Fin k) :
    restrictBlockMatrix hEF Q p q = Q (⟨p.1.1, hEF p.1.2⟩, p.2) (⟨q.1.1, hEF q.1.2⟩, q.2) := rfl

@[simp, grind =]
theorem restrictBlockMatrix_groupBlockToeplitz {G : Type*} [Group G] {E F : Finset G}
    (hEF : E ⊆ F) {k : ℕ} (φ : G → Matrix (Fin k) (Fin k) ℂ) :
    restrictBlockMatrix hEF (groupBlockToeplitz φ F) = groupBlockToeplitz φ E := by
  ext p q
  rfl

theorem IsPartialUnitalPD.restrictBlockMatrix {G : Type*} [Group G] {E F : Finset G}
    (hEF : E ⊆ F) {k : ℕ} {Q : Matrix (F × Fin k) (F × Fin k) ℂ}
    (hQ : IsPartialUnitalPD F k Q) :
    IsPartialUnitalPD E k (Matrix.restrictBlockMatrix hEF Q) := by
  refine ⟨hQ.1.submatrix _, fun g i j ↦ hQ.2.1 ⟨g.1, hEF g.2⟩ i j,
    fun g₁ h₁ g₂ h₂ heq i j ↦ hQ.2.2 ⟨g₁.1, hEF g₁.2⟩ ⟨h₁.1, hEF h₁.2⟩
      ⟨g₂.1, hEF g₂.2⟩ ⟨h₂.1, hEF h₂.2⟩ heq i j⟩

theorem IsNonsingularPartialPD.restrictBlockMatrix {G : Type*} [Group G] [DecidableEq G]
    {E F : Finset G} (hEF : E ⊆ F) {k : ℕ} {Q : Matrix (F × Fin k) (F × Fin k) ℂ}
    (hQ : IsNonsingularPartialPD F k Q) :
    IsNonsingularPartialPD E k (Matrix.restrictBlockMatrix hEF Q) := by
  have hpd : Q.PosDef := (hQ.1.1.posDef_iff_det_ne_zero).mpr hQ.2
  have hinj : Function.Injective (fun p : E × Fin k ↦ ((⟨p.1.1, hEF p.1.2⟩ : F), p.2)) := by
    rintro ⟨⟨x₁, _⟩, i₁⟩ ⟨⟨x₂, _⟩, i₂⟩ heq
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rfl
  have hsub_pd : (Matrix.restrictBlockMatrix hEF Q).PosDef := hpd.submatrix hinj
  exact ⟨hQ.1.restrictBlockMatrix hEF, (hsub_pd.posSemidef.posDef_iff_det_ne_zero).mp hsub_pd⟩

end BlockToeplitz

end Matrix

/-! ### Basis-free operator determinant modulus and log-determinant entropy -/

namespace LogDetEntropy

section OperatorEntropy

variable {J K H : Type*}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Basis-free determinant modulus $|\det T| = \sqrt{\|\det(T^\ast T)\|}$ of a continuous linear
map $T : K \to H$ between complex Hilbert spaces. -/
def absDet (T : K →L[ℂ] H) : ℝ :=
  Real.sqrt ‖LinearMap.det ((T.adjoint.comp T) : K →ₗ[ℂ] K)‖

theorem absDet_def (T : K →L[ℂ] H) :
    absDet T = Real.sqrt ‖LinearMap.det ((T.adjoint.comp T) : K →ₗ[ℂ] K)‖ := rfl

theorem absDet_nonneg (T : K →L[ℂ] H) : 0 ≤ absDet T :=
  Real.sqrt_nonneg _

/-- Gram-determinant identity $|\det T|^2 = \|\det(T^\ast T)\|$. -/
theorem absDet_sq (T : K →L[ℂ] H) :
    absDet T ^ 2 = ‖LinearMap.det ((T.adjoint.comp T) : K →ₗ[ℂ] K)‖ :=
  Real.sq_sqrt (norm_nonneg _)

@[simp, grind =]
theorem absDet_id : absDet (ContinuousLinearMap.id ℂ K) = 1 := by
  unfold absDet
  have hid : ((ContinuousLinearMap.id ℂ K).adjoint.comp (ContinuousLinearMap.id ℂ K) : K →ₗ[ℂ] K) =
      LinearMap.id := by
    ext x
    simp [ContinuousLinearMap.adjoint_id]
  rw [hid, LinearMap.det_id, norm_one, Real.sqrt_one]

/-- $|\det T| = 0$ if and only if $T$ is not injective (for finite-dimensional $K$). -/
theorem absDet_eq_zero_iff_not_injective [FiniteDimensional ℂ K] {T : K →L[ℂ] H} :
    absDet T = 0 ↔ ¬ Function.Injective T := by
  have hker : LinearMap.ker ((T.adjoint.comp T) : K →ₗ[ℂ] K) = LinearMap.ker (T : K →ₗ[ℂ] H) := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hx
      have h0 : ⟪x, T.adjoint (T x)⟫_ℂ = 0 := by
        have htx : T.adjoint (T x) = 0 := hx
        rw [htx, inner_zero_right]
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at h0
      exact h0
    · intro hx
      change T.adjoint (T x) = 0
      rw [hx, map_zero]
  have hinj_eq :
      Function.Injective ((T.adjoint.comp T) : K →ₗ[ℂ] K) ↔ Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, hker, LinearMap.ker_eq_bot]
    rfl
  rw [absDet_def, Real.sqrt_eq_zero (norm_nonneg _), norm_eq_zero,
    LinearMap.det_eq_zero_iff_ker_ne_bot, Ne, LinearMap.ker_eq_bot, hinj_eq]

theorem absDet_pos_iff_injective [FiniteDimensional ℂ K] {T : K →L[ℂ] H} :
    0 < absDet T ↔ Function.Injective T := by
  rw [lt_iff_le_and_ne, and_iff_right (absDet_nonneg T), ne_comm, Ne,
    absDet_eq_zero_iff_not_injective, not_not]

/-- Surjective multiplicativity of the abstract determinant modulus: if $S : J \to K$ is surjective
between finite-dimensional complex Hilbert spaces, then $|\det(T \circ S)| = |\det T| \cdot
|\det S|$. -/
theorem absDet_comp_of_surjective [FiniteDimensional ℂ J] [FiniteDimensional ℂ K]
    (T : K →L[ℂ] H) {S : J →L[ℂ] K} (hS : Function.Surjective S) :
    absDet (T.comp S) = absDet T * absDet S := by
  by_cases hSinj : Function.Injective S
  · let eS : J ≃ₗ[ℂ] K := LinearEquiv.ofBijective (S : J →ₗ[ℂ] K) ⟨hSinj, hS⟩
    have hdim : Module.finrank ℂ J = Module.finrank ℂ K := eS.finrank_eq
    let bK := stdOrthonormalBasis ℂ K
    let bJ := (stdOrthonormalBasis ℂ J).reindex (finCongr hdim)
    let MS := LinearMap.toMatrix bJ.toBasis bK.toBasis (S : J →ₗ[ℂ] K)
    let A : K →L[ℂ] K := T.adjoint.comp T
    let MA := LinearMap.toMatrix bK.toBasis bK.toBasis (A : K →ₗ[ℂ] K)
    have hMadj : LinearMap.toMatrix bK.toBasis bJ.toBasis (S.adjoint : K →ₗ[ℂ] J) = MSᴴ := by
      have hadj_eq : (S.adjoint : K →ₗ[ℂ] J) = LinearMap.adjoint (S : J →ₗ[ℂ] K) := by
        ext x
        apply ext_inner_left ℂ
        intro y
        rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right,
          LinearMap.adjoint_inner_right]
        rfl
      rw [hadj_eq]
      exact LinearMap.toMatrix_adjoint bJ bK (S : J →ₗ[ℂ] K)
    have hSS_mat :
        LinearMap.toMatrix bJ.toBasis bJ.toBasis ((S.adjoint.comp S) : J →ₗ[ℂ] J) =
          MSᴴ * MS := by
      have hm := LinearMap.toMatrix_comp bJ.toBasis bK.toBasis bJ.toBasis
        (S.adjoint : K →ₗ[ℂ] J) (S : J →ₗ[ℂ] K)
      simpa [MS, hMadj] using hm
    have hTS_adj :
        ((T.comp S).adjoint.comp (T.comp S) : J →ₗ[ℂ] J) =
          (S.adjoint : K →ₗ[ℂ] J).comp ((A : K →ₗ[ℂ] K).comp (S : J →ₗ[ℂ] K)) := by
      ext x
      simp [A]
    have hTS_mat :
        LinearMap.toMatrix bJ.toBasis bJ.toBasis
            (((T.comp S).adjoint.comp (T.comp S)) : J →ₗ[ℂ] J) =
          MSᴴ * (MA * MS) := by
      rw [hTS_adj, LinearMap.toMatrix_comp bJ.toBasis bK.toBasis bJ.toBasis,
        LinearMap.toMatrix_comp bJ.toBasis bK.toBasis bK.toBasis, hMadj]
    have hdet_SS :
        ‖LinearMap.det ((S.adjoint.comp S) : J →ₗ[ℂ] J)‖ = ‖MS.det‖ ^ 2 := by
      rw [← LinearMap.det_toMatrix bJ.toBasis, hSS_mat, Matrix.det_mul, Matrix.det_conjTranspose,
        norm_mul, norm_star, sq]
    have hdet_A : ‖LinearMap.det (A : K →ₗ[ℂ] K)‖ = ‖MA.det‖ := by
      rw [← LinearMap.det_toMatrix bK.toBasis]
    have hdet_TS :
        ‖LinearMap.det (((T.comp S).adjoint.comp (T.comp S)) : J →ₗ[ℂ] J)‖ =
          ‖MA.det‖ * ‖MS.det‖ ^ 2 := by
      rw [← LinearMap.det_toMatrix bJ.toBasis, hTS_mat, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_conjTranspose, norm_mul, norm_mul, norm_star]
      ring
    rw [absDet_def, absDet_def, absDet_def, hdet_TS, ← hdet_A, ← hdet_SS,
      Real.sqrt_mul (norm_nonneg _)]
  · have hTS_not_inj : ¬ Function.Injective (T.comp S) :=
      fun hTS ↦ hSinj (Function.Injective.of_comp (f := T) hTS)
    rw [absDet_eq_zero_iff_not_injective.mpr hSinj,
      absDet_eq_zero_iff_not_injective.mpr hTS_not_inj, mul_zero]

/-- Log-determinant entropy $\mathrm{H}(T) = \log |\det T| \in [-\infty, +\infty)$, equal to
$\bot = -\infty$ when $|\det T| = 0$. -/
def entropy (T : K →L[ℂ] H) : EReal :=
  if absDet T = 0 then ⊥ else ((Real.log (absDet T) : ℝ) : EReal)

theorem entropy_def (T : K →L[ℂ] H) :
    entropy T = if absDet T = 0 then ⊥ else ((Real.log (absDet T) : ℝ) : EReal) := rfl

theorem entropy_lt_top (T : K →L[ℂ] H) : entropy T < ⊤ := by
  unfold entropy
  split_ifs
  · exact bot_lt_top
  · exact EReal.coe_lt_top _

@[simp, grind =]
theorem entropy_eq_bot_iff [FiniteDimensional ℂ K] {T : K →L[ℂ] H} :
    entropy T = ⊥ ↔ ¬ Function.Injective T := by
  unfold entropy
  split_ifs with h
  · simp [absDet_eq_zero_iff_not_injective.mp h]
  · simp [absDet_eq_zero_iff_not_injective.not.mp h]

omit [CompleteSpace H] in
/-- Orthogonal-complement projection $P_L^\perp = I_H - P_L$. -/
def complProjection (L : Submodule ℂ H) [L.HasOrthogonalProjection] : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - L.starProjection

omit [CompleteSpace H] in
theorem complProjection_def (L : Submodule ℂ H) [L.HasOrthogonalProjection] :
    complProjection L = ContinuousLinearMap.id ℂ H - L.starProjection := rfl

/-- Conditional log-determinant entropy $\mathrm{H}(T \mid L) = \mathrm{H}(P_L^\perp T)$. -/
def condEntropy (T : K →L[ℂ] H) (L : Submodule ℂ H) [L.HasOrthogonalProjection] : EReal :=
  entropy ((complProjection L).comp T)

theorem condEntropy_def (T : K →L[ℂ] H) (L : Submodule ℂ H) [L.HasOrthogonalProjection] :
    condEntropy T L = entropy ((complProjection L).comp T) := rfl

/-- Subspace mutual information $\mathrm{I}(L\,;\,M) = -\mathrm{H}(P_L^\perp \iota_M)$ for a
closed subspace $L$ with orthogonal projection and a complete subspace $M \subseteq H$. -/
def subspaceMutualInfo (L M : Submodule ℂ H) [L.HasOrthogonalProjection]
    [CompleteSpace M] : EReal :=
  -entropy ((complProjection L).comp M.subtypeL)

theorem subspaceMutualInfo_def (L M : Submodule ℂ H) [L.HasOrthogonalProjection]
    [CompleteSpace M] :
    subspaceMutualInfo L M = -entropy ((complProjection L).comp M.subtypeL) := rfl

omit [CompleteSpace H] in
/-- Orthogonal-sum complement projection factorization: if $L \perp M$, then
$P_{L + M}^\perp = P_M^\perp P_L^\perp$. -/
theorem complProjection_sup_of_isOrtho {L M : Submodule ℂ H} [L.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] [(L ⊔ M).HasOrthogonalProjection] (hortho : Submodule.IsOrtho L M) :
    complProjection (L ⊔ M) = (complProjection M).comp (complProjection L) := by
  have hML : M.starProjection.comp L.starProjection = 0 :=
    hortho.symm.starProjection_comp_starProjection
  have hsup : (L ⊔ M).starProjection = L.starProjection + M.starProjection := by
    ext v
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem L v)
        (Submodule.starProjection_apply_mem M v)
    · intro w hw
      rcases Submodule.mem_sup.mp hw with ⟨uL, huL, uM, huM, rfl⟩
      have h1 : ⟪v - L.starProjection v, uL⟫_ℂ = 0 :=
        Submodule.starProjection_inner_eq_zero v uL huL
      have h2 : ⟪M.starProjection v, uL⟫_ℂ = 0 :=
        hortho.symm.inner_eq (Submodule.starProjection_apply_mem M v) huL
      have h3 : ⟪v - M.starProjection v, uM⟫_ℂ = 0 :=
        Submodule.starProjection_inner_eq_zero v uM huM
      have h4 : ⟪L.starProjection v, uM⟫_ℂ = 0 :=
        hortho.inner_eq (Submodule.starProjection_apply_mem L v) huM
      have hexp1 : ⟪v - (L.starProjection v + M.starProjection v), uL⟫_ℂ =
          ⟪v - L.starProjection v, uL⟫_ℂ - ⟪M.starProjection v, uL⟫_ℂ := by
        rw [sub_add_eq_sub_sub, inner_sub_left]
      have hexp2 : ⟪v - (L.starProjection v + M.starProjection v), uM⟫_ℂ =
          ⟪v - M.starProjection v, uM⟫_ℂ - ⟪L.starProjection v, uM⟫_ℂ := by
        rw [add_comm (L.starProjection v), sub_add_eq_sub_sub, inner_sub_left]
      simp [inner_add_right, hexp1, hexp2, h1, h2, h3, h4]
  ext v
  have hMLv : M.starProjection (L.starProjection v) = 0 := by
    simpa using congrArg (fun f : H →L[ℂ] H ↦ f v) hML
  simp only [complProjection, hsup, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, ContinuousLinearMap.id_apply, map_sub, hMLv, sub_zero]
  abel

end OperatorEntropy

end LogDetEntropy
