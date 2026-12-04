module

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.Convex.Basic

import PaperLib.Dynamics.DiscreteStability.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Maximal Output Admissible Sets and Block-Triangular Schur Stability

This module develops block-structured Schur stability criteria and the Gilbert–Tan theory of
maximal output admissible sets for discrete-time linear systems $x_{k+1} = A x_k$ with output
$y_k = C x_k \in Y$:

1. **Block-triangular, block-diagonal, and planar Schur stability (`namespace Matrix`)**: upper
   and lower block-triangular Schur stability (`isSchurStable_fromBlocks_zero₂₁_iff`,
   `isSchurStable_fromBlocks_zero₁₂_iff`), uniform and dependent block-diagonal Schur stability
   (`isSchurStable_blockDiagonal_iff`, `isSchurStable_blockDiagonal'_iff`), augmented reference
   system stability (`isSchurStable_augSystem`), and Jury's planar Schur stability criterion
   `isSchurStable_fin_two_abs_trace_iff`.
2. **Maximal output admissible sets, precursor iteration, and invariance**: finite-horizon and
   infinite-horizon output admissible sets (`finiteOutputAdmissibleSet`,
   `maxOutputAdmissibleSet`), polyhedral specializations (`polyOutputSet`,
   `polyFiniteOutputAdmissibleSet`, `polyMaxOutputAdmissibleSet`), finite determinability
   `IsFinitelyDetermined`, exact bridge `finiteOutputAdmissibleSet_eq_robustPrecursorAutIter` to
   `Dynamics.robustPrecursorAutIter`, fixed-point determinability equivalence
   `isFinitelyDetermined_iff_exists_succ_eq`, forward invariance and `IsGreatest` maximality, and
   closedness and convexity preservation.
3. **Gilbert–Tan finite determinability and polyhedral specialization**: the Gilbert–Tan finite
   determinability theorem `exists_maxOutputAdmissibleSet_eq_finite` for Schur-stable observable
   pairs with bounded output constraint sets containing $0$ in their interior, automatic
   observability `isObservable_of_isBounded_polyOutputSet` for bounded polyhedral constraints, and
   the polyhedral finite determinability theorem `exists_polyMaxOutputAdmissibleSet_eq_finite`.
4. **Planar sharpness counterexamples**: concrete `Fin 2` counterexamples refuting finite
   determinability when either a polyhedral right-hand side vanishes or the polyhedral state
   constraint set is unbounded.

## Main declarations

- `Matrix.isSchurStable_fromBlocks_zero₂₁_iff`, `Matrix.isSchurStable_fromBlocks_zero₁₂_iff`,
  `Matrix.isSchurStable_blockDiagonal_iff`, `Matrix.isSchurStable_blockDiagonal'_iff`,
  `Matrix.isSchurStable_augSystem`, `Matrix.isSchurStable_fin_two_abs_trace_iff`.
- `Matrix.finiteOutputAdmissibleSet`, `Matrix.maxOutputAdmissibleSet`, `Matrix.polyOutputSet`,
  `Matrix.polyFiniteOutputAdmissibleSet`, `Matrix.polyMaxOutputAdmissibleSet`,
  `Matrix.IsFinitelyDetermined`.
- `Matrix.finiteOutputAdmissibleSet_zero`, `Matrix.finiteOutputAdmissibleSet_succ`,
  `Matrix.finiteOutputAdmissibleSet_antitone`, `Matrix.maxOutputAdmissibleSet_subset_finite`,
  `Matrix.maxOutputAdmissibleSet_eq_iInter`,
  `Matrix.finiteOutputAdmissibleSet_eq_robustPrecursorAutIter`,
  `Matrix.isFinitelyDetermined_iff_exists_succ_eq`,
  `Matrix.isPositiveInvariantSet_maxOutputAdmissibleSet`,
  `Matrix.isGreatest_maxOutputAdmissibleSet`, `Matrix.isClosed_maxOutputAdmissibleSet`,
  `Matrix.convex_maxOutputAdmissibleSet`.
- `Matrix.exists_maxOutputAdmissibleSet_eq_finite`,
  `Matrix.isObservable_of_isBounded_polyOutputSet`,
  `Matrix.exists_polyMaxOutputAdmissibleSet_eq_finite`.
- `Matrix.exists_not_finitelyDetermined_zero_rhs_witness`,
  `Matrix.exists_not_finitelyDetermined_unbounded_output_witness`.
-/

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### 1. Block-triangular, block-diagonal, and planar Schur stability -/

section BlockSchurStability

private lemma isSchurStable_iff_isDiscreteAttracting_toLin' {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) :
    A.IsSchurStable ↔ Dynamics.IsDiscreteAttracting (Matrix.toLin' A) := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one, Dynamics.isDiscreteAttracting_iff]
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔
      z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) := fun z ↦ by
    rw [← Matrix.spectrum_toLin',
      Module.End.mem_spectrum_iff_isRoot_charpoly (Matrix.toLin' (A.map Complex.ofRealHom)) z,
      Matrix.charpoly_toLin', Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map]
    have haeval :
        Polynomial.eval₂ Complex.ofRealHom z A.charpoly = Polynomial.aeval z A.charpoly := rfl
    rw [haeval, Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
  simp_rw [hspec]

/-- An upper block-triangular real matrix `Matrix.fromBlocks A B 0 D` is Schur stable if and only
if both diagonal blocks `A` and `D` are Schur stable. -/
public theorem isSchurStable_fromBlocks_zero₂₁_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) :
    (Matrix.fromBlocks A B 0 D).IsSchurStable ↔ A.IsSchurStable ∧ D.IsSchurStable := by
  simp_rw [isSchurStable_iff_isDiscreteAttracting_toLin']
  exact Dynamics.isDiscreteAttracting_toLin'_fromBlocks_zero₂₁_iff A B D

/-- A lower block-triangular real matrix `Matrix.fromBlocks A 0 C D` is Schur stable if and only
if both diagonal blocks `A` and `D` are Schur stable. -/
public theorem isSchurStable_fromBlocks_zero₁₂_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    (Matrix.fromBlocks A 0 C D).IsSchurStable ↔ A.IsSchurStable ∧ D.IsSchurStable := by
  simp_rw [isSchurStable_iff_isDiscreteAttracting_toLin']
  exact Dynamics.isDiscreteAttracting_toLin'_fromBlocks_zero₁₂_iff A C D

private lemma tendsto_matrix_zero_iff {r c : Type*} {f : ℕ → Matrix r c ℝ} :
    Tendsto f atTop (𝓝 0) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) atTop (𝓝 0) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-- A uniformly sized block-diagonal real matrix `Matrix.blockDiagonal B` is Schur stable if and
only if every diagonal block `B i` is Schur stable. -/
public theorem isSchurStable_blockDiagonal_iff {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] (B : o → Matrix m m ℝ) :
    (Matrix.blockDiagonal B).IsSchurStable ↔ ∀ i, (B i).IsSchurStable := by
  simp_rw [isSchurStable_iff, tendsto_matrix_zero_iff]
  constructor
  · intro h l i j
    have hij := h (i, l) (j, l)
    refine hij.congr fun k ↦ ?_
    rw [← Matrix.blockDiagonal_pow]
    change Matrix.blockDiagonal (fun x ↦ B x ^ k) (i, l) (j, l) = (B l ^ k) i j
    rw [Matrix.blockDiagonal_apply_eq]
  · rintro h ⟨i, o₁⟩ ⟨j, o₂⟩
    rcases eq_or_ne o₁ o₂ with rfl | hne
    · refine (h o₁ i j).congr fun k ↦ ?_
      rw [← Matrix.blockDiagonal_pow]
      change (B o₁ ^ k) i j = Matrix.blockDiagonal (fun x ↦ B x ^ k) (i, o₁) (j, o₁)
      rw [Matrix.blockDiagonal_apply_eq]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [← Matrix.blockDiagonal_pow, Matrix.blockDiagonal_apply_ne _ _ _ hne]

/-- A dependently sized block-diagonal real matrix `Matrix.blockDiagonal' B` is Schur stable if
and only if every diagonal block `B i` is Schur stable. -/
public theorem isSchurStable_blockDiagonal'_iff {o : Type*} {m : o → Type*} [Fintype o]
    [DecidableEq o] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i, Matrix (m i) (m i) ℝ) :
    (Matrix.blockDiagonal' B).IsSchurStable ↔ ∀ i, (B i).IsSchurStable := by
  simp_rw [isSchurStable_iff, tendsto_matrix_zero_iff]
  constructor
  · intro h l i j
    have hij := h ⟨l, i⟩ ⟨l, j⟩
    refine hij.congr fun k ↦ ?_
    rw [← Matrix.blockDiagonal'_pow]
    change Matrix.blockDiagonal' (fun x ↦ B x ^ k) ⟨l, i⟩ ⟨l, j⟩ = (B l ^ k) i j
    rw [Matrix.blockDiagonal'_apply_eq]
  · rintro h ⟨o₁, i⟩ ⟨o₂, j⟩
    rcases eq_or_ne o₁ o₂ with rfl | hne
    · refine (h o₁ i j).congr fun k ↦ ?_
      rw [← Matrix.blockDiagonal'_pow]
      change (B o₁ ^ k) i j = Matrix.blockDiagonal' (fun x ↦ B x ^ k) ⟨o₁, i⟩ ⟨o₁, j⟩
      rw [Matrix.blockDiagonal'_apply_eq]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [← Matrix.blockDiagonal'_pow, Matrix.blockDiagonal'_apply_ne _ _ _ hne]

/-- An upper block-triangular reference-augmented system `Matrix.fromBlocks A B 0 (lam • 1)` is
Schur stable whenever `A` is Schur stable and `|lam| < 1`. -/
public theorem isSchurStable_augSystem {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {lam : ℝ}
    (hA : A.IsSchurStable) (hlam : |lam| < 1) :
    (Matrix.fromBlocks A B 0 (lam • (1 : Matrix m m ℝ))).IsSchurStable :=
  (isSchurStable_fromBlocks_zero₂₁_iff A B (lam • (1 : Matrix m m ℝ))).mpr
    ⟨hA, isSchurStable_smul_one hlam⟩

private lemma twoD_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.charpoly =
      Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
  rw [Matrix.det_fin_two]
  ring

private lemma abs_lt_one_and_abs_lt_one_iff (r₁ r₂ : ℝ) :
    |r₁| < 1 ∧ |r₂| < 1 ↔ |r₁ + r₂| < 1 + r₁ * r₂ ∧ r₁ * r₂ < 1 := by
  rw [abs_lt, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  · rintro ⟨⟨htl, htu⟩, hdet⟩
    have hpos_sub : 0 < (1 - r₁) * (1 - r₂) := by linarith
    have hpos_add : 0 < (1 + r₁) * (1 + r₂) := by linarith
    have hr1u : r₁ < 1 := by
      by_contra! hle
      have hr2gt : 1 < r₂ := by nlinarith
      nlinarith
    have hr2u : r₂ < 1 := by
      by_contra! hle
      have hr1gt : 1 < r₁ := by nlinarith
      nlinarith
    have hr1l : -1 < r₁ := by
      by_contra! hle
      have hr2lt : r₂ < -1 := by nlinarith
      nlinarith
    have hr2l : -1 < r₂ := by
      by_contra! hle
      have hr1lt : r₁ < -1 := by nlinarith
      nlinarith
    exact ⟨⟨hr1l, hr1u⟩, ⟨hr2l, hr2u⟩⟩

/-- **Jury's 2D Schur stability criterion**: a real $2 \times 2$ matrix `A` is Schur stable if
and only if $|\mathrm{tr}(A)| < 1 + \det(A)$ and $\det(A) < 1$. -/
public theorem isSchurStable_fin_two_abs_trace_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.IsSchurStable ↔ |A.trace| < 1 + A.det ∧ A.det < 1 := by
  let w : ℂ := (A.trace : ℂ) ^ 2 - 4 * (A.det : ℂ)
  have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C w).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) w]
    norm_num
  obtain ⟨s, hs⟩ := Complex.exists_root hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hs
  let z₁ : ℂ := ((A.trace : ℂ) + s) / 2
  let z₂ : ℂ := ((A.trace : ℂ) - s) / 2
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔ z = z₁ ∨ z = z₂ := by
    intro z
    rw [← Matrix.spectrum_toLin',
      Module.End.mem_spectrum_iff_isRoot_charpoly (Matrix.toLin' (A.map Complex.ofRealHom)) z,
      Matrix.charpoly_toLin', Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map]
    have haeval :
        Polynomial.eval₂ Complex.ofRealHom z A.charpoly = Polynomial.aeval z A.charpoly := rfl
    rw [haeval, twoD_charpoly_eq A]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap]
    have hfact : z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = (z - z₁) * (z - z₂) := by
      dsimp only [z₁, z₂]
      linear_combination (1 / 4 : ℂ) * hs
    rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  have hnorm_iff :
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1) ↔ ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 := by
    simp_rw [hspec]
    exact ⟨fun h ↦ ⟨h z₁ (Or.inl rfl), h z₂ (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ _ hμ ↦ hμ.elim (fun heq ↦ heq ▸ h1) (fun heq ↦ heq ▸ h2)⟩
  rw [hnorm_iff]
  have hsum : z₁ + z₂ = (A.trace : ℂ) := by dsimp only [z₁, z₂]; ring
  have hprod : z₁ * z₂ = (A.det : ℂ) := by
    dsimp only [z₁, z₂]
    linear_combination -(1 / 4 : ℂ) * hs
  have him1 : z₁.im + z₂.im = 0 := by simpa using congrArg Complex.im hsum
  have him2 : z₁.re * z₂.im + z₁.im * z₂.re = 0 := by simpa using congrArg Complex.im hprod
  have hz2im : z₂.im = -z₁.im := eq_neg_of_add_eq_zero_right him1
  have him_mul : z₁.im * (z₂.re - z₁.re) = 0 := by rw [hz2im] at him2; linarith
  rcases mul_eq_zero.mp him_mul with hz1im | hzre
  · have hz2im0 : z₂.im = 0 := by linarith
    let r₁ : ℝ := z₁.re
    let r₂ : ℝ := z₂.re
    have hz1_eq : z₁ = (r₁ : ℂ) := Complex.ext rfl hz1im
    have hz2_eq : z₂ = (r₂ : ℂ) := Complex.ext rfl hz2im0
    have htr : A.trace = r₁ + r₂ := by
      have hre := congrArg Complex.re hsum
      simpa [r₁, r₂] using hre.symm
    have hdet : A.det = r₁ * r₂ := by
      have hre := congrArg Complex.re hprod
      simpa [r₁, r₂, hz1im, hz2im0] using hre.symm
    rw [hz1_eq, hz2_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      htr, hdet]
    exact abs_lt_one_and_abs_lt_one_iff r₁ r₂
  · have hz2_eq : z₂ = star z₁ := Complex.ext (sub_eq_zero.mp hzre) hz2im
    have htr : A.trace = 2 * z₁.re := by
      have hre := congrArg Complex.re hsum
      have hz2re : z₂.re = z₁.re := sub_eq_zero.mp hzre
      simp only [Complex.add_re, Complex.ofReal_re, hz2re] at hre
      linarith
    have hdet : A.det = ‖z₁‖ ^ 2 := by
      have hconj : z₁ * star z₁ = ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
        change z₁ * starRingEnd ℂ z₁ = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hz2_eq, hconj] at hprod
      exact (Complex.ofReal_inj.mp hprod).symm
    rw [hz2_eq, norm_star, and_self, htr, hdet]
    constructor
    · intro hn
      have hre : |2 * z₁.re| ≤ 2 * ‖z₁‖ := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z₁) (by norm_num)
      have hsq : ‖z₁‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₁]
      have hquad : 2 * ‖z₁‖ < 1 + ‖z₁‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖z₁‖)]
      exact ⟨lt_of_le_of_lt hre hquad, hsq⟩
    · rintro ⟨_, hdet_lt⟩
      nlinarith [norm_nonneg z₁]

end BlockSchurStability

/-! ### 2. Maximal output admissible sets, precursor iteration, and invariance -/

section OutputAdmissibleDefinitions

variable {R n m : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- The $k$-step finite-horizon output admissible set
$O_k(A, C, Y) = \{x \in R^n : \forall j \le k,\ (C A^j) x \in Y\}$ of the autonomous linear
system $x_{t+1} = A x_t$ with output $y_t = C x_t$. -/
def finiteOutputAdmissibleSet (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R))
    (k : ℕ) : Set (n → R) :=
  {x : n → R | ∀ j ≤ k, (C * A ^ j) *ᵥ x ∈ Y}

/-- Definitional characterization of `Matrix.finiteOutputAdmissibleSet`. -/
theorem finiteOutputAdmissibleSet_def (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R))
    (k : ℕ) :
    finiteOutputAdmissibleSet A C Y k = {x : n → R | ∀ j ≤ k, (C * A ^ j) *ᵥ x ∈ Y} := rfl

/-- Membership characterization of `Matrix.finiteOutputAdmissibleSet`. -/
@[simp, grind =]
lemma mem_finiteOutputAdmissibleSet_iff {A : Matrix n n R} {C : Matrix m n R}
    {Y : Set (m → R)} {k : ℕ} {x : n → R} :
    x ∈ finiteOutputAdmissibleSet A C Y k ↔ ∀ j ≤ k, (C * A ^ j) *ᵥ x ∈ Y := Iff.rfl

/-- The maximal output admissible set
$O_\infty(A, C, Y) = \{x \in R^n : \forall j \in \mathbb{N},\ (C A^j) x \in Y\}$ of the
autonomous linear system $x_{t+1} = A x_t$ with output $y_t = C x_t$. -/
def maxOutputAdmissibleSet (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R)) :
    Set (n → R) :=
  {x : n → R | ∀ j : ℕ, (C * A ^ j) *ᵥ x ∈ Y}

/-- Definitional characterization of `Matrix.maxOutputAdmissibleSet`. -/
theorem maxOutputAdmissibleSet_def (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R)) :
    maxOutputAdmissibleSet A C Y = {x : n → R | ∀ j : ℕ, (C * A ^ j) *ᵥ x ∈ Y} := rfl

/-- Membership characterization of `Matrix.maxOutputAdmissibleSet`. -/
@[simp, grind =]
lemma mem_maxOutputAdmissibleSet_iff {A : Matrix n n R} {C : Matrix m n R} {Y : Set (m → R)}
    {x : n → R} :
    x ∈ maxOutputAdmissibleSet A C Y ↔ ∀ j : ℕ, (C * A ^ j) *ᵥ x ∈ Y := Iff.rfl

/-- Predicate that the maximal output admissible set $O_\infty(A, C, Y)$ is finitely determined,
meaning $O_\infty(A, C, Y) = O_k(A, C, Y)$ for some finite horizon $k \in \mathbb{N}$. -/
def IsFinitelyDetermined (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R)) : Prop :=
  ∃ k : ℕ, maxOutputAdmissibleSet A C Y = finiteOutputAdmissibleSet A C Y k

/-- Definitional characterization of `Matrix.IsFinitelyDetermined`. -/
theorem isFinitelyDetermined_def (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R)) :
    IsFinitelyDetermined A C Y =
      (∃ k : ℕ, maxOutputAdmissibleSet A C Y = finiteOutputAdmissibleSet A C Y k) := rfl

/-- Equivalence characterizing `Matrix.IsFinitelyDetermined`. -/
@[simp, grind =]
lemma isFinitelyDetermined_iff {A : Matrix n n R} {C : Matrix m n R} {Y : Set (m → R)} :
    IsFinitelyDetermined A C Y ↔
      ∃ k : ℕ, maxOutputAdmissibleSet A C Y = finiteOutputAdmissibleSet A C Y k := Iff.rfl

end OutputAdmissibleDefinitions

section PolyhedralDefinitions

/-- Polyhedral output constraint set $\{y \in \mathbb{R}^m : \forall i,\ y_i \le h_i\}$. -/
def polyOutputSet {m : Type*} (h : m → ℝ) : Set (m → ℝ) :=
  {y : m → ℝ | ∀ i, y i ≤ h i}

/-- Definitional characterization of `Matrix.polyOutputSet`. -/
theorem polyOutputSet_def {m : Type*} (h : m → ℝ) :
    polyOutputSet h = {y : m → ℝ | ∀ i, y i ≤ h i} := rfl

/-- Membership characterization of `Matrix.polyOutputSet`. -/
@[simp, grind =]
lemma mem_polyOutputSet_iff {m : Type*} {h : m → ℝ} {y : m → ℝ} :
    y ∈ polyOutputSet h ↔ ∀ i, y i ≤ h i := Iff.rfl

/-- Polyhedral $k$-step finite-horizon output admissible set
$O_k(A, C, \{y : y \le h\})$. -/
def polyFiniteOutputAdmissibleSet {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : m → ℝ) (k : ℕ) : Set (n → ℝ) :=
  finiteOutputAdmissibleSet A C (polyOutputSet h) k

/-- Definitional characterization of `Matrix.polyFiniteOutputAdmissibleSet`. -/
theorem polyFiniteOutputAdmissibleSet_def {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : m → ℝ) (k : ℕ) :
    polyFiniteOutputAdmissibleSet A C h k =
      finiteOutputAdmissibleSet A C (polyOutputSet h) k := rfl

/-- Membership characterization of `Matrix.polyFiniteOutputAdmissibleSet`. -/
@[simp, grind =]
lemma mem_polyFiniteOutputAdmissibleSet_iff {n m : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix m n ℝ} {h : m → ℝ} {k : ℕ} {x : n → ℝ} :
    x ∈ polyFiniteOutputAdmissibleSet A C h k ↔
      ∀ j ≤ k, ∀ i, ((C * A ^ j) *ᵥ x) i ≤ h i := Iff.rfl

/-- Polyhedral maximal output admissible set $O_\infty(A, C, \{y : y \le h\})$. -/
def polyMaxOutputAdmissibleSet {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : m → ℝ) : Set (n → ℝ) :=
  maxOutputAdmissibleSet A C (polyOutputSet h)

/-- Definitional characterization of `Matrix.polyMaxOutputAdmissibleSet`. -/
theorem polyMaxOutputAdmissibleSet_def {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : m → ℝ) :
    polyMaxOutputAdmissibleSet A C h = maxOutputAdmissibleSet A C (polyOutputSet h) := rfl

/-- Membership characterization of `Matrix.polyMaxOutputAdmissibleSet`. -/
@[simp, grind =]
lemma mem_polyMaxOutputAdmissibleSet_iff {n m : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix m n ℝ} {h : m → ℝ} {x : n → ℝ} :
    x ∈ polyMaxOutputAdmissibleSet A C h ↔
      ∀ j : ℕ, ∀ i, ((C * A ^ j) *ᵥ x) i ≤ h i := Iff.rfl

end PolyhedralDefinitions

section OutputAdmissibleStructure

variable {R n m : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- At horizon $0$, `Matrix.finiteOutputAdmissibleSet A C Y 0` is $\{x : C x \in Y\}$. -/
theorem finiteOutputAdmissibleSet_zero (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R)) :
    finiteOutputAdmissibleSet A C Y 0 = {x : n → R | C *ᵥ x ∈ Y} := by
  ext x
  simp

/-- One-step horizon extension formula for `Matrix.finiteOutputAdmissibleSet`:
$O_{k+1}(A, C, Y) = O_k(A, C, Y) \cap \{x : (C A^{k+1}) x \in Y\}$. -/
theorem finiteOutputAdmissibleSet_succ (A : Matrix n n R) (C : Matrix m n R) (Y : Set (m → R))
    (k : ℕ) :
    finiteOutputAdmissibleSet A C Y (k + 1) =
      finiteOutputAdmissibleSet A C Y k ∩ {x : n → R | (C * A ^ (k + 1)) *ᵥ x ∈ Y} := by
  ext x
  simp only [mem_finiteOutputAdmissibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Nat.le_succ_iff]
  exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), h (k + 1) (Or.inr rfl)⟩,
    fun ⟨hk, hsucc⟩ j hj ↦ hj.elim (hk j) (fun heq ↦ heq ▸ hsucc)⟩

/-- Preimage recurrence for `Matrix.finiteOutputAdmissibleSet`:
$O_{k+1}(A, C, Y) = \{x : A x \in O_k(A, C, Y)\} \cap O_k(A, C, Y)$. -/
theorem finiteOutputAdmissibleSet_succ_eq_preimage_inter (A : Matrix n n R) (C : Matrix m n R)
    (Y : Set (m → R)) (k : ℕ) :
    finiteOutputAdmissibleSet A C Y (k + 1) =
      {x : n → R | A *ᵥ x ∈ finiteOutputAdmissibleSet A C Y k} ∩
        finiteOutputAdmissibleSet A C Y k := by
  ext x
  simp only [mem_finiteOutputAdmissibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ h j (Nat.le_succ_of_le hj)⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
    exact h (j + 1) (Nat.succ_le_succ hj)
  · rintro ⟨hpre, hx⟩ j hj
    cases j with
    | zero => exact hx 0 (Nat.zero_le k)
    | succ j =>
      have hj' := hpre j (Nat.le_of_succ_le_succ hj)
      rwa [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ] at hj'

/-- Antitonicity of `Matrix.finiteOutputAdmissibleSet` with respect to the horizon $k$. -/
theorem finiteOutputAdmissibleSet_antitone (A : Matrix n n R) (C : Matrix m n R)
    (Y : Set (m → R)) :
    Antitone (finiteOutputAdmissibleSet A C Y) :=
  fun _ _ hkl _ hx j hj ↦ hx j (hj.trans hkl)

/-- Every finite-horizon output admissible set contains the maximal output admissible set. -/
theorem maxOutputAdmissibleSet_subset_finite (A : Matrix n n R) (C : Matrix m n R)
    (Y : Set (m → R)) (k : ℕ) :
    maxOutputAdmissibleSet A C Y ⊆ finiteOutputAdmissibleSet A C Y k :=
  fun _ hx j _ ↦ hx j

/-- The maximal output admissible set equals the countable intersection of all finite-horizon
output admissible sets. -/
theorem maxOutputAdmissibleSet_eq_iInter (A : Matrix n n R) (C : Matrix m n R)
    (Y : Set (m → R)) :
    maxOutputAdmissibleSet A C Y = ⋂ k : ℕ, finiteOutputAdmissibleSet A C Y k := by
  ext x
  simp only [mem_maxOutputAdmissibleSet_iff, Set.mem_iInter, mem_finiteOutputAdmissibleSet_iff]
  exact ⟨fun h _ j _ ↦ h j, fun h j ↦ h j j le_rfl⟩

/-- Exact bridge identifying `Matrix.finiteOutputAdmissibleSet` with the autonomous precursor
iteration `Dynamics.robustPrecursorAutIter`. -/
theorem finiteOutputAdmissibleSet_eq_robustPrecursorAutIter (A : Matrix n n R)
    (C : Matrix m n R) (Y : Set (m → R)) (k : ℕ) :
    finiteOutputAdmissibleSet A C Y k =
      Dynamics.robustPrecursorAutIter (fun x (_ : Unit) ↦ A *ᵥ x)
        {x : n → R | C *ᵥ x ∈ Y} Set.univ k := by
  induction k with
  | zero => exact finiteOutputAdmissibleSet_zero A C Y
  | succ k ih =>
    rw [finiteOutputAdmissibleSet_succ_eq_preimage_inter, Dynamics.robustPrecursorAutIter_succ,
      ih]
    congr 1
    ext x
    simp

/-- The maximal output admissible set $O_\infty(A, C, Y)$ is a positive invariant set for
$x \mapsto A x$ inside $\{x : C x \in Y\}$. -/
theorem isPositiveInvariantSet_maxOutputAdmissibleSet (A : Matrix n n R) (C : Matrix m n R)
    (Y : Set (m → R)) :
    Dynamics.IsPositiveInvariantSet (fun x ↦ A *ᵥ x) {x : n → R | C *ᵥ x ∈ Y}
      (maxOutputAdmissibleSet A C Y) := by
  refine ⟨fun x hx ↦ ?_, fun x hx j ↦ ?_⟩
  · simpa using hx 0
  · change (C * A ^ j) *ᵥ (A *ᵥ x) ∈ Y
    rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
    exact hx (j + 1)

/-- `Matrix.maxOutputAdmissibleSet A C Y` is the greatest positive invariant set for $x \mapsto A x$
contained in $\{x : C x \in Y\}$. -/
theorem isGreatest_maxOutputAdmissibleSet (A : Matrix n n R) (C : Matrix m n R)
    (Y : Set (m → R)) :
    IsGreatest
      {Ω : Set (n → R) |
        Dynamics.IsPositiveInvariantSet (fun x ↦ A *ᵥ x) {x : n → R | C *ᵥ x ∈ Y} Ω}
      (maxOutputAdmissibleSet A C Y) := by
  refine ⟨isPositiveInvariantSet_maxOutputAdmissibleSet A C Y, fun Ω hΩ x hx j ↦ ?_⟩
  have hpow : (A ^ j) *ᵥ x ∈ Ω := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact hΩ.2 _ ih
  rw [← mulVec_mulVec]
  exact hΩ.1 hpow

/-- Finite determinability equivalence: $O_\infty(A, C, Y)$ is finitely determined if and only
if two consecutive finite-horizon iterates coincide ($O_{k+1} = O_k$). -/
theorem isFinitelyDetermined_iff_exists_succ_eq (A : Matrix n n R) (C : Matrix m n R)
    (Y : Set (m → R)) :
    IsFinitelyDetermined A C Y ↔
      ∃ k : ℕ, finiteOutputAdmissibleSet A C Y (k + 1) = finiteOutputAdmissibleSet A C Y k := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Set.Subset.antisymm (finiteOutputAdmissibleSet_antitone A C Y (Nat.le_succ k)) ?_⟩
    rw [← hk]
    exact maxOutputAdmissibleSet_subset_finite A C Y (k + 1)
  · rintro ⟨k, hfix⟩
    refine ⟨k, ?_⟩
    let g : (n → R) → Unit → (n → R) := fun x _ ↦ A *ᵥ x
    let 𝕏 : Set (n → R) := {x : n → R | C *ᵥ x ∈ Y}
    have hfix' : Dynamics.robustPrecursorAutIter g 𝕏 Set.univ (k + 1) =
        Dynamics.robustPrecursorAutIter g 𝕏 Set.univ k := by
      rw [← finiteOutputAdmissibleSet_eq_robustPrecursorAutIter,
        ← finiteOutputAdmissibleSet_eq_robustPrecursorAutIter]
      exact hfix
    have hgreat_iter := Dynamics.isGreatest_robustPrecursorAutIter_of_succ_eq hfix'
    rw [← finiteOutputAdmissibleSet_eq_robustPrecursorAutIter] at hgreat_iter
    have hgreat_pos :
        IsGreatest
          {Ω : Set (n → R) | Dynamics.IsPositiveInvariantSet (fun x ↦ A *ᵥ x) 𝕏 Ω}
          (finiteOutputAdmissibleSet A C Y k) := by
      refine ⟨⟨hgreat_iter.1.1, fun x hx ↦ hgreat_iter.1.2 x hx () (Set.mem_univ ())⟩,
        fun Ω hΩ ↦ hgreat_iter.2 ⟨hΩ.1, fun x hx _ _ ↦ hΩ.2 x hx⟩⟩
    exact (isGreatest_maxOutputAdmissibleSet A C Y).unique hgreat_pos

end OutputAdmissibleStructure

section PolyhedralStructure

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- At horizon $0$, `Matrix.polyFiniteOutputAdmissibleSet A C h 0` is
$\{x : \forall i,\ (C x)_i \le h_i\}$. -/
theorem polyFiniteOutputAdmissibleSet_zero (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : m → ℝ) :
    polyFiniteOutputAdmissibleSet A C h 0 = {x : n → ℝ | ∀ i, (C *ᵥ x) i ≤ h i} :=
  finiteOutputAdmissibleSet_zero A C (polyOutputSet h)

/-- One-step horizon extension formula for `Matrix.polyFiniteOutputAdmissibleSet`. -/
theorem polyFiniteOutputAdmissibleSet_succ (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : m → ℝ)
    (k : ℕ) :
    polyFiniteOutputAdmissibleSet A C h (k + 1) =
      polyFiniteOutputAdmissibleSet A C h k ∩
        {x : n → ℝ | ∀ i, ((C * A ^ (k + 1)) *ᵥ x) i ≤ h i} :=
  finiteOutputAdmissibleSet_succ A C (polyOutputSet h) k

/-- Antitonicity of `Matrix.polyFiniteOutputAdmissibleSet` in the horizon $k$. -/
theorem polyFiniteOutputAdmissibleSet_antitone (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (h : m → ℝ) :
    Antitone (polyFiniteOutputAdmissibleSet A C h) :=
  finiteOutputAdmissibleSet_antitone A C (polyOutputSet h)

/-- Every polyhedral finite-horizon output admissible set contains
`Matrix.polyMaxOutputAdmissibleSet A C h`. -/
theorem polyMaxOutputAdmissibleSet_subset_finite (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (h : m → ℝ) (k : ℕ) :
    polyMaxOutputAdmissibleSet A C h ⊆ polyFiniteOutputAdmissibleSet A C h k :=
  maxOutputAdmissibleSet_subset_finite A C (polyOutputSet h) k

/-- Countable intersection characterization of `Matrix.polyMaxOutputAdmissibleSet`. -/
theorem polyMaxOutputAdmissibleSet_eq_iInter (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (h : m → ℝ) :
    polyMaxOutputAdmissibleSet A C h = ⋂ k : ℕ, polyFiniteOutputAdmissibleSet A C h k :=
  maxOutputAdmissibleSet_eq_iInter A C (polyOutputSet h)

end PolyhedralStructure

section TopologicalConvexity

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Closedness of `Matrix.finiteOutputAdmissibleSet A C Y k` whenever `Y` is closed. -/
theorem isClosed_finiteOutputAdmissibleSet (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Y : Set (m → ℝ)} (hY : IsClosed Y) (k : ℕ) :
    IsClosed (finiteOutputAdmissibleSet A C Y k) := by
  have heq : finiteOutputAdmissibleSet A C Y k =
      ⋂ j ∈ Finset.range (k + 1), ((C * A ^ j).mulVecLin) ⁻¹' Y := by
    ext x
    simp
  rw [heq]
  exact isClosed_biInter fun j _ ↦
    hY.preimage (LinearMap.continuous_of_finiteDimensional ((C * A ^ j).mulVecLin))

/-- Closedness of `Matrix.maxOutputAdmissibleSet A C Y` whenever `Y` is closed. -/
theorem isClosed_maxOutputAdmissibleSet (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Y : Set (m → ℝ)} (hY : IsClosed Y) :
    IsClosed (maxOutputAdmissibleSet A C Y) := by
  have heq : maxOutputAdmissibleSet A C Y = ⋂ j : ℕ, ((C * A ^ j).mulVecLin) ⁻¹' Y := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun j ↦
    hY.preimage (LinearMap.continuous_of_finiteDimensional ((C * A ^ j).mulVecLin))

/-- Convexity of `Matrix.finiteOutputAdmissibleSet A C Y k` whenever `Y` is convex. -/
theorem convex_finiteOutputAdmissibleSet (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Y : Set (m → ℝ)} (hY : Convex ℝ Y) (k : ℕ) :
    Convex ℝ (finiteOutputAdmissibleSet A C Y k) := by
  have heq : finiteOutputAdmissibleSet A C Y k =
      ⋂ j ∈ Finset.range (k + 1), ((C * A ^ j).mulVecLin) ⁻¹' Y := by
    ext x
    simp
  rw [heq]
  exact convex_iInter fun j ↦ convex_iInter fun _ ↦
    hY.linear_preimage ((C * A ^ j).mulVecLin)

/-- Convexity of `Matrix.maxOutputAdmissibleSet A C Y` whenever `Y` is convex. -/
theorem convex_maxOutputAdmissibleSet (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Y : Set (m → ℝ)} (hY : Convex ℝ Y) :
    Convex ℝ (maxOutputAdmissibleSet A C Y) := by
  have heq : maxOutputAdmissibleSet A C Y = ⋂ j : ℕ, ((C * A ^ j).mulVecLin) ⁻¹' Y := by
    ext x
    simp
  rw [heq]
  exact convex_iInter fun j ↦ hY.linear_preimage ((C * A ^ j).mulVecLin)

/-- Closedness of the polyhedral output set `Matrix.polyOutputSet h`. -/
theorem isClosed_polyOutputSet (h : m → ℝ) : IsClosed (polyOutputSet h) := by
  have heq : polyOutputSet h = ⋂ i : m, (fun y : m → ℝ ↦ y i) ⁻¹' Set.Iic (h i) := by
    ext y
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_apply i)

/-- Convexity of the polyhedral output set `Matrix.polyOutputSet h`. -/
theorem convex_polyOutputSet (h : m → ℝ) : Convex ℝ (polyOutputSet h) := by
  refine convex_iff_forall_pos.mpr fun y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * y₁ i + b * y₂ i
      ≤ a * h i + b * h i :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) ha.le)
          (mul_le_mul_of_nonneg_left (hy₂ i) hb.le)
    _ = (a + b) * h i := (add_mul a b (h i)).symm
    _ = h i := by rw [hab, one_mul]

/-- Closedness of the polyhedral maximal output admissible set
`Matrix.polyMaxOutputAdmissibleSet A C h`. -/
theorem isClosed_polyMaxOutputAdmissibleSet (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (h : m → ℝ) :
    IsClosed (polyMaxOutputAdmissibleSet A C h) :=
  isClosed_maxOutputAdmissibleSet A C (isClosed_polyOutputSet h)

/-- Convexity of the polyhedral maximal output admissible set
`Matrix.polyMaxOutputAdmissibleSet A C h`. -/
theorem convex_polyMaxOutputAdmissibleSet (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : m → ℝ) :
    Convex ℝ (polyMaxOutputAdmissibleSet A C h) :=
  convex_maxOutputAdmissibleSet A C (convex_polyOutputSet h)

end TopologicalConvexity

/-! ### 3. Gilbert–Tan finite determinability and polyhedral specialization -/

section GilbertTanTheorem

private lemma norm_mulVec_apply_le {n m : Type*} [Fintype n] (M : Matrix m n ℝ) (x : n → ℝ)
    (i : m) :
    ‖(M *ᵥ x) i‖ ≤ (∑ j : n, ‖M i j‖) * ‖x‖ := by
  rw [mulVec, dotProduct]
  calc ‖∑ j : n, M i j * x j‖
      ≤ ∑ j : n, ‖M i j * x j‖ := norm_sum_le _ _
    _ = ∑ j : n, ‖M i j‖ * ‖x j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ j : n, ‖M i j‖ * ‖x‖ := by
        gcongr with j _
        exact norm_le_pi_norm x j
    _ = (∑ j : n, ‖M i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Core finite-determinability engine: if `A` is Schur stable, `(0 : m → ℝ) ∈ interior Y`, and
some finite-horizon iterate `finiteOutputAdmissibleSet A C Y k₀` is bounded, then
`maxOutputAdmissibleSet A C Y = finiteOutputAdmissibleSet A C Y k` for some `k : ℕ`. -/
theorem exists_maxOutputAdmissibleSet_eq_finite_of_isBounded {n m : Type*} [Fintype n]
    [DecidableEq n] [Finite m] {A : Matrix n n ℝ} {C : Matrix m n ℝ} {Y : Set (m → ℝ)}
    (hA : A.IsSchurStable) (h0 : (0 : m → ℝ) ∈ interior Y) {k₀ : ℕ}
    (hbdd : Bornology.IsBounded (finiteOutputAdmissibleSet A C Y k₀)) :
    ∃ k : ℕ, maxOutputAdmissibleSet A C Y = finiteOutputAdmissibleSet A C Y k := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [← isFinitelyDetermined_iff, isFinitelyDetermined_iff_exists_succ_eq]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : m → ℝ) h0
  have hballY : Metric.ball (0 : m → ℝ) ε ⊆ Y := hball.trans interior_subset
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  have hrow_tendsto :
      ∀ i : m, Tendsto (fun k : ℕ ↦ (∑ j : n, ‖(C * A ^ k) i j‖) * R) atTop (𝓝 0) := by
    intro i
    have hsum_tendsto :
        Tendsto (fun k : ℕ ↦ ∑ j : n, ‖(C * A ^ k) i j‖) atTop (𝓝 0) := by
      have h0sum : (0 : ℝ) = ∑ _j : n, (0 : ℝ) := by simp
      rw [h0sum]
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hcont : Continuous (fun M : Matrix n n ℝ ↦ ‖(C * M) i j‖) :=
        ((continuous_apply_apply i j).comp (continuous_const.matrix_mul continuous_id)).norm
      simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_apply, norm_zero] using
        (hcont.tendsto 0).comp (isSchurStable_iff.mp hA)
    simpa using hsum_tendsto.mul_const R
  have hev : ∀ᶠ k : ℕ in atTop,
      ∀ i : m, (∑ j : n, ‖(C * A ^ k) i j‖) * R < ε :=
    Filter.eventually_all.mpr fun i ↦ (tendsto_order.1 (hrow_tendsto i)).2 ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max k₀ K
  refine ⟨N, Set.Subset.antisymm (finiteOutputAdmissibleSet_antitone A C Y (Nat.le_succ N)) ?_⟩
  rw [finiteOutputAdmissibleSet_succ]
  refine Set.subset_inter Set.Subset.rfl fun x hx ↦ hballY ?_
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro i
  have hx0 : x ∈ finiteOutputAdmissibleSet A C Y k₀ :=
    finiteOutputAdmissibleSet_antitone A C Y (le_max_left k₀ K) hx
  have hxR : ‖x‖ ≤ R := hR x hx0
  have hsum_nonneg : 0 ≤ ∑ j : n, ‖(C * A ^ (N + 1)) i j‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖((C * A ^ (N + 1)) *ᵥ x) i‖
      ≤ (∑ j : n, ‖(C * A ^ (N + 1)) i j‖) * ‖x‖ := norm_mulVec_apply_le _ x i
    _ ≤ (∑ j : n, ‖(C * A ^ (N + 1)) i j‖) * R :=
        mul_le_mul_of_nonneg_left hxR hsum_nonneg
    _ < ε := hK (N + 1) ((le_max_right k₀ K).trans (Nat.le_succ N)) i

private lemma isBounded_finiteOutputAdmissibleSet_card {n m : Type*} [Fintype n] [DecidableEq n]
    [Finite m] {A : Matrix n n ℝ} {C : Matrix m n ℝ} {Y : Set (m → ℝ)}
    (hObs : Matrix.IsObservable A C) (hY : Bornology.IsBounded Y) :
    Bornology.IsBounded (finiteOutputAdmissibleSet A C Y (Fintype.card n)) := by
  let _ : Fintype m := Fintype.ofFinite m
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    let d : ℕ := Fintype.card n
    let Φ : (n → ℝ) → ℝ := fun x ↦ ∑ j ∈ Finset.range d, ‖(C * A ^ j) *ᵥ x‖
    have hΦ_cont : Continuous Φ := by
      refine continuous_finsetSum (Finset.range d) fun j _ ↦ ?_
      exact (LinearMap.continuous_of_finiteDimensional ((C * A ^ j).mulVecLin)).norm
    let e₀ : n → ℝ := Pi.single i₀ 1
    have he₀ : e₀ ∈ Metric.sphere (0 : n → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · by_cases hi : i = i₀ <;> simp [e₀, hi]
      · simpa [e₀] using norm_le_pi_norm e₀ i₀
    obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
      (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn ⟨e₀, he₀⟩ hΦ_cont.continuousOn
    have hc_pos : 0 < Φ x_min := by
      have hx_ne : x_min ≠ 0 := by
        intro h0
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx_min_mem
        exact zero_ne_one hx_min_mem
      have hnot_mem : x_min ∉ unobservableSubmoduleUpTo A C d := by
        rw [isObservable_iff_unobservableSubmoduleUpTo_card.mp hObs]
        exact hx_ne
      rw [mem_unobservableSubmoduleUpTo_iff] at hnot_mem
      push Not at hnot_mem
      obtain ⟨j, hj, hj_ne⟩ := hnot_mem
      exact lt_of_lt_of_le (norm_pos_iff.mpr hj_ne)
        (Finset.single_le_sum (fun k _ ↦ norm_nonneg ((C * A ^ k) *ᵥ x_min))
          (Finset.mem_range.mpr hj))
    have hΦ_smul : ∀ (r : ℝ) (x : n → ℝ), Φ (r • x) = |r| * Φ x := fun r x ↦ by
      simp only [Φ, mulVec_smul, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
    have hΦ_lower : ∀ x : n → ℝ, Φ x_min * ‖x‖ ≤ Φ x := by
      intro x
      by_cases hx : x = 0
      · rw [hx, norm_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : n → ℝ := ‖x‖⁻¹ • x
        have hu_mem : u ∈ Metric.sphere (0 : n → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          simp [u, norm_smul, hx_pos.ne']
        have hle : Φ x_min ≤ Φ u := hx_min hu_mem
        rw [hΦ_smul, abs_of_pos (inv_pos.mpr hx_pos)] at hle
        calc Φ x_min * ‖x‖
            ≤ (‖x‖⁻¹ * Φ x) * ‖x‖ := mul_le_mul_of_nonneg_right hle hx_pos.le
          _ = Φ x := by field_simp [hx_pos.ne']
    obtain ⟨R_Y, hR_Y⟩ := hY.exists_norm_le
    let R₀ : ℝ := max R_Y 0
    have hR₀_nonneg : 0 ≤ R₀ := le_max_right R_Y 0
    refine isBounded_iff_forall_norm_le.mpr ⟨(d : ℝ) * R₀ / Φ x_min, fun x hx ↦ ?_⟩
    rw [le_div_iff₀ hc_pos, mul_comm]
    have hΦ_upper : Φ x ≤ (d : ℝ) * R₀ := by
      calc Φ x
          = ∑ j ∈ Finset.range d, ‖(C * A ^ j) *ᵥ x‖ := rfl
        _ ≤ ∑ _j ∈ Finset.range d, R₀ := by
            gcongr with j hj
            exact (hR_Y _ (hx j (Finset.mem_range.mp hj).le)).trans (le_max_left R_Y 0)
        _ = (d : ℝ) * R₀ := by simp
    exact (hΦ_lower x).trans hΦ_upper
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine isBounded_iff_forall_norm_le.mpr ⟨0, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero]

/-- **Gilbert–Tan Finite Determinability Theorem**: if `A` is Schur stable, `(A, C)` is
observable, `Y` is bounded, and `(0 : m → ℝ) ∈ interior Y`, then the maximal output admissible
set equals a finite-horizon output admissible set `finiteOutputAdmissibleSet A C Y k` for some
`k : ℕ`. -/
theorem exists_maxOutputAdmissibleSet_eq_finite {n m : Type*} [Fintype n] [DecidableEq n]
    [Finite m] {A : Matrix n n ℝ} {C : Matrix m n ℝ} {Y : Set (m → ℝ)}
    (hA : A.IsSchurStable) (hObs : Matrix.IsObservable A C)
    (hY : Bornology.IsBounded Y) (h0 : (0 : m → ℝ) ∈ interior Y) :
    ∃ k : ℕ, maxOutputAdmissibleSet A C Y = finiteOutputAdmissibleSet A C Y k :=
  exists_maxOutputAdmissibleSet_eq_finite_of_isBounded hA h0
    (isBounded_finiteOutputAdmissibleSet_card hObs hY)

/-- When `∀ i, 0 < h i`, the origin `0 : m → ℝ` lies in the interior of
`Matrix.polyOutputSet h`. -/
theorem zero_mem_interior_polyOutputSet {m : Type*} [Finite m] {h : m → ℝ}
    (hh : ∀ i, 0 < h i) :
    (0 : m → ℝ) ∈ interior (polyOutputSet h) := by
  let U : Set (m → ℝ) := Set.pi Set.univ fun i ↦ Set.Iio (h i)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Iio
  have hU_sub : U ⊆ polyOutputSet h := fun y hy i ↦ (hy i (Set.mem_univ i)).le
  have h0U : (0 : m → ℝ) ∈ U := fun i _ ↦ hh i
  exact interior_maximal hU_sub hU_open h0U

/-- Automatic observability from bounded polyhedral constraints: if `∀ i, 0 ≤ h i` and the
polyhedral state constraint set $\{z \in \mathbb{R}^n : \forall i,\ (C z)_i \le h_i\}$ is
bounded, then `(A, C)` is observable for every `A : Matrix n n ℝ`. -/
theorem isObservable_of_isBounded_polyOutputSet {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {C : Matrix m n ℝ} {h : m → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hbdd : Bornology.IsBounded {z : n → ℝ | ∀ i, (C *ᵥ z) i ≤ h i}) :
    Matrix.IsObservable A C := by
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have hCx : C *ᵥ x = 0 := by simpa using hx 0
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  by_contra hx_ne
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let t : ℝ := (|R| + 1) / ‖x‖
  have ht_pos : 0 < t := div_pos (by positivity) hx_pos
  have hmem : t • x ∈ {z : n → ℝ | ∀ i, (C *ᵥ z) i ≤ h i} := fun i ↦ by
    rw [mulVec_smul, Pi.smul_apply, hCx, Pi.zero_apply, smul_zero]
    exact hh i
  have hle : ‖t • x‖ ≤ R := hR (t • x) hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hle
  have hcalc : t * ‖x‖ = |R| + 1 := by
    dsimp only [t]
    field_simp [hx_pos.ne']
  linarith [le_abs_self R]

/-- **Polyhedral Finite Determinability Theorem**: if `A` is Schur stable,
$\{z \in \mathbb{R}^n : \forall i,\ (C z)_i \le h_i\}$ is bounded, and `∀ i, 0 < h i`, then the
polyhedral maximal output admissible set equals `polyFiniteOutputAdmissibleSet A C h k` for some
`k : ℕ`. -/
theorem exists_polyMaxOutputAdmissibleSet_eq_finite {n m : Type*} [Fintype n] [DecidableEq n]
    [Finite m] {A : Matrix n n ℝ} {C : Matrix m n ℝ} {h : m → ℝ}
    (hA : A.IsSchurStable)
    (hbdd : Bornology.IsBounded {z : n → ℝ | ∀ i, (C *ᵥ z) i ≤ h i})
    (hh : ∀ i, 0 < h i) :
    ∃ k : ℕ, polyMaxOutputAdmissibleSet A C h = polyFiniteOutputAdmissibleSet A C h k := by
  have hbdd0 : Bornology.IsBounded (finiteOutputAdmissibleSet A C (polyOutputSet h) 0) := by
    simpa only [finiteOutputAdmissibleSet_zero, mem_polyOutputSet_iff] using hbdd
  exact exists_maxOutputAdmissibleSet_eq_finite_of_isBounded hA
    (zero_mem_interior_polyOutputSet hh) hbdd0

end GilbertTanTheorem

/-! ### 4. Concrete `Fin 2` positive and sharpness witnesses -/

section PlanarWitnesses

private noncomputable def jordanHalfMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2], ![0, 1 / 2]]

private noncomputable def boxHalfspaceMat : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

private lemma isSchurStable_jordanHalfMat : jordanHalfMat.IsSchurStable := by
  rw [isSchurStable_fin_two_abs_trace_iff]
  have htr : jordanHalfMat.trace = 1 := by
    simp [jordanHalfMat, Matrix.trace_fin_two]
    norm_num
  have hdet : jordanHalfMat.det = 1 / 4 := by
    simp [jordanHalfMat, Matrix.det_fin_two]
    norm_num
  rw [htr, hdet]
  norm_num

private lemma jordanHalfMat_pow (k : ℕ) :
    jordanHalfMat ^ k =
      Matrix.of ![![(1 / 2 : ℝ) ^ k, (k : ℝ) * (1 / 2 : ℝ) ^ k], ![0, (1 / 2 : ℝ) ^ k]] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordanHalfMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma boxHalfspaceMat_mulVec_le_iff (h : Fin 4 → ℝ) (z : Fin 2 → ℝ) :
    (∀ i, (boxHalfspaceMat *ᵥ z) i ≤ h i) ↔
      -h 1 ≤ z 0 ∧ z 0 ≤ h 0 ∧ -h 3 ≤ z 1 ∧ z 1 ≤ h 2 := by
  constructor
  · intro hz
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    simp [boxHalfspaceMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1l, h0u, h3l, h2u⟩ i
    fin_cases i <;>
      simp [boxHalfspaceMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

private lemma isCompact_boxHalfspace (h : Fin 4 → ℝ) :
    IsCompact {z : Fin 2 → ℝ | ∀ i, (boxHalfspaceMat *ᵥ z) i ≤ h i} := by
  have heq : {z : Fin 2 → ℝ | ∀ i, (boxHalfspaceMat *ᵥ z) i ≤ h i} =
      Set.pi Set.univ (fun i : Fin 2 ↦
        if i = 0 then Set.Icc (-h 1) (h 0) else Set.Icc (-h 3) (h 2)) := by
    ext z
    rw [Set.mem_ofPred_eq, boxHalfspaceMat_mulVec_le_iff, Set.mem_univ_pi, Fin.forall_fin_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Set.mem_Icc]
    tauto
  rw [heq]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- Positive `Fin 2` witness: for `jordanHalfMat` with symmetric unit box output bounds, all
hypotheses of the polyhedral finite determinability theorem hold and `polyMaxOutputAdmissibleSet`
is finitely determined. -/
theorem exists_polyMaxOutputAdmissibleSet_finitelyDetermined_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 4) (Fin 2) ℝ) (h : Fin 4 → ℝ),
      A.IsSchurStable ∧
      Matrix.IsObservable A C ∧
      Bornology.IsBounded {z : Fin 2 → ℝ | ∀ i, (C *ᵥ z) i ≤ h i} ∧
      (∀ i, 0 < h i) ∧
      ∃ k : ℕ, polyMaxOutputAdmissibleSet A C h = polyFiniteOutputAdmissibleSet A C h k := by
  let h : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hh_pos : ∀ i, 0 < h i := fun i ↦ by fin_cases i <;> norm_num [h]
  have hbdd : Bornology.IsBounded {z : Fin 2 → ℝ | ∀ i, (boxHalfspaceMat *ᵥ z) i ≤ h i} :=
    (isCompact_boxHalfspace h).isBounded
  have hObs : Matrix.IsObservable jordanHalfMat boxHalfspaceMat :=
    isObservable_of_isBounded_polyOutputSet jordanHalfMat (fun i ↦ (hh_pos i).le) hbdd
  exact ⟨jordanHalfMat, boxHalfspaceMat, h, isSchurStable_jordanHalfMat, hObs, hbdd, hh_pos,
    exists_polyMaxOutputAdmissibleSet_eq_finite isSchurStable_jordanHalfMat hbdd hh_pos⟩

/-- Sharpness witness 1 (zero right-hand side): for `A = !![1/2, 1/2; 0, 1/2]`, box+halfspace
`C`, and `h = ![0, 1, 1, 1]`, `A` is Schur stable, `(A, C)` is observable, the state constraint
set is compact, `0 ≤ h`, yet `polyMaxOutputAdmissibleSet A C h` is not finitely determined. -/
theorem exists_not_finitelyDetermined_zero_rhs_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 4) (Fin 2) ℝ) (h : Fin 4 → ℝ),
      A.IsSchurStable ∧
      Matrix.IsObservable A C ∧
      IsCompact {z : Fin 2 → ℝ | ∀ i, (C *ᵥ z) i ≤ h i} ∧
      (∀ i, 0 ≤ h i) ∧
      ¬ ∃ k : ℕ, polyMaxOutputAdmissibleSet A C h = polyFiniteOutputAdmissibleSet A C h k := by
  let h : Fin 4 → ℝ := ![0, 1, 1, 1]
  have hh_nonneg : ∀ i, 0 ≤ h i := fun i ↦ by fin_cases i <;> norm_num [h]
  have hcomp : IsCompact {z : Fin 2 → ℝ | ∀ i, (boxHalfspaceMat *ᵥ z) i ≤ h i} :=
    isCompact_boxHalfspace h
  have hObs : Matrix.IsObservable jordanHalfMat boxHalfspaceMat :=
    isObservable_of_isBounded_polyOutputSet jordanHalfMat hh_nonneg hcomp.isBounded
  refine ⟨jordanHalfMat, boxHalfspaceMat, h, isSchurStable_jordanHalfMat, hObs, hcomp,
    hh_nonneg, ?_⟩
  rintro ⟨k, hk⟩
  let x : Fin 2 → ℝ := ![-((k : ℝ) / (k + 1)), 1 / (k + 1)]
  have hx_eval : ∀ j : ℕ,
      (jordanHalfMat ^ j) *ᵥ x =
        ![((j : ℝ) - k) / ((k + 1 : ℝ) * 2 ^ j), 1 / ((k + 1 : ℝ) * 2 ^ j)] := by
    intro j
    rw [jordanHalfMat_pow j]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x]
      field_simp
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x]
  have hx_mem : x ∈ polyFiniteOutputAdmissibleSet jordanHalfMat boxHalfspaceMat h k := by
    intro j hj
    rw [mem_polyOutputSet_iff, ← mulVec_mulVec, hx_eval j, boxHalfspaceMat_mulVec_le_iff]
    have hj_le : (j : ℝ) ≤ k := Nat.cast_le.mpr hj
    have hk_le : (k : ℝ) ≤ (k + 1 : ℝ) * 2 ^ j := by
      have hpow_ge : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hden_pos : (0 : ℝ) < (k + 1 : ℝ) * 2 ^ j := by positivity
    have hh0 : h 0 = 0 := rfl
    have hh1 : h 1 = 1 := rfl
    have hh2 : h 2 = 1 := rfl
    have hh3 : h 3 = 1 := rfl
    rw [hh0, hh1, hh2, hh3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change -1 ≤ ((j : ℝ) - k) / ((k + 1 : ℝ) * 2 ^ j)
      rw [le_div_iff₀ hden_pos]
      linarith
    · change ((j : ℝ) - k) / ((k + 1 : ℝ) * 2 ^ j) ≤ 0
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj_le) hden_pos.le
    · change -1 ≤ 1 / ((k + 1 : ℝ) * 2 ^ j)
      exact le_trans (by norm_num) (div_nonneg zero_le_one hden_pos.le)
    · change 1 / ((k + 1 : ℝ) * 2 ^ j) ≤ 1
      rw [div_le_one hden_pos]
      have hpow_ge : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
  have hx_inf : x ∈ polyMaxOutputAdmissibleSet jordanHalfMat boxHalfspaceMat h := hk ▸ hx_mem
  have hsucc := hx_inf (k + 1) 0
  rw [← mulVec_mulVec, hx_eval (k + 1)] at hsucc
  simp only [boxHalfspaceMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    one_mul, zero_mul, add_zero, h] at hsucc
  have hpos : (0 : ℝ) < 1 / ((k + 1 : ℝ) * 2 ^ (k + 1)) := by positivity
  linarith

/-- Sharpness witness 2 (unbounded state constraint set): for `A = !![1/2, 1/2; 0, 1/2]`,
`C = !![1, 0]`, and `h = ![1]`, `A` is Schur stable, `(A, C)` is observable, `0 < h`, yet
`polyMaxOutputAdmissibleSet A C h` is not finitely determined. -/
theorem exists_not_finitelyDetermined_unbounded_output_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ) (h : Fin 1 → ℝ),
      A.IsSchurStable ∧
      Matrix.IsObservable A C ∧
      (∀ i, 0 < h i) ∧
      ¬ ∃ k : ℕ, polyMaxOutputAdmissibleSet A C h = polyFiniteOutputAdmissibleSet A C h k := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let h : Fin 1 → ℝ := ![1]
  have hh_pos : ∀ i, 0 < h i := fun i ↦ by fin_cases i; norm_num [h]
  have hObs : Matrix.IsObservable jordanHalfMat C := by
    rw [isObservable_iff_forall_eq_zero]
    intro x hx
    have hx0 : x 0 = 0 := by
      have h0 := congr_fun (hx 0) 0
      simpa [C, jordanHalfMat_pow 0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hx1 : x 1 = 0 := by
      have h1 := congr_fun (hx 1) 0
      simp only [C, jordanHalfMat_pow 1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply] at h1
      linarith
    ext i
    fin_cases i <;> assumption
  refine ⟨jordanHalfMat, C, h, isSchurStable_jordanHalfMat, hObs, hh_pos, ?_⟩
  rintro ⟨k, hk⟩
  let m_slope : ℝ := (2 : ℝ) ^ k + 1
  let x : Fin 2 → ℝ := ![(2 : ℝ) ^ k - k * m_slope, m_slope]
  have hx_eval : ∀ j : ℕ,
      ((C * jordanHalfMat ^ j) *ᵥ x) 0 =
        ((2 : ℝ) ^ k + ((j : ℝ) - k) * m_slope) / (2 : ℝ) ^ j := by
    intro j
    rw [← mulVec_mulVec, jordanHalfMat_pow j]
    have hhalf : (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ j := by rw [div_pow, one_pow]
    simp only [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, hhalf, x]
    field_simp
    ring
  have hx_mem : x ∈ polyFiniteOutputAdmissibleSet jordanHalfMat C h k := by
    intro j hj i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hx_eval j]
    simp only [Matrix.cons_val_zero, h]
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [div_le_one h2j_pos]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hr_bound : (2 : ℝ) ^ r - 1 ≤ (r : ℝ) * (2 : ℝ) ^ r := by
      cases r with
      | zero => norm_num
      | succ r =>
        have hr1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by norm_cast; omega
        have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by positivity
        nlinarith
    have h2j_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ j := h2j_pos.le
    have hkey : (2 : ℝ) ^ (j + r) - (2 : ℝ) ^ j ≤ (r : ℝ) * m_slope := by
      calc (2 : ℝ) ^ (j + r) - (2 : ℝ) ^ j
          = (2 : ℝ) ^ j * ((2 : ℝ) ^ r - 1) := by rw [pow_add]; ring
        _ ≤ (2 : ℝ) ^ j * ((r : ℝ) * (2 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hr_bound h2j_nonneg
        _ = (r : ℝ) * (2 : ℝ) ^ (j + r) := by rw [pow_add]; ring
        _ ≤ (r : ℝ) * ((2 : ℝ) ^ (j + r) + 1) := by
            gcongr
            linarith
    push_cast
    linarith
  have hx_inf : x ∈ polyMaxOutputAdmissibleSet jordanHalfMat C h := hk ▸ hx_mem
  have hsucc := hx_inf (k + 1) 0
  rw [hx_eval (k + 1)] at hsucc
  simp only [Matrix.cons_val_zero, h] at hsucc
  have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  rw [div_le_one h2k1_pos] at hsucc
  have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
  push_cast at hsucc
  dsimp only [m_slope] at hsucc
  linarith

end PlanarWitnesses

end Matrix
