/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicGaussian
public import PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation.MatrixFourier
public import PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation.ParabolicRank
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Adelic Matrix Poisson Summation and Singular-Orbit Sharpness

For a number field `K` and matrix size `n : ℕ`, under standard Lean axioms, building on the trace
pairing and matrix Fourier inversion in
`PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation.MatrixFourier` and the maximal
parabolic rank stratification in
`PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation.ParabolicRank`, this module establishes
the full `n × n` adelic matrix Poisson summation formula with global idelic determinant scaling,
the rank-stratified lattice sum decomposition into `{0}`, singular parabolic strata
`0 < rank(γ) < n`, and `GL_n(K)`, a concrete `n = 2` Gaussian non-vacuity witness, and an explicit
`n = 2` sharpness counterexample showing that restricting both sides of matrix Poisson summation to
`GL_2(K)` fails even when `Φ(0) = 0` and `Φ̂(0) = 0`.

## Main declarations

* `GodementJacquet.flatVecMatrixEquiv`, `GodementJacquet.summable_norm_matrix_prod`,
  `GodementJacquet.tsum_matrix_prod_eq`, `GodementJacquet.summable_norm_matrixPureTensor_diag`,
  `GodementJacquet.summable_norm_adelicMatrixSchwartzSpan`: matrix coordinate flattening
  equivalence, absolute summability over `Mat_n(K)`, and entrywise product summation.
* `GodementJacquet.adelic_matrix_poisson_summation_pureTensor`,
  `GodementJacquet.adelic_matrix_poisson_summation_one`: global `n × n` adelic matrix Poisson
  summation at `(1, 1)` on pure tensors and on `AdelicMatrixSchwartzSpan K n`.
* `GodementJacquet.adelicDetNorm`, `GodementJacquet.adelicDetNorm_rat`,
  `GodementJacquet.diagonalAdelicGL`, `GodementJacquet.ratToAdelicGL`,
  `GodementJacquet.adelic_matrix_poisson_summation_diag`,
  `GodementJacquet.adelic_matrix_poisson_summation_diag_transpose`,
  `GodementJacquet.adelic_matrix_poisson_summation_rat_torus`: global idelic determinant norm,
  product formula triviality on `GL_n(K)`, and two-sided diagonal/rational-torus `n × n` matrix
  Poisson summation with `|det(g⁻¹ * h)|_𝔸 ^ (-n)` scaling.
* `GodementJacquet.tsum_matrix_eq_zero_add_singular_add_gl`: rank-stratified decomposition of
  absolutely convergent lattice sums over `Mat_n(K)` (`1 ≤ n`) into `{0}`,
  `ParabolicRank.singularRankStrata n K`, and `GL_n(K)`.
* `GodementJacquet.matrixGaussianPureTensor`,
  `GodementJacquet.matrixGaussianPureTensor_mem_and_zero`,
  `GodementJacquet.tsum_matrixGaussianPureTensor_re_pos`,
  `GodementJacquet.isolatedArchBumpSchwartz`,
  `GodementJacquet.isolatedOriginSchwartz`, `GodementJacquet.isolatedOneSchwartz`,
  `GodementJacquet.singularSharpnessWitness`,
  `GodementJacquet.tsum_gl_singularSharpnessWitness_ne_fourier`: concrete `n = 2` non-vacuity
  witness and rank-`1` boundary sharpness counterexample on `GL_2(K)`.

## Source correspondence

* Textbook references: R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture
  Notes in Math. 260, Springer (1972), §§12–13, D. Bump, *Automorphic Forms and Representations*,
  Cambridge Studies Adv. Math. 55 (1997), §§3.1–3.3, and D. Goldfeld and J. Hundley, *Automorphic
  Representations and L-Functions for the General Linear Group*, Cambridge Studies Adv. Math. 129
  (2011), Ch. 11.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain Matrix MeasureTheory Module NumberField
  NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
  Set Topology TauCeti.GlobalNumberFields TauCeti.LFunctions TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ContDiff NNReal Pointwise Real SchwartzMap
  nonZeroDivisors NumberField.AdeleRing NumberField.AdelicTheta.Global

namespace PaperLib.GodementJacquet

/-- Classical `Fintype` instance on real infinite places of a number field `K`. -/
noncomputable local instance instFintypeIsRealMPS {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of a number field `K`. -/
noncomputable local instance instFintypeIsComplexMPS {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Global `n × n` Adelic Matrix Poisson Summation and Determinant Scaling -/

section MatrixPoissonSummation

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private def finConsMPS {α : Type*} {m : ℕ} (x₀ : α) (xs : Fin m → α) : Fin (m + 1) → α :=
  Fin.cons (α := fun _ : Fin (m + 1) ↦ α) x₀ xs

private lemma prod_finCons_mps {α : Type*} {m : ℕ} (h : Fin (m + 1) → α → ℂ)
    (x₀ : α) (xs : Fin m → α) :
    (∏ k : Fin (m + 1), h k (finConsMPS x₀ xs k)) =
      h 0 x₀ * ∏ j : Fin m, h j.succ (xs j) := by
  rw [Fin.prod_univ_succ]
  rfl

private lemma summable_norm_pi_prod {α : Type*} {m : ℕ} {h : Fin m → α → ℂ}
    (hh : ∀ k : Fin m, Summable (fun x : α ↦ ‖h k x‖)) :
    Summable (fun xs : Fin m → α ↦ ‖∏ k : Fin m, h k (xs k)‖) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ α)
    have hf : Summable (fun x₀ : α ↦ ‖h 0 x₀‖) := hh 0
    have hg : Summable (fun xs : Fin m → α ↦ ‖∏ j : Fin m, h j.succ (xs j)‖) :=
      ih fun j ↦ hh j.succ
    have hprod : Summable (fun p : α × (Fin m → α) ↦
        ‖h 0 p.1‖ * ‖∏ j : Fin m, h j.succ (p.2 j)‖) :=
      Summable.mul_of_nonneg hf hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    dsimp only [Function.comp_apply, e, Fin.consEquiv_apply]
    rw [show Fin.cons p.1 p.2 = finConsMPS p.1 p.2 from rfl, prod_finCons_mps, norm_mul]

private lemma tsum_pi_prod_eq {α : Type*} {m : ℕ} {h : Fin m → α → ℂ}
    (hh : ∀ k : Fin m, Summable (fun x : α ↦ ‖h k x‖)) :
    (∑' xs : Fin m → α, ∏ k : Fin m, h k (xs k)) =
      ∏ k : Fin m, ∑' x : α, h k x := by
  induction m with
  | zero =>
    rw [tsum_fintype]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.univ_unique, Finset.sum_singleton]
  | succ m ih =>
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ α)
    have hf : Summable (fun x₀ : α ↦ ‖h 0 x₀‖) := hh 0
    have hg : Summable (fun xs : Fin m → α ↦ ‖∏ j : Fin m, h j.succ (xs j)‖) :=
      summable_norm_pi_prod fun j ↦ hh j.succ
    rw [← e.tsum_eq]
    have hcongr : (∑' p : α × (Fin m → α), ∏ k : Fin (m + 1), h k (e p k)) =
        ∑' p : α × (Fin m → α), h 0 p.1 * ∏ j : Fin m, h j.succ (p.2 j) :=
      tsum_congr fun p ↦ by
        dsimp only [e, Fin.consEquiv_apply]
        exact prod_finCons_mps h p.1 p.2
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm hf hg, ih (fun j ↦ hh j.succ), Fin.prod_univ_succ]

/-- Equivalence between `Fin (n * n) → α` and `Matrix (Fin n) (Fin n) α` via `flatVecToMatrix`. -/
@[expose]
def flatVecMatrixEquiv (n : ℕ) (α : Type*) :
    (Fin (n * n) → α) ≃ Matrix (Fin n) (Fin n) α where
  toFun := flatVecToMatrix n
  invFun M k := M ((finProdEquivFinSq n).symm k).1 ((finProdEquivFinSq n).symm k).2
  left_inv xs := funext fun _ ↦ by simp
  right_inv M := Matrix.ext fun _ _ ↦ by simp

/-- Entrywise evaluation of `flatVecMatrixEquiv`. -/
@[simp]
theorem flatVecMatrixEquiv_apply {α : Type*} (xs : Fin (n * n) → α) (i j : Fin n) :
    flatVecMatrixEquiv n α xs i j = xs (finProdEquivFinSq n (i, j)) := rfl

/-- Entrywise product summability over all matrices `γ : Matrix (Fin n) (Fin n) α`. -/
theorem summable_norm_matrix_prod {α : Type*} {h : Fin n → Fin n → α → ℂ}
    (hh : ∀ i j : Fin n, Summable (fun x : α ↦ ‖h i j x‖)) :
    Summable (fun γ : Matrix (Fin n) (Fin n) α ↦ ‖∏ i : Fin n, ∏ j : Fin n, h i j (γ i j)‖) := by
  let hflat : Fin (n * n) → α → ℂ :=
    fun k x ↦ h ((finProdEquivFinSq n).symm k).1 ((finProdEquivFinSq n).symm k).2 x
  rw [← (flatVecMatrixEquiv n α).summable_iff]
  refine (summable_norm_pi_prod (h := hflat) (fun _ ↦ hh _ _)).congr fun xs ↦ ?_
  dsimp only [Function.comp_apply]
  exact congrArg norm (prod_flatVecToMatrix h xs).symm

/-- Exact `n × n` matrix product summation formula:
`∑' γ : Mat_n(α), ∏ i, ∏ j, h i j (γ i j) = ∏ i, ∏ j, ∑' x : α, h i j x`. -/
theorem tsum_matrix_prod_eq {α : Type*} {h : Fin n → Fin n → α → ℂ}
    (hh : ∀ i j : Fin n, Summable (fun x : α ↦ ‖h i j x‖)) :
    (∑' γ : Matrix (Fin n) (Fin n) α, ∏ i : Fin n, ∏ j : Fin n, h i j (γ i j)) =
      ∏ i : Fin n, ∏ j : Fin n, ∑' x : α, h i j x := by
  let hflat : Fin (n * n) → α → ℂ :=
    fun k x ↦ h ((finProdEquivFinSq n).symm k).1 ((finProdEquivFinSq n).symm k).2 x
  rw [← (flatVecMatrixEquiv n α).tsum_eq]
  have hcongr : (∑' xs : Fin (n * n) → α,
      ∏ i : Fin n, ∏ j : Fin n, h i j (flatVecMatrixEquiv n α xs i j)) =
      ∑' xs : Fin (n * n) → α, ∏ k : Fin (n * n), hflat k (xs k) :=
    tsum_congr (prod_flatVecToMatrix h)
  rw [hcongr, tsum_pi_prod_eq (fun _ ↦ hh _ _)]
  exact prod_finSq_symm (fun i j ↦ ∑' x : α, h i j x)

private lemma diagonal_mul_diagonal_apply {R : Type*} [CommRing R]
    (a b : Fin n → R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.diagonal a * M * Matrix.diagonal b) i j = M i j * (a i * b j) := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Absolute summability of a factorized matrix pure tensor over `Mat_n(K)` along a diagonal idele
shift. -/
theorem summable_norm_matrixPureTensor_diag (Φ : Fin n → Fin n → AdelicSchwartz K)
    (d e : Fin n → IdeleGroup (𝓞 K) K) :
    Summable (fun γ : Matrix (Fin n) (Fin n) K ↦
      ‖matrixPureTensor Φ
        (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) *
          γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
          Matrix.diagonal (fun j ↦ (e j : AdeleRing (𝓞 K) K)))‖) := by
  have hentry (γ : Matrix (Fin n) (Fin n) K) :
      matrixPureTensor Φ
        (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) *
          γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
          Matrix.diagonal (fun j ↦ (e j : AdeleRing (𝓞 K) K))) =
        ∏ i : Fin n, ∏ j : Fin n,
          Φ i j (algebraMap K (AdeleRing (𝓞 K) K) (γ i j) *
            (((d i)⁻¹ * e j : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) := by
    rw [matrixPureTensor_def]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [diagonal_mul_diagonal_apply, Matrix.map_apply, Units.val_mul]
  refine (summable_norm_matrix_prod fun i j ↦
    summable_norm_adelicSchwartz_mul (Φ i j) ((d i)⁻¹ * e j)).congr fun γ ↦ ?_
  exact congrArg norm (hentry γ).symm

/-- Absolute summability over `Mat_n(K)` for any `F ∈ AdelicMatrixSchwartzSpan K n`. -/
theorem summable_norm_adelicMatrixSchwartzSpan
    {F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hF : F ∈ AdelicMatrixSchwartzSpan K n) :
    Summable (fun γ : Matrix (Fin n) (Fin n) K ↦
      ‖F (γ.map (algebraMap K (AdeleRing (𝓞 K) K)))‖) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨Φ, rfl⟩
    have h1 := summable_norm_matrixPureTensor_diag Φ (fun _ ↦ 1) (fun _ ↦ 1)
    simpa [Matrix.diagonal_one] using h1
  · simp
  · intro F₁ F₂ _ _ ih₁ ih₂
    exact (ih₁.add ih₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_add_le _ _
  · intro c F₁ _ ih₁
    refine (ih₁.mul_left ‖c‖).congr fun _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]

/-- **Global `n × n` Adelic Matrix Poisson Summation at `(1, 1)` on Pure Tensors**. -/
theorem adelic_matrix_poisson_summation_pureTensor (Φ : Fin n → Fin n → AdelicSchwartz K) :
    (∑' γ : Matrix (Fin n) (Fin n) K,
        matrixPureTensor Φ (γ.map (algebraMap K (AdeleRing (𝓞 K) K)))) =
      ∑' γ : Matrix (Fin n) (Fin n) K,
        matrixFourierPureTensor Φ (γ.map (algebraMap K (AdeleRing (𝓞 K) K))) := by
  have hhL : ∀ i j : Fin n,
      Summable (fun x : K ↦ ‖Φ i j (algebraMap K (AdeleRing (𝓞 K) K) x)‖) := fun i j ↦ by
    simpa only [Units.val_one, mul_one] using summable_norm_adelicSchwartz_mul (Φ i j) 1
  have hhR : ∀ i j : Fin n,
      Summable (fun x : K ↦
        ‖adelicFourier (Φ j i) (algebraMap K (AdeleRing (𝓞 K) K) x)‖) := fun i j ↦ by
    simpa only [Units.val_one, mul_one] using
      summable_norm_adelicSchwartz_mul (adelicFourier (Φ j i)) 1
  simp_rw [matrixPureTensor_def, matrixFourierPureTensor_def, Matrix.map_apply]
  rw [tsum_matrix_prod_eq hhL, tsum_matrix_prod_eq hhR, Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
    adelic_poisson_summation_one (Φ j i)

/-- **Global `n × n` Adelic Matrix Poisson Summation at `(1, 1)`** on
`AdelicMatrixSchwartzSpan K n`: `∑_{γ ∈ Mat_n(K)} F(γ) = ∑_{γ ∈ Mat_n(K)} F̂(γ)`. -/
theorem adelic_matrix_poisson_summation_one
    {F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hF : F ∈ AdelicMatrixSchwartzSpan K n) :
    (∑' γ : Matrix (Fin n) (Fin n) K, F (γ.map (algebraMap K (AdeleRing (𝓞 K) K)))) =
      ∑' γ : Matrix (Fin n) (Fin n) K,
        matrixFourierFun K n F (γ.map (algebraMap K (AdeleRing (𝓞 K) K))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨Φ, rfl⟩
    rw [matrixFourierFun_matrixPureTensor]
    exact adelic_matrix_poisson_summation_pureTensor Φ
  · simp
  · intro F₁ F₂ h₁ h₂ ih₁ ih₂
    have hs₁ := (summable_norm_adelicMatrixSchwartzSpan h₁).of_norm
    have hs₂ := (summable_norm_adelicMatrixSchwartzSpan h₂).of_norm
    have hsF₁ := (summable_norm_adelicMatrixSchwartzSpan (matrixFourierFun_mem_span h₁)).of_norm
    have hsF₂ := (summable_norm_adelicMatrixSchwartzSpan (matrixFourierFun_mem_span h₂)).of_norm
    rw [matrixFourierFun_add_mem h₁ h₂]
    simp only [Pi.add_apply]
    rw [hs₁.tsum_add hs₂, hsF₁.tsum_add hsF₂, ih₁, ih₂]
  · intro c F₁ _ ih₁
    rw [matrixFourierFun_smul]
    simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, ih₁]

variable (K)

/-- Global idelic determinant norm `|det g|_𝔸` for `g : Matrix.GeneralLinearGroup (Fin n) 𝔸_K`. -/
@[expose]
def adelicDetNorm (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) : ℝ :=
  ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ)

/-- Diagonal embedding of an `n`-tuple of global ideles into `GL_n(𝔸_K)`. -/
@[expose]
def diagonalAdelicGL (d : Fin n → IdeleGroup (𝓞 K) K) :
    Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) where
  val := Matrix.diagonal fun i ↦ (d i : AdeleRing (𝓞 K) K)
  inv := Matrix.diagonal fun i ↦ (((d i)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext i
    exact Units.mul_inv (d i)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext i
    exact Units.inv_mul (d i)

/-- Diagonal embedding of `GL_n(K)` into `GL_n(𝔸_K)`. -/
@[expose]
def ratToAdelicGL (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) :=
  Units.map (RingHom.mapMatrix (algebraMap K (AdeleRing (𝓞 K) K))).toMonoidHom γ

variable {K}

/-- Definitional expansion of `adelicDetNorm K g`. -/
theorem adelicDetNorm_def (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    adelicDetNorm K g = ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ) := rfl

/-- Strict positivity of `adelicDetNorm K g`. -/
theorem adelicDetNorm_pos (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    0 < adelicDetNorm K g :=
  NNReal.coe_pos.mpr (ideleNorm (Matrix.GeneralLinearGroup.det g)).ne_zero.bot_lt

/-- `adelicDetNorm K 1 = 1`. -/
@[simp]
theorem adelicDetNorm_one :
    adelicDetNorm K (1 : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) = 1 := by
  simp [adelicDetNorm_def]

/-- Multiplicativity of `adelicDetNorm K`: `|det(g * h)|_𝔸 = |det g|_𝔸 * |det h|_𝔸`. -/
theorem adelicDetNorm_mul (g h : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    adelicDetNorm K (g * h) = adelicDetNorm K g * adelicDetNorm K h := by
  simp [adelicDetNorm_def, map_mul]

/-- Inversion law for `adelicDetNorm K`: `|det g⁻¹|_𝔸 = (|det g|_𝔸)⁻¹`. -/
@[simp]
theorem adelicDetNorm_inv (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    adelicDetNorm K g⁻¹ = (adelicDetNorm K g)⁻¹ := by
  simp [adelicDetNorm_def, map_inv]

/-- Underlying matrix of `diagonalAdelicGL K d`. -/
@[simp]
theorem coe_diagonalAdelicGL (d : Fin n → IdeleGroup (𝓞 K) K) :
    ((diagonalAdelicGL K d : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) =
      Matrix.diagonal fun i ↦ (d i : AdeleRing (𝓞 K) K) := rfl

/-- Inverse of `diagonalAdelicGL K d` equals `diagonalAdelicGL K (fun i ↦ (d i)⁻¹)`. -/
@[simp]
theorem diagonalAdelicGL_inv (d : Fin n → IdeleGroup (𝓞 K) K) :
    (diagonalAdelicGL K d)⁻¹ = diagonalAdelicGL K (fun i ↦ (d i)⁻¹) :=
  Units.ext rfl

/-- Determinant norm of `diagonalAdelicGL K d` as the product of coordinate idele norms. -/
theorem adelicDetNorm_diagonalAdelicGL (d : Fin n → IdeleGroup (𝓞 K) K) :
    adelicDetNorm K (diagonalAdelicGL K d) =
      ∏ i : Fin n, ((ideleNorm (d i) : ℝ≥0) : ℝ) := by
  have hdet : Matrix.GeneralLinearGroup.det (diagonalAdelicGL K d) = ∏ i : Fin n, d i := by
    apply Units.ext
    change Matrix.det
      ((diagonalAdelicGL K d : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) =
      ((Units.coeHom (AdeleRing (𝓞 K) K)) (∏ i : Fin n, d i))
    rw [coe_diagonalAdelicGL, Matrix.det_diagonal, _root_.map_prod]
    rfl
  have hcast : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ≥0ˣ),
      (((∏ i ∈ s, f i : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ∏ i ∈ s, ((f i : ℝ≥0) : ℝ) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, NNReal.coe_mul, ih]
  rw [adelicDetNorm_def, hdet, _root_.map_prod, hcast]

/-- Underlying matrix of `ratToAdelicGL K γ`. -/
@[simp]
theorem coe_ratToAdelicGL (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    ((ratToAdelicGL K γ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) =
      (γ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K)) := rfl

/-- **Global Product Formula on `GL_n(K)`**: every rational matrix `γ : GL_n(K)` has idelic
determinant norm `1`. -/
@[simp]
theorem adelicDetNorm_rat (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    adelicDetNorm K (ratToAdelicGL K γ) = 1 := by
  have hdet : Matrix.GeneralLinearGroup.det (ratToAdelicGL K γ) =
      IdeleGroup.unitEmbedding (𝓞 K) K (Matrix.GeneralLinearGroup.det γ) := by
    apply Units.ext
    change Matrix.det
      ((ratToAdelicGL K γ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) =
      algebraMap K (AdeleRing (𝓞 K) K) (Matrix.det (γ : Matrix (Fin n) (Fin n) K))
    rw [coe_ratToAdelicGL, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hker : IdeleGroup.unitEmbedding (𝓞 K) K (Matrix.GeneralLinearGroup.det γ) ∈
      (ideleNorm (K := K)).ker :=
    principalSubgroup_le_ker_ideleNorm ⟨Matrix.GeneralLinearGroup.det γ, rfl⟩
  rw [adelicDetNorm_def, hdet, MonoidHom.mem_ker.mp hker]
  simp

/-- **Two-Sided Diagonal/Torus `n × n` Adelic Matrix Poisson Summation (Trace-Pairing Form)**:
for `g = diagonalAdelicGL K d` and `h = diagonalAdelicGL K e`,
`∑_{γ ∈ Mat_n(K)} Φ(g⁻¹ γ h) = |det(g⁻¹ h)|_𝔸^(-n) ∑_{γ ∈ Mat_n(K)} Φ̂(h⁻¹ γ g)`. -/
theorem adelic_matrix_poisson_summation_diag (Φ : Fin n → Fin n → AdelicSchwartz K)
    (d e : Fin n → IdeleGroup (𝓞 K) K) :
    (∑' γ : Matrix (Fin n) (Fin n) K,
        matrixPureTensor Φ
          ((((diagonalAdelicGL K d)⁻¹ :
              Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
              Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
            γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
            (diagonalAdelicGL K e : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)))) =
      (((adelicDetNorm K ((diagonalAdelicGL K d)⁻¹ * diagonalAdelicGL K e)) ^ n)⁻¹ : ℂ) *
        ∑' γ : Matrix (Fin n) (Fin n) K,
          matrixFourierPureTensor Φ
            ((((diagonalAdelicGL K e)⁻¹ :
                Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
              (diagonalAdelicGL K d : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))) := by
  rw [diagonalAdelicGL_inv, diagonalAdelicGL_inv, coe_diagonalAdelicGL, coe_diagonalAdelicGL,
    coe_diagonalAdelicGL, coe_diagonalAdelicGL]
  have hLHS_entry (γ : Matrix (Fin n) (Fin n) K) :
      matrixPureTensor Φ
        (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) *
          γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
          Matrix.diagonal (fun j ↦ (e j : AdeleRing (𝓞 K) K))) =
        ∏ i : Fin n, ∏ j : Fin n,
          Φ i j (algebraMap K (AdeleRing (𝓞 K) K) (γ i j) *
            (((d i)⁻¹ * e j : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) := by
    rw [matrixPureTensor_def]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [diagonal_mul_diagonal_apply, Matrix.map_apply, Units.val_mul]
  have hRHS_entry (γ : Matrix (Fin n) (Fin n) K) :
      matrixFourierPureTensor Φ
        (Matrix.diagonal (fun i ↦ (((e i)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) *
          γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
          Matrix.diagonal (fun j ↦ (d j : AdeleRing (𝓞 K) K))) =
        ∏ i : Fin n, ∏ j : Fin n,
          adelicFourier (Φ j i) (algebraMap K (AdeleRing (𝓞 K) K) (γ i j) *
            ((((d j)⁻¹ * e i)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) := by
    rw [matrixFourierPureTensor_def]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [diagonal_mul_diagonal_apply, Matrix.map_apply]
    have hinv : (((d j)⁻¹ * e i)⁻¹ : IdeleGroup (𝓞 K) K) = (e i)⁻¹ * d j := by
      rw [_root_.mul_inv_rev, inv_inv]
    rw [hinv, Units.val_mul]
  simp_rw [hLHS_entry, hRHS_entry]
  rw [tsum_matrix_prod_eq (fun i j ↦ summable_norm_adelicSchwartz_mul (Φ i j) ((d i)⁻¹ * e j)),
    tsum_matrix_prod_eq (fun i j ↦
      summable_norm_adelicSchwartz_mul (adelicFourier (Φ j i)) (((d j)⁻¹ * e i)⁻¹))]
  have h1D (i j : Fin n) :
      (∑' x : K, Φ i j (algebraMap K (AdeleRing (𝓞 K) K) x *
          (((d i)⁻¹ * e j : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))) =
        (((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)⁻¹ : ℂ) *
          ∑' y : K, adelicFourier (Φ i j) (algebraMap K (AdeleRing (𝓞 K) K) y *
            ((((d i)⁻¹ * e j)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) :=
    adelic_poisson_summation (Φ i j) ((d i)⁻¹ * e j)
  simp_rw [h1D]
  have hprod_split :
      (∏ i : Fin n, ∏ j : Fin n,
        ((((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)⁻¹ : ℂ) *
          ∑' y : K, adelicFourier (Φ i j) (algebraMap K (AdeleRing (𝓞 K) K) y *
            ((((d i)⁻¹ * e j)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)))) =
      (∏ i : Fin n, ∏ j : Fin n, (((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)⁻¹ : ℂ)) *
        (∏ i : Fin n, ∏ j : Fin n,
          ∑' y : K, adelicFourier (Φ j i) (algebraMap K (AdeleRing (𝓞 K) K) y *
            ((((d j)⁻¹ * e i)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))) := by
    have hmul : (∏ i : Fin n, ∏ j : Fin n,
        ((((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)⁻¹ : ℂ) *
          ∑' y : K, adelicFourier (Φ i j) (algebraMap K (AdeleRing (𝓞 K) K) y *
            ((((d i)⁻¹ * e j)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)))) =
        (∏ i : Fin n, ∏ j : Fin n, (((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)⁻¹ : ℂ)) *
        (∏ i : Fin n, ∏ j : Fin n,
          ∑' y : K, adelicFourier (Φ i j) (algebraMap K (AdeleRing (𝓞 K) K) y *
            ((((d i)⁻¹ * e j)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))) := by
      simp_rw [Finset.prod_mul_distrib]
    rw [hmul]
    congr 1
    exact Finset.prod_comm
  rw [hprod_split]
  congr 1
  have hjac_real :
      (∏ i : Fin n, ∏ j : Fin n, ((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)) =
        (adelicDetNorm K (diagonalAdelicGL K (fun i ↦ (d i)⁻¹) * diagonalAdelicGL K e)) ^ n := by
    rw [adelicDetNorm_mul, adelicDetNorm_diagonalAdelicGL, adelicDetNorm_diagonalAdelicGL]
    have hinner (i : Fin n) :
        (∏ j : Fin n, ((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)) =
          ((ideleNorm (d i)⁻¹ : ℝ≥0) : ℝ) ^ n *
            ∏ j : Fin n, ((ideleNorm (e j) : ℝ≥0) : ℝ) := by
      simp_rw [map_mul, Units.val_mul, NNReal.coe_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [mul_pow, Finset.prod_pow]
  have hcast :
      (∏ i : Fin n, ∏ j : Fin n, (((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ)⁻¹ : ℂ)) =
        (((∏ i : Fin n, ∏ j : Fin n, ((ideleNorm ((d i)⁻¹ * e j) : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp_rw [← Finset.prod_inv_distrib]
    push_cast
    rfl
  rw [hcast, hjac_real]
  push_cast
  rfl

/-- **Transpose-Pairing Form of Diagonal/Torus `n × n` Adelic Matrix Poisson Summation**:
reindexing the dual lattice sum by `γ ↦ γᵀ` on `Mat_n(K)` yields
`∑_{γ} Φ(g⁻¹ γ h) = |det(g⁻¹ h)|_𝔸^(-n) ∑_{γ} Φ̂_dot(gᵀ γ (h⁻¹)ᵀ)`. -/
theorem adelic_matrix_poisson_summation_diag_transpose (Φ : Fin n → Fin n → AdelicSchwartz K)
    (d e : Fin n → IdeleGroup (𝓞 K) K) :
    (∑' γ : Matrix (Fin n) (Fin n) K,
        matrixPureTensor Φ
          ((((diagonalAdelicGL K d)⁻¹ :
              Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
              Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
            γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
            (diagonalAdelicGL K e : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)))) =
      (((adelicDetNorm K ((diagonalAdelicGL K d)⁻¹ * diagonalAdelicGL K e)) ^ n)⁻¹ : ℂ) *
        ∑' γ : Matrix (Fin n) (Fin n) K,
          matrixFourierDotPureTensor Φ
            (((diagonalAdelicGL K d : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)))ᵀ *
              γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
              ((((diagonalAdelicGL K e)⁻¹ :
                  Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                  Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)))ᵀ) := by
  rw [adelic_matrix_poisson_summation_diag Φ d e]
  congr 1
  let trEquiv : Matrix (Fin n) (Fin n) K ≃ Matrix (Fin n) (Fin n) K :=
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose }
  rw [← trEquiv.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  rw [matrixFourierDotPureTensor_eq_transpose]
  congr 1
  dsimp only [trEquiv, Equiv.coe_fn_mk]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_map, Matrix.mul_assoc]

/-- **Two-Sided Rational-Torus `GL_n(K) · T(𝔸_K)` Matrix Poisson Summation**: combining diagonal
idele scaling with rational `GL_n(K)` shearing `g = ratToAdelicGL K u₁ * diagonalAdelicGL K d`
and `h = ratToAdelicGL K u₂ * diagonalAdelicGL K e` preserves the exact global Jacobian
`|det(g⁻¹ * h)|_𝔸 ^ (-n)` by the product formula `adelicDetNorm_rat`. -/
theorem adelic_matrix_poisson_summation_rat_torus (Φ : Fin n → Fin n → AdelicSchwartz K)
    (u₁ u₂ : Matrix.GeneralLinearGroup (Fin n) K) (d e : Fin n → IdeleGroup (𝓞 K) K) :
    let g := ratToAdelicGL K u₁ * diagonalAdelicGL K d
    let h := ratToAdelicGL K u₂ * diagonalAdelicGL K e
    (∑' γ : Matrix (Fin n) (Fin n) K,
        matrixPureTensor Φ
          (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
              Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
            γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
            (h : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)))) =
      (((adelicDetNorm K (g⁻¹ * h)) ^ n)⁻¹ : ℂ) *
        ∑' γ : Matrix (Fin n) (Fin n) K,
          matrixFourierPureTensor Φ
            (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
              (g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))) := by
  intro g h
  let shearL : Matrix (Fin n) (Fin n) K ≃ Matrix (Fin n) (Fin n) K :=
    { toFun := fun γ ↦
        (u₁ : Matrix (Fin n) (Fin n) K) * γ *
          (((u₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
      invFun := fun γ ↦
        (((u₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) * γ *
          (u₂ : Matrix (Fin n) (Fin n) K)
      left_inv := fun γ ↦ by simp [Matrix.mul_assoc]
      right_inv := fun γ ↦ by simp [Matrix.mul_assoc] }
  let shearR : Matrix (Fin n) (Fin n) K ≃ Matrix (Fin n) (Fin n) K :=
    { toFun := fun γ ↦
        (u₂ : Matrix (Fin n) (Fin n) K) * γ *
          (((u₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
      invFun := fun γ ↦
        (((u₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) * γ *
          (u₁ : Matrix (Fin n) (Fin n) K)
      left_inv := fun γ ↦ by simp [Matrix.mul_assoc]
      right_inv := fun γ ↦ by simp [Matrix.mul_assoc] }
  have hLHS :
      (∑' γ : Matrix (Fin n) (Fin n) K,
          matrixPureTensor Φ
            (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
              (h : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)))) =
        ∑' γ : Matrix (Fin n) (Fin n) K,
          matrixPureTensor Φ
            ((((diagonalAdelicGL K d)⁻¹ :
                Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
              (diagonalAdelicGL K e : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))) := by
    rw [← shearL.tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    congr 1
    have hg_inv : g⁻¹ = (diagonalAdelicGL K d)⁻¹ * ratToAdelicGL K u₁⁻¹ := by
      have hu₁_inv : (ratToAdelicGL K u₁)⁻¹ = ratToAdelicGL K u₁⁻¹ := Units.ext rfl
      dsimp only [g]
      rw [_root_.mul_inv_rev, hu₁_inv]
    dsimp only [shearL, Equiv.coe_fn_mk]
    rw [hg_inv]
    dsimp only [h]
    rw [Units.val_mul, Units.val_mul, coe_ratToAdelicGL, coe_ratToAdelicGL,
      Matrix.map_mul, Matrix.map_mul]
    have hu₁ : ((u₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (algebraMap K (AdeleRing (𝓞 K) K)) *
        (u₁ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K)) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hu₂ : ((u₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (algebraMap K (AdeleRing (𝓞 K) K)) *
        (u₂ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K)) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    set di : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) :=
      (((diagonalAdelicGL K d)⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))
    set em := (diagonalAdelicGL K e : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))
    set a₁ := (u₁ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K))
    set a₁i := ((u₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
      (algebraMap K (AdeleRing (𝓞 K) K))
    set a₂ := (u₂ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K))
    set a₂i := ((u₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
      (algebraMap K (AdeleRing (𝓞 K) K))
    set gm := γ.map (algebraMap K (AdeleRing (𝓞 K) K))
    calc
      (di * a₁i) * (a₁ * gm * a₂i) * (a₂ * em) =
          di * (a₁i * a₁) * gm * (a₂i * a₂) * em := by simp [Matrix.mul_assoc]
      _ = di * gm * em := by rw [hu₁, hu₂, Matrix.mul_one, Matrix.mul_one]
  have hRHS :
      (∑' γ : Matrix (Fin n) (Fin n) K,
          matrixFourierPureTensor Φ
            (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
              (g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)))) =
        ∑' γ : Matrix (Fin n) (Fin n) K,
          matrixFourierPureTensor Φ
            ((((diagonalAdelicGL K e)⁻¹ :
                Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              γ.map (algebraMap K (AdeleRing (𝓞 K) K)) *
              (diagonalAdelicGL K d : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))) := by
    rw [← shearR.tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    congr 1
    have hh_inv : h⁻¹ = (diagonalAdelicGL K e)⁻¹ * ratToAdelicGL K u₂⁻¹ := by
      have hu₂_inv : (ratToAdelicGL K u₂)⁻¹ = ratToAdelicGL K u₂⁻¹ := Units.ext rfl
      dsimp only [h]
      rw [_root_.mul_inv_rev, hu₂_inv]
    dsimp only [shearR, Equiv.coe_fn_mk]
    rw [hh_inv]
    dsimp only [g]
    rw [Units.val_mul, Units.val_mul, coe_ratToAdelicGL, coe_ratToAdelicGL,
      Matrix.map_mul, Matrix.map_mul]
    have hu₂ : ((u₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (algebraMap K (AdeleRing (𝓞 K) K)) *
        (u₂ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K)) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hu₁ : ((u₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (algebraMap K (AdeleRing (𝓞 K) K)) *
        (u₁ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K)) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    set ei : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) :=
      (((diagonalAdelicGL K e)⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))
    set dm := (diagonalAdelicGL K d : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))
    set a₂ := (u₂ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K))
    set a₂i := ((u₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
      (algebraMap K (AdeleRing (𝓞 K) K))
    set a₁ := (u₁ : Matrix (Fin n) (Fin n) K).map (algebraMap K (AdeleRing (𝓞 K) K))
    set a₁i := ((u₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
      (algebraMap K (AdeleRing (𝓞 K) K))
    set gm := γ.map (algebraMap K (AdeleRing (𝓞 K) K))
    calc
      (ei * a₂i) * (a₂ * gm * a₁i) * (a₁ * dm) =
          ei * (a₂i * a₂) * gm * (a₁i * a₁) * dm := by simp [Matrix.mul_assoc]
      _ = ei * gm * dm := by rw [hu₂, hu₁, Matrix.mul_one, Matrix.mul_one]
  have hdet : adelicDetNorm K (g⁻¹ * h) =
      adelicDetNorm K ((diagonalAdelicGL K d)⁻¹ * diagonalAdelicGL K e) := by
    dsimp only [g, h]
    rw [adelicDetNorm_mul, adelicDetNorm_inv, adelicDetNorm_mul, adelicDetNorm_mul,
      adelicDetNorm_rat, adelicDetNorm_rat, one_mul, one_mul,
      adelicDetNorm_mul, adelicDetNorm_inv]
  rw [hLHS, hRHS, hdet]
  exact adelic_matrix_poisson_summation_diag Φ d e

omit [NumberField K] in
/-- **Rank-Stratified Lattice Sum Decomposition (`n ≥ 1`)**: for any summable family
`Ψ : Matrix (Fin n) (Fin n) K → ℂ` (`1 ≤ n`), the full `Mat_n(K)` sum splits into the rank-`0`
origin term `Ψ 0`, the singular non-zero parabolic strata `ParabolicRank.singularRankStrata n K`,
and the invertible `GL_n(K)` orbit sum. -/
theorem tsum_matrix_eq_zero_add_singular_add_gl {n : ℕ} (hn : 1 ≤ n)
    {Ψ : Matrix (Fin n) (Fin n) K → ℂ} (hΨ : Summable (fun γ ↦ ‖Ψ γ‖)) :
    (∑' γ : Matrix (Fin n) (Fin n) K, Ψ γ) =
      Ψ 0 + (∑' γ : ParabolicRank.singularRankStrata n K, Ψ γ.1) +
        ∑' g : Matrix.GeneralLinearGroup (Fin n) K, Ψ (g : Matrix (Fin n) (Fin n) K) := by
  classical
  let S_sing := ParabolicRank.singularRankStrata n K
  let S_inv := ParabolicRank.invertibleStratum n K
  have hdisj0_s : Disjoint ({0} : Set (Matrix (Fin n) (Fin n) K)) S_sing :=
    ParabolicRank.disjoint_zero_singularRankStrata n K
  have hdisj0_i : Disjoint ({0} : Set (Matrix (Fin n) (Fin n) K)) S_inv :=
    ParabolicRank.disjoint_zero_invertibleStratum hn K
  have hdisj_si : Disjoint S_sing S_inv :=
    ParabolicRank.disjoint_singularRankStrata_invertibleStratum n K
  have hunion : ({0} : Set (Matrix (Fin n) (Fin n) K)) ∪ S_sing ∪ S_inv = Set.univ :=
    ParabolicRank.mat_eq_zero_union_singular_union_invertible n K
  have hsum : Summable Ψ := hΨ.of_norm
  have huniv : (∑' γ : (Set.univ : Set (Matrix (Fin n) (Fin n) K)), Ψ γ.1) =
      ∑' γ : Matrix (Fin n) (Fin n) K, Ψ γ :=
    (Equiv.Set.univ (Matrix (Fin n) (Fin n) K)).tsum_eq fun γ ↦ Ψ γ
  have h0 : (∑' γ : ({0} : Set (Matrix (Fin n) (Fin n) K)), Ψ γ.1) = Ψ 0 := by simp
  let glEquiv : Matrix.GeneralLinearGroup (Fin n) K ≃ S_inv :=
    Equiv.ofBijective
      (fun g ↦ ⟨(g : Matrix (Fin n) (Fin n) K),
        ParabolicRank.mem_invertibleStratum_iff.mpr
          ((ParabolicRank.rank_eq_iff_exists_gl _).mpr ⟨g, rfl⟩)⟩)
      ⟨fun g₁ g₂ h ↦ Units.ext (congrArg Subtype.val h),
        fun ⟨M, hM⟩ ↦ by
          obtain ⟨g, rfl⟩ := (ParabolicRank.rank_eq_iff_exists_gl M).mp
            (ParabolicRank.mem_invertibleStratum_iff.mp hM)
          exact ⟨g, rfl⟩⟩
  have hinv_eq : (∑' γ : S_inv, Ψ γ.1) =
      ∑' g : Matrix.GeneralLinearGroup (Fin n) K, Ψ (g : Matrix (Fin n) (Fin n) K) :=
    (glEquiv.tsum_eq fun γ ↦ Ψ γ.1).symm
  have hsub (s : Set (Matrix (Fin n) (Fin n) K)) : Summable (Ψ ∘ (↑) : s → ℂ) :=
    hsum.comp_injective Subtype.val_injective
  have hsub_union :
      (∑' γ : (({0} ∪ S_sing : Set (Matrix (Fin n) (Fin n) K))), Ψ γ.1) =
        (∑' γ : ({0} : Set (Matrix (Fin n) (Fin n) K)), Ψ γ.1) + ∑' γ : S_sing, Ψ γ.1 :=
    Summable.tsum_union_of_disjoint hdisj0_s (hsub {0}) (hsub S_sing)
  rw [← huniv, ← hunion]
  rw [Summable.tsum_union_of_disjoint (hdisj0_i.sup_left hdisj_si)
    (hsub ({0} ∪ S_sing)) (hsub S_inv)]
  rw [hsub_union, h0, hinv_eq]

end MatrixPoissonSummation

/-! ### 2. Concrete `n = 2` Non-Vacuity Witness and Rank-`1` Sharpness Counterexample -/

section WitnessAndSharpness

variable (K : Type*) [Field K] [NumberField K]

/-- Canonical global adelic Gaussian matrix pure tensor on `Mat_n(𝔸_K)`. -/
@[expose]
def matrixGaussianPureTensor (n : ℕ) :
    Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ :=
  matrixPureTensor (fun _ _ ↦ adelicGaussian K)

/-- `matrixGaussianPureTensor K n` belongs to `AdelicMatrixSchwartzSpan K n` and takes value `1`
at the origin `0`. -/
theorem matrixGaussianPureTensor_mem_and_zero (n : ℕ) :
    matrixGaussianPureTensor K n ∈ AdelicMatrixSchwartzSpan K n ∧
      matrixGaussianPureTensor K n 0 = 1 := by
  refine ⟨matrixPureTensor_mem_span _, ?_⟩
  simp [matrixGaussianPureTensor, matrixPureTensor_def]

/-- Non-vacuity witness: the lattice sum of `matrixGaussianPureTensor K 2` over `Mat_2(K)` has
strictly positive real part (hence both sides of `n = 2` matrix Poisson summation are nonzero). -/
theorem tsum_matrixGaussianPureTensor_re_pos :
    0 < (∑' γ : Matrix (Fin 2) (Fin 2) K,
      matrixGaussianPureTensor K 2 (γ.map (algebraMap K (AdeleRing (𝓞 K) K)))).re := by
  have hh : ∀ _ _ : Fin 2,
      Summable (fun x : K ↦ ‖adelicGaussian K (algebraMap K (AdeleRing (𝓞 K) K) x)‖) :=
    fun _ _ ↦ by simpa only [Units.val_one, mul_one] using
      summable_norm_adelicSchwartz_mul (adelicGaussian K) 1
  simp_rw [matrixGaussianPureTensor, matrixPureTensor_def, Matrix.map_apply]
  rw [tsum_matrix_prod_eq hh]
  have h1d_real : ∃ r : ℝ, 0 < r ∧
      (∑' x : K, adelicGaussian K (algebraMap K (AdeleRing (𝓞 K) K) x)) = (r : ℂ) := by
    let φ : K → ℂ := fun x ↦ adelicGaussian K (algebraMap K (AdeleRing (𝓞 K) K) x)
    have hnonneg : ∀ x : K, 0 ≤ (φ x).re ∧ (φ x).im = 0 := fun x ↦ by
      dsimp only [φ]
      rw [adelicGaussian_apply]
      by_cases hx : (algebraMap K (AdeleRing (𝓞 K) K) x).2 ∈
          (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K))
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, archGaussian_one,
          Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨(Real.exp_pos _).le, rfl⟩
      · rw [Set.indicator_of_notMem hx, mul_zero]
        exact ⟨le_rfl, rfl⟩
    have hsum : Summable φ := (hh 0 0).of_norm
    have hre_sum : Summable (fun x : K ↦ (φ x).re) := Complex.reCLM.summable hsum
    have him_eq : (∑' x : K, φ x).im = 0 := by
      rw [← Complex.imCLM_apply, ContinuousLinearMap.map_tsum Complex.imCLM hsum]
      simp_rw [Complex.imCLM_apply, (hnonneg _).2]
      exact tsum_zero
    have hre_pos : 0 < (∑' x : K, φ x).re := by
      rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum Complex.reCLM hsum]
      have h0 : (φ 0).re = 1 := by simp [φ]
      have hle := hre_sum.le_tsum 0 (fun x _ ↦ (hnonneg x).1)
      simp only [Complex.reCLM_apply]
      exact zero_lt_one.trans_le (h0 ▸ hle)
    refine ⟨(∑' x : K, φ x).re, hre_pos, Complex.ext rfl him_eq⟩
  obtain ⟨r, hr_pos, hr_eq⟩ := h1d_real
  simp_rw [hr_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos hr_pos _

/-- Compactly supported Archimedean Schwartz bump on `mixedSpace K` taking value `1` at `0` and
vanishing at all nonzero integral lattice points. -/
@[expose]
def isolatedArchBumpSchwartz : 𝓢(mixedSpace K, ℂ) := by
  let δ := (exists_pos_le_mixedInner (idealLattice K 1)).choose
  have hδ : 0 < δ := (exists_pos_le_mixedInner (idealLattice K 1)).choose_spec.1
  let rOut : ℝ := Real.sqrt (δ / 2)
  have hrOut : 0 < rOut := Real.sqrt_pos.mpr (half_pos hδ)
  let b : ContDiffBump (0 : euclidean.mixedSpace K) :=
    ⟨rOut / 2, rOut, half_pos hrOut, half_lt_self hrOut⟩
  let fC : euclidean.mixedSpace K → ℂ := fun u ↦ (b u : ℂ)
  have hsupp : HasCompactSupport fC := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hdiff : ContDiff ℝ (∞) fC := Complex.ofRealCLM.contDiff.comp b.contDiff
  exact SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K).symm
    (hsupp.toSchwartzMap hdiff)

private lemma isolatedArchBumpSchwartz_zero :
    isolatedArchBumpSchwartz K 0 = 1 := by
  dsimp [isolatedArchBumpSchwartz]
  let δ := (exists_pos_le_mixedInner (idealLattice K 1)).choose
  have hδ : 0 < δ := (exists_pos_le_mixedInner (idealLattice K 1)).choose_spec.1
  let rOut : ℝ := Real.sqrt (δ / 2)
  have hrOut : 0 < rOut := Real.sqrt_pos.mpr (half_pos hδ)
  let b : ContDiffBump (0 : euclidean.mixedSpace K) :=
    ⟨rOut / 2, rOut, half_pos hrOut, half_lt_self hrOut⟩
  change (b ((euclidean.toMixed K).symm 0) : ℂ) = 1
  rw [map_zero, b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hrOut).le)]
  exact Complex.ofReal_one

private lemma isolatedArchBumpSchwartz_mixedEmbedding_eq_zero {x : K}
    (hx_mem : x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)) (hx_ne : x ≠ 0) :
    isolatedArchBumpSchwartz K (mixedEmbedding K x) = 0 := by
  dsimp [isolatedArchBumpSchwartz]
  let δ := (exists_pos_le_mixedInner (idealLattice K 1)).choose
  have hspec := (exists_pos_le_mixedInner (idealLattice K 1)).choose_spec
  have hδ : 0 < δ := hspec.1
  let rOut : ℝ := Real.sqrt (δ / 2)
  have hrOut : 0 < rOut := Real.sqrt_pos.mpr (half_pos hδ)
  let b : ContDiffBump (0 : euclidean.mixedSpace K) :=
    ⟨rOut / 2, rOut, half_pos hrOut, half_lt_self hrOut⟩
  change (b ((euclidean.toMixed K).symm (mixedEmbedding K x)) : ℂ) = 0
  have hlat : mixedEmbedding K x ∈ idealLattice K 1 :=
    (mem_idealLattice K 1).mpr ⟨x, hx_mem, rfl⟩
  have hlat_ne : (⟨mixedEmbedding K x, hlat⟩ : idealLattice K 1) ≠ 0 := fun h0 ↦
    hx_ne (mixedEmbedding_injective K (by simpa using congrArg Subtype.val h0))
  have hinner_ge : δ ≤ mixedInner K (mixedEmbedding K x) (mixedEmbedding K x) :=
    hspec.2 ⟨mixedEmbedding K x, hlat⟩ hlat_ne
  let u := (euclidean.toMixed K).symm (mixedEmbedding K x)
  have hu_norm_sq : ‖u‖ ^ 2 = mixedInner K (mixedEmbedding K x) (mixedEmbedding K x) := by
    rw [← real_inner_self_eq_norm_sq u, ← mixedInner_toMixed K u u,
      ContinuousLinearEquiv.apply_symm_apply]
  have hrOut_le : rOut ≤ dist u 0 := by
    rw [dist_zero_right]
    have hsq : rOut ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [Real.sq_sqrt (half_pos hδ).le, hu_norm_sq]
      linarith
    exact (Real.sqrt_sq hrOut.le) ▸ (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg u))
  rw [b.zero_of_le_dist hrOut_le, Complex.ofReal_zero]

/-- 1D Schwartz–Bruhat bump supported on `𝓞̂_K` isolating `0 ∈ K` (`η_K(0) = 1`, `η_K(x) = 0`
for all `x ∈ K \ {0}`). -/
@[expose]
def isolatedOriginSchwartz : AdelicSchwartz K :=
  AdelicSchwartz.pureTensorZero (isolatedArchBumpSchwartz K) 1

/-- 1D Schwartz–Bruhat bump isolating `1 ∈ K` (`η_1(1) = 1`, `η_1(x) = 0` for all `x ∈ K \ {1}`),
defined as the global additive translate of `isolatedOriginSchwartz K` by `1 ∈ K`. -/
@[expose]
def isolatedOneSchwartz : AdelicSchwartz K :=
  AdelicSchwartz.pureTensorZero
    ((isolatedArchBumpSchwartz K).compSubConstCLM ℂ (mixedEmbedding K 1)) 1

private lemma isolatedOriginSchwartz_algebraMap [DecidableEq K] (x : K) :
    isolatedOriginSchwartz K (algebraMap K (AdeleRing (𝓞 K) K) x) = if x = 0 then 1 else 0 := by
  rw [isolatedOriginSchwartz, AdelicSchwartz.pureTensorZero_apply,
    AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def,
    ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  by_cases hx0 : x = 0
  · subst hx0
    have hmem : algebraMap K (FiniteAdeleRing (𝓞 K) K) 0 ∈
        (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) := by
      rw [map_zero]
      exact (finiteIdealSubgroup K 1).zero_mem
    rw [ite_eq_left rfl, map_zero, isolatedArchBumpSchwartz_zero, Set.indicator_of_mem hmem,
      Pi.one_apply, mul_one]
  · rw [ite_eq_right hx0]
    by_cases hxI : x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
    · rw [isolatedArchBumpSchwartz_mixedEmbedding_eq_zero K hxI hx0, zero_mul]
    · have hnot : algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∉
          (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) := by
        rw [SetLike.mem_coe, algebraMap_mem_finiteIdealSubgroup_iff]
        exact hxI
      rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma isolatedOneSchwartz_eq_sub_one (z : AdeleRing (𝓞 K) K) :
    isolatedOneSchwartz K z =
      isolatedOriginSchwartz K (z - algebraMap K (AdeleRing (𝓞 K) K) 1) := by
  rw [isolatedOneSchwartz, isolatedOriginSchwartz, AdelicSchwartz.pureTensorZero_apply,
    AdelicSchwartz.pureTensorZero_apply]
  have h1_mem : (algebraMap K (AdeleRing (𝓞 K) K) 1).2 ∈ finiteIdealSubgroup K 1 := by
    rw [AdeleRing.algebraMap_snd_def, algebraMap_mem_finiteIdealSubgroup_iff]
    exact FractionalIdeal.one_mem_one _
  have hind_iff : z.2 ∈ finiteIdealSubgroup K 1 ↔
      (z - algebraMap K (AdeleRing (𝓞 K) K) 1).2 ∈ finiteIdealSubgroup K 1 :=
    ⟨fun hz ↦ (finiteIdealSubgroup K 1).sub_mem hz h1_mem,
      fun hsub ↦ by
        have hadd := (finiteIdealSubgroup K 1).add_mem hsub h1_mem
        rwa [← Prod.snd_add, sub_add_cancel] at hadd⟩
  have harch : ((isolatedArchBumpSchwartz K).compSubConstCLM ℂ (mixedEmbedding K 1))
      (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1) =
      isolatedArchBumpSchwartz K
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (z - algebraMap K (AdeleRing (𝓞 K) K) 1).1) := by
    rw [SchwartzMap.compSubConstCLM_apply]
    congr 1
    change InfiniteAdeleRing.ringEquiv_mixedSpace K z.1 - mixedEmbedding K 1 =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (z.1 - (algebraMap K (AdeleRing (𝓞 K) K) 1).1)
    rw [map_sub, AdeleRing.algebraMap_fst_def,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rw [harch]
  by_cases hz : z.2 ∈ finiteIdealSubgroup K 1
  · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hz),
      Set.indicator_of_mem (SetLike.mem_coe.mpr (hind_iff.mp hz)), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (show z.2 ∉ (finiteIdealSubgroup K 1 : Set _) from hz),
      Set.indicator_of_notMem
        (show (z - algebraMap K _ 1).2 ∉ (finiteIdealSubgroup K 1 : Set _) from
          mt hind_iff.mpr hz)]

private lemma isolatedOneSchwartz_algebraMap [DecidableEq K] (x : K) :
    isolatedOneSchwartz K (algebraMap K (AdeleRing (𝓞 K) K) x) = if x = 1 then 1 else 0 := by
  rw [isolatedOneSchwartz_eq_sub_one, ← map_sub, isolatedOriginSchwartz_algebraMap]
  by_cases hx1 : x = 1
  · subst hx1
    simp
  · have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    rw [ite_eq_right hx1, ite_eq_right hne]

private lemma adelicFourier_isolatedOne_eq_origin_algebraMap (y : K) :
    adelicFourier (isolatedOneSchwartz K) (algebraMap K (AdeleRing (𝓞 K) K) y) =
      adelicFourier (isolatedOriginSchwartz K) (algebraMap K (AdeleRing (𝓞 K) K) y) := by
  rw [adelicFourier_apply, adelicFourier_apply]
  let a₁ : AdeleRing (𝓞 K) K := algebraMap K (AdeleRing (𝓞 K) K) 1
  let ay : AdeleRing (𝓞 K) K := algebraMap K (AdeleRing (𝓞 K) K) y
  have hshift := integral_sub_right_eq_self
    (fun z : AdeleRing (𝓞 K) K ↦ adelicChar K (-(z * ay)) * isolatedOriginSchwartz K z) a₁
    (μ := adelicHaar K)
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [isolatedOneSchwartz_eq_sub_one]
  congr 1
  have hchar : adelicChar K (-((x - a₁) * ay)) =
      adelicChar K (-(x * ay)) * adelicChar K (a₁ * ay) := by
    rw [← adelicChar_add]
    congr 1
    ring
  have htriv : adelicChar K (a₁ * ay) = 1 := by
    dsimp only [a₁, ay]
    rw [← map_mul, adelicChar_algebraMap]
  rw [hchar, htriv, mul_one]

/-- Explicit `n = 2` Schwartz–Bruhat function in `AdelicMatrixSchwartzSpan K 2` isolating `I_2`
with weight `+1` and the rank-`1` singular matrix `E_{0,0}` with weight `-1`. -/
@[expose]
def singularSharpnessWitness :
    Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K) → ℂ :=
  matrixPureTensor
      (fun i j : Fin 2 ↦ if i = j then isolatedOneSchwartz K else isolatedOriginSchwartz K) -
    matrixPureTensor
      (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then isolatedOneSchwartz K else isolatedOriginSchwartz K)

/-- **Invertible-Restriction Sharpness Theorem (`n = 2`)**: `singularSharpnessWitness K` lies in
`AdelicMatrixSchwartzSpan K 2` and vanishes at `0` together with its matrix Fourier transform at
`0` (so all rank-`0` boundary terms are zero), yet restricting both lattice sums to `GL_2(K)`
breaks matrix Poisson summation (`1 ≠ 0`) because of the omitted rank-`1` singular matrix
`E_{0,0}`. -/
theorem tsum_gl_singularSharpnessWitness_ne_fourier :
    singularSharpnessWitness K ∈ AdelicMatrixSchwartzSpan K 2 ∧
    singularSharpnessWitness K 0 = 0 ∧
    matrixFourierFun K 2 (singularSharpnessWitness K) 0 = 0 ∧
    (∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
        singularSharpnessWitness K
          ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K)))) = 1 ∧
    (∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
        matrixFourierFun K 2 (singularSharpnessWitness K)
          ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K)))) = 0 ∧
    (∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
        singularSharpnessWitness K
          ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K)))) ≠
      ∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
        matrixFourierFun K 2 (singularSharpnessWitness K)
          ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K))) := by
  classical
  let Φ₁ : Fin 2 → Fin 2 → AdelicSchwartz K :=
    fun i j ↦ if i = j then isolatedOneSchwartz K else isolatedOriginSchwartz K
  let Φ₂ : Fin 2 → Fin 2 → AdelicSchwartz K :=
    fun i j ↦ if i = 0 ∧ j = 0 then isolatedOneSchwartz K else isolatedOriginSchwartz K
  have hmem₁ : matrixPureTensor Φ₁ ∈ AdelicMatrixSchwartzSpan K 2 := matrixPureTensor_mem_span Φ₁
  have hmem₂ : matrixPureTensor Φ₂ ∈ AdelicMatrixSchwartzSpan K 2 := matrixPureTensor_mem_span Φ₂
  have hmem : singularSharpnessWitness K ∈ AdelicMatrixSchwartzSpan K 2 :=
    (AdelicMatrixSchwartzSpan K 2).sub_mem hmem₁ hmem₂
  have hzero_mat : (0 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) =
      (0 : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K)) := by
    ext i j
    simp
  have h00_one : isolatedOneSchwartz K 0 = 0 := by
    have h := isolatedOneSchwartz_algebraMap K 0
    rw [map_zero, ite_eq_right zero_ne_one] at h
    exact h
  have h11_one : isolatedOneSchwartz K 1 = 1 := by
    have h := isolatedOneSchwartz_algebraMap K 1
    rw [map_one, ite_eq_left rfl] at h
    exact h
  have h00_orig : isolatedOriginSchwartz K 0 = 1 := by
    have h := isolatedOriginSchwartz_algebraMap K 0
    rw [map_zero, ite_eq_left rfl] at h
    exact h
  have h01_ne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have h10_ne : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  have hΦ₁_00 : Φ₁ 0 0 = isolatedOneSchwartz K := ite_eq_left rfl
  have hΦ₁_01 : Φ₁ 0 1 = isolatedOriginSchwartz K := ite_eq_right h01_ne
  have hΦ₁_10 : Φ₁ 1 0 = isolatedOriginSchwartz K := ite_eq_right h10_ne
  have hΦ₁_11 : Φ₁ 1 1 = isolatedOneSchwartz K := ite_eq_left rfl
  have hΦ₂_00 : Φ₂ 0 0 = isolatedOneSchwartz K := ite_eq_left ⟨rfl, rfl⟩
  have hΦ₂_01 : Φ₂ 0 1 = isolatedOriginSchwartz K := ite_eq_right fun h ↦ h01_ne h.2.symm
  have hΦ₂_10 : Φ₂ 1 0 = isolatedOriginSchwartz K := ite_eq_right fun h ↦ h10_ne h.1
  have hΦ₂_11 : Φ₂ 1 1 = isolatedOriginSchwartz K := ite_eq_right fun h ↦ h10_ne h.1
  have hval_zero : singularSharpnessWitness K 0 = 0 := by
    let Z : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K) := 0
    change matrixPureTensor Φ₁ Z - matrixPureTensor Φ₂ Z = 0
    rw [matrixPureTensor_def, matrixPureTensor_def]
    simp only [Z, Matrix.zero_apply]
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      hΦ₁_00, hΦ₁_01, hΦ₁_10, hΦ₁_11, hΦ₂_00, hΦ₂_01, hΦ₂_10, hΦ₂_11, h00_one]
    ring
  have hF_rat_zero : ∀ γ : Matrix (Fin 2) (Fin 2) K,
      matrixFourierFun K 2 (singularSharpnessWitness K)
        (γ.map (algebraMap K (AdeleRing (𝓞 K) K))) = 0 := by
    intro γ
    change matrixFourierFun K 2 (matrixPureTensor Φ₁ - matrixPureTensor Φ₂) _ = 0
    rw [matrixFourierFun_sub_mem hmem₁ hmem₂, Pi.sub_apply, matrixFourierFun_matrixPureTensor,
      matrixFourierFun_matrixPureTensor, matrixFourierPureTensor_def, matrixFourierPureTensor_def,
      sub_eq_zero]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [Φ₁, Φ₂, Matrix.map_apply]
    by_cases hdiag : j = i
    · by_cases h00 : j = 0 ∧ i = 0
      · rw [ite_eq_left hdiag, ite_eq_left h00]
      · rw [ite_eq_left hdiag, ite_eq_right h00, adelicFourier_isolatedOne_eq_origin_algebraMap]
    · have hn00 : ¬(j = 0 ∧ i = 0) := fun ⟨hj, hi⟩ ↦ hdiag (hj.trans hi.symm)
      rw [ite_eq_right hdiag, ite_eq_right hn00]
  have hF_zero : matrixFourierFun K 2 (singularSharpnessWitness K) 0 = 0 := by
    rw [hzero_mat]
    exact hF_rat_zero 0
  have hgl_val : ∀ g : Matrix.GeneralLinearGroup (Fin 2) K,
      singularSharpnessWitness K
        ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K))) =
        if g = 1 then 1 else 0 := by
    intro g
    set M : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K)
    change matrixPureTensor Φ₁ (M.map (algebraMap K (AdeleRing (𝓞 K) K))) -
      matrixPureTensor Φ₂ (M.map (algebraMap K (AdeleRing (𝓞 K) K))) = _
    have hΦ₂_gl : matrixPureTensor Φ₂ (M.map (algebraMap K (AdeleRing (𝓞 K) K))) = 0 := by
      rw [matrixPureTensor_def, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
        hΦ₂_00, hΦ₂_01, hΦ₂_10, hΦ₂_11]
      simp only [Matrix.map_apply]
      rw [isolatedOneSchwartz_algebraMap, isolatedOriginSchwartz_algebraMap,
        isolatedOriginSchwartz_algebraMap, isolatedOriginSchwartz_algebraMap]
      by_cases h10 : M 1 0 = 0
      · by_cases h11 : M 1 1 = 0
        · exfalso
          have hdet0 : Matrix.det M = 0 := by
            rw [Matrix.det_fin_two, h10, h11]
            ring
          exact (Matrix.GeneralLinearGroup.det g).ne_zero hdet0
        · rw [ite_eq_right h11]
          ring
      · rw [ite_eq_right h10]
        ring
    rw [hΦ₂_gl, sub_zero]
    by_cases hg1 : g = 1
    · subst hg1
      have hM1 : M = 1 := rfl
      rw [ite_eq_left rfl, hM1, matrixPureTensor_def, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two, hΦ₁_00, hΦ₁_01, hΦ₁_10, hΦ₁_11]
      simp [h11_one, h00_orig]
    · rw [ite_eq_right hg1]
      have hne_mat : M ≠ 1 := fun hmat ↦ hg1 (Units.ext hmat)
      rw [matrixPureTensor_def, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
        hΦ₁_00, hΦ₁_01, hΦ₁_10, hΦ₁_11]
      simp only [Matrix.map_apply]
      rw [isolatedOneSchwartz_algebraMap, isolatedOriginSchwartz_algebraMap,
        isolatedOriginSchwartz_algebraMap, isolatedOneSchwartz_algebraMap]
      by_cases h00 : M 0 0 = 1
      · by_cases h01 : M 0 1 = 0
        · by_cases h10 : M 1 0 = 0
          · have h11 : M 1 1 ≠ 1 := fun h11 ↦ hne_mat <| by
              ext i j
              fin_cases i
              · fin_cases j
                · exact h00
                · exact h01
              · fin_cases j
                · exact h10
                · exact h11
            rw [ite_eq_right h11]
            ring
          · rw [ite_eq_right h10]
            ring
        · rw [ite_eq_right h01]
          ring
      · rw [ite_eq_right h00]
        ring
  have hsum_primal :
      (∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
          singularSharpnessWitness K
            ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K)))) = 1 := by
    simp_rw [hgl_val]
    exact tsum_ite_eq 1 1
  have hsum_dual :
      (∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
          matrixFourierFun K 2 (singularSharpnessWitness K)
            ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K)))) = 0 := by
    simp_rw [hF_rat_zero]
    exact tsum_zero
  have hne :
      (∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
          singularSharpnessWitness K
            ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K)))) ≠
        ∑' g : Matrix.GeneralLinearGroup (Fin 2) K,
          matrixFourierFun K 2 (singularSharpnessWitness K)
            ((g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K (AdeleRing (𝓞 K) K))) := by
    rw [hsum_primal, hsum_dual]
    norm_num
  exact ⟨hmem, hval_zero, hF_zero, hsum_primal, hsum_dual, hne⟩

end WitnessAndSharpness

end PaperLib.GodementJacquet

end
