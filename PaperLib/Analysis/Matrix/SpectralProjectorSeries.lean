module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Perturbation Series for Symmetric Spectral Projectors

Xia's (2021) resolvent-residue perturbation expansion and remainder bounds for symmetric spectral
projectors inside `namespace Matrix`:
1. `Matrix.spectralProjectorPow`: orthogonal complement projector (`s = 0`) and negative-power
   pseudoinverses (`s ≥ 1`), with symmetry, orthogonality, power laws, and `Δ⁻¹ ^ s` norm bounds.
2. `Matrix.spectralSeriesTerm`: homogeneous degree-`k` signed composition sum `S_k(E)` with
   explicit `k = 0, 1, 2` formulas, scalar homogeneity, and transpose symmetry.
3. `Matrix.spectralNorm_spectralProjector_sub_sum_le`: Cauchy contour integral on `C(0, Δ / 2)`
   and Neumann-series bounds `‖S_k(E)‖ ≤ (2‖E‖ / Δ) ^ k` and `K₀`-th remainder
   `≤ 2 * (2‖E‖ / Δ) ^ (K₀ + 1)` when `Eᵀ = E` and `‖E‖ ≤ Δ / 4`, plus `K₀ = 1, 2`
   specializations and invariant-subspace / top-eigenvector bridges.
4. Concrete `Fin 2` non-vacuity and sharpness witnesses.
-/

public section
namespace Matrix
open Complex MeasureTheory Metric Topology
open scoped BigOperators InnerProductSpace Matrix Real
/-! ### Section 1: Spectral Projector and Pseudoinverse Powers -/
section SpectralProjectorPow
variable {ι κ : Type*}
/-- Orthogonal complement projector (`s = 0`) and negative-power pseudoinverses (`s ≥ 1`). -/
noncomputable def spectralProjectorPow [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix ι κ ℝ) (d : κ → ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1 - U₀ * U₀ᵀ
  | s + 1 => U₀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (s + 1)) * U₀ᵀ

/-- Definitional expansion of `Matrix.spectralProjectorPow`. -/
theorem spectralProjectorPow_def [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix ι κ ℝ) (d : κ → ℝ) (s : ℕ) : spectralProjectorPow U₀ d s = match s with
      | 0 => 1 - U₀ * U₀ᵀ
      | k + 1 => U₀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (k + 1)) * U₀ᵀ := by rfl

@[simp, grind =] theorem spectralProjectorPow_zero [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix ι κ ℝ) (d : κ → ℝ) : spectralProjectorPow U₀ d 0 = 1 - U₀ * U₀ᵀ := by rfl

@[simp, grind =] theorem spectralProjectorPow_succ [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix ι κ ℝ) (d : κ → ℝ) (s : ℕ) : spectralProjectorPow U₀ d (s + 1) =
      U₀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (s + 1)) * U₀ᵀ := by rfl

@[simp] theorem transpose_spectralProjectorPow [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix ι κ ℝ) (d : κ → ℝ) (s : ℕ) :
    (spectralProjectorPow U₀ d s)ᵀ = spectralProjectorPow U₀ d s := by
  cases s <;> simp [transpose_sub, transpose_mul, Matrix.mul_assoc]

/-- Every `spectralProjectorPow U₀ d s` is Hermitian. -/
theorem isHermitian_spectralProjectorPow [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U₀ : Matrix ι κ ℝ) (d : κ → ℝ) (s : ℕ) : (spectralProjectorPow U₀ d s).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_spectralProjectorPow]
section OrthonormalAlgebra
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- When `U₀ᵀ * U₀ = 1`, `spectralProjectorPow U₀ d 0` is idempotent. -/
theorem spectralProjectorPow_zero_mul_self {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (d : κ → ℝ) :
    spectralProjectorPow U₀ d 0 * spectralProjectorPow U₀ d 0 = spectralProjectorPow U₀ d 0 := by
  have hP : (U₀ * U₀ᵀ) * (U₀ * U₀ᵀ) = U₀ * U₀ᵀ := by
    rw [show (U₀ * U₀ᵀ) * (U₀ * U₀ᵀ) = U₀ * (U₀ᵀ * U₀) * U₀ᵀ by simp only [Matrix.mul_assoc],
      hU₀, Matrix.mul_one]
  simp only [spectralProjectorPow_zero, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP,
    sub_self, sub_zero]

/-- When `U₀ᵀ * U₀ = 1`, `spectralProjectorPow U₀ d 0` annihilates positive indices on the right. -/
theorem spectralProjectorPow_zero_mul_succ {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (d : κ → ℝ) (s : ℕ) : spectralProjectorPow U₀ d 0 * spectralProjectorPow U₀ d (s + 1) = 0 := by
  simp only [spectralProjectorPow_zero, spectralProjectorPow_succ, sub_mul, Matrix.one_mul]
  rw [show U₀ * U₀ᵀ * (U₀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (s + 1)) * U₀ᵀ) =
      U₀ * (U₀ᵀ * U₀) * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (s + 1)) * U₀ᵀ by
    simp only [Matrix.mul_assoc], hU₀, Matrix.mul_one, sub_self]

/-- When `U₀ᵀ * U₀ = 1`, positive-index terms annihilate `spectralProjectorPow U₀ d 0`. -/
theorem spectralProjectorPow_succ_mul_zero {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (d : κ → ℝ) (s : ℕ) : spectralProjectorPow U₀ d (s + 1) * spectralProjectorPow U₀ d 0 = 0 := by
  simpa only [transpose_mul, transpose_spectralProjectorPow, transpose_zero] using
    congrArg transpose (spectralProjectorPow_zero_mul_succ hU₀ d s)

/-- Multiplicative law for positive-index `spectralProjectorPow` terms when `U₀ᵀ * U₀ = 1`. -/
theorem spectralProjectorPow_succ_mul_succ {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (d : κ → ℝ) (a b : ℕ) : spectralProjectorPow U₀ d (a + 1) * spectralProjectorPow U₀ d (b + 1) =
      spectralProjectorPow U₀ d (a + b + 2) := by
  simp only [spectralProjectorPow_succ]
  rw [show (U₀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (a + 1)) * U₀ᵀ) *
        (U₀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (b + 1)) * U₀ᵀ) =
      U₀ * (Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (a + 1)) * (U₀ᵀ * U₀) *
        Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ (b + 1))) * U₀ᵀ by simp only [Matrix.mul_assoc],
    hU₀, Matrix.mul_one, diagonal_mul_diagonal]
  congr 2; exact congrArg Matrix.diagonal (funext fun i ↦ by rw [← pow_add]; ring_nf)

/-- Power identity `spectralProjectorPow U₀ d (s + 1) = (spectralProjectorPow U₀ d 1) ^ (s + 1)`. -/
theorem spectralProjectorPow_succ_eq_pow {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (d : κ → ℝ) (s : ℕ) :
    spectralProjectorPow U₀ d (s + 1) = (spectralProjectorPow U₀ d 1) ^ (s + 1) := by
  induction s with
  | zero => rw [pow_one]
  | succ k ih => rw [pow_succ, ← ih, spectralProjectorPow_succ_mul_succ hU₀ d k 0]

/-- Spectral norm bound at `s = 0`: `spectralNorm (spectralProjectorPow U₀ d 0) ≤ 1`. -/
theorem spectralNorm_spectralProjectorPow_zero_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (d : κ → ℝ) : spectralNorm (spectralProjectorPow U₀ d 0) ≤ 1 := by
  rw [spectralProjectorPow_zero]
  exact (isOrthonormalCols_iff.mpr hU₀).spectralNorm_one_sub_mul_transpose_self_le_one

/-- Spectral norm bound at `s + 1` when `0 < Δ` and `∀ i, Δ ≤ |d i|`. -/
theorem spectralNorm_spectralProjectorPow_succ_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd : ∀ i, Δ ≤ |d i|) (s : ℕ) :
    spectralNorm (spectralProjectorPow U₀ d (s + 1)) ≤ Δ⁻¹ ^ (s + 1) := by
  have hUorth : U₀.IsOrthonormalCols := isOrthonormalCols_iff.mpr hU₀
  rw [spectralProjectorPow_succ, hUorth.spectralNorm_mul_transpose_right,
    hUorth.spectralNorm_mul_left]
  refine (spectralNorm_le_iff (pow_nonneg (inv_nonneg.mpr hΔ.le) (s + 1))).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hΔ.le) (s + 1)) (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show ((Matrix.diagonal fun j ↦ (d j)⁻¹ ^ (s + 1)).toEuclideanLin x).ofLp i =
      (d i)⁻¹ ^ (s + 1) * x.ofLp i by simp [toLpLin_apply, Matrix.mulVec_diagonal],
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, ← sq_abs ((d i)⁻¹ ^ _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by
    rw [abs_pow, abs_inv]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_anti₀ hΔ (hd i)) (s + 1)) 2)
    (sq_nonneg _)

/-- Unified spectral norm bound `spectralNorm (spectralProjectorPow U₀ d s) ≤ Δ⁻¹ ^ s`. -/
theorem spectralNorm_spectralProjectorPow_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd : ∀ i, Δ ≤ |d i|) (s : ℕ) :
    spectralNorm (spectralProjectorPow U₀ d s) ≤ Δ⁻¹ ^ s := by
  cases s with
  | zero => simpa using spectralNorm_spectralProjectorPow_zero_le hU₀ d
  | succ k => exact spectralNorm_spectralProjectorPow_succ_le hU₀ hΔ hd k
end OrthonormalAlgebra
end SpectralProjectorPow

/-! ### Section 2: Homogeneous Degree-`k` Perturbation Series Term -/

section SpectralSeriesTerm
variable {ι : Type*} [Fintype ι]
/-- Homogeneous degree-`k` Xia perturbation series term `S_k(E)` for `P_neg : ℕ → Matrix ι ι ℝ`. -/
def spectralSeriesTerm (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → Fin (k + 1) ↦ ∑ j, (α j : ℕ) = k),
    (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (α j : ℕ) ≠ 0).card + 1) •
      Fin.foldl k (fun acc j ↦ acc * E * P_neg (α j.succ)) (P_neg (α 0))

/-- Definitional expansion of `Matrix.spectralSeriesTerm`. -/
theorem spectralSeriesTerm_def (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) (k : ℕ) :
    spectralSeriesTerm P_neg E k =
      ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → Fin (k + 1) ↦ ∑ j, (α j : ℕ) = k),
        (-1 : ℝ) ^ ((Finset.univ.filter fun j ↦ (α j : ℕ) ≠ 0).card + 1) •
          Fin.foldl k (fun acc j ↦ acc * E * P_neg (α j.succ)) (P_neg (α 0)) := by rfl

@[simp] theorem spectralSeriesTerm_zero (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) :
    spectralSeriesTerm P_neg E 0 = -(P_neg 0) := by
  rw [spectralSeriesTerm_def, Finset.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 1))]
  · simp
  · intro α _ hα; exfalso; apply hα; ext j; fin_cases j; simp [Subsingleton.elim (α 0) (0 : Fin 1)]
  · intro hmem; exfalso; exact hmem (by simp)

private lemma sum_fin_two_fun {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ α : Fin 2 → Fin 2, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 := ⟨fun α ↦ (α 0, α 1), fun p ↦ ![p.1, p.2],
      fun α ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) (fun α ↦ congrArg f (e.left_inv α).symm)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, e, add_assoc]

private lemma sum_fin_three_fun {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 3) → M) :
    ∑ α : Fin 3 → Fin 3, f α = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f ![a, b, c] := by
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    ⟨fun α ↦ (α 0, α 1, α 2), fun p ↦ ![p.1, p.2.1, p.2.2],
      fun α ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) (fun α ↦ congrArg f (e.left_inv α).symm)]
  simp only [Fintype.sum_prod_type]; rfl

/-- Degree-`1` series term: `P_neg 1 * E * P_neg 0 + P_neg 0 * E * P_neg 1`. -/
theorem spectralSeriesTerm_one (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) :
    spectralSeriesTerm P_neg E 1 = P_neg 1 * E * P_neg 0 + P_neg 0 * E * P_neg 1 := by
  rw [spectralSeriesTerm_def, Finset.sum_filter, sum_fin_two_fun]
  have hc : (Finset.univ.filter fun j : Fin 2 ↦ ((![0, 1] : Fin 2 → Fin 2) j : ℕ) ≠ 0).card = 1 ∧
      (Finset.univ.filter fun j : Fin 2 ↦ ((![1, 0] : Fin 2 → Fin 2) j : ℕ) ≠ 0).card = 1 := by
    decide
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte, hc.1, hc.2, Fin.foldl_succ,
    Fin.foldl_zero, Fin.succ_zero_eq_one]; norm_num; rw [add_comm]

/-- Degree-`2` series term: explicit 6-term second-order expansion. -/
theorem spectralSeriesTerm_two (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) :
    spectralSeriesTerm P_neg E 2 =
      P_neg 2 * E * P_neg 0 * E * P_neg 0 + P_neg 0 * E * P_neg 2 * E * P_neg 0 +
      P_neg 0 * E * P_neg 0 * E * P_neg 2 - P_neg 1 * E * P_neg 1 * E * P_neg 0 -
      P_neg 1 * E * P_neg 0 * E * P_neg 1 - P_neg 0 * E * P_neg 1 * E * P_neg 1 := by
  rw [spectralSeriesTerm_def, Finset.sum_filter, sum_fin_three_fun]
  have hc : (Finset.univ.filter fun j : Fin 3 ↦ ((![2, 0, 0] : Fin 3 → Fin 3) j : ℕ) ≠ 0).card = 1 ∧
      (Finset.univ.filter fun j : Fin 3 ↦ ((![0, 2, 0] : Fin 3 → Fin 3) j : ℕ) ≠ 0).card = 1 ∧
      (Finset.univ.filter fun j : Fin 3 ↦ ((![0, 0, 2] : Fin 3 → Fin 3) j : ℕ) ≠ 0).card = 1 ∧
      (Finset.univ.filter fun j : Fin 3 ↦ ((![1, 1, 0] : Fin 3 → Fin 3) j : ℕ) ≠ 0).card = 2 ∧
      (Finset.univ.filter fun j : Fin 3 ↦ ((![1, 0, 1] : Fin 3 → Fin 3) j : ℕ) ≠ 0).card = 2 ∧
      (Finset.univ.filter fun j : Fin 3 ↦ ((![0, 1, 1] : Fin 3 → Fin 3) j : ℕ) ≠ 0).card = 2 := by
    decide
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, zero_add, add_zero,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, Fin.foldl_succ, Fin.foldl_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; norm_num; abel_nf

private lemma fin_foldl_smul_general (c : ℝ) (E : Matrix ι ι ℝ) (k : ℕ)
    (f : Fin (k + 1) → Matrix ι ι ℝ) : Fin.foldl k (fun acc j ↦ acc * (c • E) * f j.succ) (f 0) =
      c ^ k • Fin.foldl k (fun acc j ↦ acc * E * f j.succ) (f 0) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    have ih' := ih (fun i ↦ f i.castSucc); simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih'
    change (Fin.foldl m (fun acc j ↦ acc * (c • E) * f j.castSucc.succ) (f 0)) * (c • E) *
        f (Fin.last m).succ =
      c ^ (m + 1) • ((Fin.foldl m (fun acc j ↦ acc * E * f j.castSucc.succ) (f 0)) * E *
        f (Fin.last m).succ)
    rw [ih', Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      ← pow_succ' c m]

/-- Degree-`k` scalar homogeneity of `Matrix.spectralSeriesTerm`. -/
theorem spectralSeriesTerm_smul (P_neg : ℕ → Matrix ι ι ℝ) (c : ℝ) (E : Matrix ι ι ℝ) (k : ℕ) :
    spectralSeriesTerm P_neg (c • E) k = c ^ k • spectralSeriesTerm P_neg E k := by
  rw [spectralSeriesTerm_def, spectralSeriesTerm_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [fin_foldl_smul_general c E k (fun j ↦ P_neg (α j)), smul_comm]

/-- Negation scaling of `Matrix.spectralSeriesTerm`. -/
theorem spectralSeriesTerm_neg (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) (k : ℕ) :
    spectralSeriesTerm P_neg (-E) k = (-1 : ℝ) ^ k • spectralSeriesTerm P_neg E k := by
  rw [show -E = (-1 : ℝ) • E by simp, spectralSeriesTerm_smul]

private lemma mul_fin_foldl_assoc (A E B : Matrix ι ι ℝ) (m : ℕ) (g : Fin m → Matrix ι ι ℝ) :
    A * E * Fin.foldl m (fun acc j ↦ acc * E * g j) B =
      Fin.foldl m (fun acc j ↦ acc * E * g j) (A * E * B) := by
  induction m generalizing B with
  | zero => simp
  | succ k ih => simpa only [Fin.foldl_succ, mul_assoc] using ih (B * E * g 0) (fun j ↦ g j.succ)

private lemma fin_foldl_ext {α : Type*} : ∀ (n : ℕ) {f₁ f₂ : α → Fin n → α} {b₁ b₂ : α},
      b₁ = b₂ → (∀ a i, f₁ a i = f₂ a i) → Fin.foldl n f₁ b₁ = Fin.foldl n f₂ b₂
  | 0, _, _, _, _, hb, _ => hb
  | k + 1, _, _, _, _, hb, hf => by
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact fin_foldl_ext k (by rw [hb, hf]) fun a i ↦ hf a i.succ

private lemma transpose_fin_foldl (k : ℕ) (E : Matrix ι ι ℝ) (f : Fin (k + 1) → Matrix ι ι ℝ) :
    (Fin.foldl k (fun acc j ↦ acc * E * f j.succ) (f 0))ᵀ =
      Fin.foldl k (fun acc j ↦ acc * Eᵀ * (f (Fin.rev j.succ))ᵀ) (f (Fin.rev 0))ᵀ := by
  induction k with
  | zero => simp [Fin.rev_zero]
  | succ m ih =>
    rw [Fin.foldl_succ_last]; have ih' := ih (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih'
    change ((Fin.foldl m (fun acc j ↦ acc * E * f j.castSucc.succ) (f 0)) * E *
        f (Fin.last m).succ)ᵀ = _
    rw [transpose_mul, transpose_mul, ih', ← mul_assoc, mul_fin_foldl_assoc]
    symm; rw [Fin.foldl_succ, show (Fin.last m).succ = Fin.rev (0 : Fin (m + 2)) by ext; simp]
    refine fin_foldl_ext m rfl fun _ j ↦ ?_
    congr 2; apply congrArg f; ext; simp [Fin.val_rev, Fin.val_castSucc]

/-- General transpose identity for `Matrix.spectralSeriesTerm`. -/
theorem transpose_spectralSeriesTerm_eq (P_neg : ℕ → Matrix ι ι ℝ) (E : Matrix ι ι ℝ) (k : ℕ) :
    (spectralSeriesTerm P_neg E k)ᵀ = spectralSeriesTerm (fun s ↦ (P_neg s)ᵀ) Eᵀ k := by
  rw [spectralSeriesTerm_def, spectralSeriesTerm_def, transpose_sum, Finset.sum_filter,
    Finset.sum_filter]
  let e : (Fin (k + 1) → Fin (k + 1)) ≃ (Fin (k + 1) → Fin (k + 1)) :=
    ⟨fun α j ↦ α (Fin.rev j), fun α j ↦ α (Fin.rev j),
      fun α ↦ by ext j; simp, fun α ↦ by ext j; simp⟩
  refine Fintype.sum_equiv e _ _ fun α ↦ ?_
  simp_rw [show ∀ j : Fin (k + 1), (e α) j = α (Fin.rev j) from fun _ ↦ rfl]
  rw [show (∑ j : Fin (k + 1), (α (Fin.rev j) : ℕ)) = ∑ j : Fin (k + 1), (α j : ℕ) from
      Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl,
    show (Finset.univ.filter fun j : Fin (k + 1) ↦ (α (Fin.rev j) : ℕ) ≠ 0).card =
      (Finset.univ.filter fun j : Fin (k + 1) ↦ (α j : ℕ) ≠ 0).card from
      Finset.card_bij (fun j _ ↦ Fin.rev j)
        (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun j hj ↦ ⟨Fin.rev j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev] at hj ⊢; exact hj,
          Fin.rev_rev j⟩)]
  split_ifs
  · rw [transpose_smul, transpose_fin_foldl k E (fun j ↦ P_neg (α j))]
  · simp

/-- Symmetry of `spectralSeriesTerm` when every `P_neg s` and `E` are symmetric. -/
theorem transpose_spectralSeriesTerm {P_neg : ℕ → Matrix ι ι ℝ}
    (hP : ∀ s, (P_neg s)ᵀ = P_neg s) {E : Matrix ι ι ℝ} (hE : Eᵀ = E) (k : ℕ) :
    (spectralSeriesTerm P_neg E k)ᵀ = spectralSeriesTerm P_neg E k := by
  rw [transpose_spectralSeriesTerm_eq, hE]; simp_rw [hP]
end SpectralSeriesTerm

/-! ### Section 3: Cauchy Contour Integral & Symmetric Spectral Projector Expansion -/

section SymmetricXiaTheorem
section PrivateCauchyHelpers
private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by ext i; simp

private lemma finrank_range_of_orthonormal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : Uᵀ * U = 1) :
    Module.finrank ℝ (LinearMap.range U.toEuclideanLin) = Fintype.card κ := by
  classical
  refine (LinearMap.finrank_range_of_inj fun x y h ↦ ?_).trans finrank_euclideanSpace
  have h1 := congrArg Uᵀ.toEuclideanLin h
  rwa [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hU,
    toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h1

private lemma continuousOn_sum {α E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset α) (f : α → ℂ → E) (U : Set ℂ)
    (hf : ∀ a ∈ s, ContinuousOn (f a) U) : ContinuousOn (fun z ↦ ∑ a ∈ s, f a z) U := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    rw [show (fun z ↦ ∑ x ∈ insert a s, f x z) = fun z ↦ f a z + ∑ x ∈ s, f x z by
      ext z; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma differentiableOn_sum {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset α) (f : α → ℂ → E) (U : Set ℂ) (hf : ∀ a ∈ s, DifferentiableOn ℂ (f a) U) :
    DifferentiableOn ℂ (fun z ↦ ∑ a ∈ s, f a z) U := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun z ↦ ∑ x ∈ insert a s, f x z) = fun z ↦ f a z + ∑ x ∈ s, f x z by
      ext z; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private noncomputable def complexifyVec {ι : Type*} (v : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)

private lemma norm_complexifyVec {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖complexifyVec u‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [complexifyVec]
section FixedIndex
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
private noncomputable def realMatToCLM (M : Matrix ι ι ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M.map (algebraMap ℝ ℂ))

private lemma realMatToCLM_one : realMatToCLM (1 : Matrix ι ι ℝ) = 1 := by
  rw [realMatToCLM, show (1 : Matrix ι ι ℝ).map (algebraMap ℝ ℂ) = 1 by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp, map_one]

private lemma realMatToCLM_add (A B : Matrix ι ι ℝ) :
    realMatToCLM (A + B) = realMatToCLM A + realMatToCLM B := by
  rw [realMatToCLM, realMatToCLM, realMatToCLM, ← map_add]; congr 1; ext; simp

private lemma realMatToCLM_sub (A B : Matrix ι ι ℝ) :
    realMatToCLM (A - B) = realMatToCLM A - realMatToCLM B := by
  rw [realMatToCLM, realMatToCLM, realMatToCLM, ← map_sub]; congr 1; ext; simp

private lemma realMatToCLM_mul (A B : Matrix ι ι ℝ) :
    realMatToCLM (A * B) = realMatToCLM A * realMatToCLM B := by
  rw [realMatToCLM, realMatToCLM, realMatToCLM, ← map_mul]; congr 1; ext; simp [Matrix.mul_apply]

private lemma realMatToCLM_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    realMatToCLM (c • A) = (c : ℂ) • realMatToCLM A := by
  rw [realMatToCLM, realMatToCLM, ← map_smul]; congr 1; ext; simp

private lemma realMatToCLM_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    realMatToCLM (∑ x ∈ s, f x) = ∑ x ∈ s, realMatToCLM (f x) := by
  rw [realMatToCLM]; simp_rw [realMatToCLM]; rw [← map_sum]; congr 1; ext; simp [Matrix.sum_apply]

private lemma realMatToCLM_complexifyVec (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    realMatToCLM M (complexifyVec v) = complexifyVec (M.toEuclideanLin v) := by
  ext; simp only [realMatToCLM, complexifyVec, Matrix.mulVec, dotProduct, toLpLin_apply]
  push_cast; rfl

private lemma norm_realMatToCLM (M : Matrix ι ι ℝ) : ‖realMatToCLM M‖ = spectralNorm M := by
  have hpyth : ∀ u v : EuclideanSpace ℝ ι,
      ‖complexifyVec u + Complex.I • complexifyVec v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := fun u v ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (complexifyVec u + Complex.I • complexifyVec v).ofLp i =
        (u.ofLp i : ℂ) + (v.ofLp i : ℂ) * Complex.I by simp [complexifyVec, mul_comm],
      Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]; simp [Real.norm_eq_abs]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (spectralNorm_nonneg M) fun x ↦ ?_)
    ((spectralNorm_le_iff (norm_nonneg _)).mpr fun u ↦ by
      calc ‖M.toEuclideanLin u‖ = ‖realMatToCLM M (complexifyVec u)‖ := by
              rw [realMatToCLM_complexifyVec, norm_complexifyVec]
        _ ≤ ‖realMatToCLM M‖ * ‖u‖ := by
              simpa [norm_complexifyVec] using (realMatToCLM M).le_opNorm (complexifyVec u))
  let xr : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i).re
  let xi : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i).im
  have hx : x = complexifyVec xr + Complex.I • complexifyVec xi := by
    ext i; simp only [complexifyVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xr, xi]
    rw [mul_comm Complex.I, Complex.re_add_im]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spectralNorm_nonneg M) (norm_nonneg x))).mp ?_
  rw [show realMatToCLM M x = complexifyVec (M.toEuclideanLin xr) +
        Complex.I • complexifyVec (M.toEuclideanLin xi) by
      rw [hx, map_add, map_smul, realMatToCLM_complexifyVec, realMatToCLM_complexifyVec],
    hpyth, mul_pow, show ‖x‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 by rw [hx, hpyth], mul_add]
  have hr := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm M xr) 2
  have hi := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm M xi) 2
  rw [mul_pow] at hr hi; exact add_le_add hr hi

private noncomputable def resolventZeroMat (U₀ : Matrix ι κ ℝ) (d : κ → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  let U₀c : Matrix ι κ ℂ := U₀.map (algebraMap ℝ ℂ)
  z⁻¹ • (1 - U₀c * U₀cᴴ) + U₀c * Matrix.diagonal (fun i ↦ (z - (d i : ℂ))⁻¹) * U₀cᴴ

private lemma toCLM_mul_diag_conjTranspose (U₀c : Matrix ι κ ℂ) (f : κ → ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U₀c * Matrix.diagonal f * U₀cᴴ) = ∑ i : κ, f i •
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ) := by
  have hmat : U₀c * Matrix.diagonal f * U₀cᴴ =
      ∑ i : κ, f i • (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ) := by
    ext a b; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_mul, mul_ite, mul_zero, zero_mul,
      ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmat, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

private lemma resolventZeroMat_mul_sub {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (d : κ → ℝ)
    {z : ℂ} (hz0 : z ≠ 0) (hzd : ∀ i, z ≠ (d i : ℂ)) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z) *
      (z • 1 - realMatToCLM (U₀ * Matrix.diagonal d * U₀ᵀ)) = 1 := by
  let A₀ := U₀ * Matrix.diagonal d * U₀ᵀ; let U₀c : Matrix ι κ ℂ := U₀.map (algebraMap ℝ ℂ)
  have hU₀c : U₀cᴴ * U₀c = 1 := by
    rw [show U₀cᴴ = U₀ᵀ.map (algebraMap ℝ ℂ) by ext i j; simp [U₀c], ← Matrix.map_mul, hU₀,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hA₀c : A₀.map (algebraMap ℝ ℂ) = U₀c * Matrix.diagonal (fun i ↦ (d i : ℂ)) * U₀cᴴ := by
    ext a b; simp [A₀, U₀c, Matrix.mul_apply, Matrix.diagonal_apply]
  have hAM_perp : A₀.map (algebraMap ℝ ℂ) * (1 - U₀c * U₀cᴴ) = 0 := by
    rw [hA₀c, mul_sub, Matrix.mul_one, show U₀c * Matrix.diagonal (fun i ↦ (d i : ℂ)) * U₀cᴴ *
        (U₀c * U₀cᴴ) = U₀c * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U₀cᴴ * U₀c) * U₀cᴴ by
      simp only [Matrix.mul_assoc], hU₀c, Matrix.mul_one, sub_self]
  have hMR : (z • 1 - A₀.map (algebraMap ℝ ℂ)) * resolventZeroMat U₀ d z = 1 := by
    dsimp only [resolventZeroMat]
    rw [mul_add, mul_smul_comm, sub_mul, smul_mul_assoc, Matrix.one_mul, hAM_perp, sub_zero,
      smul_smul, inv_mul_cancel₀ hz0, one_smul, sub_mul, smul_mul_assoc, Matrix.one_mul, hA₀c,
      show U₀c * Matrix.diagonal (fun i ↦ (d i : ℂ)) * U₀cᴴ *
        (U₀c * Matrix.diagonal (fun i ↦ (z - (d i : ℂ))⁻¹) * U₀cᴴ) =
        U₀c * (Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U₀cᴴ * U₀c) *
          Matrix.diagonal (fun i ↦ (z - (d i : ℂ))⁻¹)) * U₀cᴴ by simp only [Matrix.mul_assoc],
      hU₀c, Matrix.mul_one, diagonal_mul_diagonal, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hdiag : z • Matrix.diagonal (fun i : κ ↦ (z - (d i : ℂ))⁻¹) -
        Matrix.diagonal (fun i : κ ↦ (d i : ℂ) * (z - (d i : ℂ))⁻¹) = 1 := by
      ext i j; rcases eq_or_ne i j with rfl | hij
      · simp [← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hzd i))]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, sub_add_cancel]
  rw [show z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) - realMatToCLM A₀ =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (z • 1 - A₀.map (algebraMap ℝ ℂ)) by
    simp only [realMatToCLM, map_sub, map_smul, map_one],
    ← map_mul, mul_eq_one_comm.mp hMR, map_one]

private lemma norm_toEuclideanCLM_resolventZeroMat_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd : ∀ i, Δ ≤ |d i|) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) (Δ / 2)) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z)‖ ≤ 2 / Δ := by
  let U₀c : Matrix ι κ ℂ := U₀.map (algebraMap ℝ ℂ)
  have hU₀c : U₀cᴴ * U₀c = 1 := by
    rw [show U₀cᴴ = U₀ᵀ.map (algebraMap ℝ ℂ) by ext i j; simp [U₀c], ← Matrix.map_mul, hU₀,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hadj : ∀ (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ),
      ⟪x, U₀c.toEuclideanLin y⟫_ℂ = ⟪U₀cᴴ.toEuclideanLin x, y⟫_ℂ := fun x y ↦ by
    simp only [PiLp.inner_apply, toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, RCLike.inner_apply, map_sum, map_mul, star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomp_id : ∀ y : EuclideanSpace ℂ κ, U₀cᴴ.toEuclideanLin (U₀c.toEuclideanLin y) = y :=
    fun y ↦ by ext j; simp [toLpLin_apply, Matrix.mulVec_mulVec, hU₀c]
  have hnorm_U₀ : ∀ y : EuclideanSpace ℂ κ, ‖U₀c.toEuclideanLin y‖ = ‖y‖ := fun y ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hadj, hcomp_id]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let y := U₀cᴴ.toEuclideanLin x; let x₁ := x - U₀c.toEuclideanLin y
  have horth : ∀ v : EuclideanSpace ℂ κ, ⟪x₁, U₀c.toEuclideanLin v⟫_ℂ = 0 := fun v ↦ by
    rw [hadj, show U₀cᴴ.toEuclideanLin x₁ = 0 by simp [x₁, y, hcomp_id], inner_zero_left]
  have hx_pyth : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖y‖ ^ 2 := by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x₁ (U₀c.toEuclideanLin y)
      (horth y)
    rw [sub_add_cancel x (U₀c.toEuclideanLin y), hnorm_U₀ y] at hp; nlinarith
  let w : EuclideanSpace ℂ κ := WithLp.toLp 2 fun i ↦ (z - (d i : ℂ))⁻¹ * y.ofLp i
  have hact : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z) x =
      z⁻¹ • x₁ + U₀c.toEuclideanLin w := by
    ext i; simp only [Matrix.ofLp_toEuclideanCLM, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, x₁, y, w, toLpLin_apply]
    rw [resolventZeroMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec x.ofLp U₀c U₀cᴴ,
      ← Matrix.mulVec_mulVec x.ofLp (U₀c * Matrix.diagonal _) U₀cᴴ,
      ← Matrix.mulVec_mulVec (U₀cᴴ *ᵥ x.ofLp) U₀c (Matrix.diagonal _),
      show (Matrix.diagonal fun k ↦ (z - (d k : ℂ))⁻¹) *ᵥ (U₀cᴴ *ᵥ x.ofLp) =
        fun k ↦ (z - (d k : ℂ))⁻¹ * (U₀cᴴ *ᵥ x.ofLp) k by ext k; exact Matrix.mulVec_diagonal _ _ _]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hz_norm : ‖z‖ = Δ / 2 := mem_sphere_zero_iff_norm.mp hz
  have hw_le : ‖w‖ ^ 2 ≤ (2 / Δ) ^ 2 * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [w, norm_mul, mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hdist : Δ / 2 ≤ ‖z - (d i : ℂ)‖ := by
      have h1 := norm_sub_norm_le (d i : ℂ) z
      rw [Complex.norm_real, Real.norm_eq_abs, hz_norm, norm_sub_rev] at h1; linarith [hd i]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by rw [norm_inv]; exact (inv_anti₀ (half_pos hΔ) hdist).trans_eq (inv_div Δ 2)) 2
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z⁻¹ • x₁) (U₀c.toEuclideanLin w)
    (by rw [inner_smul_left, horth w, mul_zero])
  rw [← hact, norm_smul, norm_inv, hz_norm, inv_div, hnorm_U₀ w] at hp
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg x))).mp ?_
  rw [show ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z) x‖ ^ 2 =
      (2 / Δ) ^ 2 * ‖x₁‖ ^ 2 + ‖w‖ ^ 2 by nlinarith, mul_pow, hx_pyth, mul_add]; gcongr
end FixedIndex
private def polyRem {R : Type*} [Ring R] [Module ℂ R] : ℕ → R → R → R → ℂ → R
  | 0, _, B, _, _ => B
  | k + 1, A, B, E, c => ((A + c • B) * E) * polyRem k A B E c + (B * E) * ((A * E) ^ k * A)

private lemma polyRem_spec {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (A B E : R) (c : ℂ) :
    ∀ k : ℕ, ((A + c • B) * E) ^ k * (A + c • B) = (A * E) ^ k * A + c • polyRem k A B E c
  | 0 => by simp [polyRem]
  | k + 1 => by
    rw [pow_succ', mul_assoc, polyRem_spec A B E c k, polyRem, mul_add, mul_smul_comm, add_mul,
      smul_mul_assoc, add_mul, smul_mul_assoc, pow_succ', smul_add]; simp only [mul_assoc]; abel

private lemma differentiableOn_polyRem {Op : Type*} [NormedRing Op] [NormedAlgebra ℂ Op]
    (A B : ℂ → Op) (E : Op) (c : ℂ → ℂ) {s : Set ℂ}
    (hA : DifferentiableOn ℂ A s) (hB : DifferentiableOn ℂ B s) (hc : DifferentiableOn ℂ c s) :
    ∀ k : ℕ, DifferentiableOn ℂ (fun z ↦ polyRem k (A z) (B z) E (c z)) s
  | 0 => hB
  | k + 1 =>
    (((hA.add (hc.smul hB)).mul_const E).mul (differentiableOn_polyRem A B E c hA hB hc k)).add
      ((hB.mul_const E).mul (((hA.mul_const E).pow k).mul hA))

private lemma complex_mul_inv_sub_eq (z w : ℂ) (hw : w ≠ 0) (hzw : z ≠ w) : ∀ k : ℕ,
    z * (z - w)⁻¹ =
      -(∑ j ∈ Finset.range k, z ^ (j + 1) * w⁻¹ ^ (j + 1)) + z ^ (k + 1) * w⁻¹ ^ k * (z - w)⁻¹
  | 0 => by simp
  | k + 1 => by
    rw [complex_mul_inv_sub_eq z w hw hzw k, Finset.sum_range_succ, neg_add, add_assoc]; congr 1
    calc z ^ (k + 1) * w⁻¹ ^ k * (z - w)⁻¹
        = z ^ (k + 1) * (w⁻¹ ^ k * (w⁻¹ * w)) * (z - w)⁻¹ := by rw [inv_mul_cancel₀ hw, mul_one]
      _ = -(z ^ (k + 1) * w⁻¹ ^ (k + 1) * ((z - w) * (z - w)⁻¹)) +
            z ^ (k + 1 + 1) * w⁻¹ ^ (k + 1) * (z - w)⁻¹ := by
          rw [pow_succ w⁻¹ k, pow_succ z (k + 1)]; ring
      _ = -(z ^ (k + 1) * w⁻¹ ^ (k + 1)) + z ^ (k + 1 + 1) * w⁻¹ ^ (k + 1) * (z - w)⁻¹ := by
          rw [mul_inv_cancel₀ (sub_ne_zero.mpr hzw), mul_one]

private lemma sum_mul_pow_mul_sum {R : Type*} [Ring R] {K : ℕ} (f : Fin (K + 1) → R) (E : R) :
    ∀ m : ℕ, ((∑ s : Fin (K + 1), f s) * E) ^ m * (∑ s : Fin (K + 1), f s) =
      ∑ α : Fin (m + 1) → Fin (K + 1), Fin.foldl m (fun acc j ↦ acc * E * f (α j.succ)) (f (α 0))
  | 0 => by
    simp only [pow_zero, one_mul, Fin.foldl_zero]
    exact (Fintype.sum_equiv ⟨fun α : Fin 1 → Fin (K + 1) ↦ α 0, fun s _ ↦ s,
      fun α ↦ by ext j; fin_cases j; rfl, fun _ ↦ rfl⟩ _ f fun _ ↦ rfl).symm
  | m + 1 => by
    rw [show ((∑ s : Fin (K + 1), f s) * E) ^ (m + 1) * (∑ s : Fin (K + 1), f s) =
        (((∑ s : Fin (K + 1), f s) * E) ^ m * (∑ s : Fin (K + 1), f s)) * E *
          (∑ s : Fin (K + 1), f s) by rw [pow_succ]; simp only [mul_assoc],
      sum_mul_pow_mul_sum f E m, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    let e : (Fin (m + 1) → Fin (K + 1)) × Fin (K + 1) ≃ (Fin (m + 2) → Fin (K + 1)) :=
      ⟨fun p ↦ Fin.snoc (α := fun _ ↦ Fin (K + 1)) p.1 p.2,
        fun β ↦ (fun i ↦ β i.castSucc, β (Fin.last (m + 1))),
        fun p ↦ Prod.ext (funext fun i ↦ by simp) (by simp),
        fun β ↦ by ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j⟩
    rw [(Fintype.sum_prod_type (fun p : (Fin (m + 1) → Fin (K + 1)) × Fin (K + 1) ↦
      Fin.foldl m (fun acc j ↦ acc * E * f (p.1 j.succ)) (f (p.1 0)) * E * f p.2)).symm]
    refine Fintype.sum_equiv e _ _ fun ⟨α, s⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.foldl_succ_last]
    rw [show Fin.snoc (α := fun _ ↦ Fin (K + 1)) α s 0 = α 0 by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc],
      show Fin.snoc (α := fun _ ↦ Fin (K + 1)) α s (Fin.last m).succ = s by
        rw [Fin.succ_last, Fin.snoc_last]]
    congr 2; refine fin_foldl_ext m rfl fun _ j ↦ ?_; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]

private lemma fin_foldl_smul_complex {Op : Type*} [Ring Op] [Module ℂ Op]
    [IsScalarTower ℂ Op Op] [SMulCommClass ℂ Op Op] (E : Op) :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℂ) (g : Fin (m + 1) → Op),
      Fin.foldl m (fun acc j ↦ acc * E * (c j.succ • g j.succ)) (c 0 • g 0) =
        (∏ j : Fin (m + 1), c j) • Fin.foldl m (fun acc j ↦ acc * E * g j.succ) (g 0)
  | 0, _, _ => by simp
  | m + 1, c, g => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.prod_univ_castSucc]
    have ih := fin_foldl_smul_complex E m (fun i ↦ c i.castSucc) (fun i ↦ g i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih
    change (Fin.foldl m (fun acc j ↦ acc * E * (c j.castSucc.succ • g j.castSucc.succ))
        (c 0 • g 0)) * E * (c (Fin.last m).succ • g (Fin.last m).succ) = _
    rw [ih, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_assoc, smul_eq_mul]
    congr 1; simp [mul_comm]

private lemma two_pi_I_inv_mul_circleIntegral_inv_pow_mul_pow {R : ℝ} (hR : 0 < R) (k S : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, R), (z ^ (k + 1))⁻¹ * z ^ S =
      if S = k then 1 else 0 := by
  rw [show (∮ z in C(0, R), (z ^ (k + 1))⁻¹ * z ^ S) =
      ∮ z in C(0, R), (z - 0) ^ ((S : ℤ) - ((k + 1 : ℕ) : ℤ)) from
    circleIntegral.integral_congr hR.le fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
      rw [sub_zero, zpow_sub₀ hz0, zpow_natCast, zpow_natCast, mul_comm, div_eq_mul_inv]]
  by_cases hSk : S = k
  · subst hSk; simp_rw [show ∀ z : ℂ, (z - 0) ^ ((S : ℤ) - ((S + 1 : ℕ) : ℤ)) = (z - 0)⁻¹ from
      fun z ↦ by rw [show (S : ℤ) - ((S + 1 : ℕ) : ℤ) = (-1 : ℤ) by omega]; simp]
    rw [circleIntegral.integral_sub_center_inv 0 hR.ne',
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])]; simp
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 R, mul_zero]; simp [hSk]

private lemma realMatToCLM_fin_foldl {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℝ) :
    ∀ (m : ℕ) (f : Fin (m + 1) → Matrix ι ι ℝ),
      realMatToCLM (Fin.foldl m (fun acc j ↦ acc * E * f j.succ) (f 0)) =
        Fin.foldl m (fun acc j ↦ acc * realMatToCLM E * realMatToCLM (f j.succ))
          (realMatToCLM (f 0))
  | 0, _ => rfl
  | m + 1, f => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    have ih := realMatToCLM_fin_foldl E m (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih
    change realMatToCLM ((Fin.foldl m (fun acc j ↦ acc * E * f j.castSucc.succ) (f 0)) * E *
        f (Fin.last m).succ) = _; rw [realMatToCLM_mul, realMatToCLM_mul, ih]

private lemma circleIntegral_resolventZero_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U₀ : Matrix ι κ ℝ) {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ i, Δ ≤ |d i|) (E : Matrix ι ι ℝ) (k : ℕ) : -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ z in C(0, Δ / 2),
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z) * realMatToCLM E) ^ k *
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z)) =
      realMatToCLM (spectralSeriesTerm (spectralProjectorPow U₀ d) E k) := by
  let Op := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι
  let toCLM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ); let U₀c := U₀.map (algebraMap ℝ ℂ)
  have hU₀c_conj : U₀cᴴ = U₀ᵀ.map (algebraMap ℝ ℂ) := by ext i j; simp [U₀c]
  let P_neg := spectralProjectorPow U₀ d; let E_op : Op := realMatToCLM E
  let Q_op : ℕ → ℂ → Op := fun s z ↦
    ((-1 : ℂ) ^ (if s = 0 then 0 else 1) * z ^ s) • realMatToCLM (P_neg s)
  let S_tilde : ℕ → ℂ → Op := fun m z ↦ ∑ s : Fin (m + 1), Q_op s z
  let H_op : ℕ → ℂ → Op := fun m z ↦
    ∑ i : κ, ((d i : ℂ)⁻¹ ^ m * (z - (d i : ℂ))⁻¹) • toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ)
  let G_op : ℂ → Op := fun z ↦ polyRem k (S_tilde k z) (H_op k z) E_op (z ^ (k + 1))
  have hP_succ_op : ∀ s : ℕ, realMatToCLM (P_neg (s + 1)) =
      ∑ i : κ, (d i : ℂ)⁻¹ ^ (s + 1) • toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ) := fun s ↦ by
    have hmap : (P_neg (s + 1)).map (algebraMap ℝ ℂ) =
        U₀c * Matrix.diagonal (fun i ↦ (d i : ℂ)⁻¹ ^ (s + 1)) * U₀cᴴ := by
      simp only [P_neg, spectralProjectorPow_succ, U₀c, hU₀c_conj, Matrix.map_mul]; congr 2
      ext a b; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [realMatToCLM, hmap, toCLM_mul_diag_conjTranspose]
  have hball_ne : ∀ z ∈ ball (0 : ℂ) (3 * Δ / 4), ∀ i : κ, (d i : ℂ) ≠ 0 ∧ z ≠ (d i : ℂ) := by
    intro z hz i; rw [mem_ball_zero_iff] at hz
    have hdi : Δ ≤ ‖(d i : ℂ)‖ := by simpa [Complex.norm_real, Real.norm_eq_abs] using hd i
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hdi; linarith, fun hzd ↦ by rw [hzd] at hz; linarith⟩
  have hR₀_eq : ∀ z ∈ sphere (0 : ℂ) (Δ / 2),
      (toCLM (resolventZeroMat U₀ d z) * E_op) ^ k * toCLM (resolventZeroMat U₀ d z) =
      ((z ^ (k + 1))⁻¹ • ((S_tilde k z * E_op) ^ k * S_tilde k z)) + G_op z := fun z hz ↦ by
    have hz_ball : z ∈ ball (0 : ℂ) (3 * Δ / 4) := by
      rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; linarith
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
    let F_op := realMatToCLM (P_neg 0) +
      z • toCLM (U₀c * Matrix.diagonal (fun i ↦ (z - (d i : ℂ))⁻¹) * U₀cᴴ)
    have hF_split : F_op = S_tilde k z + z ^ (k + 1) • H_op k z := by
      dsimp only [F_op]; rw [toCLM_mul_diag_conjTranspose, Finset.smul_sum]
      have hterm_eq : (∑ i : κ, z • ((z - (d i : ℂ))⁻¹ •
          toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ))) =
          -(∑ j ∈ Finset.range k, z ^ (j + 1) • realMatToCLM (P_neg (j + 1))) +
            z ^ (k + 1) • H_op k z := by
        simp_rw [fun i : κ ↦ show z • ((z - (d i : ℂ))⁻¹ •
            toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ)) =
            -(∑ j ∈ Finset.range k, (z ^ (j + 1) * (d i : ℂ)⁻¹ ^ (j + 1)) •
              toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ)) +
              (z ^ (k + 1) * (d i : ℂ)⁻¹ ^ k * (z - (d i : ℂ))⁻¹) •
                toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ) by
          rw [smul_smul, complex_mul_inv_sub_eq z (d i : ℂ) (hball_ne z hz_ball i).1
            (hball_ne z hz_ball i).2 k, add_smul, neg_smul, Finset.sum_smul],
          Finset.sum_add_distrib, Finset.sum_neg_distrib]; congr 1
        · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hP_succ_op j, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
        · simp only [H_op, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_assoc]
      rw [hterm_eq, ← add_assoc]; congr 1; dsimp only [S_tilde]; rw [Fin.sum_univ_succ]
      rw [show Q_op ((0 : Fin (k + 1)) : ℕ) z = realMatToCLM (P_neg 0) by simp [Q_op]]; congr 1
      rw [Finset.sum_range, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Q_op]
    have hR₀_F : toCLM (resolventZeroMat U₀ d z) = z⁻¹ • F_op := by
      dsimp only [F_op, resolventZeroMat]
      rw [realMatToCLM, show (P_neg 0).map (algebraMap ℝ ℂ) = 1 - U₀c * U₀cᴴ by
        ext a b; simp only [P_neg, spectralProjectorPow_zero, U₀c, hU₀c_conj, Matrix.map_apply,
          Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]; split_ifs <;> simp,
        map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    have hpow_pull : ∀ (m : ℕ) (X : Op), ((z⁻¹ • X) * E_op) ^ m * (z⁻¹ • X) =
        (z ^ (m + 1))⁻¹ • ((X * E_op) ^ m * X) := fun m X ↦ by
      induction m with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_assoc, ihn, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_assoc,
          smul_eq_mul, ← mul_inv, ← pow_succ z (n + 1), pow_succ' (X * E_op) n]; simp [mul_assoc]
    rw [hR₀_F, hpow_pull k F_op, hF_split, polyRem_spec (S_tilde k z) (H_op k z) E_op
      (z ^ (k + 1)) k, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero (k + 1) hz0), one_smul]
  have hG_diff : DifferentiableOn ℂ G_op (ball (0 : ℂ) (3 * Δ / 4)) :=
    differentiableOn_polyRem (S_tilde k) (H_op k) E_op (fun z ↦ z ^ (k + 1))
      (differentiableOn_sum (Finset.univ : Finset (Fin (k + 1))) (fun s z ↦ Q_op s z) _
        fun s _ ↦ ((differentiableOn_pow (s : ℕ)).const_mul _).smul_const _)
      (differentiableOn_sum (Finset.univ : Finset κ) (fun i z ↦
        ((d i : ℂ)⁻¹ ^ k * (z - (d i : ℂ))⁻¹) • toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ)) _
        fun i _ ↦ (((differentiableOn_id.sub_const _).inv fun z hz ↦
          sub_ne_zero.mpr (hball_ne z hz i).2).const_mul _).smul_const _)
      (differentiableOn_pow (k + 1)) k
  have hG_int : (∮ z in C(0, Δ / 2), G_op z) = 0 := by
    have hsub : closedBall (0 : ℂ) (Δ / 2) ⊆ ball (0 : ℂ) (3 * Δ / 4) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith
    exact (DiffContOnCl.mk (hG_diff.mono (ball_subset_closedBall.trans hsub))
      (hG_diff.continuousOn.mono
        (closure_ball_subset_closedBall.trans hsub))).circleIntegral_eq_zero (half_pos hΔ).le
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ (z ^ (k + 1))⁻¹) (sphere (0 : ℂ) (Δ / 2)) :=
    (continuousOn_pow (k + 1)).inv₀ fun z hz h0 ↦ by
      have hz0 : z = 0 := by by_contra hne; exact pow_ne_zero (k + 1) hne h0
      rw [hz0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
  have hmain_int : (∮ z in C(0, Δ / 2),
      (z ^ (k + 1))⁻¹ • ((S_tilde k z * E_op) ^ k * S_tilde k z)) =
      ∑ α : Fin (k + 1) → Fin (k + 1),
        ((-1 : ℂ) ^ (Finset.univ.filter fun j ↦ (α j : ℕ) ≠ 0).card *
          ∮ z in C(0, Δ / 2), (z ^ (k + 1))⁻¹ * z ^ (∑ j, (α j : ℕ))) •
            realMatToCLM (Fin.foldl k (fun acc j ↦ acc * E * P_neg (α j.succ)) (P_neg (α 0))) := by
    have hexpand : ∀ z : ℂ, (z ^ (k + 1))⁻¹ • ((S_tilde k z * E_op) ^ k * S_tilde k z) =
        ∑ α : Fin (k + 1) → Fin (k + 1),
          ((-1 : ℂ) ^ (Finset.univ.filter fun j ↦ (α j : ℕ) ≠ 0).card *
            ((z ^ (k + 1))⁻¹ * z ^ (∑ j, (α j : ℕ)))) •
              realMatToCLM (Fin.foldl k (fun acc j ↦ acc * E * P_neg (α j.succ))
                (P_neg (α 0))) := fun z ↦ by
      dsimp only [S_tilde]
      rw [sum_mul_pow_mul_sum (fun s : Fin (k + 1) ↦ Q_op s z) E_op k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [show Fin.foldl k (fun acc j ↦ acc * E_op * Q_op (α j.succ) z) (Q_op (α 0) z) =
          (∏ j : Fin (k + 1), (-1 : ℂ) ^ (if (α j : ℕ) = 0 then 0 else 1) * z ^ (α j : ℕ)) •
            realMatToCLM (Fin.foldl k (fun acc j ↦ acc * E * P_neg (α j.succ)) (P_neg (α 0))) by
        rw [realMatToCLM_fin_foldl E k (fun j ↦ P_neg (α j))]; exact fin_foldl_smul_complex E_op k
          (fun j ↦ (-1 : ℂ) ^ (if (α j : ℕ) = 0 then 0 else 1) * z ^ (α j : ℕ))
          (fun j ↦ realMatToCLM (P_neg (α j))),
        smul_smul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        Finset.card_filter, show (∑ j : Fin (k + 1), if (α j : ℕ) = 0 then 0 else 1) =
          ∑ x : Fin (k + 1), if (α x : ℕ) ≠ 0 then 1 else 0 from
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all, mul_left_comm]
    simp_rw [hexpand]; rw [circleIntegral.integral_fun_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [circleIntegral.integral_smul_const, circleIntegral.integral_const_mul]
    · exact fun _ _ ↦ ContinuousOn.circleIntegrable (half_pos hΔ).le
        ((continuousOn_const.mul (hinv_cont.mul (continuous_pow _).continuousOn)).smul
          continuousOn_const)
  have hS_cont : ContinuousOn (S_tilde k) (sphere (0 : ℂ) (Δ / 2)) :=
    continuousOn_sum (Finset.univ : Finset (Fin (k + 1))) (fun s z ↦ Q_op s z) _ fun s _ ↦
      ((continuous_pow (s : ℕ)).continuousOn.const_mul _).smul continuousOn_const
  have hmain_cont : ContinuousOn (fun z ↦ (z ^ (k + 1))⁻¹ • ((S_tilde k z * E_op) ^ k *
      S_tilde k z)) (sphere (0 : ℂ) (Δ / 2)) :=
    hinv_cont.smul (((hS_cont.mul continuousOn_const).pow k).mul hS_cont)
  rw [circleIntegral.integral_congr (half_pos hΔ).le hR₀_eq, circleIntegral.integral_add
      (ContinuousOn.circleIntegrable (half_pos hΔ).le hmain_cont)
      (ContinuousOn.circleIntegrable (half_pos hΔ).le <| hG_diff.continuousOn.mono fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; linarith),
    hG_int, add_zero, hmain_int, ← smul_neg, ← Finset.sum_neg_distrib, Finset.smul_sum,
    spectralSeriesTerm_def, realMatToCLM_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← neg_smul, smul_smul, mul_neg, mul_left_comm,
    two_pi_I_inv_mul_circleIntegral_inv_pow_mul_pow (half_pos hΔ)]
  split_ifs with hSk
  · simp only [mul_one, realMatToCLM_smul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one]; congr 1; rw [pow_succ']; ring
  · simp

private lemma opNorm_pow_le_clm {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : ∀ k : ℕ, ‖T ^ k‖ ≤ ‖T‖ ^ k
  | 0 => by
    change ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)‖ ≤ 1 ^ 0
    simpa using ContinuousLinearMap.norm_id_le
  | k + 1 => by
    rw [pow_succ, pow_succ]; exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_pow_le_clm T k) (norm_nonneg T))

private lemma norm_two_pi_I_inv_circleIntegral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {R : ℝ} (C : ℝ) (hR : 0 < R) {f : ℂ → E}
    (hf : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    ‖-((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, R), f z)‖ ≤ R * C := by
  rw [norm_neg, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R), f z‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * C) :=
        mul_le_mul_of_nonneg_left (circleIntegral.norm_integral_le_of_norm_le_const hR.le hf)
          (by positivity)
    _ = R * C := by have hpi := Real.pi_ne_zero; field_simp

private lemma circleIntegral_sub_inv_of_lt_norm {w : ℂ} {R : ℝ} (hR : 0 < R) (hw : R < ‖w‖) :
    (∮ z in C(0, R), (z - w)⁻¹) = 0 := by
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) ‖w‖ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - w)⁻¹) (ball (0 : ℂ) ‖w‖) :=
    (differentiableOn_id.sub_const w).inv fun z hz hzw ↦ by
      have heq : z = w := sub_eq_zero.mp hzw
      rw [heq, mem_ball_zero_iff] at hz; exact lt_irrefl _ hz
  exact (DiffContOnCl.mk (hdiff.mono (ball_subset_closedBall.trans hsub))
    (hdiff.continuousOn.mono
      (closure_ball_subset_closedBall.trans hsub))).circleIntegral_eq_zero hR.le
section HermitianRiesz
variable {ι κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ'] [DecidableEq κ']
private noncomputable def eigenRankOne {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : ι) :
    Matrix ι ι ℝ := of fun a b ↦ (hA.eigenvectorBasis j).ofLp a * (hA.eigenvectorBasis j).ofLp b

private lemma toEuclideanLin_eigenRankOne {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : ι)
    (x : EuclideanSpace ℝ ι) : (eigenRankOne hA j).toEuclideanLin x =
      ⟪hA.eigenvectorBasis j, x⟫_ℝ • hA.eigenvectorBasis j := by
  ext a; simp only [eigenRankOne, toLpLin_apply, Matrix.mulVec, dotProduct, of_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_eigenRankOne {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ j : ι, eigenRankOne hA j = 1 := by
  apply Matrix.toEuclideanLin.injective; ext1 x; simp only [map_sum, LinearMap.sum_apply,
    toEuclideanLin_eigenRankOne, toEuclideanLin_one_apply]; exact hA.eigenvectorBasis.sum_repr' x

private lemma mul_eigenRankOne {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : ι) :
    A * eigenRankOne hA j = hA.eigenvalues j • eigenRankOne hA j := by
  apply Matrix.toEuclideanLin.injective; ext1 x; rw [toEuclideanLin_mul_apply,
    toEuclideanLin_eigenRankOne, map_smul, hA.toEuclideanLin_eigenvectorBasis, map_smul,
    LinearMap.smul_apply, toEuclideanLin_eigenRankOne, smul_comm]; rfl

private lemma proj_eq_sum_eigenRankOne {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (Ω : Set ℝ)
    [DecidablePred fun j : ι ↦ hA.eigenvalues j ∈ Ω] {Uhat : Matrix ι κ' ℝ}
    (hUhat : Uhatᵀ * Uhat = 1) (hrange : LinearMap.range Uhat.toEuclideanLin =
      Module.End.pointSpectralSubspace A.toEuclideanLin Ω) :
    Uhat * Uhatᵀ = ∑ j ∈ Finset.univ.filter (fun j ↦ hA.eigenvalues j ∈ Ω), eigenRankOne hA j := by
  apply Matrix.toEuclideanLin.injective; ext1 x
  let S := Finset.univ.filter (fun j : ι ↦ hA.eigenvalues j ∈ Ω)
  let y := ∑ j ∈ S, ⟪hA.eigenvectorBasis j, x⟫_ℝ • hA.eigenvectorBasis j
  let z := ∑ j ∈ Sᶜ, ⟪hA.eigenvectorBasis j, x⟫_ℝ • hA.eigenvectorBasis j
  have hW : ∀ j : ι, ∀ T : Set ℝ, hA.eigenvalues j ∈ T →
      hA.eigenvectorBasis j ∈ Module.End.pointSpectralSubspace A.toEuclideanLin T := fun j T hj ↦
    Module.End.eigenspace_le_pointSpectralSubspace hj
      (Module.End.mem_eigenspace_iff.mpr (hA.toEuclideanLin_eigenvectorBasis j))
  have hy : y ∈ Module.End.pointSpectralSubspace A.toEuclideanLin Ω :=
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hW j Ω (Finset.mem_filter.mp hj).2)
  have hz : z ∈ (Module.End.pointSpectralSubspace A.toEuclideanLin Ω)ᗮ := by
    rw [(isSymmetric_toEuclideanLin_iff.mpr hA).orthogonal_pointSpectralSubspace Ω]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hW j Ωᶜ (by simpa [S] using hj))
  have hxyz : x = y + z := by
    rw [← hA.eigenvectorBasis.sum_repr' x]; exact (Finset.sum_add_sum_compl S _).symm
  have hproj : (Uhat * Uhatᵀ).toEuclideanLin x = y := by
    let W := Module.End.pointSpectralSubspace A.toEuclideanLin Ω
    have hclm : (Uhat * Uhatᵀ).toEuclideanLin x =
        (LinearMap.range Uhat.toEuclideanLin).starProjection x := ContinuousLinearMap.ext_iff.mp
      (isOrthonormalCols_iff.mpr hUhat).toEuclideanLin_mul_transpose_eq_starProjection x
    rw [hclm, show (LinearMap.range Uhat.toEuclideanLin).starProjection = W.starProjection by
      congr!]; exact Submodule.eq_starProjection_of_mem_orthogonal hy
      (by rw [show x - y = z by rw [hxyz]; abel]; exact hz)
  rw [hproj, map_sum, LinearMap.sum_apply]
  exact (Finset.sum_congr rfl fun j _ ↦ toEuclideanLin_eigenRankOne hA j x).symm

private lemma riesz_circleIntegral_hermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : 0 < r) {R : ℂ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hRM : ∀ z ∈ sphere (0 : ℂ) r, R z * (z • 1 - realMatToCLM A) = 1)
    {Uhat : Matrix ι κ' ℝ} (hUhat : Uhatᵀ * Uhat = 1)
    (hrange : LinearMap.range Uhat.toEuclideanLin =
      Module.End.pointSpectralSubspace A.toEuclideanLin {μ : ℝ | r ≤ |μ|}) :
    -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, r), R z) =
      realMatToCLM (Uhat * Uhatᵀ) - 1 := by
  classical
  have hne_r : ∀ j : ι, |hA.eigenvalues j| ≠ r := fun j hj ↦ by
    let z : ℂ := (hA.eigenvalues j : ℂ)
    have hz : z ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs]; exact hj
    have hzero : realMatToCLM (eigenRankOne hA j) = 0 := by
      calc realMatToCLM (eigenRankOne hA j)
          = R z * ((z • 1 - realMatToCLM A) * realMatToCLM (eigenRankOne hA j)) := by
            rw [← mul_assoc, hRM z hz, one_mul]
        _ = 0 := by rw [sub_mul, smul_mul_assoc, one_mul, ← realMatToCLM_mul, mul_eigenRankOne,
          realMatToCLM_smul, sub_self, mul_zero]
    have hv := congrArg (fun T ↦ T (complexifyVec (hA.eigenvectorBasis j))) hzero
    simp only [realMatToCLM_complexifyVec, toEuclideanLin_eigenRankOne,
      orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal, ↓reduceIte, one_smul,
      zero_apply] at hv
    have hnorm : ‖complexifyVec (hA.eigenvectorBasis j)‖ = 1 := by
      rw [norm_complexifyVec, hA.eigenvectorBasis.orthonormal.1 j]
    rw [hv, norm_zero] at hnorm; norm_num at hnorm
  have hR_eq : ∀ z ∈ sphere (0 : ℂ) r, R z =
      ∑ j : ι, (z - (hA.eigenvalues j : ℂ))⁻¹ • realMatToCLM (eigenRankOne hA j) := fun z hz ↦ by
    have hMR_spec : (z • 1 - realMatToCLM A) *
        (∑ j : ι, (z - (hA.eigenvalues j : ℂ))⁻¹ • realMatToCLM (eigenRankOne hA j)) = 1 := by
      rw [Finset.mul_sum]
      calc ∑ j : ι, (z • 1 - realMatToCLM A) *
              ((z - (hA.eigenvalues j : ℂ))⁻¹ • realMatToCLM (eigenRankOne hA j))
          = ∑ j : ι, realMatToCLM (eigenRankOne hA j) := Finset.sum_congr rfl fun j _ ↦ by
            have hzj : z - (hA.eigenvalues j : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hne_r j <| by
              have h1 := mem_sphere_zero_iff_norm.mp hz
              rw [h, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
            rw [mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, ← realMatToCLM_mul,
              mul_eigenRankOne, realMatToCLM_smul, ← sub_smul, smul_smul, inv_mul_cancel₀ hzj,
              one_smul]
        _ = 1 := by rw [← realMatToCLM_sum, sum_eigenRankOne, realMatToCLM_one]
    calc R z = R z * ((z • 1 - realMatToCLM A) *
            ∑ j : ι, (z - (hA.eigenvalues j : ℂ))⁻¹ • realMatToCLM (eigenRankOne hA j)) := by
            rw [hMR_spec, mul_one]
      _ = ∑ j : ι, (z - (hA.eigenvalues j : ℂ))⁻¹ • realMatToCLM (eigenRankOne hA j) := by
            rw [← mul_assoc, hRM z hz, one_mul]
  rw [circleIntegral.integral_congr hr.le hR_eq, circleIntegral.integral_fun_sum]
  · rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hterm : ∀ j : ι, -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, r), (z - (hA.eigenvalues j : ℂ))⁻¹ • realMatToCLM (eigenRankOne hA j)) =
        if |hA.eigenvalues j| < r then -realMatToCLM (eigenRankOne hA j) else 0 := fun j ↦ by
      rw [circleIntegral.integral_smul_const, smul_smul]; split_ifs with hlt
      · rw [circleIntegral.integral_sub_inv_of_mem_ball (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hlt),
          inv_mul_cancel₀ h2pi, one_smul]
      · rw [circleIntegral_sub_inv_of_lt_norm hr (by
          simpa [Complex.norm_real, Real.norm_eq_abs] using
            lt_of_le_of_ne (not_lt.mp hlt) (hne_r j).symm), mul_zero, zero_smul, neg_zero]
    simp_rw [hterm, ← Finset.sum_filter]
    let S := Finset.univ.filter (fun j : ι ↦ r ≤ |hA.eigenvalues j|)
    rw [show Finset.univ.filter (fun j : ι ↦ |hA.eigenvalues j| < r) = Sᶜ by ext j; simp [S],
      Finset.sum_neg_distrib, proj_eq_sum_eigenRankOne hA {μ : ℝ | r ≤ |μ|} hUhat hrange,
      show Finset.univ.filter (fun j : ι ↦ hA.eigenvalues j ∈ {μ : ℝ | r ≤ |μ|}) = S by
        ext j; simp [S], realMatToCLM_sum]
    have htot : (∑ j ∈ S, realMatToCLM (eigenRankOne hA j)) +
        ∑ j ∈ Sᶜ, realMatToCLM (eigenRankOne hA j) = 1 := by
      rw [Finset.sum_add_sum_compl, ← realMatToCLM_sum, sum_eigenRankOne, realMatToCLM_one]
    exact eq_sub_of_add_eq' (by rw [← htot]; abel)
  · exact fun j _ ↦ ContinuousOn.circleIntegrable hr.le
      (((continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz h0 ↦ hne_r j <| by
        have h1 := mem_sphere_zero_iff_norm.mp hz
        have heq : z = (hA.eigenvalues j : ℂ) := sub_eq_zero.mp h0
        rw [heq, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1).smul continuousOn_const)
end HermitianRiesz
private lemma continuousOn_resolventZero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U₀ : Matrix ι κ ℝ) {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ i, Δ ≤ |d i|) : ContinuousOn
      (fun z ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z))
      (sphere (0 : ℂ) (Δ / 2)) := by
  let toCLM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ); let U₀c := U₀.map (algebraMap ℝ ℂ)
  rw [show (fun z ↦ toCLM (resolventZeroMat U₀ d z)) = fun z ↦ z⁻¹ • toCLM (1 - U₀c * U₀cᴴ) +
      ∑ i : κ, (z - (d i : ℂ))⁻¹ • toCLM (U₀c * Matrix.single i i (1 : ℂ) * U₀cᴴ) by
    ext1 z; simp only [resolventZeroMat, map_add, map_smul]; congr 1
    exact toCLM_mul_diag_conjTranspose U₀c _]
  refine ContinuousOn.add ((continuousOn_id.inv₀ fun z hz h0 ↦ by
      have hz0 : z = 0 := h0; rw [hz0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith).smul
      continuousOn_const)
    (continuousOn_sum (Finset.univ : Finset κ) _ _ fun i _ ↦
      ((continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz h0 ↦ by
        have h1 := mem_sphere_zero_iff_norm.mp hz
        have heq : z = (d i : ℂ) := sub_eq_zero.mp h0
        rw [heq, Complex.norm_real, Real.norm_eq_abs] at h1; linarith [hd i]).smul
      continuousOn_const)
end PrivateCauchyHelpers
variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']
/-- Spectral norm bound `‖S_k(E)‖ ≤ (2 * ‖E‖ / Δ) ^ k` when `U₀ᵀ * U₀ = 1` and `∀ i, Δ ≤ |d i|`. -/
theorem spectralNorm_spectralSeriesTerm_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd : ∀ i, Δ ≤ |d i|) (E : Matrix ι ι ℝ) (k : ℕ) :
    spectralNorm (spectralSeriesTerm (spectralProjectorPow U₀ d) E k) ≤
      (2 * spectralNorm E / Δ) ^ k := by
  have hEnn := spectralNorm_nonneg E
  rw [← norm_realMatToCLM, ← circleIntegral_resolventZero_pow U₀ hΔ hd E k]
  refine (norm_two_pi_I_inv_circleIntegral_le (((2 / Δ) * spectralNorm E) ^ k * (2 / Δ))
    (half_pos hΔ) fun z hz ↦ ?_).trans_eq (by have := hΔ.ne'; field_simp)
  have hR₀ := norm_toEuclideanCLM_resolventZeroMat_le hU₀ hΔ hd hz
  have hRE : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z) *
      realMatToCLM E‖ ≤ (2 / Δ) * spectralNorm E := (norm_mul_le _ _).trans
    (by rw [norm_realMatToCLM]; exact mul_le_mul_of_nonneg_right hR₀ hEnn)
  exact (norm_mul_le _ _).trans <|
    (mul_le_mul_of_nonneg_right (opNorm_pow_le_clm _ k) (norm_nonneg _)).trans <|
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hRE k) hR₀ (norm_nonneg _) (by positivity)

/-- Perturbation series expansion and `K₀`-th order remainder bound `2 * (2 * ‖E‖ / Δ) ^ (K₀ + 1)`
for symmetric spectral projectors when `Eᵀ = E` and `spectralNorm E ≤ Δ / 4`. -/
theorem spectralNorm_spectralProjector_sub_sum_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd : ∀ i, Δ ≤ |d i|) {E : Matrix ι ι ℝ} (hE : Eᵀ = E)
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix ι κ' ℝ} (hUhat : Uhatᵀ * Uhat = 1)
    (hrange : LinearMap.range Uhat.toEuclideanLin =
      Module.End.pointSpectralSubspace (U₀ * Matrix.diagonal d * U₀ᵀ + E).toEuclideanLin
        {μ : ℝ | Δ / 2 ≤ |μ|}) (K₀ : ℕ) : spectralNorm (Uhat * Uhatᵀ -
      (U₀ * U₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀, spectralSeriesTerm (spectralProjectorPow U₀ d) E k)) ≤
      2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1) := by
  let Op := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι
  let A₀ := U₀ * Matrix.diagonal d * U₀ᵀ; let A := A₀ + E; have hEnn := spectralNorm_nonneg E
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [A, A₀, transpose_add, transpose_mul, Matrix.mul_assoc, hE]
  let R₀ : ℂ → Op := fun z ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (resolventZeroMat U₀ d z)
  let E_op : Op := realMatToCLM E; let T : ℂ → Op := fun z ↦ R₀ z * E_op
  let R : ℂ → Op := fun z ↦ Ring.inverse (1 - T z) * R₀ z
  have hTz_le : ∀ z ∈ sphere (0 : ℂ) (Δ / 2), ‖T z‖ ≤ (2 / Δ) * spectralNorm E := fun z hz ↦
    (norm_mul_le _ _).trans <| by
      rw [norm_realMatToCLM]
      exact mul_le_mul_of_nonneg_right (norm_toEuclideanCLM_resolventZeroMat_le hU₀ hΔ hd hz) hEnn
  have hT_half : ∀ z ∈ sphere (0 : ℂ) (Δ / 2), ‖T z‖ ≤ 1 / 2 := fun z hz ↦
    (hTz_le z hz).trans <| (mul_le_mul_of_nonneg_left hE_norm (by positivity)).trans_eq
      (by field_simp [hΔ.ne']; ring)
  have hT_lt : ∀ z ∈ sphere (0 : ℂ) (Δ / 2), ‖T z‖ < 1 := fun z hz ↦
    (hT_half z hz).trans_lt (by norm_num)
  have hinv_le : ∀ z ∈ sphere (0 : ℂ) (Δ / 2), ‖Ring.inverse (1 - T z)‖ ≤ 2 := fun z hz ↦ by
    let u := Units.oneSub (T z) (hT_lt z hz)
    have hid : Ring.inverse (1 - T z) = 1 + Ring.inverse (1 - T z) * T z := by
      have hmul : Ring.inverse (1 - T z) * (1 - T z) = 1 := by
        rw [NormedRing.inverse_one_sub (T z) (hT_lt z hz)]; exact u.inv_val
      rwa [mul_sub, mul_one, sub_eq_iff_eq_add] at hmul
    linarith [(congrArg norm hid).le.trans <| (norm_add_le _ _).trans <|
      (add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)).trans <|
        add_le_add_right (mul_le_mul_of_nonneg_left (hT_half z hz) (norm_nonneg _)) 1]
  have hRM : ∀ z ∈ sphere (0 : ℂ) (Δ / 2), R z * (z • 1 - realMatToCLM A) = 1 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
    have hzd : ∀ i, z ≠ (d i : ℂ) := fun i h0 ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp hz
      rw [h0, Complex.norm_real, Real.norm_eq_abs] at h1; linarith [hd i]
    let u := Units.oneSub (T z) (hT_lt z hz)
    calc R z * (z • 1 - realMatToCLM A)
        = Ring.inverse (1 - T z) * (R₀ z * ((z • 1 - realMatToCLM A₀) - E_op)) := by
            rw [show z • (1 : Op) - realMatToCLM A = (z • 1 - realMatToCLM A₀) - E_op by
              simp [A, E_op, realMatToCLM_add, sub_add_eq_sub_sub], mul_assoc]
      _ = 1 := by rw [mul_sub, resolventZeroMat_mul_sub hU₀ d hz0 hzd,
        NormedRing.inverse_one_sub (T z) (hT_lt z hz)]; exact u.inv_val
  have hR₀_cont : ContinuousOn R₀ (sphere (0 : ℂ) (Δ / 2)) := continuousOn_resolventZero U₀ hΔ hd
  have hT_cont : ContinuousOn T (sphere (0 : ℂ) (Δ / 2)) := hR₀_cont.mul continuousOn_const
  have hR_cont : ContinuousOn R (sphere (0 : ℂ) (Δ / 2)) := ContinuousOn.mul
    (fun z hz ↦ ContinuousAt.comp_continuousWithinAt (f := fun w ↦ (1 : Op) - T w)
      (g := Ring.inverse) (NormedRing.inverse_continuousAt (Units.oneSub (T z) (hT_lt z hz)))
      ((continuousOn_const.sub hT_cont) z hz)) hR₀_cont
  have hneumann : ∀ z ∈ sphere (0 : ℂ) (Δ / 2),
      R z = R₀ z + (∑ k ∈ Finset.Icc 1 K₀, T z ^ k * R₀ z) + T z ^ (K₀ + 1) * R z := fun z hz ↦ by
    have h1 : R z = (∑ k ∈ Finset.range (K₀ + 1), T z ^ k) * R₀ z +
        (T z ^ (K₀ + 1) * Ring.inverse (1 - T z)) * R₀ z := by
      dsimp only [R]; rw [← add_mul, ← NormedRing.inverse_one_sub_nth_order' (K₀ + 1) (hT_lt z hz)]
    rwa [Finset.sum_mul, mul_assoc, show Finset.range (K₀ + 1) = insert 0 (Finset.Icc 1 K₀) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), pow_zero, one_mul] at h1
  have hsum_cont := continuousOn_sum (Finset.Icc 1 K₀) (fun k z ↦ T z ^ k * R₀ z) _
    fun k _ ↦ (hT_cont.pow k).mul hR₀_cont
  have hint_eq : -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, Δ / 2), R z) =
      -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, Δ / 2), R₀ z) +
      (∑ k ∈ Finset.Icc 1 K₀, -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, Δ / 2), T z ^ k * R₀ z)) +
      (-((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, Δ / 2), T z ^ (K₀ + 1) * R z)) := by
    rw [(circleIntegral.integral_congr (half_pos hΔ).le hneumann).trans (circleIntegral.integral_add
          (ContinuousOn.circleIntegrable (half_pos hΔ).le (hR₀_cont.add hsum_cont))
          (ContinuousOn.circleIntegrable (half_pos hΔ).le ((hT_cont.pow (K₀ + 1)).mul hR_cont))),
      circleIntegral.integral_add (ContinuousOn.circleIntegrable (half_pos hΔ).le hR₀_cont)
        (ContinuousOn.circleIntegrable (half_pos hΔ).le hsum_cont),
      circleIntegral.integral_fun_sum (s := Finset.Icc 1 K₀) (f := fun k z ↦ T z ^ k * R₀ z)
        (c := 0) (R := Δ / 2)
        (fun k _ ↦ ContinuousOn.circleIntegrable (half_pos hΔ).le ((hT_cont.pow k).mul hR₀_cont)),
      smul_add, smul_add, Finset.smul_sum, neg_add, neg_add, Finset.sum_neg_distrib]
  rw [riesz_circleIntegral_hermitian hA (half_pos hΔ) hRM hUhat hrange,
    show -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, Δ / 2), R₀ z) =
      realMatToCLM (U₀ * U₀ᵀ) - 1 by
      simpa [pow_zero, one_mul, spectralSeriesTerm_zero, spectralProjectorPow_zero, neg_sub,
        realMatToCLM_sub, realMatToCLM_one] using circleIntegral_resolventZero_pow U₀ hΔ hd E 0,
    show (∑ k ∈ Finset.Icc 1 K₀, -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, Δ / 2), T z ^ k * R₀ z)) = realMatToCLM (∑ k ∈ Finset.Icc 1 K₀,
          spectralSeriesTerm (spectralProjectorPow U₀ d) E k) by
      rw [realMatToCLM_sum]
      exact Finset.sum_congr rfl fun k _ ↦ circleIntegral_resolventZero_pow U₀ hΔ hd E k] at hint_eq
  rw [← norm_realMatToCLM, show realMatToCLM (Uhat * Uhatᵀ -
      (U₀ * U₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀, spectralSeriesTerm (spectralProjectorPow U₀ d) E k)) =
      -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, Δ / 2), T z ^ (K₀ + 1) * R z) by
    rw [realMatToCLM_sub, realMatToCLM_add]; exact sub_eq_of_eq_add' (by
      have h := congrArg (· + (1 : Op)) hint_eq
      calc realMatToCLM (Uhat * Uhatᵀ) = realMatToCLM (Uhat * Uhatᵀ) - 1 + 1 := by abel
        _ = _ := by rw [h]; abel)]
  refine (norm_two_pi_I_inv_circleIntegral_le (((2 / Δ) * spectralNorm E) ^ (K₀ + 1) * (4 / Δ))
    (half_pos hΔ) fun z hz ↦ ?_).trans_eq (by have := hΔ.ne'; field_simp; ring)
  have hRz : ‖R z‖ ≤ 4 / Δ := (norm_mul_le _ _).trans <| (mul_le_mul (hinv_le z hz)
      (norm_toEuclideanCLM_resolventZeroMat_le hU₀ hΔ hd hz) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  exact (norm_mul_le _ _).trans <|
    (mul_le_mul_of_nonneg_right (opNorm_pow_le_clm _ _) (norm_nonneg _)).trans <|
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hTz_le z hz) _) hRz (norm_nonneg _)
        (by positivity)

/-- First-order (`K₀ = 1`) specialization of `Matrix.spectralNorm_spectralProjector_sub_sum_le`. -/
theorem spectralNorm_spectralProjector_sub_firstOrder_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd : ∀ i, Δ ≤ |d i|) {E : Matrix ι ι ℝ} (hE : Eᵀ = E)
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix ι κ' ℝ} (hUhat : Uhatᵀ * Uhat = 1)
    (hrange : LinearMap.range Uhat.toEuclideanLin =
      Module.End.pointSpectralSubspace (U₀ * Matrix.diagonal d * U₀ᵀ + E).toEuclideanLin
        {μ : ℝ | Δ / 2 ≤ |μ|}) : spectralNorm
      (Uhat * Uhatᵀ - (U₀ * U₀ᵀ + spectralSeriesTerm (spectralProjectorPow U₀ d) E 1)) ≤
      2 * (2 * spectralNorm E / Δ) ^ 2 := by
  simpa using spectralNorm_spectralProjector_sub_sum_le hU₀ hΔ hd hE hE_norm hUhat hrange 1

/-- Second-order (`K₀ = 2`) specialization of `Matrix.spectralNorm_spectralProjector_sub_sum_le`. -/
theorem spectralNorm_spectralProjector_sub_secondOrder_le {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hd : ∀ i, Δ ≤ |d i|) {E : Matrix ι ι ℝ} (hE : Eᵀ = E)
    (hE_norm : spectralNorm E ≤ Δ / 4) {Uhat : Matrix ι κ' ℝ} (hUhat : Uhatᵀ * Uhat = 1)
    (hrange : LinearMap.range Uhat.toEuclideanLin =
      Module.End.pointSpectralSubspace (U₀ * Matrix.diagonal d * U₀ᵀ + E).toEuclideanLin
        {μ : ℝ | Δ / 2 ≤ |μ|}) : spectralNorm
      (Uhat * Uhatᵀ - (U₀ * U₀ᵀ + spectralSeriesTerm (spectralProjectorPow U₀ d) E 1 +
        spectralSeriesTerm (spectralProjectorPow U₀ d) E 2)) ≤
      2 * (2 * spectralNorm E / Δ) ^ 3 := by
  have h := spectralNorm_spectralProjector_sub_sum_le hU₀ hΔ hd hE hE_norm hUhat hrange 2
  rwa [show (∑ k ∈ Finset.Icc 1 2, spectralSeriesTerm (spectralProjectorPow U₀ d) E k) =
      spectralSeriesTerm (spectralProjectorPow U₀ d) E 1 +
        spectralSeriesTerm (spectralProjectorPow U₀ d) E 2 by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)], ← add_assoc]
    at h

/-- Invariant-subspace norm-separation characterization of `{μ : ℝ | r ≤ |μ|}`. -/
theorem range_toEuclideanLin_eq_pointSpectralSubspace_of_invariant_sep
    {A : Matrix ι ι ℝ} (hA_symm : Aᵀ = A) {Uhat : Matrix ι κ' ℝ} (hUhat : Uhatᵀ * Uhat = 1)
    (hinv : (1 - Uhat * Uhatᵀ) * A * Uhat = 0) {r : ℝ} (hr : 0 < r)
    (hlow : ∀ y : EuclideanSpace ℝ κ', r * ‖y‖ ≤ ‖(A * Uhat).toEuclideanLin y‖)
    (hhigh : spectralNorm (A * (1 - Uhat * Uhatᵀ)) < r) : LinearMap.range Uhat.toEuclideanLin =
      Module.End.pointSpectralSubspace A.toEuclideanLin {μ : ℝ | r ≤ |μ|} := by
  have hA : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA_symm]
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hA
  have hUorth : Uhat.IsOrthonormalCols := isOrthonormalCols_iff.mpr hUhat
  let W := LinearMap.range Uhat.toEuclideanLin
  let V := Module.End.pointSpectralSubspace A.toEuclideanLin {μ : ℝ | r ≤ |μ|}
  have hW_inv : ∀ x ∈ W, A.toEuclideanLin x ∈ W := by
    rintro _ ⟨y, rfl⟩
    have h1 : (1 - Uhat * Uhatᵀ) * (A * Uhat) = 0 := by rwa [Matrix.mul_assoc] at hinv
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    have h2 : A * Uhat = Uhat * (Uhatᵀ * A * Uhat) := by
      simpa only [Matrix.mul_assoc] using sub_eq_zero.mp h1
    exact ⟨(Uhatᵀ * A * Uhat).toEuclideanLin y, by
      rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, h2]⟩
  have hWp_inv : ∀ z ∈ Wᗮ, A.toEuclideanLin z ∈ Wᗮ := fun z hz w hw ↦ by
    rw [← hsym w z]; exact (W.mem_orthogonal z).mp hz (A.toEuclideanLin w) (hW_inv w hw)
  have hV_le_W : V ≤ W := by
    rw [Module.End.pointSpectralSubspace_le_iff]; intro μ hμ x hx
    have hx' : A.toEuclideanLin x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    let x₁ : EuclideanSpace ℝ ι := W.starProjection x; let x₂ : EuclideanSpace ℝ ι := x - x₁
    have hx₁W : x₁ ∈ W := Submodule.starProjection_apply_mem W x
    have hx₂Wp : x₂ ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hx_sum : x₁ + x₂ = x := add_sub_cancel x₁ x
    have hAx₂ : A.toEuclideanLin x₂ = μ • x₂ := by
      have hdiff : A.toEuclideanLin x₁ - μ • x₁ = μ • x₂ - A.toEuclideanLin x₂ :=
        sub_eq_sub_iff_add_eq_add.mpr (by
          rw [add_comm (μ • x₂)]; simpa only [← hx_sum, map_add, smul_add] using hx')
      have horth := (W.mem_orthogonal _).mp
        (sub_mem (Submodule.smul_mem Wᗮ μ hx₂Wp) (hWp_inv x₂ hx₂Wp)) _
        (sub_mem (hW_inv x₁ hx₁W) (Submodule.smul_mem W μ hx₁W))
      rw [hdiff, real_inner_self_eq_norm_sq] at horth
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp horth))).symm
    have hx₂0 : x₂ = 0 := by
      by_contra hne
      have hclm : (1 - Uhat * Uhatᵀ).toEuclideanLin x₂ = Wᗮ.starProjection x₂ :=
        ContinuousLinearMap.ext_iff.mp
          hUorth.toEuclideanLin_one_sub_mul_transpose_eq_starProjection x₂
      have hproj : (1 - Uhat * Uhatᵀ).toEuclideanLin x₂ = x₂ := by
        rw [hclm, Submodule.starProjection_eq_self_iff.mpr hx₂Wp]
      have h1 : r * ‖x₂‖ ≤ ‖(A * (1 - Uhat * Uhatᵀ)).toEuclideanLin x₂‖ := by
        rw [toEuclideanLin_mul_apply, hproj, hAx₂, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hμ (norm_nonneg x₂)
      exact lt_irrefl (r * ‖x₂‖) <| (h1.trans (norm_toEuclideanLin_le_spectralNorm _ x₂)).trans_lt
        (mul_lt_mul_of_pos_right hhigh (norm_pos_iff.mpr hne))
    rw [← hx_sum, hx₂0, add_zero]; exact hx₁W
  refine le_antisymm ?_ hV_le_W; intro w hw
  let w₁ : EuclideanSpace ℝ ι := V.starProjection w; let w₂ : EuclideanSpace ℝ ι := w - w₁
  have hw₁V : w₁ ∈ V := Submodule.starProjection_apply_mem V w
  have hw₂Vp : w₂ ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have hw₂0 : w₂ = 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ := sub_mem hw (hV_le_W hw₁V); have hy' : Uhat.toEuclideanLin y = w₂ := hy
    have hlow_w₂ : r * ‖w₂‖ ≤ ‖A.toEuclideanLin w₂‖ := by
      rw [← show ‖y‖ = ‖w₂‖ by rw [← hy', hUorth.norm_toEuclideanLin], ← hy',
        ← toEuclideanLin_mul_apply]; exact hlow y
    let b := hA.eigenvectorBasis
    have hparseval : ∀ u : EuclideanSpace ℝ ι, ‖u‖ ^ 2 = ∑ j : ι, ⟪b j, u⟫_ℝ ^ 2 := fun u ↦ by
      rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hlt : ‖A.toEuclideanLin w₂‖ ^ 2 < r ^ 2 * ‖w₂‖ ^ 2 := by
      rw [hparseval (A.toEuclideanLin w₂), hparseval w₂, Finset.mul_sum]
      simp_rw [fun j : ι ↦ show ⟪b j, A.toEuclideanLin w₂⟫_ℝ = hA.eigenvalues j * ⟪b j, w₂⟫_ℝ by
        rw [← hsym (b j) w₂, hA.toEuclideanLin_eigenvectorBasis j, real_inner_smul_left]; rfl]
      have hle : ∀ j ∈ (Finset.univ : Finset ι),
          (hA.eigenvalues j * ⟪b j, w₂⟫_ℝ) ^ 2 ≤ r ^ 2 * ⟪b j, w₂⟫_ℝ ^ 2 := fun j _ ↦ by
        by_cases hj : r ≤ |hA.eigenvalues j|
        · rw [(V.mem_orthogonal w₂).mp hw₂Vp _ (Module.End.eigenspace_le_pointSpectralSubspace hj
            (Module.End.mem_eigenspace_iff.mpr (hA.toEuclideanLin_eigenvectorBasis j)))]; simp
        · rw [not_le] at hj; rw [mul_pow, ← sq_abs (hA.eigenvalues j), ← sq_abs r, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hj.le 2) (sq_nonneg _)
      obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : ι, ⟪b j₀, w₂⟫_ℝ ≠ 0 := by
        by_contra hall; push Not at hall; apply hne; rw [← b.sum_repr' w₂]; simp [hall]
      have hj₀_lt : |hA.eigenvalues j₀| < r := not_le.mp fun hj ↦ hj₀_ne <|
        (V.mem_orthogonal w₂).mp hw₂Vp _ <| Module.End.eigenspace_le_pointSpectralSubspace hj
          (Module.End.mem_eigenspace_iff.mpr (hA.toEuclideanLin_eigenvectorBasis j₀))
      refine Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, ?_⟩
      rw [mul_pow, ← sq_abs (hA.eigenvalues j₀)]
      exact mul_lt_mul_of_pos_right (sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hr]; exact hj₀_lt))
        (sq_pos_of_ne_zero hj₀_ne)
    have hsq := pow_le_pow_left₀ (by positivity) hlow_w₂ 2; rw [mul_pow] at hsq; linarith
  rw [show w = w₁ + w₂ by simp [w₂], hw₂0, add_zero]; exact hw₁V

/-- Perturbation series expansion and remainder bound under invariant-subspace norm separation. -/
theorem spectralNorm_spectralProjector_sub_sum_le_of_invariant_sep
    {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1) {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ i, Δ ≤ |d i|) {E : Matrix ι ι ℝ} (hE : Eᵀ = E) (hE_norm : spectralNorm E ≤ Δ / 4)
    {Uhat : Matrix ι κ' ℝ} (hUhat : Uhatᵀ * Uhat = 1)
    (hinv : (1 - Uhat * Uhatᵀ) * (U₀ * Matrix.diagonal d * U₀ᵀ + E) * Uhat = 0)
    (hlow : ∀ y : EuclideanSpace ℝ κ',
      (Δ / 2) * ‖y‖ ≤ ‖((U₀ * Matrix.diagonal d * U₀ᵀ + E) * Uhat).toEuclideanLin y‖)
    (hhigh : spectralNorm ((U₀ * Matrix.diagonal d * U₀ᵀ + E) * (1 - Uhat * Uhatᵀ)) < Δ / 2)
    (K₀ : ℕ) : spectralNorm (Uhat * Uhatᵀ -
      (U₀ * U₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀, spectralSeriesTerm (spectralProjectorPow U₀ d) E k)) ≤
      2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1) :=
  spectralNorm_spectralProjector_sub_sum_le hU₀ hΔ hd hE hE_norm hUhat
    (range_toEuclideanLin_eq_pointSpectralSubspace_of_invariant_sep
      (by simp [transpose_add, transpose_mul, Matrix.mul_assoc, hE]) hUhat hinv
      (half_pos hΔ) hlow hhigh) K₀

/-- Weyl-separation bridge for an orthonormal eigenvector matrix `Uhat : Matrix ι κ ℝ`. -/
theorem range_toEuclideanLin_eq_pointSpectralSubspace_of_top_eigenvectors
    {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1) {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ i, Δ ≤ |d i|) {E : Matrix ι ι ℝ} (hE : Eᵀ = E) (hE_norm : spectralNorm E ≤ Δ / 4)
    {Uhat : Matrix ι κ ℝ} (hUhat : Uhatᵀ * Uhat = 1) {d_hat : κ → ℝ}
    (heig : (U₀ * Matrix.diagonal d * U₀ᵀ + E) * Uhat = Uhat * Matrix.diagonal d_hat)
    (hd_hat : ∀ i, Δ / 2 ≤ |d_hat i|) : LinearMap.range Uhat.toEuclideanLin =
      Module.End.pointSpectralSubspace (U₀ * Matrix.diagonal d * U₀ᵀ + E).toEuclideanLin
        {μ : ℝ | Δ / 2 ≤ |μ|} := by
  let A₀ := U₀ * Matrix.diagonal d * U₀ᵀ; let A := A₀ + E
  have hA₀_symm : A₀ᵀ = A₀ := by simp [A₀, transpose_mul, Matrix.mul_assoc]
  have hA₀ : A₀.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA₀_symm]
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; simp [A, hA₀_symm, transpose_add, hE]
  have hAU₀ : A₀ * U₀ = U₀ * Matrix.diagonal d := by
    rw [show A₀ * U₀ = U₀ * Matrix.diagonal d * (U₀ᵀ * U₀) by simp only [A₀, Matrix.mul_assoc],
      hU₀, Matrix.mul_one]
  have hA₀_inv : (1 - U₀ * U₀ᵀ) * A₀ * U₀ = 0 := by
    rw [Matrix.mul_assoc, hAU₀, Matrix.sub_mul, Matrix.one_mul, show U₀ * U₀ᵀ *
        (U₀ * Matrix.diagonal d) = U₀ * (U₀ᵀ * U₀) * Matrix.diagonal d by
      simp only [Matrix.mul_assoc], hU₀, Matrix.mul_one, sub_self]
  have hA₀_perp : A₀ * (1 - U₀ * U₀ᵀ) = 0 := by
    rw [mul_sub, Matrix.mul_one, show A₀ * (U₀ * U₀ᵀ) = U₀ * Matrix.diagonal d * (U₀ᵀ * U₀) * U₀ᵀ by
      simp only [A₀, Matrix.mul_assoc], hU₀, Matrix.mul_one, sub_self]
  have hncard : ∀ (r : ℝ), 0 < r → r ≤ Δ →
      {i : Fin (Fintype.card ι) | r ≤ |hA₀.eigenvalues₀ i|}.ncard = Fintype.card κ :=
    fun r hr₀ hrΔ ↦ by
      have hlow : ∀ y : EuclideanSpace ℝ κ, r * ‖y‖ ≤ ‖(A₀ * U₀).toEuclideanLin y‖ := fun y ↦ by
        rw [hAU₀, toEuclideanLin_mul_apply, (isOrthonormalCols_iff.mpr hU₀).norm_toEuclideanLin]
        refine (mul_le_mul_of_nonneg_right hrΔ (norm_nonneg y)).trans
          ((sq_le_sq₀ (mul_nonneg hΔ.le (norm_nonneg y)) (norm_nonneg _)).mp ?_)
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show ((Matrix.diagonal d).toEuclideanLin y).ofLp i = d i * y.ofLp i by
          simp [toLpLin_apply, Matrix.mulVec_diagonal], Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, mul_pow, ← sq_abs (d i)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ.le (hd i) 2) (sq_nonneg _)
      have hS := range_toEuclideanLin_eq_pointSpectralSubspace_of_invariant_sep hA₀_symm hU₀
        hA₀_inv hr₀ hlow (by rw [hA₀_perp, spectralNorm_zero]; exact hr₀)
      have hf := (isSymmetric_toEuclideanLin_iff.mpr hA₀).finrank_pointSpectralSubspace
        finrank_euclideanSpace {μ : ℝ | r ≤ |μ|}
      rw [← hS, finrank_range_of_orthonormal hU₀] at hf; exact hf.symm
  let S₁ : Set (Fin (Fintype.card ι)) := {i | Δ ≤ |hA₀.eigenvalues₀ i|}
  let S₂ : Set (Fin (Fintype.card ι)) := {i | Δ / 8 ≤ |hA₀.eigenvalues₀ i|}
  have hS12 : S₁ = S₂ := Set.eq_of_subset_of_ncard_le
    (fun i hi ↦ by simp only [S₁, S₂, Set.mem_ofPred_eq] at hi ⊢; linarith)
    (by rw [hncard Δ hΔ le_rfl, hncard (Δ / 8) (by linarith) (by linarith)])
  have hSA_eq : {i : Fin (Fintype.card ι) | Δ / 2 ≤ |hA.eigenvalues₀ i|} = S₁ := by
    ext i; simp only [S₁, Set.mem_ofPred_eq]
    have hdiff : |hA.eigenvalues₀ i - hA₀.eigenvalues₀ i| ≤ Δ / 4 := by
      have hw := hA.abs_eigenvalues₀_sub_le_norm hA₀ i
      rw [show A - A₀ = E from add_sub_cancel_left A₀ E, ← spectralNorm_eq_l2OpNorm] at hw
      exact hw.trans hE_norm
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · by_contra hnot; have hnot2 : i ∉ S₂ := by rwa [← hS12]
      simp only [S₂, Set.mem_ofPred_eq, not_le] at hnot2
      have htri := abs_add_le (hA.eigenvalues₀ i - hA₀.eigenvalues₀ i) (hA₀.eigenvalues₀ i)
      rw [sub_add_cancel] at htri; linarith
    · have htri := abs_add_le (hA₀.eigenvalues₀ i - hA.eigenvalues₀ i) (hA.eigenvalues₀ i)
      rw [sub_add_cancel, abs_sub_comm] at htri; linarith
  have hdim_V : Module.finrank ℝ
      (Module.End.pointSpectralSubspace A.toEuclideanLin {μ : ℝ | Δ / 2 ≤ |μ|}) =
      Fintype.card κ := by
    rw [(isSymmetric_toEuclideanLin_iff.mpr hA).finrank_pointSpectralSubspace
      finrank_euclideanSpace {μ : ℝ | Δ / 2 ≤ |μ|}]
    change {i : Fin (Fintype.card ι) | Δ / 2 ≤ |hA.eigenvalues₀ i|}.ncard = Fintype.card κ
    rw [hSA_eq, hncard Δ hΔ le_rfl]
  have hle : LinearMap.range Uhat.toEuclideanLin ≤
      Module.End.pointSpectralSubspace A.toEuclideanLin {μ : ℝ | Δ / 2 ≤ |μ|} := by
    rintro _ ⟨y, rfl⟩; rw [show y = ∑ j : κ, y.ofLp j • EuclideanSpace.single j (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_; rw [map_smul]
    refine Submodule.smul_mem _ _ (Module.End.eigenspace_le_pointSpectralSubspace (hd_hat j) ?_)
    rw [Module.End.mem_eigenspace_iff, ← toEuclideanLin_mul_apply, heig, toEuclideanLin_mul_apply,
      show (Matrix.diagonal d_hat).toEuclideanLin (EuclideanSpace.single j 1) =
        d_hat j • EuclideanSpace.single j 1 by ext k; simp [toLpLin_apply], map_smul]; rfl
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_range_of_orthonormal hUhat).trans hdim_V.symm)

/-- Perturbation series expansion and remainder bound for orthonormal eigenvectors `Uhat`. -/
theorem spectralNorm_spectralProjector_sub_sum_le_of_top_eigenvectors
    {U₀ : Matrix ι κ ℝ} (hU₀ : U₀ᵀ * U₀ = 1) {d : κ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : ∀ i, Δ ≤ |d i|) {E : Matrix ι ι ℝ} (hE : Eᵀ = E) (hE_norm : spectralNorm E ≤ Δ / 4)
    {Uhat : Matrix ι κ ℝ} (hUhat : Uhatᵀ * Uhat = 1) {d_hat : κ → ℝ}
    (heig : (U₀ * Matrix.diagonal d * U₀ᵀ + E) * Uhat = Uhat * Matrix.diagonal d_hat)
    (hd_hat : ∀ i, Δ / 2 ≤ |d_hat i|) (K₀ : ℕ) : spectralNorm (Uhat * Uhatᵀ -
      (U₀ * U₀ᵀ + ∑ k ∈ Finset.Icc 1 K₀, spectralSeriesTerm (spectralProjectorPow U₀ d) E k)) ≤
      2 * (2 * spectralNorm E / Δ) ^ (K₀ + 1) :=
  spectralNorm_spectralProjector_sub_sum_le hU₀ hΔ hd hE hE_norm hUhat
    (range_toEuclideanLin_eq_pointSpectralSubspace_of_top_eigenvectors hU₀ hΔ hd hE hE_norm hUhat
      heig hd_hat) K₀
end SymmetricXiaTheorem

/-! ### Section 4: Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses
private lemma spectralNorm_one_fin2 : spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  refine le_antisymm ((spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
    rw [toEuclideanLin_one_apply, one_mul]) ?_
  simpa [toEuclideanLin_one_apply, PiLp.norm_single] using norm_toEuclideanLin_le_spectralNorm
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (PiLp.single 2 (0 : Fin 2) (1 : ℝ))

private lemma fin2_col_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    (Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * Matrix.of ![![a], ![b]] = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte]; nlinarith

private lemma fin2_traceless_symm_norm {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    spectralNorm (Matrix.of ![![a, b], ![b, -a]] : Matrix (Fin 2) (Fin 2) ℝ) = c := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, -a]]
  have hsq : Mᵀ * M = (c ^ 2) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith
  have h1 : spectralNorm M ^ 2 = c ^ 2 := by
    rw [← spectralNorm_transpose_mul_self, hsq, spectralNorm_smul, spectralNorm_one_fin2,
      abs_of_nonneg (sq_nonneg c), mul_one]
  nlinarith [spectralNorm_nonneg M]

/-- Concrete `2 × 2` symmetric Pythagorean witness (`63^2 + 16^2 = 65^2`) with non-zero first-
and second-order Xia perturbation series terms and certified remainder bounds. -/
theorem xia_symmetric_fin_two_positive_witness :
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]; let d : Fin 1 → ℝ := ![65]
    let Uhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![63 / 65], ![16 / 65]]
    let E : Matrix (Fin 2) (Fin 2) ℝ := (65 : ℝ) • (Uhat * Uhatᵀ) - U₀ * Matrix.diagonal d * U₀ᵀ
    U₀ᵀ * U₀ = 1 ∧ Uhatᵀ * Uhat = 1 ∧ Eᵀ = E ∧ spectralNorm E = 16 ∧ spectralNorm E ≤ 65 / 4 ∧
      spectralSeriesTerm (spectralProjectorPow U₀ d) E 1 ≠ 0 ∧
      spectralSeriesTerm (spectralProjectorPow U₀ d) E 2 ≠ 0 ∧ spectralNorm (Uhat * Uhatᵀ -
        (U₀ * U₀ᵀ + spectralSeriesTerm (spectralProjectorPow U₀ d) E 1)) ≤ 2 * (32 / 65 : ℝ) ^ 2 ∧
      spectralNorm (Uhat * Uhatᵀ - (U₀ * U₀ᵀ + spectralSeriesTerm (spectralProjectorPow U₀ d) E 1 +
          spectralSeriesTerm (spectralProjectorPow U₀ d) E 2)) ≤ 2 * (32 / 65 : ℝ) ^ 3 := by
  intro U₀ d Uhat E; have hU₀ : U₀ᵀ * U₀ = 1 := fin2_col_unit (by norm_num)
  have hUhat : Uhatᵀ * Uhat = 1 := fin2_col_unit (by norm_num)
  have hE_symm : Eᵀ = E := by
    simp [E, transpose_sub, transpose_smul, transpose_mul, Matrix.mul_assoc]
  have hE_eq : E = Matrix.of ![![-256 / 65, 1008 / 65], ![1008 / 65, -(-256 / 65)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, U₀, Uhat, d, Matrix.vecMul, dotProduct, Matrix.vecHead, Function.swap] <;> norm_num
  have hEnorm : spectralNorm E = 16 := hE_eq ▸ fin2_traceless_symm_norm (by norm_num) (by norm_num)
  have hE_le : spectralNorm E ≤ 65 / 4 := by rw [hEnorm]; norm_num
  have hP0 : spectralProjectorPow U₀ d 0 = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, d, Matrix.vecHead, Function.swap]
  have hPs : ∀ s : ℕ, spectralProjectorPow U₀ d (s + 1) =
      Matrix.of ![![65⁻¹ ^ (s + 1), 0], ![0, 0]] := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, d, Matrix.vecHead, Function.swap]
  have heig : (U₀ * Matrix.diagonal d * U₀ᵀ + E) * Uhat = Uhat * Matrix.diagonal d := by
    rw [show U₀ * Matrix.diagonal d * U₀ᵀ + E = (65 : ℝ) • (Uhat * Uhatᵀ) by simp [E],
      Matrix.smul_mul, Matrix.mul_assoc, hUhat, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Uhat, d] <;> norm_num
  have hrange := range_toEuclideanLin_eq_pointSpectralSubspace_of_top_eigenvectors hU₀
    (by norm_num : (0 : ℝ) < 65) (fun i ↦ by fin_cases i; simp [d]) hE_symm hE_le hUhat heig
    (fun i ↦ by fin_cases i; simp [d])
  have hb1 := spectralNorm_spectralProjector_sub_firstOrder_le hU₀ (by norm_num : (0 : ℝ) < 65)
    (fun i ↦ by fin_cases i; simp [d]) hE_symm hE_le hUhat hrange
  have hb2 := spectralNorm_spectralProjector_sub_secondOrder_le hU₀ (by norm_num : (0 : ℝ) < 65)
    (fun i ↦ by fin_cases i; simp [d]) hE_symm hE_le hUhat hrange
  rw [hEnorm, show (2 * (16 : ℝ) / 65) = 32 / 65 by norm_num] at hb1 hb2
  refine ⟨hU₀, hUhat, hE_symm, hEnorm, hE_le, fun h0 ↦ ?_, fun h0 ↦ ?_, hb1, hb2⟩
  · have h := congrFun (congrFun h0 0) 1; rw [spectralSeriesTerm_one, hP0, hPs 0] at h
    simp [hE_eq] at h
  · have h := congrFun (congrFun h0 0) 0; rw [spectralSeriesTerm_two, hP0, hPs 0, hPs 1] at h
    simp [hE_eq] at h

/-- Sharpness witness on `Fin 2`: when `E = diag(-1, 1)` violates `spectralNorm E ≤ Δ / 4`
for `Δ = 1`, `S₁(E) = S₂(E) = 0` and the truncated expansion misses `Uhat * Uhatᵀ` by norm `1`. -/
theorem xia_symmetric_sharpness_fin_two_witness :
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]; let d : Fin 1 → ℝ := ![1]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]
    let Uhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    U₀ᵀ * U₀ = 1 ∧ Uhatᵀ * Uhat = 1 ∧ Eᵀ = E ∧ spectralNorm E = 1 ∧
      (U₀ * Matrix.diagonal d * U₀ᵀ + E) * Uhat = Uhat * Matrix.diagonal d ∧
      spectralSeriesTerm (spectralProjectorPow U₀ d) E 1 = 0 ∧
      spectralSeriesTerm (spectralProjectorPow U₀ d) E 2 = 0 ∧
      spectralNorm (Uhat * Uhatᵀ - (U₀ * U₀ᵀ + spectralSeriesTerm (spectralProjectorPow U₀ d) E 1 +
          spectralSeriesTerm (spectralProjectorPow U₀ d) E 2)) = 1 := by
  intro U₀ d E Uhat
  have hEnorm : spectralNorm E = 1 := (show E = Matrix.of ![![-1, 0], ![0, -(-1)]] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E]) ▸
    fin2_traceless_symm_norm zero_le_one (by norm_num)
  have hP0 : spectralProjectorPow U₀ d 0 = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, d, Matrix.vecHead, Function.swap]
  have hPs : ∀ s : ℕ, spectralProjectorPow U₀ d (s + 1) =
      Matrix.of ![![1, 0], ![0, 0]] := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, d, Matrix.vecHead, Function.swap]
  have hA0 : U₀ * Matrix.diagonal d * U₀ᵀ = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [show Matrix.diagonal d = 1 by ext i j; fin_cases i; fin_cases j; simp [d], Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, Matrix.vecHead, Function.swap]
  have hS1 : spectralSeriesTerm (spectralProjectorPow U₀ d) E 1 = 0 := by
    rw [spectralSeriesTerm_one, hP0, hPs 0]; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hS2 : spectralSeriesTerm (spectralProjectorPow U₀ d) E 2 = 0 := by
    rw [spectralSeriesTerm_two, hP0, hPs 0, hPs 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  refine ⟨fin2_col_unit (by norm_num), fin2_col_unit (by norm_num),
    by ext i j; fin_cases i <;> fin_cases j <;> simp [E], hEnorm,
    by rw [hA0]; ext i j; fin_cases i <;> fin_cases j <;> simp [E, Uhat, d], hS1, hS2, ?_⟩
  rw [hS1, hS2, add_zero, add_zero, show Uhat * Uhatᵀ - U₀ * U₀ᵀ = E by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, Uhat, E, Matrix.vecHead, Function.swap]]
  exact hEnorm
end Witnesses
end Matrix
