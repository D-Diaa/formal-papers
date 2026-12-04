/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Rank Mumford Good Hermitian Matrix Metrics and Functorial Closures

This module develops higher-rank Mumford good Hermitian metrics (`IsMumfordGoodMetric`) along
normal-crossing boundary divisors in punctured polydisc radial coordinates, including joint $C^2$
regularity, mixed-branch Poincaré curvature bounds, Jacobi's derivative formula for determinants,
all five functorial closures (duals, direct sums, tensor products, determinants, and ramified
pullbacks), and the determinant bridge to `GoodHermitianBundle.IsPreLogLogHermitianMetric`.
-/

public section

namespace PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordMatrixMetric

open Filter Matrix
open scoped Topology
open AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle

/-! ### Section 1: Open Polydisc, Logarithmic Envelopes, and Growth Predicates -/

/-- Open punctured polydisc $(0, e^{-1})^r \subset \mathbb{R}^r$. -/
@[expose] noncomputable def openPolydisk (r : ℕ) : Set (Fin r → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) (Real.exp (-1))

/-- Normal-crossing logarithmic envelope $\mathcal{L}_{r, N}(t) = \prod_j (\log(1/t_j))^N$. -/
@[expose] noncomputable def logPolyEnvelope (r N : ℕ) (t : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, (logInv (t j)) ^ N

/-- Pointwise evaluation formula for `logPolyEnvelope`. -/
theorem logPolyEnvelope_apply (r N : ℕ) (t : Fin r → ℝ) :
    logPolyEnvelope r N t = ∏ j : Fin r, (logInv (t j)) ^ N := rfl

/-- Logarithmic polynomial growth $|f(t)| \le C\mathcal{L}_{r,N}(t)$ on $\Delta_r^{\mathrm{ll}}$. -/
@[expose] def IsLogPolyBounded (r : ℕ) (f : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t, IsPolydiskPoint r t → |f t| ≤ C * logPolyEnvelope r N t

/-- Uniform boundedness on $\Delta_r^{\mathrm{ll}}$ for Poincaré-scaled matrix entries. -/
@[expose] def IsPoincareUniformBounded (r : ℕ) (f : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ t, IsPolydiskPoint r t → |f t| ≤ C

section Helpers
variable {r : ℕ}

private lemma isOpen_openPolydisk (r : ℕ) : IsOpen (openPolydisk r) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

private lemma mem_openPolydisk {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) : t ∈ openPolydisk r :=
  fun i _ ↦ ht.mem_Ioo_exp_neg_one i

private lemma upd_mem_openPolydisk {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j : Fin r) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) : Function.update t j s ∈ openPolydisk r :=
  fun i _ ↦ by by_cases h : i = j <;> simp [h, hs, ht i (Set.mem_univ _)]

private lemma one_le_logInv_pt {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r) :
    1 ≤ logInv (t j) :=
  (Real.one_lt_exp_iff.mpr one_pos).le.trans (exp_one_le_logInv (ht j).1 (ht j).2)

private lemma logInv_pos_pt {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r) :
    0 < logInv (t j) := zero_lt_one.trans_le (one_le_logInv_pt ht j)

private lemma one_le_logPoly (N : ℕ) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    1 ≤ logPolyEnvelope r N t := Finset.one_le_prod₀ fun j _ ↦ one_le_pow₀ (one_le_logInv_pt ht j)

private lemma logPoly_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) :
    logPolyEnvelope r N₁ t ≤ logPolyEnvelope r N₂ t :=
  Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (logInv_pos_pt ht j).le N₁)
    fun j _ ↦ pow_le_pow_right₀ (one_le_logInv_pt ht j) hN

private lemma closed_sum {α κ : Type*} {P : (α → ℝ) → Prop} (h0 : P 0)
    (hadd : ∀ {f g}, P f → P g → P (f + g)) (s : Finset κ) (f : κ → α → ℝ)
    (hf : ∀ i ∈ s, P (f i)) : P (fun t ↦ ∑ i ∈ s, f i t) :=
  (show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i from funext fun _ ↦ (Finset.sum_apply ..).symm) ▸
    Finset.sum_induction f P (fun _ _ ↦ hadd) h0 hf

private lemma closed_prod {α κ : Type*} {P : (α → ℝ) → Prop} (h1 : P 1)
    (hmul : ∀ {f g}, P f → P g → P (f * g)) (s : Finset κ) (f : κ → α → ℝ)
    (hf : ∀ i ∈ s, P (f i)) : P (fun t ↦ ∏ i ∈ s, f i t) :=
  (show (fun t ↦ ∏ i ∈ s, f i t) = ∏ i ∈ s, f i from funext fun _ ↦ (Finset.prod_apply ..).symm) ▸
    Finset.prod_induction f P (fun _ _ ↦ hmul) h1 hf

private lemma poincareBdd_congr {f g : (Fin r → ℝ) → ℝ} (h : ∀ t, IsPolydiskPoint r t → f t = g t)
    (hf : IsPoincareUniformBounded r f) : IsPoincareUniformBounded r g :=
  let ⟨C, hC, hb⟩ := hf; ⟨C, hC, fun t ht ↦ h t ht ▸ hb t ht⟩

private lemma logPoly_congr {f g : (Fin r → ℝ) → ℝ} (h : ∀ t, IsPolydiskPoint r t → f t = g t)
    (hf : IsLogPolyBounded r f) : IsLogPolyBounded r g :=
  let ⟨N, C, hC, hb⟩ := hf; ⟨N, C, hC, fun t ht ↦ h t ht ▸ hb t ht⟩

private lemma poincareBdd_add {f g : (Fin r → ℝ) → ℝ} (hf : IsPoincareUniformBounded r f)
    (hg : IsPoincareUniformBounded r g) : IsPoincareUniformBounded r (f + g) :=
  let ⟨C₁, h₁, b₁⟩ := hf; let ⟨C₂, h₂, b₂⟩ := hg
  ⟨C₁ + C₂, add_nonneg h₁ h₂, fun t ht ↦ (abs_add_le _ _).trans (add_le_add (b₁ t ht) (b₂ t ht))⟩

private lemma poincareBdd_smul (c : ℝ) {f : (Fin r → ℝ) → ℝ} (hf : IsPoincareUniformBounded r f) :
    IsPoincareUniformBounded r (fun t ↦ c * f t) := let ⟨C, hC, hb⟩ := hf
  ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun t ht ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg c)⟩

private lemma logPoly_const (r : ℕ) (c : ℝ) : IsLogPolyBounded r (fun _ ↦ c) :=
  ⟨0, |c|, abs_nonneg c, fun _ _ ↦ by simp [logPolyEnvelope]⟩

private lemma logPoly_add {f g : (Fin r → ℝ) → ℝ} (hf : IsLogPolyBounded r f)
    (hg : IsLogPolyBounded r g) : IsLogPolyBounded r (f + g) :=
  let ⟨N₁, C₁, h₁, b₁⟩ := hf; let ⟨N₂, C₂, h₂, b₂⟩ := hg
  ⟨max N₁ N₂, C₁ + C₂, add_nonneg h₁ h₂, fun t ht ↦ by
    rw [Pi.add_apply]; linarith [abs_add_le (f t) (g t), b₁ t ht, b₂ t ht,
      mul_le_mul_of_nonneg_left (logPoly_mono (le_max_left N₁ N₂) ht) h₁,
      mul_le_mul_of_nonneg_left (logPoly_mono (le_max_right N₁ N₂) ht) h₂]⟩

private lemma logPoly_smul (c : ℝ) {f : (Fin r → ℝ) → ℝ} (hf : IsLogPolyBounded r f) :
    IsLogPolyBounded r (fun t ↦ c * f t) := let ⟨N, C, hC, hb⟩ := hf
  ⟨N, |c| * C, mul_nonneg (abs_nonneg c) hC, fun t ht ↦ by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg c)⟩

private lemma logPoly_mul {f g : (Fin r → ℝ) → ℝ} (hf : IsLogPolyBounded r f)
    (hg : IsLogPolyBounded r g) : IsLogPolyBounded r (f * g) :=
  let ⟨N₁, C₁, h₁, b₁⟩ := hf; let ⟨N₂, C₂, h₂, b₂⟩ := hg
  ⟨N₁ + N₂, C₁ * C₂, mul_nonneg h₁ h₂, fun t ht ↦ by
    rw [Pi.mul_apply, abs_mul, ← show logPolyEnvelope r N₁ t * logPolyEnvelope r N₂ t =
      logPolyEnvelope r (N₁ + N₂) t by simp [logPolyEnvelope, ← Finset.prod_mul_distrib, ← pow_add]]
    linarith [mul_le_mul (b₁ t ht) (b₂ t ht) (abs_nonneg _)
      (mul_nonneg h₁ (zero_le_one.trans (one_le_logPoly N₁ ht)))]⟩

end Helpers

/-! ### Section 2: Matrix Calculus, Mixed-Branch `IsMumfordGoodMetric`, and Closures -/

section MatrixDefs
variable {r : ℕ} {ι : Type*}

/-- Entrywise joint $C^2$ smoothness of a matrix field on $(0, e^{-1})^r$. -/
@[expose] def IsMatrixRadialSmooth (r : ℕ) (h : (Fin r → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∀ a b : ι, ContDiffOn ℝ 2 (fun t ↦ h t a b) (openPolydisk r)

/-- Positive-definiteness of a Hermitian matrix field on $(0, e^{-1})^r$. -/
@[expose] def IsSlicePosDef (r : ℕ) (h : (Fin r → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∀ t ∈ openPolydisk r, (h t).PosDef

/-- Entrywise first radial partial derivative $\partial_j A(t)$ of a matrix field. -/
@[expose] noncomputable def matRadialPartial (j : Fin r) (A : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) : Matrix ι ι ℝ := Matrix.of fun a b ↦ radialPartial j (fun x ↦ A x a b) t

/-- Entrywise evaluation of `matRadialPartial`. -/
@[simp] theorem matRadialPartial_apply (j : Fin r) (A : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ)
    (a b : ι) : matRadialPartial j A t a b = deriv (fun s ↦ A (Function.update t j s) a b) (t j) :=
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- Radial Chern connection matrix $\theta_j(h)(t) = h(t)^{-1}\partial_j h(t)$. -/
@[expose] noncomputable def chernConnection (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) : Matrix ι ι ℝ := (h t)⁻¹ * matRadialPartial j h t

/-- Explicit formula for the radial Chern connection matrix. -/
theorem chernConnection_eq (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    chernConnection j h t = (h t)⁻¹ * matRadialPartial j h t := rfl

/-- Diagonal radial Chern curvature $\Theta_j(h) = \partial_j \theta_j(h) + t_j^{-1}\theta_j(h)$. -/
@[expose] noncomputable def chernCurvature (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) : Matrix ι ι ℝ :=
  matRadialPartial j (chernConnection j h) t + (t j)⁻¹ • chernConnection j h t

/-- Explicit formula for the diagonal radial Chern curvature matrix. -/
theorem chernCurvature_eq (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    chernCurvature j h t =
      matRadialPartial j (chernConnection j h) t + (t j)⁻¹ • chernConnection j h t := rfl

/-- Mixed radial Chern curvature $\Theta_{j,k}(h)$ ($\Theta_j$ for $k=j$, $\partial_k\theta_j$
otherwise). -/
@[expose] noncomputable def mixedChernCurvature (j k : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) : Matrix ι ι ℝ :=
  if k = j then chernCurvature j h t else matRadialPartial k (chernConnection j h) t

/-- Diagonal specialization of `mixedChernCurvature`. -/
theorem mixedChernCurvature_self (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    mixedChernCurvature j j h t = chernCurvature j h t := by simp [mixedChernCurvature]

/-- Off-diagonal specialization of `mixedChernCurvature`. -/
theorem mixedChernCurvature_of_ne {j k : Fin r} (hkj : k ≠ j) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) :
    mixedChernCurvature j k h t = matRadialPartial k (chernConnection j h) t := by
  simp [mixedChernCurvature, hkj]

/-- Poincaré-scaled connection matrix $t_j \log(1/t_j)\,\theta_j(h)(t)$. -/
@[expose] noncomputable def poincareConnection (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) : Matrix ι ι ℝ := (t j * logInv (t j)) • chernConnection j h t

/-- Explicit formula for the Poincaré-scaled connection matrix. -/
theorem poincareConnection_eq (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    poincareConnection j h t = (t j * logInv (t j)) • chernConnection j h t := rfl

/-- Mixed Poincaré-scaled curvature $t_j\log(1/t_j)\,t_k\log(1/t_k)\,\Theta_{j,k}(h)(t)$. -/
@[expose] noncomputable def poincareMixedCurvature (j k : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) : Matrix ι ι ℝ :=
  (t j * logInv (t j) * (t k * logInv (t k))) • mixedChernCurvature j k h t

/-- Explicit formula for the mixed Poincaré-scaled curvature matrix. -/
theorem poincareMixedCurvature_eq (j k : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    poincareMixedCurvature j k h t =
      (t j * logInv (t j) * (t k * logInv (t k))) • mixedChernCurvature j k h t := rfl

/-- Normalized Chern--Weil curvature matrix $\Omega_j(h)(t) = -\frac{1}{4\pi}\Theta_j(h)(t)$. -/
@[expose] noncomputable def chernWeilCurvMatrix (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) : Matrix ι ι ℝ := (-(1 / (4 * Real.pi))) • chernCurvature j h t

/-- Explicit formula for the normalized Chern--Weil curvature matrix. -/
theorem chernWeilCurvMatrix_eq (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    chernWeilCurvMatrix j h t = (-(1 / (4 * Real.pi))) • chernCurvature j h t := rfl

/-- Higher-rank Mumford good Hermitian metric predicate along `r` normal-crossing branches,
requiring joint $C^2$ regularity and uniform Poincaré bounds on all mixed curvatures. -/
@[expose] def IsMumfordGoodMetric (r : ℕ) (h : (Fin r → ℝ) → Matrix ι ι ℝ) : Prop :=
  IsSlicePosDef r h ∧ IsMatrixRadialSmooth r h ∧ (∀ a b : ι, IsLogPolyBounded r (fun t ↦ h t a b)) ∧
    (∀ a b : ι, IsLogPolyBounded r (fun t ↦ (h t)⁻¹ a b)) ∧
    (∀ (j : Fin r) (a b : ι), IsPoincareUniformBounded r (fun t ↦ poincareConnection j h t a b)) ∧
    (∀ (j k : Fin r) (a b : ι),
      IsPoincareUniformBounded r (fun t ↦ poincareMixedCurvature j k h t a b))

/-- Dual bundle Hermitian metric $h^\vee(t) = h(t)^{-1}$. -/
@[expose] noncomputable def dualMetric (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    Matrix ι ι ℝ := (h t)⁻¹

/-- Determinant line-bundle Hermitian metric $\det(h)$ on `Fin 1`. -/
@[expose] noncomputable def detMetric (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (h t).det

end MatrixDefs

/-- Direct-sum Hermitian metric $h_1 \oplus h_2$ on `ι₁ ⊕ ι₂`. -/
@[expose] def directSumMetric {r : ℕ} {ι₁ ι₂ : Type*} (h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ)
    (h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ) (t : Fin r → ℝ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromBlocks (h₁ t) 0 0 (h₂ t)

/-- Tensor-product Hermitian metric $h_1 \otimes h_2$ on `ι₁ × ι₂`. -/
@[expose] def tensorProductMetric {r : ℕ} {ι₁ ι₂ : Type*} (h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ)
    (h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ) (t : Fin r → ℝ) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ :=
  Matrix.kroneckerMap (· * ·) (h₁ t) (h₂ t)

/-- Ramified normal-crossing polydisc coordinate map $u_i(t) = t_i^{d_i}$. -/
@[expose] def ramifiedPullbackCoord {r : ℕ} (d : Fin r → ℕ) (t : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ (t i) ^ (d i)

/-- Pullback Hermitian metric $(f^* h)(t) = h(u(t))$ along a ramified covering. -/
@[expose] def pullbackMetric {r : ℕ} {ι : Type*} (d : Fin r → ℕ)
    (h : (Fin r → ℝ) → Matrix ι ι ℝ) (t : Fin r → ℝ) : Matrix ι ι ℝ := h (ramifiedPullbackCoord d t)

section MatrixCalc
variable {r : ℕ} {ι : Type*}

private lemma transpose_pd {M : Matrix ι ι ℝ} (hM : M.PosDef) : Mᵀ = M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian.eq

/-- Radial partial derivative preserves $C^m$ regularity on `openPolydisk r`. -/
theorem contDiffOn_radialPartial (m : ℕ) {f : (Fin r → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f (openPolydisk r)) (j : Fin r) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (radialPartial j f) (openPolydisk r) :=
  ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin r → ℝ)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen (isOpen_openPolydisk r) le_rfl) :
      ContDiffOn ℝ (m : WithTop ℕ∞) _ (openPolydisk r)).congr fun t ht ↦ by
    have h1 : HasFDerivAt (fun u : ℝ ↦ Function.update t j u)
        (ContinuousLinearMap.pi fun i ↦ if i = j then ContinuousLinearMap.id ℝ ℝ else 0) (t j) :=
      hasFDerivAt_pi.mpr fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self, ↓reduceIte]; exact hasFDerivAt_id (t i)
        · simpa [Function.update_of_ne hi, hi] using hasFDerivAt_const (t i) (t j)
    exact ((by simpa [Function.update_eq_self] using ((hf.differentiableOn
      (by exact_mod_cast Nat.succ_ne_zero m)).differentiableAt
      ((isOpen_openPolydisk r).mem_nhds ht)).hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f t) (Function.update t j (t j))).comp_hasDerivAt (t j)
        (hasDerivAt_iff_hasFDerivAt.mpr (h1.congr_fderiv
          (by ext i; by_cases hi : i = j <;> simp [hi])))).deriv

private lemma diffAt_slice {n : WithTop ℕ∞} (hn : n ≠ 0) {f : (Fin r → ℝ) → ℝ}
    (hf : ContDiffOn ℝ n f (openPolydisk r)) {t : Fin r → ℝ} (ht : t ∈ openPolydisk r)
    (k : Fin r) : DifferentiableAt ℝ (fun u ↦ f (Function.update t k u)) (t k) :=
  ((hf.comp (contDiff_update (k := n) (x := t) (i := k)).contDiffOn
    fun _ hs ↦ upd_mem_openPolydisk ht k hs).differentiableOn hn).differentiableAt
    (isOpen_Ioo.mem_nhds (ht k (Set.mem_univ _)))

variable [Fintype ι] [DecidableEq ι]

private lemma mul_inv_pd {M : Matrix ι ι ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 :=
  ⟨Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')⟩

private lemma smooth_det {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hsm : IsMatrixRadialSmooth r h) :
    ContDiffOn ℝ 2 (fun t ↦ (h t).det) (openPolydisk r) := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (closed_prod
    (P := fun g ↦ ContDiffOn ℝ 2 g (openPolydisk r)) contDiffOn_const (fun hf hg ↦ hf.mul hg)
    Finset.univ _ fun i _ ↦ hsm (σ i) i)

private lemma smooth_inv {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hpos : IsSlicePosDef r h)
    (hsm : IsMatrixRadialSmooth r h) : IsMatrixRadialSmooth r (dualMetric h) := fun a b ↦ by
  rw [show (fun t ↦ dualMetric h t a b) = fun t ↦ ((h t).det)⁻¹ * (h t).adjugate a b from
    funext fun t ↦ by simp [dualMetric, Matrix.inv_def, Ring.inverse_eq_inv']]
  refine ((smooth_det hsm).inv fun t ht ↦ (hpos t ht).det_pos.ne').mul ?_
  simp_rw [Matrix.adjugate_apply]; refine smooth_det fun i k ↦ ?_
  by_cases hik : i = b; · subst hik; simpa using contDiffOn_const
  · simpa [Matrix.updateRow_ne hik] using hsm i k

/-- Entries of the radial Chern connection $\theta_j(h)$ are $C^1$ on `openPolydisk r`. -/
theorem contDiffOn_chernConnection {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hpos : IsSlicePosDef r h)
    (hsm : IsMatrixRadialSmooth r h) (j : Fin r) (a b : ι) :
    ContDiffOn ℝ 1 (fun t ↦ chernConnection j h t a b) (openPolydisk r) := by
  simp_rw [chernConnection, Matrix.mul_apply, matRadialPartial, Matrix.of_apply]
  exact ContDiffOn.sum fun k _ ↦
    ((smooth_inv hpos hsm a k).of_le (by norm_num)).mul (contDiffOn_radialPartial 1 (hsm k b) j)

private lemma diff_conn_dir {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hpos : IsSlicePosDef r h)
    (hsm : IsMatrixRadialSmooth r h) {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j k : Fin r)
    (a b : ι) :
    DifferentiableAt ℝ (fun u ↦ chernConnection j h (Function.update t k u) a b) (t k) :=
  diffAt_slice one_ne_zero (contDiffOn_chernConnection hpos hsm j a b) ht k

/-- Exact radial product-rule derivative $\frac{d}{ds}(s\,\theta_j(h)) = s\,\Theta_j(h)$. -/
theorem hasDerivAt_mul_chernConnection {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hpos : IsSlicePosDef r h)
    (hsm : IsMatrixRadialSmooth r h) {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j : Fin r)
    (a b : ι) : HasDerivAt (fun s ↦ s * chernConnection j h (Function.update t j s) a b)
      (t j * chernCurvature j h t a b) (t j) :=
  ((hasDerivAt_id' _).fun_mul (diff_conn_dir hpos hsm ht j j a b).hasDerivAt).congr_deriv <| by
    rw [Function.update_eq_self, chernCurvature, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      matRadialPartial_apply]; field_simp [(ht j (Set.mem_univ _)).1.ne']; ring

/-- Connection and mixed-curvature computation from an open-polydisc identity for $\theta_j(h)$. -/
theorem mixedChernCurvature_of_conn_eq (h B : (Fin r → ℝ) → Matrix ι ι ℝ) (j k : Fin r)
    {t : Fin r → ℝ} (ht : t ∈ openPolydisk r)
    (hopen : ∀ x ∈ openPolydisk r, chernConnection j h x = B x) :
    chernConnection j h t = B t ∧ mixedChernCurvature j k h t =
      if k = j then matRadialPartial j B t + (t j)⁻¹ • B t else matRadialPartial k B t :=
  have hp : ∀ l, matRadialPartial l (chernConnection j h) t = matRadialPartial l B t := fun l ↦ by
    ext a b; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds (ht l (Set.mem_univ _))] with s hs
      exact congrFun (congrFun (hopen _ (upd_mem_openPolydisk ht l hs)) a) b)
  ⟨hopen t ht, by unfold mixedChernCurvature; by_cases hkj : k = j <;>
    simp [hkj, chernCurvature, hopen t ht, hp]⟩

end MatrixCalc

section MetricClosures
variable {r : ℕ} {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Exact dual-metric connection and mixed-branch curvature laws on the open polydisc. -/
theorem chernConnCurv_dualMetric {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hpos : IsSlicePosDef r h)
    (hsm : IsMatrixRadialSmooth r h) {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j k : Fin r) :
    chernConnection j (dualMetric h) t = -(chernConnection j h t)ᵀ ∧
      mixedChernCurvature j k (dualMetric h) t = -(mixedChernCurvature j k h t)ᵀ := by
  have hsm' := smooth_inv hpos hsm
  have hm := mixedChernCurvature_of_conn_eq (dualMetric h)
    (fun x ↦ -(chernConnection j h x)ᵀ) j k ht fun x hx ↦ by
      have hpd := hpos x hx
      have hleib : matRadialPartial j h x * dualMetric h x +
          h x * matRadialPartial j (dualMetric h) x = 0 := by
        ext a b; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
          matRadialPartial_apply]
        have hd := (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
          (diffAt_slice (by norm_num) (hsm a l) hx j).hasDerivAt.fun_mul
            (diffAt_slice (by norm_num) (hsm' l b) hx j).hasDerivAt).deriv
        rw [Filter.EventuallyEq.deriv_eq (by
            filter_upwards [isOpen_Ioo.mem_nhds (hx j (Set.mem_univ _))] with u hu
            simpa only [dualMetric, Matrix.mul_apply] using congrFun
              (congrFun (mul_inv_pd (hpos _ (upd_mem_openPolydisk hx j hu))).1 a) b),
          deriv_const, Function.update_eq_self, Finset.sum_add_distrib] at hd; exact hd.symm
      rw [chernConnection, dualMetric, Matrix.nonsing_inv_nonsing_inv _
        (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'), eq_neg_of_add_eq_zero_right hleib]
      unfold dualMetric chernConnection
      rw [Matrix.transpose_mul, transpose_pd hpd.inv,
        show (matRadialPartial j h x)ᵀ = matRadialPartial j h x by
          ext a b; exact Filter.EventuallyEq.deriv_eq (by
            filter_upwards [isOpen_Ioo.mem_nhds (hx j (Set.mem_univ _))] with u hu
            exact congrFun (congrFun (transpose_pd (hpos _ (upd_mem_openPolydisk hx j hu))) a) b)]
  exact ⟨hm.1, by rw [hm.2]; unfold mixedChernCurvature; by_cases hkj : k = j <;>
    (ext a b; simp [hkj, chernCurvature, deriv.fun_neg, add_comm])⟩

/-- **Dual Closure of Mumford Good Metrics** (Mumford 1977, Prop. 1.3). -/
theorem IsMumfordGoodMetric.dual {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) : IsMumfordGoodMetric r (dualMetric h) := by
  rcases hh with ⟨hpos, hsm, hbd, hinv, hconn, hcurv⟩
  exact ⟨fun t ht ↦ (hpos t ht).inv, smooth_inv hpos hsm, hinv, fun a b ↦ logPoly_congr (fun t ht ↦
      by simp [dualMetric, Matrix.nonsing_inv_nonsing_inv (h t)
        (isUnit_iff_ne_zero.mpr (hpos t (mem_openPolydisk ht)).det_pos.ne')]) (hbd a b),
    fun j a b ↦ poincareBdd_congr (fun t ht ↦ by simp [poincareConnection,
      (chernConnCurv_dualMetric hpos hsm (mem_openPolydisk ht) j j).1])
      (poincareBdd_smul (-1) (hconn j b a)),
    fun j k a b ↦ poincareBdd_congr (fun t ht ↦ by simp [poincareMixedCurvature,
      (chernConnCurv_dualMetric hpos hsm (mem_openPolydisk ht) j k).2])
      (poincareBdd_smul (-1) (hcurv j k b a))⟩

private lemma inv_fromBlocks_zero {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [Matrix.fromBlocks_multiply, (mul_inv_pd hA).1, (mul_inv_pd hB).1]; simp [fromBlocks_one]

/-- Exact direct-sum connection and mixed-branch curvature laws on the open polydisc. -/
theorem chernConnCurv_directSumMetric {h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ}
    {h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ} (hpos₁ : IsSlicePosDef r h₁) (hpos₂ : IsSlicePosDef r h₂)
    {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j k : Fin r) :
    chernConnection j (directSumMetric h₁ h₂) t =
        Matrix.fromBlocks (chernConnection j h₁ t) 0 0 (chernConnection j h₂ t) ∧
      mixedChernCurvature j k (directSumMetric h₁ h₂) t =
        Matrix.fromBlocks (mixedChernCurvature j k h₁ t) 0 0 (mixedChernCurvature j k h₂ t) := by
  have hcc := mixedChernCurvature_of_conn_eq (directSumMetric h₁ h₂) (fun x ↦
    Matrix.fromBlocks (chernConnection j h₁ x) 0 0 (chernConnection j h₂ x)) j k ht fun x hx ↦ by
    rw [chernConnection, directSumMetric, inv_fromBlocks_zero (hpos₁ x hx) (hpos₂ x hx),
      show matRadialPartial j (directSumMetric h₁ h₂) x =
        Matrix.fromBlocks (matRadialPartial j h₁ x) 0 0 (matRadialPartial j h₂ x) by
        ext (a | a) (b | b) <;> simp [matRadialPartial_apply, directSumMetric],
      Matrix.fromBlocks_multiply]; simp [chernConnection]
  exact ⟨hcc.1, by rw [hcc.2]; unfold mixedChernCurvature; by_cases hkj : k = j <;>
    (ext (a | a) (b | b) <;> simp [hkj, chernCurvature, smul_eq_mul])⟩

/-- **Direct-Sum Closure of Mumford Good Metrics** (Mumford 1977, Prop. 1.3). -/
theorem IsMumfordGoodMetric.directSum {h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ}
    {h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ} (hh₁ : IsMumfordGoodMetric r h₁)
    (hh₂ : IsMumfordGoodMetric r h₂) : IsMumfordGoodMetric r (directSumMetric h₁ h₂) := by
  rcases hh₁ with ⟨hpos₁, hsm₁, hbd₁, hinv₁, hconn₁, hcurv₁⟩
  rcases hh₂ with ⟨hpos₂, hsm₂, hbd₂, hinv₂, hconn₂, hcurv₂⟩
  have hblk : ∀ {P : ((Fin r → ℝ) → ℝ) → Prop}, P 0 →
      (∀ {f g}, P f → (∀ t, IsPolydiskPoint r t → f t = g t) → P g) →
      ∀ {F : (Fin r → ℝ) → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {F₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ}
      {F₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ},
      (∀ t, IsPolydiskPoint r t → F t = Matrix.fromBlocks (F₁ t) 0 0 (F₂ t)) →
      (∀ a b, P (fun t ↦ F₁ t a b)) → (∀ a b, P (fun t ↦ F₂ t a b)) →
      ∀ a b, P (fun t ↦ F t a b) := fun {_} h0 hc {_ _ _} heq h₁ h₂ a b ↦ by
    rcases a, b with ⟨a | a, b | b⟩ <;>
      exact hc (by first | exact h₁ a b | exact h₂ a b | exact h0) (fun t ht ↦ by simp [heq t ht])
  let hp0 : IsPoincareUniformBounded r 0 := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  exact ⟨fun t ht ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by simp only [Matrix.IsHermitian, directSumMetric, Matrix.fromBlocks_conjTranspose,
            Matrix.conjTranspose_zero, (hpos₁ t ht).isHermitian.eq, (hpos₂ t ht).isHermitian.eq],
        fun x hx ↦ by
          let x₁ := fun i ↦ x (.inl i); let x₂ := fun i ↦ x (.inr i)
          rw [show star x ⬝ᵥ (directSumMetric h₁ h₂ t *ᵥ x) =
              star x₁ ⬝ᵥ (h₁ t *ᵥ x₁) + star x₂ ⬝ᵥ (h₂ t *ᵥ x₂) by
            simp [directSumMetric, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, x₁, x₂]]
          by_cases hx₁ : x₁ = 0
          · rw [show star x₁ ⬝ᵥ (h₁ t *ᵥ x₁) = 0 by simp [hx₁], zero_add]
            exact (hpos₂ t ht).dotProduct_mulVec_pos fun h2 ↦ hx (funext fun
              | .inl i => congrFun hx₁ i | .inr j => congrFun h2 j)
          · linarith [(hpos₁ t ht).dotProduct_mulVec_pos hx₁,
              (hpos₂ t ht).posSemidef.dotProduct_mulVec_nonneg x₂]⟩,
    fun a b ↦ by rcases a, b with ⟨a | a, b | b⟩ <;>
      first | exact hsm₁ a b | exact hsm₂ a b | exact contDiffOn_const,
    hblk (logPoly_const r 0) (fun hf h ↦ logPoly_congr h hf) (fun _ _ ↦ rfl) hbd₁ hbd₂,
    hblk (logPoly_const r 0) (fun hf h ↦ logPoly_congr h hf) (fun t ht ↦ inv_fromBlocks_zero
      (hpos₁ t (mem_openPolydisk ht)) (hpos₂ t (mem_openPolydisk ht))) hinv₁ hinv₂,
    fun j ↦ hblk hp0 (fun hf h ↦ poincareBdd_congr h hf) (fun t ht ↦ by simp [poincareConnection,
      (chernConnCurv_directSumMetric hpos₁ hpos₂ (mem_openPolydisk ht) j j).1,
      Matrix.fromBlocks_smul]) (hconn₁ j) (hconn₂ j),
    fun j k ↦ hblk hp0 (fun hf h ↦ poincareBdd_congr h hf) (fun t ht ↦ by
      simp [poincareMixedCurvature, (chernConnCurv_directSumMetric hpos₁ hpos₂
        (mem_openPolydisk ht) j k).2, Matrix.fromBlocks_smul]) (hcurv₁ j k) (hcurv₂ j k)⟩

private lemma inv_kronecker_pd {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef)
    (hB : B.PosDef) :
    (Matrix.kroneckerMap (· * ·) A B)⁻¹ = Matrix.kroneckerMap (· * ·) A⁻¹ B⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_kronecker_mul, (mul_inv_pd hA).1, (mul_inv_pd hB).1,
      Matrix.kroneckerMap_one_one (· * ·) zero_mul mul_zero (mul_one 1)]

/-- Exact tensor-product connection and mixed-branch curvature laws on the open polydisc. -/
theorem chernConnCurv_tensorProductMetric {h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ}
    {h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ} (hpos₁ : IsSlicePosDef r h₁)
    (hsm₁ : IsMatrixRadialSmooth r h₁) (hpos₂ : IsSlicePosDef r h₂)
    (hsm₂ : IsMatrixRadialSmooth r h₂) {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j k : Fin r) :
    chernConnection j (tensorProductMetric h₁ h₂) t =
        Matrix.kroneckerMap (· * ·) (chernConnection j h₁ t) (1 : Matrix ι₂ ι₂ ℝ) +
          Matrix.kroneckerMap (· * ·) (1 : Matrix ι₁ ι₁ ℝ) (chernConnection j h₂ t) ∧
      mixedChernCurvature j k (tensorProductMetric h₁ h₂) t =
        Matrix.kroneckerMap (· * ·) (mixedChernCurvature j k h₁ t) (1 : Matrix ι₂ ι₂ ℝ) +
          Matrix.kroneckerMap (· * ·) (1 : Matrix ι₁ ι₁ ℝ) (mixedChernCurvature j k h₂ t) := by
  let g := tensorProductMetric h₁ h₂; let I₁ : Matrix ι₁ ι₁ ℝ := 1; let I₂ : Matrix ι₂ ι₂ ℝ := 1
  let K : Matrix ι₁ ι₁ ℝ → Matrix ι₂ ι₂ ℝ → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ :=
    Matrix.kroneckerMap (· * ·)
  have hm := mixedChernCurvature_of_conn_eq g (fun x ↦
    K (chernConnection j h₁ x) I₂ + K I₁ (chernConnection j h₂ x)) j k ht fun x hx ↦ by
    have hpd₁ := hpos₁ x hx; have hpd₂ := hpos₂ x hx
    rw [chernConnection, show g x = K (h₁ x) (h₂ x) from rfl, inv_kronecker_pd hpd₁ hpd₂,
      show matRadialPartial j g x =
        K (matRadialPartial j h₁ x) (h₂ x) + K (h₁ x) (matRadialPartial j h₂ x) by
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simpa [Function.update_eq_self, g, tensorProductMetric, K] using
          ((diffAt_slice (by norm_num) (hsm₁ a₁ b₁) hx j).hasDerivAt.fun_mul
            (diffAt_slice (by norm_num) (hsm₂ a₂ b₂) hx j).hasDerivAt).deriv,
      mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      (mul_inv_pd hpd₂).2, (mul_inv_pd hpd₁).2]; rfl
  refine ⟨hm.1, ?_⟩; rw [hm.2]; unfold mixedChernCurvature
  have hdk := fun l a₁ a₂ b₁ b₂ ↦ (((diff_conn_dir hpos₁ hsm₁ ht j l a₁ b₁).hasDerivAt.mul_const
    (I₂ a₂ b₂)).fun_add ((diff_conn_dir hpos₂ hsm₂ ht j l a₂ b₂).hasDerivAt.const_mul
      (I₁ a₁ b₁))).deriv
  by_cases hkj : k = j
  · subst k; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [chernCurvature, K, I₁, I₂, hdk j]; ring
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simpa [hkj, K, I₁, I₂] using hdk k a₁ a₂ b₁ b₂

/-- **Tensor-Product Closure of Mumford Good Metrics** (Mumford 1977, Prop. 1.3). -/
theorem IsMumfordGoodMetric.tensorProduct {h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ}
    {h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ} (hh₁ : IsMumfordGoodMetric r h₁)
    (hh₂ : IsMumfordGoodMetric r h₂) : IsMumfordGoodMetric r (tensorProductMetric h₁ h₂) := by
  rcases hh₁ with ⟨hpos₁, hsm₁, hbd₁, hinv₁, hconn₁, hcurv₁⟩
  rcases hh₂ with ⟨hpos₂, hsm₂, hbd₂, hinv₂, hconn₂, hcurv₂⟩
  let I₁ : Matrix ι₁ ι₁ ℝ := 1; let I₂ : Matrix ι₂ ι₂ ℝ := 1
  let K : Matrix ι₁ ι₁ ℝ → Matrix ι₂ ι₂ ℝ → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ :=
    Matrix.kroneckerMap (· * ·)
  have hK1 : Matrix.kroneckerMap (· * ·) (1 : Matrix ι₁ ι₁ ℝ) (1 : Matrix ι₂ ι₂ ℝ) = 1 :=
    Matrix.kroneckerMap_one_one (· * ·) zero_mul mul_zero (mul_one 1)
  exact ⟨fun t ht ↦ by
      have hA := hpos₁ t ht; have hB := hpos₂ t ht
      let U : Matrix ι₁ ι₁ ℝ := hA.isHermitian.eigenvectorUnitary
      let V : Matrix ι₂ ι₂ ℝ := hB.isHermitian.eigenvectorUnitary
      let DA := Matrix.diagonal hA.isHermitian.eigenvalues
      let DB := Matrix.diagonal hB.isHermitian.eigenvalues; let W := K U V
      have hstW : star W = K (star U) (star V) := by
        ext ⟨_, _⟩ ⟨_, _⟩; simp [W, K, Matrix.star_eq_conjTranspose]
      have hW : IsUnit W := ⟨⟨W, star W,
        by rw [hstW, ← Matrix.mul_kronecker_mul,
            show U * star U = 1 from Unitary.coe_mul_star_self _,
            show V * star V = 1 from Unitary.coe_mul_star_self _, hK1],
        by rw [hstW, ← Matrix.mul_kronecker_mul,
            show star U * U = 1 from Unitary.coe_star_mul_self _,
            show star V * V = 1 from Unitary.coe_star_mul_self _, hK1]⟩, rfl⟩
      rw [show tensorProductMetric h₁ h₂ t = W * K DA DB * star W by
        rw [tensorProductMetric, show h₁ t = U * DA * star U by
            simpa [U, DA, Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem,
          show h₂ t = V * DB * star V by
            simpa [V, DB, Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem,
          hstW, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul],
        hW.posDef_star_right_conjugate_iff, show K DA DB = Matrix.diagonal (fun p : ι₁ × ι₂ ↦
          hA.isHermitian.eigenvalues p.1 * hB.isHermitian.eigenvalues p.2) by
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
            simp [K, DA, DB, h1, h2], Matrix.posDef_diagonal_iff]
      exact fun p ↦ mul_pos (hA.eigenvalues_pos p.1) (hB.eigenvalues_pos p.2),
    fun a b ↦ (hsm₁ a.1 b.1).mul (hsm₂ a.2 b.2),
    fun a b ↦ logPoly_mul (hbd₁ a.1 b.1) (hbd₂ a.2 b.2),
    fun a b ↦ logPoly_congr (fun t ht ↦ by simp [tensorProductMetric,
      inv_kronecker_pd (hpos₁ t (mem_openPolydisk ht)) (hpos₂ t (mem_openPolydisk ht))])
      (logPoly_mul (hinv₁ a.1 b.1) (hinv₂ a.2 b.2)),
    fun j a b ↦ poincareBdd_congr (fun t ht ↦ by
      simp [poincareConnection, (chernConnCurv_tensorProductMetric hpos₁ hsm₁ hpos₂ hsm₂
        (mem_openPolydisk ht) j j).1, I₁, I₂]; ring)
      (poincareBdd_add (poincareBdd_smul (I₂ a.2 b.2) (hconn₁ j a.1 b.1))
        (poincareBdd_smul (I₁ a.1 b.1) (hconn₂ j a.2 b.2))),
    fun j k a b ↦ poincareBdd_congr (fun t ht ↦ by
      simp [poincareMixedCurvature, (chernConnCurv_tensorProductMetric hpos₁ hsm₁ hpos₂ hsm₂
        (mem_openPolydisk ht) j k).2, I₁, I₂]; ring)
      (poincareBdd_add (poincareBdd_smul (I₂ a.2 b.2) (hcurv₁ j k a.1 b.1))
        (poincareBdd_smul (I₁ a.1 b.1) (hcurv₂ j k a.2 b.2)))⟩

/-- **Jacobi's Formula**: $(\det A)'(s) = \mathrm{tr}(\mathrm{adj}(A(s))\,A'(s))$. -/
theorem hasDerivAt_det_jacobi (A A' : ℝ → Matrix ι ι ℝ) (s : ℝ)
    (hA : ∀ a b : ι, HasDerivAt (fun u ↦ A u a b) (A' s a b) s) :
    HasDerivAt (fun u ↦ (A u).det) ((A s).adjugate * A' s).trace s := by
  have hfprod : ∀ (s0 : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ),
      (∀ i ∈ s0, HasDerivAt (f i) (f' i) s) →
      HasDerivAt (fun u ↦ ∏ i ∈ s0, f i u) (∑ k ∈ s0, (∏ i ∈ s0.erase k, f i s) * f' k) s := by
    intro s0 f f' hf; induction s0 using Finset.induction_on with
    | empty => simpa using hasDerivAt_const s (1 : ℝ)
    | insert a s0 ha ih =>
      simp_rw [Finset.prod_insert ha]
      refine ((hf a (by simp)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ).congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hk),
          Finset.prod_insert (by simp [ha]), mul_assoc]
  simp_rw [Matrix.det_apply']
  refine (HasDerivAt.fun_sum fun σ _ ↦ (hfprod Finset.univ (fun i u ↦ A u (σ i) i)
    (fun i ↦ A' s (σ i) i) fun i _ ↦ hA (σ i) i).const_mul _).congr_deriv ?_
  have hcol : ∀ k : ι, (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ i ∈ Finset.univ.erase k, A s (σ i) i) * A' s (σ k) k)) =
      ∑ a : ι, (A s).adjugate k a * A' s a k := fun k ↦
    Eq.trans (b := ((A s).updateCol k (fun a ↦ A' s a k)).det) (by
      rw [Matrix.det_apply']; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k), Matrix.updateCol_self]
      congr 2; exact Finset.prod_congr rfl fun i hi ↦ by
        simp [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)])
    (by rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]; rfl)
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [hcol]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma inv_fin1_apply (x : ℝ) : (Matrix.of fun (_ _ : Fin 1) ↦ x)⁻¹ 0 0 = x⁻¹ := by
  rw [Matrix.inv_def, show (Matrix.of fun (_ _ : Fin 1) ↦ x).det = x by simp, Ring.inverse_eq_inv',
    Matrix.adjugate_fin_one]; simp

private lemma posDef_fin1 {x : ℝ} (hx : 0 < x) : (Matrix.of fun (_ _ : Fin 1) ↦ x).PosDef := by
  rw [show Matrix.of (fun (_ _ : Fin 1) ↦ x) = Matrix.diagonal fun _ ↦ x by
    ext a b; simp [Subsingleton.elim a b], Matrix.posDef_diagonal_iff]; exact fun _ ↦ hx

/-- Exact determinant trace laws for connection and mixed-branch curvature. -/
theorem chernConnCurv_detMetric {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hpos : IsSlicePosDef r h) (hsm : IsMatrixRadialSmooth r h)
    {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j k : Fin r) :
    chernConnection j (detMetric h) t 0 0 = (chernConnection j h t).trace ∧
      mixedChernCurvature j k (detMetric h) t 0 0 = (mixedChernCurvature j k h t).trace := by
  have hcc := mixedChernCurvature_of_conn_eq (detMetric h)
    (fun x ↦ Matrix.of fun (_ _ : Fin 1) ↦ (chernConnection j h x).trace) j k ht fun x hx ↦ by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    have hjac := hasDerivAt_det_jacobi (fun u ↦ h (Function.update x j u))
      (fun u ↦ matRadialPartial j h (Function.update x j u)) (x j) fun p q ↦ by
        simpa [matRadialPartial_apply, Function.update_eq_self] using
          (diffAt_slice (by norm_num) (hsm p q) hx j).hasDerivAt
    rw [chernConnection, Matrix.mul_apply, Fin.sum_univ_one,
      show detMetric h x = Matrix.of fun (_ _ : Fin 1) ↦ (h x).det from rfl, inv_fin1_apply,
      show matRadialPartial j (detMetric h) x 0 0 = ((h x).adjugate * matRadialPartial j h x).trace
        by simpa [matRadialPartial_apply, detMetric, Function.update_eq_self] using hjac.deriv,
      chernConnection, Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Ring.inverse_eq_inv']; rfl
  refine ⟨congrFun (congrFun hcc.1 0) 0, ?_⟩
  have h2 := congrFun (congrFun hcc.2 0) 0; unfold mixedChernCurvature at h2 ⊢
  have hd : ∀ l, deriv (fun s ↦ (chernConnection j h (Function.update t l s)).trace) (t l) =
      (matRadialPartial l (chernConnection j h) t).trace := fun l ↦
    deriv_fun_sum fun a _ ↦ diff_conn_dir hpos hsm ht j l a a
  by_cases hkj : k = j <;> simp only [hkj, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, matRadialPartial_apply, Matrix.of_apply, chernCurvature, Matrix.trace_add,
    Matrix.trace_smul] at h2 ⊢ <;> rw [h2, hd]

/-- **Determinant Closure of Mumford Good Metrics** (Mumford 1977, Prop. 1.3). -/
theorem IsMumfordGoodMetric.det {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) : IsMumfordGoodMetric r (detMetric h) := by
  rcases hh with ⟨hpos, hsm, hbd, hinv, hconn, hcurv⟩
  have hdet_p : ∀ g : (Fin r → ℝ) → Matrix ι ι ℝ, (∀ a b, IsLogPolyBounded r (fun t ↦ g t a b)) →
      IsLogPolyBounded r (fun t ↦ (g t).det) := fun g hg ↦ by
    simp_rw [Matrix.det_apply']; exact closed_sum (logPoly_const r 0) logPoly_add Finset.univ _
      fun σ _ ↦ logPoly_smul _ (closed_prod (logPoly_const r 1) logPoly_mul Finset.univ _
        fun i _ ↦ hg (σ i) i)
  let hp0 : IsPoincareUniformBounded r 0 := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  exact ⟨fun t ht ↦ posDef_fin1 (hpos t ht).det_pos, fun _ _ ↦ smooth_det hsm,
    fun _ _ ↦ hdet_p h hbd, fun a b ↦ logPoly_congr (fun t _ ↦ by
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, detMetric, inv_fin1_apply,
        ← Ring.inverse_eq_inv', ← Matrix.det_nonsing_inv]) (hdet_p (fun t ↦ (h t)⁻¹) hinv),
    fun j a b ↦ poincareBdd_congr (fun t ht ↦ by
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simp [poincareConnection, (chernConnCurv_detMetric hpos hsm (mem_openPolydisk ht) j j).1,
        Matrix.trace, Matrix.diag, Finset.mul_sum])
      (closed_sum hp0 poincareBdd_add Finset.univ _ fun l _ ↦ hconn j l l),
    fun j k a b ↦ poincareBdd_congr (fun t ht ↦ by
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simp [poincareMixedCurvature, (chernConnCurv_detMetric hpos hsm (mem_openPolydisk ht) j k).2,
        Matrix.trace, Matrix.diag, Finset.mul_sum])
      (closed_sum hp0 poincareBdd_add Finset.univ _ fun l _ ↦ hcurv j k l l)⟩

/-- **Bridge to `GoodHermitianBundle`**: $\Phi_{\det h}(t) = -\log\det(h(t))$ satisfies
`IsPreLogLogHermitianMetric r` with curvature density $\sum_j \mathrm{tr}(\Omega_j(h)(t))$. -/
theorem isPreLogLogHermitianMetric_neg_log_det {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) :
    IsPreLogLogHermitianMetric r (fun t ↦ -Real.log (h t).det) ∧
      (∀ t, IsPolydiskPoint r t → smoothCurvatureDensity (fun x ↦ -Real.log (h x).det) t =
        ∑ j : Fin r, (chernWeilCurvMatrix j h t).trace) := by
  let Φ : (Fin r → ℝ) → ℝ := fun t ↦ -Real.log (h t).det
  rcases hh.det with ⟨hpos1, hsm1, hbd1, hinv1, hconn1, hcurv1⟩
  have hlog_bd : IsPreLogLogBounded r Φ := by
    rcases hbd1 0 0 with ⟨N₁, C₁, _, hb₁⟩; rcases hinv1 0 0 with ⟨N₂, C₂, _, hb₂⟩
    let M := max (max C₁ C₂) 1; let N := max N₁ N₂; have hM1 : 1 ≤ M := le_max_right _ _
    have hup : ∀ {x t} (ht : IsPolydiskPoint r t) {K C}, 0 < x → K ≤ N → C ≤ M →
        x ≤ C * logPolyEnvelope r K t →
        Real.log x ≤ (Real.log M + (N : ℝ) * r) * logLogEnvelope r 1 t :=
      fun {x t} ht {K C} hx hK hCM hle ↦ by
      have h1 := Real.log_le_log hx (hle.trans (mul_le_mul hCM (logPoly_mono hK ht)
        (zero_le_one.trans (one_le_logPoly _ ht)) (zero_le_one.trans hM1)))
      rw [Real.log_mul (zero_lt_one.trans_le hM1).ne'
        (zero_lt_one.trans_le (one_le_logPoly N ht)).ne', logPolyEnvelope,
        Real.log_prod fun j _ ↦ pow_ne_zero _ (logInv_pos_pt ht j).ne'] at h1
      have hle' : ∑ j : Fin r, Real.log ((logInv (t j)) ^ N) ≤
          ∑ _ : Fin r, (N : ℝ) * logLogEnvelope r 1 t := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.log_pow]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        change Real.log (logInv (t j)) ≤ ∏ i : Fin r, (logLogInv (t i)) ^ 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), pow_one]
        exact le_mul_of_one_le_right (zero_le_one.trans (one_le_logLogInv (ht j).1 (ht j).2))
          (Finset.one_le_prod₀ fun i _ ↦ by simpa using one_le_logLogInv (ht i).1 (ht i).2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle'
      linarith [le_mul_of_one_le_right (Real.log_nonneg hM1) (one_le_logLogEnvelope 1 ht)]
    refine ⟨1, Real.log M + (N : ℝ) * r, add_nonneg (Real.log_nonneg hM1) (by positivity),
      fun t ht ↦ ?_⟩
    have hdp := (hh.1 t (mem_openPolydisk ht)).det_pos
    have h1 := hup ht hdp (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))
      (by simpa [detMetric, abs_of_pos hdp] using hb₁ t ht)
    have h2 := hup ht (inv_pos.mpr hdp) (le_max_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _))
      (by simpa [detMetric, inv_fin1_apply, abs_of_pos (inv_pos.mpr hdp)] using hb₂ t ht)
    rw [Real.log_inv] at h2; rw [show |Φ t| = |Real.log (h t).det| from abs_neg _, abs_le]
    exact ⟨by linarith, h1⟩
  have hd1 : ∀ {t}, IsPolydiskPoint r t → ∀ j, ∀ s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      HasDerivAt (fun u ↦ Φ (Function.update t j u))
        (-chernConnection j (detMetric h) (Function.update t j s) 0 0) s := fun {t} ht j s hs ↦ by
    have hu := upd_mem_openPolydisk (mem_openPolydisk ht) j hs
    exact ((show HasDerivAt (fun u ↦ (h (Function.update t j u)).det)
        (matRadialPartial j (detMetric h) (Function.update t j s) 0 0) s by
      simpa [detMetric, matRadialPartial_apply, Function.update_self, Function.update_idem] using
        (diffAt_slice (by norm_num) (hsm1 0 0) hu j).hasDerivAt).log
      (hh.1 _ hu).det_pos.ne').neg.congr_deriv (by
        simp [chernConnection, detMetric, div_eq_inv_mul])
  have hp1 : ∀ {t}, IsPolydiskPoint r t → ∀ j, radialPartial j Φ t =
      -chernConnection j (detMetric h) t 0 0 := fun {t} ht j ↦ by
    change deriv (fun u ↦ Φ (Function.update t j u)) (t j) = _
    simpa [Function.update_eq_self] using (hd1 ht j _ (ht.mem_Ioo_exp_neg_one j)).deriv
  have hlap : ∀ {t}, IsPolydiskPoint r t → ∀ j, radialLaplacian j Φ t =
      -chernCurvature j (detMetric h) t 0 0 := fun {t} ht j ↦ by
    change deriv (fun s ↦ deriv (fun u ↦ Φ (Function.update t j u)) s) (t j) +
      radialPartial j Φ t / t j = _
    rw [hp1 ht j, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one j)] with s hs
        exact (hd1 ht j s hs).deriv), deriv.fun_neg, chernCurvature,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matRadialPartial_apply]; ring
  exact ⟨⟨(hasLelongSlope_zero_iff r _).mpr hlog_bd, fun t ht j ↦
      ⟨fun s hs ↦ (hd1 ht j s hs).differentiableAt,
       ((diff_conn_dir hpos1 hsm1 (mem_openPolydisk ht) j j 0 0).neg).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one j)] with s hs
        exact (hd1 ht j s hs).deriv)⟩,
      fun j ↦ let ⟨_, hC, hb⟩ := hconn1 j 0 0; (isPreLogLogBoundedOfOrder_zero_of_bdd hC fun t ht ↦
        by change |t j * logInv (t j) * radialPartial j Φ t| ≤ _
           simpa [poincareConnection, hp1 ht j, abs_neg] using hb t ht).isPreLogLogBounded,
      fun j ↦ let ⟨_, hC, hb⟩ := hcurv1 j j 0 0; (isPreLogLogBoundedOfOrder_zero_of_bdd hC
        fun t ht ↦ by
          change |(t j) ^ 2 * (logInv (t j)) ^ 2 * radialLaplacian j Φ t| ≤ _
          have h1 := hb t ht
          simp only [poincareMixedCurvature, mixedChernCurvature, ↓reduceIte, Matrix.smul_apply,
            smul_eq_mul] at h1
          rwa [hlap ht j, show (t j) ^ 2 * (logInv (t j)) ^ 2 *
            -chernCurvature j (detMetric h) t 0 0 =
            -(t j * logInv (t j) * (t j * logInv (t j)) * chernCurvature j (detMetric h) t 0 0) by
              ring, abs_neg]).isPreLogLogBounded⟩,
    fun t ht ↦ by
      change (1 / (4 * Real.pi)) * ∑ j, radialLaplacian j Φ t = _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hlap ht j, show chernCurvature j (detMetric h) t 0 0 = (chernCurvature j h t).trace by
          simpa [mixedChernCurvature] using (chernConnCurv_detMetric hh.1 hh.2.1
            (mem_openPolydisk ht) j j).2, chernWeilCurvMatrix, Matrix.trace_smul, smul_eq_mul]
        ring⟩

private lemma openPolydisk_ramifiedPullback (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) {t : Fin r → ℝ}
    (ht : t ∈ openPolydisk r) : ramifiedPullbackCoord d t ∈ openPolydisk r := fun i _ ↦
  let hi := ht i (Set.mem_univ _); ⟨pow_pos hi.1 _, lt_of_le_of_lt (pow_le_of_le_one hi.1.le
    (hi.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))).le (hd i).ne') hi.2⟩

/-- Exact Poincaré invariance of the connection and mixed-branch curvature under ramified
normal-crossing polydisc pullbacks on the open polydisc. -/
theorem poincareConnCurv_pullbackMetric (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hpos : IsSlicePosDef r h) (hsm : IsMatrixRadialSmooth r h)
    {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (i k : Fin r) :
    poincareConnection i (pullbackMetric d h) t =
        poincareConnection i h (ramifiedPullbackCoord d t) ∧
      poincareMixedCurvature i k (pullbackMetric d h) t =
        poincareMixedCurvature i k h (ramifiedPullbackCoord d t) := by
  let u := ramifiedPullbackCoord d; let g := pullbackMetric d h
  have hopen : ∀ {x}, x ∈ openPolydisk r → u x ∈ openPolydisk r :=
    fun hx ↦ openPolydisk_ramifiedPullback d hd hx
  have hupd : ∀ x l s, u (Function.update x l s) = Function.update (u x) l (s ^ (d l)) :=
    fun x l s ↦ by ext m; by_cases hm : m = l <;> simp [u, ramifiedPullbackCoord, hm]
  have hcp : ∀ {f : ℝ → ℝ} {f' : ℝ} {n : ℕ} {s : ℝ}, HasDerivAt f f' (s ^ n) →
      HasDerivAt (fun x : ℝ ↦ f (x ^ n)) (f' * ((n : ℝ) * s ^ (n - 1))) s :=
    fun {f f' n s} hf ↦ hf.comp s (hasDerivAt_pow n s)
  have hpos' : IsSlicePosDef r g := fun _ hx ↦ hpos _ (hopen hx)
  have hsm' : IsMatrixRadialSmooth r g := fun a b ↦ (hsm a b).comp (contDiffOn_pi.mpr fun l ↦
    (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) l).contDiffOn.pow (d l)) fun _ hx ↦ hopen hx
  have hmul_p : ∀ (l : Fin r) (s : ℝ), s * s ^ (d l - 1) = s ^ (d l) := fun l s ↦ by
    cases hdl : d l with | zero => exact False.elim ((hd l).ne' hdl) | succ m => simp [pow_succ']
  have hlog_p : ∀ (l : Fin r) (s : ℝ), logInv (s ^ (d l)) = (d l : ℝ) * logInv s := fun l s ↦ by
    rw [logInv_eq_neg_log, logInv_eq_neg_log, Real.log_pow]; ring
  have hcs : ∀ {x}, x ∈ openPolydisk r → ∀ l,
      chernConnection l g x = ((d l : ℝ) * (x l) ^ (d l - 1)) • chernConnection l h (u x) :=
    fun {x} hx l ↦ by
      rw [chernConnection, show matRadialPartial l g x =
          ((d l : ℝ) * (x l) ^ (d l - 1)) • matRadialPartial l h (u x) by
        ext a b; simp only [matRadialPartial_apply, Matrix.smul_apply, smul_eq_mul, g,
          pullbackMetric]; simp_rw [show ∀ s, ramifiedPullbackCoord d (Function.update x l s) =
            Function.update (u x) l (s ^ (d l)) from hupd x l]
        rw [(hcp (diffAt_slice (by norm_num) (hsm a b) (hopen hx) l).hasDerivAt).deriv]; ring,
        Matrix.mul_smul]; rfl
  refine ⟨?_, ?_⟩
  · rw [poincareConnection, hcs ht i, smul_smul, poincareConnection]; congr 1
    dsimp only [u, ramifiedPullbackCoord]; rw [hlog_p i, ← hmul_p i]; ring
  · have hut := hopen ht; by_cases hki : k = i
    · subst k; ext a b
      have heq_d : t i * chernCurvature i g t a b =
          (d i : ℝ) * (u t i * chernCurvature i h (u t) a b * ((d i : ℝ) * (t i) ^ (d i - 1))) := by
        rw [← (hasDerivAt_mul_chernConnection hpos' hsm' ht i a b).deriv,
          Filter.EventuallyEq.deriv_eq (by
            filter_upwards [isOpen_Ioo.mem_nhds (ht i (Set.mem_univ _))] with s hs
            have h1 := congrFun (congrFun (hcs (upd_mem_openPolydisk ht i hs) i) a) b
            simp only [Matrix.smul_apply, smul_eq_mul, Function.update_self, hupd] at h1
            rw [h1, ← mul_assoc, mul_left_comm s, hmul_p i, mul_assoc])]
        exact ((hcp (hasDerivAt_mul_chernConnection hpos hsm hut i a b)).const_mul (d i : ℝ)).deriv
      simp only [poincareMixedCurvature, mixedChernCurvature, ↓reduceIte, Matrix.smul_apply,
        smul_eq_mul]
      rw [show t i * logInv (t i) * (t i * logInv (t i)) * chernCurvature i g t a b =
        t i * (logInv (t i)) ^ 2 * (t i * chernCurvature i g t a b) by ring, heq_d]
      dsimp only [u, ramifiedPullbackCoord]; rw [hlog_p i, ← hmul_p i]; ring
    · ext a b; simp only [poincareMixedCurvature, mixedChernCurvature, hki, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, matRadialPartial_apply]
      rw [Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds (ht k (Set.mem_univ _))] with s hs
        simpa [Matrix.smul_apply, smul_eq_mul, Function.update_of_ne (Ne.symm hki), hupd] using
          congrFun (congrFun (hcs (upd_mem_openPolydisk ht k hs) i) a) b),
        ((hcp (diff_conn_dir hpos hsm hut i k a b).hasDerivAt).const_mul
          ((d i : ℝ) * (t i) ^ (d i - 1))).deriv]
      dsimp only [u, ramifiedPullbackCoord]; rw [hlog_p i, hlog_p k, ← hmul_p i, ← hmul_p k]; ring

/-- **Pullback Closure of Mumford Good Metrics** (Mumford 1977, Prop. 1.3). -/
theorem IsMumfordGoodMetric.pullback (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    {h : (Fin r → ℝ) → Matrix ι ι ℝ} (hh : IsMumfordGoodMetric r h) :
    IsMumfordGoodMetric r (pullbackMetric d h) := by
  let u := ramifiedPullbackCoord d
  rcases hh with ⟨hpos, hsm, hbd, hinv, hconn, hcurv⟩
  have hpd : ∀ {t}, IsPolydiskPoint r t → IsPolydiskPoint r (u t) := fun ht i ↦
    ⟨pow_pos (ht i).1 (d i), (pow_le_of_le_one (ht i).1.le
      ((ht i).2.trans (polydiskCutoff_lt_half.trans (by norm_num)).le) (hd i).ne').trans (ht i).2⟩
  have hpoly : ∀ {f : (Fin r → ℝ) → ℝ}, IsLogPolyBounded r f →
      IsLogPolyBounded r (fun t ↦ f (u t)) := fun ⟨N, C, hC, hbnd⟩ ↦
    ⟨N, C * ∏ i : Fin r, (d i : ℝ) ^ N, mul_nonneg hC (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (Nat.cast_nonneg _) N), fun t ht ↦ by
      rw [mul_assoc, ← show logPolyEnvelope r N (u t) =
          (∏ i : Fin r, (d i : ℝ) ^ N) * logPolyEnvelope r N t by
        simp only [logPolyEnvelope, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [show u t i = (t i) ^ (d i) from rfl, logInv_eq_neg_log, logInv_eq_neg_log,
            Real.log_pow, show -((d i : ℝ) * Real.log (t i)) = (d i : ℝ) * -Real.log (t i) by ring,
            mul_pow]]
      exact hbnd _ (hpd ht)⟩
  exact ⟨fun _ ht ↦ hpos _ (openPolydisk_ramifiedPullback d hd ht),
    fun a b ↦ (hsm a b).comp (contDiffOn_pi.mpr fun i ↦
      (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) i).contDiffOn.pow (d i))
      fun _ ht ↦ openPolydisk_ramifiedPullback d hd ht,
    fun a b ↦ hpoly (hbd a b), fun a b ↦ hpoly (hinv a b),
    fun i a b ↦ let ⟨C, hC, hb⟩ := hconn i a b; ⟨C, hC, fun t ht ↦ by
      simpa [(poincareConnCurv_pullbackMetric d hd hpos hsm (mem_openPolydisk ht) i i).1] using
        hb _ (hpd ht)⟩,
    fun i k a b ↦ let ⟨C, hC, hb⟩ := hcurv i k a b; ⟨C, hC, fun t ht ↦ by
      simpa [(poincareConnCurv_pullbackMetric d hd hpos hsm (mem_openPolydisk ht) i k).2] using
        hb _ (hpd ht)⟩⟩

end MetricClosures

end PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordMatrixMetric
