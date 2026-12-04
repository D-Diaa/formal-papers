module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries

/-!
# Incomplete Orthogonalization Method and Saad–Sidje Augmented-Hessenberg $\varphi$-Evaluations

Reusable Krylov infrastructure for the incomplete orthogonalization method `IOM(q)` and
Saad–Sidje augmented-Hessenberg simultaneous $\varphi_p$-evaluations inside `namespace Matrix`:
orthogonality-free Arnoldi relations (`IsArnoldiRelation`), banded upper-Hessenberg matrices
(`IsBandedUpperHessenberg`, equivalent to `IsTridiagonal` at $q = 2$), local-$q$ `IOM(q)`
decompositions (`IsIOMDecomp`), inner-product complexity (`fullArnoldiInnerProdCount`,
`iomInnerProdCount`), orthogonality-free Krylov polynomial and happy-breakdown
$\varphi_k$-exactness, the $(m + p + 1) \times (m + p + 1)$ Saad–Sidje augmented Hessenberg matrix
with exact block powers and simultaneous $\varphi$-extraction, rank-one corrected Krylov
$\varphi_p$-approximations (`krylovPhiApprox`, `krylovPhiCorrectedApprox`, `krylovPhiErrorEst`)
with the exact $\varphi_{p+1} \to \varphi_p$ lifting identity, and nontrivial `Fin 3` witnesses.

## Main declarations

- `Matrix.IsArnoldiRelation`, `Matrix.IsArnoldiDecomp.isArnoldiRelation`,
  `Matrix.IsArnoldiRelation.mul_eq_of_eq_zero`, `Matrix.IsArnoldiRelation.aeval_mul_of_eq_zero`,
  `Matrix.IsArnoldiRelation.pow_mulVec_single_zero`,
  `Matrix.IsArnoldiRelation.aeval_mulVec_single_zero`,
  `Matrix.IsArnoldiRelation.phiSeries_mul_of_eq_zero`,
  `Matrix.IsArnoldiRelation.phiSeries_mulVec_of_eq_zero`.
- `Matrix.IsBandedUpperHessenberg`, `Matrix.isBandedUpperHessenberg_two_iff_tridiagonal`,
  `Matrix.IsIOMDecomp`, `Matrix.isIOMDecomp_iff_isArnoldiDecomp_of_le`,
  `Matrix.fullArnoldiInnerProdCount`, `Matrix.iomInnerProdCount`,
  `Matrix.iomInnerProdCount_two`, `Matrix.iomInnerProdCount_two_lt_full`.
- `Matrix.saadSidjeMatrix`, `Matrix.saadSidjeMatrix_pow`,
  `Matrix.exp_smul_saadSidjeMatrix_toBlocks₁₁`, `Matrix.exp_smul_saadSidjeMatrix_col_inr`,
  `Matrix.exp_smul_saadSidjeMatrix_simultaneous_phi`.
- `Matrix.krylovPhiApprox`, `Matrix.krylovPhiCorrectedApprox`, `Matrix.krylovPhiErrorEst`,
  `Matrix.norm_krylovPhiCorrectedApprox_sub_krylovPhiApprox`,
  `Matrix.euclideanNorm_krylovPhiCorrectedApprox_sub_krylovPhiApprox`,
  `Matrix.IsArnoldiRelation.krylovPhiApprox_lifting_eq_corrected`,
  `Matrix.IsArnoldiRelation.krylovPhiCorrectedApprox_eq_exact_of_eq_zero`.
- `Matrix.exists_isBandedUpperHessenberg_and_not_fin_three`,
  `Matrix.exists_isIOMDecomp_two_not_arnoldi_and_not_iom_fin_three`,
  `Matrix.exists_saadSidjeMatrix_and_krylovPhiCorrected_nontrivial_fin_three`.
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Orthogonality-Free Arnoldi Relations and Krylov Exactness -/

section ArnoldiRelation
variable {I R : Type*} [Fintype I]

/-- A relaxed (orthogonality-free) $m$-step Arnoldi relation
$A V = V H + h_{\mathrm{sub}} v_{\mathrm{next}} e_{m-1}^\top$ with upper-Hessenberg $H$. -/
def IsArnoldiRelation [Semiring R] (A : Matrix I I R) {m : ℕ} (V : Matrix I (Fin m) R)
    (H : Matrix (Fin m) (Fin m) R) (h_sub : R) (v_next : I → R) : Prop :=
  H.IsUpperHessenberg ∧
    A * V = V * H + Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then h_sub * v_next i else 0

/-- Definitional expansion of `Matrix.IsArnoldiRelation`. -/
theorem isArnoldiRelation_def [Semiring R] (A : Matrix I I R) {m : ℕ} (V : Matrix I (Fin m) R)
    (H : Matrix (Fin m) (Fin m) R) (h_sub : R) (v_next : I → R) :
    A.IsArnoldiRelation V H h_sub v_next ↔
      H.IsUpperHessenberg ∧
        A * V = V * H + Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_sub * v_next i else 0 := Iff.rfl

@[simp, grind =] theorem isArnoldiRelation_iff [Semiring R] {A : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin m) R} {H : Matrix (Fin m) (Fin m) R} {h_sub : R} {v_next : I → R} :
    A.IsArnoldiRelation V H h_sub v_next ↔
      H.IsUpperHessenberg ∧
        A * V = V * H + Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_sub * v_next i else 0 := Iff.rfl

/-- Every full $m$-step Arnoldi decomposition satisfies `Matrix.IsArnoldiRelation`. -/
theorem IsArnoldiDecomp.isArnoldiRelation {𝕜 : Type*} [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} {m : ℕ} {Q : Matrix I (Fin m) 𝕜} {H : Matrix (Fin m) (Fin m) 𝕜}
    {h_sub : 𝕜} {q_next : EuclideanSpace 𝕜 I} (h : A.IsArnoldiDecomp Q H h_sub q_next) :
    A.IsArnoldiRelation Q H h_sub q_next.ofLp := by
  rcases isArnoldiDecomp_iff.mp h with ⟨-, -, -, hH, hAQ⟩; exact ⟨hH, hAQ⟩

/-- Happy-breakdown invariance without orthogonality: if $h_{\mathrm{sub}} = 0$,
then $A V = V H$. -/
theorem IsArnoldiRelation.mul_eq_of_eq_zero [Semiring R] {A : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin m) R} {H : Matrix (Fin m) (Fin m) R} {h_sub : R} {v_next : I → R}
    (h : A.IsArnoldiRelation V H h_sub v_next) (hh : h_sub = 0) : A * V = V * H := by
  rw [h.2, hh, show (Matrix.of fun i (j : Fin m) ↦
    if (j : ℕ) + 1 = m then (0 : R) * v_next i else 0) = 0 by ext; simp, add_zero]

/-- Power intertwining under happy breakdown: if $h_{\mathrm{sub}} = 0$, then
$A^k V = V H^k$ for every $k \in \mathbb{N}$. -/
theorem IsArnoldiRelation.pow_mul_of_eq_zero [DecidableEq I] [Semiring R] {A : Matrix I I R}
    {m : ℕ} {V : Matrix I (Fin m) R} {H : Matrix (Fin m) (Fin m) R} {h_sub : R} {v_next : I → R}
    (h : A.IsArnoldiRelation V H h_sub v_next) (hh : h_sub = 0) (k : ℕ) :
    A ^ k * V = V * H ^ k := by
  have hAV := h.mul_eq_of_eq_zero hh
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAV, Matrix.mul_assoc, ← pow_succ']

/-- Polynomial intertwining under happy breakdown without orthogonality: if $h_{\mathrm{sub}} = 0$,
then $p(A) V = V p(H)$ for every polynomial $p \in R[X]$. -/
theorem IsArnoldiRelation.aeval_mul_of_eq_zero [DecidableEq I] [CommSemiring R] {A : Matrix I I R}
    {m : ℕ} {V : Matrix I (Fin m) R} {H : Matrix (Fin m) (Fin m) R} {h_sub : R} {v_next : I → R}
    (h : A.IsArnoldiRelation V H h_sub v_next) (hh : h_sub = 0) (p : R[X]) :
    aeval A p * V = V * aeval H p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      Matrix.smul_mul, Matrix.mul_smul, h.pow_mul_of_eq_zero hh n]

private lemma isUpperHessenberg_pow_single_zero_eq_zero_semiring [Semiring R] {m : ℕ} [NeZero m]
    {H : Matrix (Fin m) (Fin m) R} (hH : H.IsUpperHessenberg) :
    ∀ j : ℕ, ∀ r : Fin m, j < (r : ℕ) → ((H ^ j) *ᵥ Pi.single 0 1) r = 0
  | 0, r, hr => by rw [pow_zero, one_mulVec, Pi.single_eq_of_ne (fun h ↦ by simp [h] at hr)]
  | j + 1, r, hr => by
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsr : (s : ℕ) + 1 < (r : ℕ)
    · rw [isUpperHessenberg_fin_iff.mp hH r s hsr, zero_mul]
    · rw [isUpperHessenberg_pow_single_zero_eq_zero_semiring hH j s (by omega), mul_zero]

/-- Monomial Krylov exactness without global orthogonality: for any $m$-step Arnoldi relation
($m \ge 1$) and every $j < m$, $A^j (V e_0) = V (H^j e_0)$. -/
theorem IsArnoldiRelation.pow_mulVec_single_zero [DecidableEq I] [Semiring R] {A : Matrix I I R}
    {m : ℕ} [NeZero m] {V : Matrix I (Fin m) R} {H : Matrix (Fin m) (Fin m) R} {h_sub : R}
    {v_next : I → R} (h : A.IsArnoldiRelation V H h_sub v_next) {j : ℕ} (hj : j < m) :
    (A ^ j) *ᵥ (V *ᵥ Pi.single 0 1) = V *ᵥ ((H ^ j) *ᵥ Pi.single 0 1) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, one_mulVec, one_mulVec]
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (Nat.lt_of_succ_lt hj), mulVec_mulVec, h.2, add_mulVec,
      pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    let w : Fin m → R := (H ^ j) *ᵥ Pi.single 0 1
    suffices (Matrix.of fun i (s : Fin m) ↦
        if (s : ℕ) + 1 = m then h_sub * v_next i else 0) *ᵥ w = 0 by rw [this, add_zero]
    ext i; simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_; split_ifs with hs
    · rw [show w s = 0 from isUpperHessenberg_pow_single_zero_eq_zero_semiring h.1 j s (by omega),
        mul_zero]
    · exact zero_mul _

/-- Polynomial Krylov exactness without global orthogonality: for any $m$-step Arnoldi relation
($m \ge 1$) and every $p \in R[X]$ with $\deg(p) < m$, $p(A)(V e_0) = V (p(H) e_0)$. -/
theorem IsArnoldiRelation.aeval_mulVec_single_zero [DecidableEq I] [CommSemiring R]
    {A : Matrix I I R} {m : ℕ} [NeZero m] {V : Matrix I (Fin m) R} {H : Matrix (Fin m) (Fin m) R}
    {h_sub : R} {v_next : I → R} (h : A.IsArnoldiRelation V H h_sub v_next)
    {p : R[X]} (hp : p ∈ Polynomial.degreeLT R m) :
    (aeval A p) *ᵥ (V *ᵥ Pi.single 0 1) = V *ᵥ ((aeval H p) *ᵥ Pi.single 0 1) := by
  rw [p.as_sum_support_C_mul_X_pow]; simp only [map_sum, sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m := WithBot.coe_lt_coe.mp
    ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans_lt
      (Polynomial.mem_degreeLT.mp hp))
  simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_mulVec, mulVec_smul, h.pow_mulVec_single_zero hj_lt]

/-- Matrix $\varphi_k$-function intertwining under happy breakdown: over $\mathbb{R}$, when
$h_{\mathrm{sub}} = 0$, $\varphi_k(\tau A) V = V \varphi_k(\tau H)$ for all $k \in \mathbb{N}$
and $\tau \in \mathbb{R}$. -/
theorem IsArnoldiRelation.phiSeries_mul_of_eq_zero [DecidableEq I] {A : Matrix I I ℝ} {m : ℕ}
    {V : Matrix I (Fin m) ℝ} {H : Matrix (Fin m) (Fin m) ℝ} {h_sub : ℝ} {v_next : I → ℝ}
    (h : A.IsArnoldiRelation V H h_sub v_next) (hh : h_sub = 0) (k : ℕ) (τ : ℝ) :
    NumericalAnalysis.phiSeries k (τ • A) * V = V * NumericalAnalysis.phiSeries k (τ • H) := by
  let fL : Matrix I I ℝ →+ Matrix I (Fin m) ℝ :=
    { toFun := fun M ↦ M * V, map_zero' := Matrix.zero_mul V,
      map_add' := fun M N ↦ Matrix.add_mul M N V }
  let fR : Matrix (Fin m) (Fin m) ℝ →+ Matrix I (Fin m) ℝ :=
    { toFun := fun M ↦ V * M, map_zero' := Matrix.mul_zero V,
      map_add' := fun M N ↦ Matrix.mul_add V M N }
  have hfL : Continuous fL := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun M : Matrix I I ℝ ↦ ∑ l : I, M i l * V l j
    exact continuous_finsetSum _ fun l _ ↦ (continuous_id.matrix_elem i l).mul continuous_const
  have hfR : Continuous fR := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ ∑ l : Fin m, V i l * M l j
    exact continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_id.matrix_elem l j)
  have hsL := (NumericalAnalysis.hasSum_matrix_phiSeries k (τ • A)).map fL hfL
  have hsR := (NumericalAnalysis.hasSum_matrix_phiSeries k (τ • H)).map fR hfR
  refine hsL.unique (by convert hsR using 1; funext n; simp only [Function.comp_apply, fL, fR,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.smul_mul, Matrix.mul_smul, smul_pow,
    h.pow_mul_of_eq_zero hh n])

/-- Exact Krylov $\varphi_k$-action under happy breakdown without orthogonality: over $\mathbb{R}$,
when $h_{\mathrm{sub}} = 0$, $\varphi_k(\tau A)(V e_0) = V (\varphi_k(\tau H) e_0)$ for all
$k \in \mathbb{N}$ and $\tau \in \mathbb{R}$. -/
theorem IsArnoldiRelation.phiSeries_mulVec_of_eq_zero [DecidableEq I] {A : Matrix I I ℝ} {m : ℕ}
    [NeZero m] {V : Matrix I (Fin m) ℝ} {H : Matrix (Fin m) (Fin m) ℝ} {h_sub : ℝ}
    {v_next : I → ℝ} (h : A.IsArnoldiRelation V H h_sub v_next) (hh : h_sub = 0) (k : ℕ)
    (τ : ℝ) :
    NumericalAnalysis.phiSeries k (τ • A) *ᵥ (V *ᵥ Pi.single 0 1) =
      V *ᵥ (NumericalAnalysis.phiSeries k (τ • H) *ᵥ Pi.single 0 1) := by
  rw [mulVec_mulVec, h.phiSeries_mul_of_eq_zero hh k τ, ← mulVec_mulVec]
end ArnoldiRelation

/-! ### 2. Banded Upper-Hessenberg Matrices, `IOM(q)` Decompositions, and Inner-Product Counts -/

section BandedHessenberg
variable {R : Type*} [Zero R]

/-- A square matrix $H \in M_{m \times m}(R)$ is *$q$-banded upper Hessenberg* if it is upper
Hessenberg ($H_{i, j} = 0$ for $j + 1 < i$) and vanishes on superdiagonals at distance $\ge q$
($H_{i, j} = 0$ for $i + q \le j$). -/
def IsBandedUpperHessenberg {m : ℕ} (q : ℕ) (H : Matrix (Fin m) (Fin m) R) : Prop :=
  H.IsUpperHessenberg ∧ ∀ i j : Fin m, (i : ℕ) + q ≤ (j : ℕ) → H i j = 0

/-- Definitional expansion of `Matrix.IsBandedUpperHessenberg`. -/
theorem isBandedUpperHessenberg_def {m : ℕ} (q : ℕ) (H : Matrix (Fin m) (Fin m) R) :
    H.IsBandedUpperHessenberg q ↔
      H.IsUpperHessenberg ∧ ∀ i j : Fin m, (i : ℕ) + q ≤ (j : ℕ) → H i j = 0 := Iff.rfl

@[simp, grind =] theorem isBandedUpperHessenberg_iff {m q : ℕ} {H : Matrix (Fin m) (Fin m) R} :
    H.IsBandedUpperHessenberg q ↔
      H.IsUpperHessenberg ∧ ∀ i j : Fin m, (i : ℕ) + q ≤ (j : ℕ) → H i j = 0 := Iff.rfl

theorem isBandedUpperHessenberg_zero {m : ℕ} (q : ℕ) :
    (0 : Matrix (Fin m) (Fin m) R).IsBandedUpperHessenberg q :=
  ⟨isUpperHessenberg_fin_iff.mpr fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Monotonicity of $q$-banded upper-Hessenberg structure in the bandwidth $q$. -/
theorem IsBandedUpperHessenberg.mono {m q₁ q₂ : ℕ} {H : Matrix (Fin m) (Fin m) R}
    (hH : H.IsBandedUpperHessenberg q₁) (hq : q₁ ≤ q₂) : H.IsBandedUpperHessenberg q₂ :=
  ⟨hH.1, fun i j hij ↦ hH.2 i j (by omega)⟩

/-- A square matrix is $2$-banded upper Hessenberg if and only if it is tridiagonal. -/
theorem isBandedUpperHessenberg_two_iff_tridiagonal {m : ℕ} {H : Matrix (Fin m) (Fin m) R} :
    H.IsBandedUpperHessenberg 2 ↔ H.IsTridiagonal := by
  rw [isBandedUpperHessenberg_iff, isUpperHessenberg_fin_iff, isTridiagonal_iff]
  exact ⟨fun ⟨hH, hB⟩ i j hij ↦ hij.elim (fun h1 ↦ hB i j (by omega)) (hH i j),
    fun hT ↦ ⟨fun i j hij ↦ hT i j (Or.inr hij), fun i j hij ↦ hT i j (Or.inl (by omega))⟩⟩

/-- When $m \le q$, $q$-banded upper Hessenberg coincides with upper Hessenberg. -/
theorem isBandedUpperHessenberg_iff_of_le {m q : ℕ} (hq : m ≤ q) {H : Matrix (Fin m) (Fin m) R} :
    H.IsBandedUpperHessenberg q ↔ H.IsUpperHessenberg := by
  rw [isBandedUpperHessenberg_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i j hij ↦ absurd hij (by omega)⟩⟩
end BandedHessenberg

section IOMDecomp
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- An $m$-step incomplete orthogonalization decomposition `IOM(q)`: a relaxed Arnoldi relation
with $q$-banded upper-Hessenberg matrix $H$, unit-norm columns of $V$, local $q$-step
orthogonality among basis columns ($0 < |i - j| \le q \implies (V^* V)_{i, j} = 0$) and between
$v_{\mathrm{next}}$ and the trailing $q$ columns ($m \le i + q$), and unit or zero
$v_{\mathrm{next}}$. -/
def IsIOMDecomp (A : Matrix I I 𝕜) {m : ℕ} (q : ℕ) (V : Matrix I (Fin m) 𝕜)
    (H : Matrix (Fin m) (Fin m) 𝕜) (h_sub : 𝕜) (v_next : EuclideanSpace 𝕜 I) : Prop :=
  A.IsArnoldiRelation V H h_sub v_next.ofLp ∧ H.IsBandedUpperHessenberg q ∧
    (∀ j : Fin m, (Vᴴ * V) j j = 1) ∧
    (∀ i j : Fin m, i ≠ j → (i : ℕ) ≤ (j : ℕ) + q → (j : ℕ) ≤ (i : ℕ) + q → (Vᴴ * V) i j = 0) ∧
    (∀ i : Fin m, m ≤ (i : ℕ) + q → (Vᴴ.toEuclideanLin v_next) i = 0) ∧
    (‖v_next‖ = 0 ∨ ‖v_next‖ = 1)

/-- Definitional expansion of `Matrix.IsIOMDecomp`. -/
theorem isIOMDecomp_def (A : Matrix I I 𝕜) {m : ℕ} (q : ℕ) (V : Matrix I (Fin m) 𝕜)
    (H : Matrix (Fin m) (Fin m) 𝕜) (h_sub : 𝕜) (v_next : EuclideanSpace 𝕜 I) :
    A.IsIOMDecomp q V H h_sub v_next ↔
      A.IsArnoldiRelation V H h_sub v_next.ofLp ∧ H.IsBandedUpperHessenberg q ∧
        (∀ j : Fin m, (Vᴴ * V) j j = 1) ∧
        (∀ i j : Fin m, i ≠ j → (i : ℕ) ≤ (j : ℕ) + q → (j : ℕ) ≤ (i : ℕ) + q →
          (Vᴴ * V) i j = 0) ∧
        (∀ i : Fin m, m ≤ (i : ℕ) + q → (Vᴴ.toEuclideanLin v_next) i = 0) ∧
        (‖v_next‖ = 0 ∨ ‖v_next‖ = 1) := Iff.rfl

@[simp, grind =] theorem isIOMDecomp_iff {A : Matrix I I 𝕜} {m q : ℕ} {V : Matrix I (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {h_sub : 𝕜} {v_next : EuclideanSpace 𝕜 I} :
    A.IsIOMDecomp q V H h_sub v_next ↔
      A.IsArnoldiRelation V H h_sub v_next.ofLp ∧ H.IsBandedUpperHessenberg q ∧
        (∀ j : Fin m, (Vᴴ * V) j j = 1) ∧
        (∀ i j : Fin m, i ≠ j → (i : ℕ) ≤ (j : ℕ) + q → (j : ℕ) ≤ (i : ℕ) + q →
          (Vᴴ * V) i j = 0) ∧
        (∀ i : Fin m, m ≤ (i : ℕ) + q → (Vᴴ.toEuclideanLin v_next) i = 0) ∧
        (‖v_next‖ = 0 ∨ ‖v_next‖ = 1) := Iff.rfl

/-- Every `IOM(q)` decomposition satisfies the relaxed Arnoldi relation. -/
theorem IsIOMDecomp.isArnoldiRelation {A : Matrix I I 𝕜} {m q : ℕ} {V : Matrix I (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {h_sub : 𝕜} {v_next : EuclideanSpace 𝕜 I}
    (h : A.IsIOMDecomp q V H h_sub v_next) : A.IsArnoldiRelation V H h_sub v_next.ofLp := h.1

/-- In `IOM(2)`, the projected matrix $H$ is tridiagonal. -/
theorem IsIOMDecomp.isTridiagonal_of_two {A : Matrix I I 𝕜} {m : ℕ} {V : Matrix I (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {h_sub : 𝕜} {v_next : EuclideanSpace 𝕜 I}
    (h : A.IsIOMDecomp 2 V H h_sub v_next) : H.IsTridiagonal :=
  isBandedUpperHessenberg_two_iff_tridiagonal.mp h.2.1

/-- When $m \le q$, `IOM(q)` is equivalent to a full $m$-step Arnoldi decomposition. -/
theorem isIOMDecomp_iff_isArnoldiDecomp_of_le {A : Matrix I I 𝕜} {m q : ℕ} (hq : m ≤ q)
    {V : Matrix I (Fin m) 𝕜} {H : Matrix (Fin m) (Fin m) 𝕜} {h_sub : 𝕜}
    {v_next : EuclideanSpace 𝕜 I} :
    A.IsIOMDecomp q V H h_sub v_next ↔ A.IsArnoldiDecomp V H h_sub v_next := by
  rw [isIOMDecomp_iff, isArnoldiDecomp_iff, isArnoldiRelation_iff,
    isBandedUpperHessenberg_iff_of_le hq]
  constructor
  · rintro ⟨⟨hH, hAV⟩, -, hdiag, hoff, hnext, hnorm⟩
    refine ⟨?_, ?_, hnorm, hH, hAV⟩
    · ext i j; by_cases hij : i = j
      · subst hij; simp [hdiag i]
      · simp [Matrix.one_apply_ne hij, hoff i j hij (by omega) (by omega)]
    · apply WithLp.ofLp_injective 2; ext i; exact hnext i (by omega)
  · rintro ⟨hV, hnext, hnorm, hH, hAV⟩
    refine ⟨⟨hH, hAV⟩, hH, fun j ↦ by simpa using congr_fun (congr_fun hV j) j,
      fun i j hij _ _ ↦ by simpa [Matrix.one_apply_ne hij] using congr_fun (congr_fun hV i) j,
      fun i _ ↦ congr_fun (congr_arg (WithLp.ofLp (p := 2)) hnext) i, hnorm⟩
end IOMDecomp

section InnerProdComplexity
/-- Number of inner products performed during $m$ steps of full Arnoldi orthogonalization:
$\sum_{j=0}^{m-1} (j + 1) = m(m + 1)/2$. -/
def fullArnoldiInnerProdCount (m : ℕ) : ℕ := m * (m + 1) / 2

/-- Definitional expansion of `Matrix.fullArnoldiInnerProdCount`. -/
theorem fullArnoldiInnerProdCount_def (m : ℕ) :
    fullArnoldiInnerProdCount m = m * (m + 1) / 2 := rfl

@[simp, grind =] theorem fullArnoldiInnerProdCount_zero : fullArnoldiInnerProdCount 0 = 0 := rfl

/-- Step recurrence for `Matrix.fullArnoldiInnerProdCount`. -/
theorem fullArnoldiInnerProdCount_succ (m : ℕ) :
    fullArnoldiInnerProdCount (m + 1) = fullArnoldiInnerProdCount m + (m + 1) := by
  unfold fullArnoldiInnerProdCount
  rw [show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Number of inner products performed during $m$ steps of `IOM(q)`:
$\sum_{j=0}^{m-1} \min(q, j + 1)$. -/
def iomInnerProdCount (q m : ℕ) : ℕ := ∑ j ∈ Finset.range m, min q (j + 1)

/-- Definitional expansion of `Matrix.iomInnerProdCount`. -/
theorem iomInnerProdCount_def (q m : ℕ) :
    iomInnerProdCount q m = ∑ j ∈ Finset.range m, min q (j + 1) := rfl

@[simp, grind =] theorem iomInnerProdCount_zero (q : ℕ) : iomInnerProdCount q 0 = 0 := by
  simp [iomInnerProdCount_def]

@[simp, grind =] theorem iomInnerProdCount_zero_left (m : ℕ) : iomInnerProdCount 0 m = 0 := by
  simp [iomInnerProdCount_def]

/-- Step recurrence for `Matrix.iomInnerProdCount`. -/
theorem iomInnerProdCount_succ (q m : ℕ) :
    iomInnerProdCount q (m + 1) = iomInnerProdCount q m + min q (m + 1) := by
  rw [iomInnerProdCount_def, iomInnerProdCount_def, Finset.sum_range_succ]

/-- `IOM(q)` never uses more inner products than full Arnoldi. -/
theorem iomInnerProdCount_le_full (q m : ℕ) :
    iomInnerProdCount q m ≤ fullArnoldiInnerProdCount m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iomInnerProdCount_succ, fullArnoldiInnerProdCount_succ]
    exact Nat.add_le_add ih (Nat.min_le_right q (m + 1))

/-- When $m \le q$, `IOM(q)` performs the exact same number of inner products as full Arnoldi. -/
theorem iomInnerProdCount_eq_full_of_le {q m : ℕ} (hq : m ≤ q) :
    iomInnerProdCount q m = fullArnoldiInnerProdCount m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iomInnerProdCount_succ, fullArnoldiInnerProdCount_succ, ih (Nat.le_of_succ_le hq),
      Nat.min_eq_right hq]

/-- Closed-form inner-product count for `IOM(2)`: for $m \ge 1$,
`iomInnerProdCount 2 m = 2 * m - 1`. -/
theorem iomInnerProdCount_two {m : ℕ} (hm : 1 ≤ m) : iomInnerProdCount 2 m = 2 * m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp [iomInnerProdCount_def]
  | succ m hm ih =>
    rw [iomInnerProdCount_succ, ih, Nat.min_eq_left (by omega : 2 ≤ m + 1)]; omega

/-- Strict complexity reduction of `IOM(2)` over full Arnoldi for every Krylov dimension $m \ge 3$:
$2m - 1 < m(m + 1)/2$. -/
theorem iomInnerProdCount_two_lt_full {m : ℕ} (hm : 3 ≤ m) :
    iomInnerProdCount 2 m < fullArnoldiInnerProdCount m := by
  rw [iomInnerProdCount_two (by omega), fullArnoldiInnerProdCount_def]
  have hmul : 4 * m ≤ m * (m + 1) := by nlinarith
  omega
end InnerProdComplexity

/-! ### 3. Saad–Sidje Augmented Hessenberg Matrix and Simultaneous $\varphi$-Extraction -/

section SaadSidjeAlgebra
variable {R : Type*} [Semiring R]

/-- The Saad–Sidje $(m + p + 1) \times (m + p + 1)$ augmented Hessenberg matrix
$\widehat{H}_{m, p} = \begin{pmatrix} H & e_0 e_0^\top \\ 0 & J_{p+1} \end{pmatrix}$
indexed by `Fin m ⊕ Fin (p + 1)`. -/
def saadSidjeMatrix {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R) (p : ℕ) :
    Matrix (Fin m ⊕ Fin (p + 1)) (Fin m ⊕ Fin (p + 1)) R :=
  Matrix.fromBlocks H
    (Matrix.of fun (r : Fin m) (c : Fin (p + 1)) ↦ if r = 0 ∧ c = 0 then 1 else 0) 0
    (Matrix.of fun (i j : Fin (p + 1)) ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0)

/-- Definitional expansion of `Matrix.saadSidjeMatrix`. -/
theorem saadSidjeMatrix_def {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R) (p : ℕ) :
    saadSidjeMatrix H p =
      Matrix.fromBlocks H
        (Matrix.of fun (r : Fin m) (c : Fin (p + 1)) ↦ if r = 0 ∧ c = 0 then 1 else 0) 0
        (Matrix.of fun (i j : Fin (p + 1)) ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) := rfl

@[simp, grind =] theorem saadSidjeMatrix_inl_inl {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R)
    (p : ℕ) (r s : Fin m) : saadSidjeMatrix H p (Sum.inl r) (Sum.inl s) = H r s := rfl

@[simp, grind =] theorem saadSidjeMatrix_inl_inr {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R)
    (p : ℕ) (r : Fin m) (c : Fin (p + 1)) :
    saadSidjeMatrix H p (Sum.inl r) (Sum.inr c) = if r = 0 ∧ c = 0 then 1 else 0 := rfl

@[simp, grind =] theorem saadSidjeMatrix_inr_inl {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R)
    (p : ℕ) (i : Fin (p + 1)) (s : Fin m) :
    saadSidjeMatrix H p (Sum.inr i) (Sum.inl s) = 0 := rfl

@[simp, grind =] theorem saadSidjeMatrix_inr_inr {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R)
    (p : ℕ) (i j : Fin (p + 1)) :
    saadSidjeMatrix H p (Sum.inr i) (Sum.inr j) = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

private lemma upperShift_pow_apply (p k : ℕ) (i j : Fin (p + 1)) :
    ((Matrix.of fun (a b : Fin (p + 1)) ↦ if (a : ℕ) + 1 = (b : ℕ) then (1 : R) else 0) ^ k) i j =
      if (i : ℕ) + k = (j : ℕ) then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); simp [hij, hne]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hlt : (i : ℕ) + 1 < p + 1
    · let i' : Fin (p + 1) := ⟨(i : ℕ) + 1, hlt⟩
      rw [Finset.sum_eq_single i']
      · simp only [Matrix.of_apply, i', ite_true, one_mul, ih]
        by_cases h : (i : ℕ) + (k + 1) = (j : ℕ)
        · have h' : (i : ℕ) + 1 + k = (j : ℕ) := by omega
          simp [h, h']
        · have h' : (i : ℕ) + 1 + k ≠ (j : ℕ) := by omega
          simp [h, h']
      · intro l _ hl; have hne : (i : ℕ) + 1 ≠ (l : ℕ) := fun h ↦ hl (Fin.ext h.symm); simp [hne]
      · intro hi'; exact absurd (Finset.mem_univ i') hi'
    · rw [ite_eq_right (by omega : (i : ℕ) + (k + 1) ≠ (j : ℕ))]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne' : (i : ℕ) + 1 ≠ (l : ℕ) := by omega
      simp [hne']

/-- Exact block power formula for the Saad–Sidje augmented Hessenberg matrix: for every
$k \in \mathbb{N}$, all four blocks of $\widehat{H}_{m, p}^k$ are given explicitly by $H^k$
(top-left), $0$ (bottom-left), the $k$-step upper shift $J_{p+1}^k$ (bottom-right), and
$(B_k)_{r, c} = (H^{k - (c + 1)} e_0)_r$ for $c + 1 \le k$ (and $0$ otherwise) in the top-right. -/
theorem saadSidjeMatrix_pow {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R) (p k : ℕ) :
    (saadSidjeMatrix H p) ^ k =
      Matrix.fromBlocks (H ^ k)
        (Matrix.of fun (r : Fin m) (c : Fin (p + 1)) ↦
          if (c : ℕ) + 1 ≤ k then ((H ^ (k - ((c : ℕ) + 1))) *ᵥ Pi.single 0 1) r else 0) 0
        (Matrix.of fun (i j : Fin (p + 1)) ↦ if (i : ℕ) + k = (j : ℕ) then 1 else 0) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]; ext a b; rcases a with r | i <;> rcases b with s | j
    · simp [Matrix.one_apply]
    · simp
    · simp
    · simp only [Matrix.one_apply, Sum.inr.injEq, fromBlocks_apply₂₂, Matrix.of_apply, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); simp [hij, hne]
  | succ k ih =>
    rw [pow_succ', ih, saadSidjeMatrix_def, fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_zero, add_zero, ← pow_succ']
    · ext r c; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
      have h1 : (∑ x : Fin m, H r x *
            if (c : ℕ) + 1 ≤ k then ((H ^ (k - ((c : ℕ) + 1))) *ᵥ Pi.single 0 1) x else 0) =
          if (c : ℕ) + 1 ≤ k then
            ((H ^ (k + 1 - ((c : ℕ) + 1))) *ᵥ Pi.single 0 1) r else 0 := by
        split_ifs with hck
        · rw [show k + 1 - ((c : ℕ) + 1) = (k - ((c : ℕ) + 1)) + 1 by omega, pow_succ',
            ← mulVec_mulVec]; rfl
        · simp
      have h2 : (∑ x : Fin (p + 1), (if r = 0 ∧ x = 0 then (1 : R) else 0) *
            if (x : ℕ) + k = (c : ℕ) then 1 else 0) =
          if k = (c : ℕ) then ((H ^ 0) *ᵥ Pi.single 0 1) r else 0 := by
        rw [Finset.sum_eq_single (0 : Fin (p + 1))]
        · simp only [Fin.val_zero, zero_add, and_true, pow_zero, one_mulVec]
          by_cases hkc : k = (c : ℕ)
          · by_cases hr : r = 0
            · subst hr; simp [hkc]
            · simp [hkc, hr]
          · simp [hkc]
        · intro x _ hx; simp [hx]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      rw [h1, h2]
      by_cases hlt : (c : ℕ) + 1 ≤ k
      · have hne : k ≠ (c : ℕ) := by omega
        have hle : (c : ℕ) + 1 ≤ k + 1 := by omega
        simp [hlt, hne, hle]
      · by_cases heq : k = (c : ℕ)
        · simp [heq]
        · have hnle : ¬ (c : ℕ) + 1 ≤ k + 1 := by omega
          simp [hlt, heq, hnle]
    · simp
    · rw [Matrix.zero_mul, zero_add]; ext i j
      have hmul := upperShift_pow_apply (R := R) p (k + 1) i j
      rw [pow_succ', Matrix.mul_apply] at hmul
      dsimp only [Matrix.mul_apply]
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hmul
      rw [upperShift_pow_apply]; rfl

/-- Top-left block entry of `(saadSidjeMatrix H p) ^ k`. -/
theorem saadSidjeMatrix_pow_inl_inl {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R) (p k : ℕ)
    (r s : Fin m) : ((saadSidjeMatrix H p) ^ k) (Sum.inl r) (Sum.inl s) = (H ^ k) r s := by
  rw [saadSidjeMatrix_pow]; rfl

/-- Top-right block entry of `(saadSidjeMatrix H p) ^ k`. -/
theorem saadSidjeMatrix_pow_inl_inr {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R) (p k : ℕ)
    (r : Fin m) (c : Fin (p + 1)) :
    ((saadSidjeMatrix H p) ^ k) (Sum.inl r) (Sum.inr c) =
      if (c : ℕ) + 1 ≤ k then ((H ^ (k - ((c : ℕ) + 1))) *ᵥ Pi.single 0 1) r else 0 := by
  rw [saadSidjeMatrix_pow]; rfl

/-- Bottom-left block entry of `(saadSidjeMatrix H p) ^ k`. -/
theorem saadSidjeMatrix_pow_inr_inl {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R) (p k : ℕ)
    (i : Fin (p + 1)) (s : Fin m) :
    ((saadSidjeMatrix H p) ^ k) (Sum.inr i) (Sum.inl s) = 0 := by
  rw [saadSidjeMatrix_pow]; rfl

/-- Bottom-right block entry of `(saadSidjeMatrix H p) ^ k`. -/
theorem saadSidjeMatrix_pow_inr_inr {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) R) (p k : ℕ)
    (i j : Fin (p + 1)) :
    ((saadSidjeMatrix H p) ^ k) (Sum.inr i) (Sum.inr j) =
      if (i : ℕ) + k = (j : ℕ) then 1 else 0 := by
  rw [saadSidjeMatrix_pow]; rfl
end SaadSidjeAlgebra

section SaadSidjeExp
/-- Top-left block of $\exp(\tau \widehat{H}_{m, p})$ equals $\exp(\tau H)$. -/
theorem exp_smul_saadSidjeMatrix_toBlocks₁₁ {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) ℝ)
    (p : ℕ) (τ : ℝ) :
    (NormedSpace.exp (τ • saadSidjeMatrix H p)).toBlocks₁₁ = NormedSpace.exp (τ • H) := by
  ext r s
  have hsL := NumericalAnalysis.matrix_phiSeries_entry_hasSum 0 (τ • saadSidjeMatrix H p)
    (Sum.inl r) (Sum.inl s)
  have hsR := NumericalAnalysis.matrix_phiSeries_entry_hasSum 0 (τ • H) r s
  rw [NumericalAnalysis.matrix_phiSeries_zero] at hsL hsR
  refine hsL.unique (by convert hsR using 1; funext k; simp [smul_pow, saadSidjeMatrix_pow_inl_inl])

/-- Bottom-left block of $\exp(\tau \widehat{H}_{m, p})$ vanishes identically. -/
theorem exp_smul_saadSidjeMatrix_toBlocks₂₁ {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) ℝ)
    (p : ℕ) (τ : ℝ) :
    (NormedSpace.exp (τ • saadSidjeMatrix H p)).toBlocks₂₁ = 0 := by
  ext i s
  have hsL := NumericalAnalysis.matrix_phiSeries_entry_hasSum 0 (τ • saadSidjeMatrix H p)
    (Sum.inr i) (Sum.inl s)
  rw [NumericalAnalysis.matrix_phiSeries_zero] at hsL
  exact hsL.unique (by
    rw [Matrix.zero_apply]
    convert hasSum_zero using 1
    funext k; simp [smul_pow, saadSidjeMatrix_pow_inr_inl])

private lemma mulVec_single_zero_apply {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (M : Matrix (Fin m) (Fin m) R) (r : Fin m) : (M *ᵥ Pi.single 0 1) r = M r 0 := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- Saad–Sidje entrywise $\varphi$-extraction: for every $\tau \in \mathbb{R}$,
$r \in \mathrm{Fin}\,m$, and $c \in \mathrm{Fin}(p + 1)$,
$(\exp(\tau \widehat{H}_{m, p}))_{\mathrm{inl}\,r, \mathrm{inr}\,c} =
\tau^{c + 1} (\varphi_{c + 1}(\tau H) e_0)_r$. -/
theorem exp_smul_saadSidjeMatrix_inl_inr {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) ℝ)
    (p : ℕ) (τ : ℝ) (r : Fin m) (c : Fin (p + 1)) :
    NormedSpace.exp (τ • saadSidjeMatrix H p) (Sum.inl r) (Sum.inr c) =
      (τ ^ ((c : ℕ) + 1)) *
        (NumericalAnalysis.phiSeries ((c : ℕ) + 1) (τ • H) *ᵥ Pi.single 0 1) r := by
  have hsL := NumericalAnalysis.matrix_phiSeries_entry_hasSum 0 (τ • saadSidjeMatrix H p)
    (Sum.inl r) (Sum.inr c)
  rw [NumericalAnalysis.matrix_phiSeries_zero] at hsL
  have hsR := (NumericalAnalysis.matrix_phiSeries_entry_hasSum ((c : ℕ) + 1) (τ • H) r 0).mul_left
    (τ ^ ((c : ℕ) + 1))
  rw [mulVec_single_zero_apply]
  have hsL_shift := (hasSum_nat_add_iff' ((c : ℕ) + 1)).mpr hsL
  have hfin : ∑ k ∈ Finset.range ((c : ℕ) + 1), (((k + 0).factorial : ℚ)⁻¹) •
      ((τ • saadSidjeMatrix H p) ^ k) (Sum.inl r) (Sum.inr c) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : ¬ (c : ℕ) + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
    simp [smul_pow, saadSidjeMatrix_pow_inl_inr, hlt]
  rw [hfin, sub_zero] at hsL_shift
  refine hsL_shift.unique (by
    convert hsR using 1; funext n
    rw [add_zero, smul_pow, smul_pow, Matrix.smul_apply, Matrix.smul_apply,
      saadSidjeMatrix_pow_inl_inr, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel,
      mulVec_single_zero_apply, pow_add]
    simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, smul_eq_mul]; ring)

/-- Saad–Sidje column $\varphi$-extraction: column $c \in \mathrm{Fin}(p + 1)$ of the top-right
block of $\exp(\tau \widehat{H}_{m, p})$ equals
$\tau^{c + 1} \varphi_{c + 1}(\tau H) e_0$. -/
theorem exp_smul_saadSidjeMatrix_col_inr {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) ℝ)
    (p : ℕ) (τ : ℝ) (c : Fin (p + 1)) :
    (fun r : Fin m ↦ NormedSpace.exp (τ • saadSidjeMatrix H p) (Sum.inl r) (Sum.inr c)) =
      (τ ^ ((c : ℕ) + 1)) •
        (NumericalAnalysis.phiSeries ((c : ℕ) + 1) (τ • H) *ᵥ Pi.single 0 1) := by
  ext r; exact exp_smul_saadSidjeMatrix_inl_inr H p τ r c

/-- Simultaneous Saad–Sidje $\varphi_p$ and $\varphi_{p+1}$ extraction: for every $p \ge 1$ and
$\tau \in \mathbb{R}$, the single matrix exponential $\exp(\tau \widehat{H}_{m, p})$ yields
$\tau^p \varphi_p(\tau H) e_0$ in column $p - 1$ and $\tau^{p+1} \varphi_{p+1}(\tau H) e_0$
in column $p$ of its top-right block. -/
theorem exp_smul_saadSidjeMatrix_simultaneous_phi {m : ℕ} [NeZero m]
    (H : Matrix (Fin m) (Fin m) ℝ) {p : ℕ} (hp : 1 ≤ p) (τ : ℝ) :
    (fun r : Fin m ↦
        NormedSpace.exp (τ • saadSidjeMatrix H p) (Sum.inl r) (Sum.inr ⟨p - 1, by omega⟩)) =
      (τ ^ p) • (NumericalAnalysis.phiSeries p (τ • H) *ᵥ Pi.single 0 1) ∧
    (fun r : Fin m ↦
        NormedSpace.exp (τ • saadSidjeMatrix H p) (Sum.inl r) (Sum.inr ⟨p, Nat.lt_succ_self p⟩)) =
      (τ ^ (p + 1)) • (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1) := by
  refine ⟨?_, exp_smul_saadSidjeMatrix_col_inr H p τ ⟨p, Nat.lt_succ_self p⟩⟩
  simpa [Nat.sub_add_cancel hp] using exp_smul_saadSidjeMatrix_col_inr H p τ ⟨p - 1, by omega⟩
end SaadSidjeExp

/-! ### 4. Rank-One Corrected Krylov $\varphi_p$-Approximation and Exact Lifting Identity -/

section KrylovPhiDefs
variable {I : Type*}

/-- Uncorrected $m$-dimensional Krylov $\varphi_p$-approximation
$\beta\, V \varphi_p(\tau H) e_0$. -/
noncomputable def krylovPhiApprox {m : ℕ} [NeZero m] (V : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β τ : ℝ) (p : ℕ) : I → ℝ :=
  β • (V *ᵥ (NumericalAnalysis.phiSeries p (τ • H) *ᵥ Pi.single 0 1))

/-- Definitional expansion of `Matrix.krylovPhiApprox`. -/
theorem krylovPhiApprox_def {m : ℕ} [NeZero m] (V : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β τ : ℝ) (p : ℕ) :
    krylovPhiApprox V H β τ p =
      β • (V *ᵥ (NumericalAnalysis.phiSeries p (τ • H) *ᵥ Pi.single 0 1)) := rfl

/-- Rank-one corrected Krylov $\varphi_p$-approximation (Sidje / Niesen–Wright):
$\beta\, V \varphi_p(\tau H) e_0 +
(\beta \tau h_{\mathrm{sub}} (\varphi_{p+1}(\tau H) e_0)_{m-1}) v_{\mathrm{next}}$. -/
noncomputable def krylovPhiCorrectedApprox {m : ℕ} [NeZero m] (V : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (h_sub : ℝ) (v_next : I → ℝ) (β τ : ℝ) (p : ℕ) : I → ℝ :=
  krylovPhiApprox V H β τ p +
    (β * τ * h_sub * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
      ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) • v_next

/-- Definitional expansion of `Matrix.krylovPhiCorrectedApprox`. -/
theorem krylovPhiCorrectedApprox_def {m : ℕ} [NeZero m] (V : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (h_sub : ℝ) (v_next : I → ℝ) (β τ : ℝ) (p : ℕ) :
    krylovPhiCorrectedApprox V H h_sub v_next β τ p =
      krylovPhiApprox V H β τ p +
        (β * τ * h_sub * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
          ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) • v_next := rfl

/-- Scalar a posteriori Krylov $\varphi_p$ error estimate
$\bigl|\beta \tau h_{\mathrm{sub}} (\varphi_{p+1}(\tau H) e_0)_{m-1}\bigr|$. -/
noncomputable def krylovPhiErrorEst {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) ℝ)
    (h_sub β τ : ℝ) (p : ℕ) : ℝ :=
  |β * τ * h_sub * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
    ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩|

/-- Definitional expansion of `Matrix.krylovPhiErrorEst`. -/
theorem krylovPhiErrorEst_def {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) ℝ)
    (h_sub β τ : ℝ) (p : ℕ) :
    krylovPhiErrorEst H h_sub β τ p =
      |β * τ * h_sub * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
        ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩| := rfl

/-- Nonnegativity of `Matrix.krylovPhiErrorEst`. -/
theorem krylovPhiErrorEst_nonneg {m : ℕ} [NeZero m] (H : Matrix (Fin m) (Fin m) ℝ)
    (h_sub β τ : ℝ) (p : ℕ) : 0 ≤ krylovPhiErrorEst H h_sub β τ p := abs_nonneg _

@[simp, grind =] theorem krylovPhiCorrectedApprox_zero_sub {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (v_next : I → ℝ) (β τ : ℝ) (p : ℕ) :
    krylovPhiCorrectedApprox V H 0 v_next β τ p = krylovPhiApprox V H β τ p := by
  simp [krylovPhiCorrectedApprox_def]

@[simp, grind =] theorem krylovPhiErrorEst_zero_sub {m : ℕ} [NeZero m]
    (H : Matrix (Fin m) (Fin m) ℝ) (β τ : ℝ) (p : ℕ) :
    krylovPhiErrorEst H 0 β τ p = 0 := by simp [krylovPhiErrorEst_def]

@[simp, grind =] theorem krylovPhiCorrectedApprox_zero_tau {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (h_sub : ℝ) (v_next : I → ℝ) (β : ℝ)
    (p : ℕ) : krylovPhiCorrectedApprox V H h_sub v_next β 0 p = krylovPhiApprox V H β 0 p := by
  simp [krylovPhiCorrectedApprox_def]

@[simp, grind =] theorem krylovPhiErrorEst_zero_tau {m : ℕ} [NeZero m]
    (H : Matrix (Fin m) (Fin m) ℝ) (h_sub β : ℝ) (p : ℕ) :
    krylovPhiErrorEst H h_sub β 0 p = 0 := by simp [krylovPhiErrorEst_def]

/-- Exact rank-one difference between the corrected and uncorrected Krylov
$\varphi_p$-approximations. -/
theorem krylovPhiCorrectedApprox_sub_krylovPhiApprox {m : ℕ} [NeZero m] (V : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (h_sub : ℝ) (v_next : I → ℝ) (β τ : ℝ) (p : ℕ) :
    krylovPhiCorrectedApprox V H h_sub v_next β τ p - krylovPhiApprox V H β τ p =
      (β * τ * h_sub * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
        ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) • v_next := by
  rw [krylovPhiCorrectedApprox_def, add_sub_cancel_left]
end KrylovPhiDefs

section KrylovPhiNormAndLifting
variable {I : Type*} [Fintype I]

/-- Exact sup-norm of the rank-one correction vector in `I → ℝ`. -/
theorem norm_krylovPhiCorrectedApprox_sub_krylovPhiApprox {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (h_sub : ℝ) (v_next : I → ℝ)
    (β τ : ℝ) (p : ℕ) :
    ‖krylovPhiCorrectedApprox V H h_sub v_next β τ p - krylovPhiApprox V H β τ p‖ =
      krylovPhiErrorEst H h_sub β τ p * ‖v_next‖ := by
  rw [krylovPhiCorrectedApprox_sub_krylovPhiApprox, norm_smul, Real.norm_eq_abs,
    krylovPhiErrorEst_def]

/-- Exact Euclidean $L^2$-norm of the rank-one correction vector in `EuclideanSpace ℝ I`. -/
theorem euclideanNorm_krylovPhiCorrectedApprox_sub_krylovPhiApprox {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (h_sub : ℝ)
    (v_next : EuclideanSpace ℝ I) (β τ : ℝ) (p : ℕ) :
    ‖WithLp.toLp 2 (krylovPhiCorrectedApprox V H h_sub v_next.ofLp β τ p -
        krylovPhiApprox V H β τ p)‖ =
      krylovPhiErrorEst H h_sub β τ p * ‖v_next‖ := by
  rw [krylovPhiCorrectedApprox_sub_krylovPhiApprox]
  change ‖(β * τ * h_sub * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
      ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) • v_next‖ = _
  rw [norm_smul, Real.norm_eq_abs, krylovPhiErrorEst_def]

/-- Exact rank-one $\varphi_{p+1} \to \varphi_p$ lifting identity for any relaxed Arnoldi relation:
$\frac{\beta}{p!} V e_0 + \tau A (\beta V \varphi_{p+1}(\tau H) e_0) =
\beta V \varphi_p(\tau H) e_0 +
(\beta \tau h_{\mathrm{sub}} (\varphi_{p+1}(\tau H) e_0)_{m-1}) v_{\mathrm{next}}$.
This holds without orthogonality of $V$ and exhibits the mandatory $\tau$ factor in the
rank-one correction term. -/
theorem IsArnoldiRelation.krylovPhiApprox_lifting_eq_corrected {A : Matrix I I ℝ} {m : ℕ}
    [NeZero m] {V : Matrix I (Fin m) ℝ} {H : Matrix (Fin m) (Fin m) ℝ} {h_sub : ℝ}
    {v_next : I → ℝ} (h : A.IsArnoldiRelation V H h_sub v_next) (β τ : ℝ) (p : ℕ) :
    (((p.factorial : ℝ)⁻¹ * β) • (V *ᵥ Pi.single 0 1)) +
        (τ • A) *ᵥ krylovPhiApprox V H β τ (p + 1) =
      krylovPhiCorrectedApprox V H h_sub v_next β τ p := by
  let w : Fin m → ℝ := NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1
  let eLast : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
  have hRw : (Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then h_sub * v_next i else 0) *ᵥ w = (h_sub * w eLast) • v_next := by
    ext i; simp only [mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single eLast]
    · have hm : (eLast : ℕ) + 1 = m := Nat.sub_add_cancel (NeZero.pos m)
      simp only [hm, ite_true]; ring
    · intro j _ hj
      have hne : (j : ℕ) + 1 ≠ m := fun heq ↦ hj (Fin.ext (by change (j : ℕ) = m - 1; omega))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ eLast) hmem
  have hHw : (τ • H) *ᵥ w =
      NumericalAnalysis.phiSeries p (τ • H) *ᵥ Pi.single 0 1 -
        ((p.factorial : ℝ)⁻¹) • (Pi.single 0 1 : Fin m → ℝ) := by
    change (τ • H) *ᵥ (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1) = _
    rw [mulVec_mulVec, NumericalAnalysis.matrix_mul_phiSeries_succ, sub_mulVec, smul_mulVec,
      one_mulVec]
    congr 1; ext r; simp [Rat.smul_def]
  have hstep : (τ • A) *ᵥ (V *ᵥ w) =
      V *ᵥ (NumericalAnalysis.phiSeries p (τ • H) *ᵥ Pi.single 0 1) -
        ((p.factorial : ℝ)⁻¹) • (V *ᵥ Pi.single 0 1) +
        (τ * (h_sub * w eLast)) • v_next := by
    rw [mulVec_mulVec, Matrix.smul_mul, h.2, smul_add, add_mulVec, ← Matrix.mul_smul,
      ← mulVec_mulVec, hHw, mulVec_sub, mulVec_smul, smul_mulVec, hRw, smul_smul]
  rw [krylovPhiApprox_def, krylovPhiCorrectedApprox_def, krylovPhiApprox_def]
  change (((p.factorial : ℝ)⁻¹ * β) • (V *ᵥ Pi.single 0 1)) + (τ • A) *ᵥ (β • (V *ᵥ w)) =
    β • (V *ᵥ (NumericalAnalysis.phiSeries p (τ • H) *ᵥ Pi.single 0 1)) +
      (β * τ * h_sub * w eLast) • v_next
  rw [mulVec_smul, hstep, smul_add, smul_sub, smul_smul, smul_smul,
    show β * (p.factorial : ℝ)⁻¹ = (p.factorial : ℝ)⁻¹ * β by ring,
    show β * (τ * (h_sub * w eLast)) = β * τ * h_sub * w eLast by ring]
  abel

/-- Happy-breakdown exactness of `Matrix.krylovPhiApprox` without orthogonality: when
$h_{\mathrm{sub}} = 0$, the Krylov $\varphi_p$-approximation equals the exact action
$\beta\,\varphi_p(\tau A)(V e_0)$. -/
theorem IsArnoldiRelation.krylovPhiApprox_eq_exact_of_eq_zero [DecidableEq I] {A : Matrix I I ℝ}
    {m : ℕ} [NeZero m] {V : Matrix I (Fin m) ℝ} {H : Matrix (Fin m) (Fin m) ℝ} {h_sub : ℝ}
    {v_next : I → ℝ} (h : A.IsArnoldiRelation V H h_sub v_next) (hh : h_sub = 0)
    (β τ : ℝ) (p : ℕ) :
    krylovPhiApprox V H β τ p =
      β • (NumericalAnalysis.phiSeries p (τ • A) *ᵥ (V *ᵥ Pi.single 0 1)) := by
  rw [krylovPhiApprox_def, h.phiSeries_mulVec_of_eq_zero hh p τ]

/-- Happy-breakdown exactness of `Matrix.krylovPhiCorrectedApprox`: when $h_{\mathrm{sub}} = 0$,
the corrected approximation coincides with the exact action $\beta\,\varphi_p(\tau A)(V e_0)$. -/
theorem IsArnoldiRelation.krylovPhiCorrectedApprox_eq_exact_of_eq_zero [DecidableEq I]
    {A : Matrix I I ℝ} {m : ℕ} [NeZero m] {V : Matrix I (Fin m) ℝ} {H : Matrix (Fin m) (Fin m) ℝ}
    {h_sub : ℝ} {v_next : I → ℝ} (h : A.IsArnoldiRelation V H h_sub v_next) (hh : h_sub = 0)
    (β τ : ℝ) (p : ℕ) :
    krylovPhiCorrectedApprox V H h_sub v_next β τ p =
      β • (NumericalAnalysis.phiSeries p (τ • A) *ᵥ (V *ᵥ Pi.single 0 1)) := by
  subst hh; rw [krylovPhiCorrectedApprox_zero_sub, h.krylovPhiApprox_eq_exact_of_eq_zero rfl β τ p]
end KrylovPhiNormAndLifting

/-! ### 5. Nontrivial Positive and Negative Separation Witnesses on `Fin 3` -/

section Witnesses
/-- Positive and negative witnesses on `Fin 3` separating $2$-banded upper-Hessenberg matrices
from general upper-Hessenberg matrices. -/
theorem exists_isBandedUpperHessenberg_and_not_fin_three {R : Type*} [Semiring R] [Nontrivial R] :
    (∃ H : Matrix (Fin 3) (Fin 3) R, H.IsBandedUpperHessenberg 2 ∧ H ≠ 0) ∧
      ∃ H : Matrix (Fin 3) (Fin 3) R, H.IsUpperHessenberg ∧ ¬ H.IsBandedUpperHessenberg 2 := by
  refine ⟨⟨1, isBandedUpperHessenberg_two_iff_tridiagonal.mpr isTridiagonal_one, one_ne_zero⟩,
    ⟨Matrix.single 0 2 1, ?_, fun h ↦ by have h02 := h.2 0 2 (by decide); simp at h02⟩⟩
  rw [isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma cyclicShift3_isIOMDecomp {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 3) (Fin 3) 𝕜 :=
      Matrix.of fun i j ↦ if ((j : ℕ) + 1) % 3 = (i : ℕ) then 1 else 0
    let H : Matrix (Fin 3) (Fin 3) 𝕜 :=
      Matrix.of fun i j ↦ if (j : ℕ) + 1 = (i : ℕ) then 1 else 0
    let v_next : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 0 1
    A.IsIOMDecomp 2 1 H 1 v_next ∧ H.IsTridiagonal ∧ ¬ A.IsArnoldiDecomp 1 H 1 v_next := by
  intro A H v_next
  have hH_trid : H.IsTridiagonal := by
    rw [isTridiagonal_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [H]
  have hH_band : H.IsBandedUpperHessenberg 2 :=
    isBandedUpperHessenberg_two_iff_tridiagonal.mpr hH_trid
  have hAV : A * (1 : Matrix (Fin 3) (Fin 3) 𝕜) =
      1 * H + Matrix.of fun i (j : Fin 3) ↦
        if (j : ℕ) + 1 = 3 then (1 : 𝕜) * v_next.ofLp i else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, H, v_next, EuclideanSpace.single]
  have hIOM : A.IsIOMDecomp 2 1 H 1 v_next := by
    refine ⟨⟨hH_band.1, hAV⟩, hH_band, fun j ↦ by simp, fun i j hij _ _ ↦ by
      simp [Matrix.one_apply_ne hij], fun i hi ↦ ?_, Or.inr (by simp [v_next])⟩
    fin_cases i
    · simp at hi
    · simp [v_next, EuclideanSpace.single]
    · simp [v_next, EuclideanSpace.single]
  have hnotArn : ¬ A.IsArnoldiDecomp 1 H 1 v_next := fun h ↦ by
    have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) (isArnoldiDecomp_iff.mp h).2.1) 0
    simp [v_next, EuclideanSpace.single] at h0
  exact ⟨hIOM, hH_trid, hnotArn⟩

/-- Nontrivial `Fin 3` separation witnesses for `Matrix.IsIOMDecomp`: the $3 \times 3$ cyclic
shift admits a tridiagonal `IOM(2)` decomposition that is not a full Arnoldi decomposition (as
$v_{\mathrm{next}} = e_0$ is orthogonal to $v_1, v_2$ but not $v_0$), and `IsIOMDecomp 2` is
non-tautological. -/
theorem exists_isIOMDecomp_two_not_arnoldi_and_not_iom_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    (∃ (A V H : Matrix (Fin 3) (Fin 3) 𝕜) (h_sub : 𝕜) (v_next : EuclideanSpace 𝕜 (Fin 3)),
      A.IsIOMDecomp 2 V H h_sub v_next ∧ H.IsTridiagonal ∧ ¬ A.IsArnoldiDecomp V H h_sub v_next) ∧
    ∃ (A V H : Matrix (Fin 3) (Fin 3) 𝕜) (h_sub : 𝕜) (v_next : EuclideanSpace 𝕜 (Fin 3)),
      ¬ A.IsIOMDecomp 2 V H h_sub v_next :=
  ⟨⟨_, 1, _, 1, _, cyclicShift3_isIOMDecomp⟩,
    ⟨0, 0, 0, 0, 0, fun h ↦ by simpa using h.2.2.1 0⟩⟩

private lemma shift3_phiSeries_last_entry (τ : ℝ) (p : ℕ) :
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (j : ℕ) + 1 = (i : ℕ) then 1 else 0
    (NumericalAnalysis.phiSeries p (τ • H) *ᵥ Pi.single 0 1) 2 =
      (((2 + p).factorial : ℝ)⁻¹) * τ ^ 2 := by
  intro H
  have h2_ent : ((τ • H) ^ 2) 2 0 = τ ^ 2 := by
    rw [sq, smul_mul_smul_comm, ← sq, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp [H]
  have hH3 : H ^ 3 = 0 := by
    ext i j; rw [pow_succ, sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_three]
  rw [mulVec_single_zero_apply]
  have hs := NumericalAnalysis.matrix_phiSeries_entry_hasSum p (τ • H) 2 0
  have hsingle : HasSum (fun k : ℕ ↦ (((k + p).factorial : ℚ)⁻¹) • ((τ • H) ^ k) 2 0)
      ((((2 + p).factorial : ℝ)⁻¹) * τ ^ 2) := by
    have h2 : (((2 + p).factorial : ℚ)⁻¹) • ((τ • H) ^ 2) 2 0 =
        (((2 + p).factorial : ℝ)⁻¹) * τ ^ 2 := by
      rw [h2_ent, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    rw [← h2]; refine hasSum_single 2 fun k hk ↦ ?_
    rcases lt_or_ge k 3 with hlt | hge
    · interval_cases k
      · simp
      · simp [H]
      · exact absurd rfl hk
    · have hHk : H ^ k = 0 := by rw [show k = 3 + (k - 3) by omega, pow_add, hH3, Matrix.zero_mul]
      rw [smul_pow, hHk, smul_zero, Matrix.zero_apply, smul_zero]
  exact hs.unique hsingle

/-- Nontrivial `Fin 3` witnesses for `saadSidjeMatrix` and `krylovPhiCorrectedApprox`, together
with a universal counterexample showing that omitting the mandatory $\tau$ factor from the
rank-one correction violates the exact lifting identity for every $\tau \notin \{0, 1\}$ and
every $p \in \mathbb{N}$. -/
theorem exists_saadSidjeMatrix_and_krylovPhiCorrected_nontrivial_fin_three :
    ∃ (A V H : Matrix (Fin 3) (Fin 3) ℝ) (h_sub : ℝ) (v_next : EuclideanSpace ℝ (Fin 3)),
      A.IsIOMDecomp 2 V H h_sub v_next ∧
      NormedSpace.exp ((1 : ℝ) • saadSidjeMatrix H 1) (Sum.inl 2) (Sum.inr 0) ≠ 0 ∧
      NormedSpace.exp ((1 : ℝ) • saadSidjeMatrix H 1) (Sum.inl 2) (Sum.inr 1) ≠ 0 ∧
      (∀ (τ : ℝ) (p : ℕ), τ ≠ 0 →
        0 < krylovPhiErrorEst H h_sub 1 τ p ∧
        krylovPhiCorrectedApprox V H h_sub v_next.ofLp 1 τ p ≠
          krylovPhiApprox V H 1 τ p) ∧
      (∀ (τ : ℝ) (p : ℕ), τ ≠ 0 → τ ≠ 1 →
        (((p.factorial : ℝ)⁻¹ * 1) • (V *ᵥ Pi.single 0 1)) +
            (τ • A) *ᵥ krylovPhiApprox V H 1 τ (p + 1) ≠
          krylovPhiApprox V H 1 τ p +
            (1 * h_sub * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
              ⟨2, by decide⟩) • v_next.ofLp) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if ((j : ℕ) + 1) % 3 = (i : ℕ) then 1 else 0
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (j : ℕ) + 1 = (i : ℕ) then 1 else 0
  let v_next : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hIOM : A.IsIOMDecomp 2 1 H 1 v_next := (cyclicShift3_isIOMDecomp (𝕜 := ℝ)).1
  have hv0 : v_next.ofLp 0 = 1 := by simp [v_next, EuclideanSpace.single]
  have hval (τ : ℝ) (p : ℕ) : (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1)
      ⟨2, by decide⟩ = (((2 + (p + 1)).factorial : ℝ)⁻¹) * τ ^ 2 :=
    shift3_phiSeries_last_entry τ (p + 1)
  have hfac_ne (τ : ℝ) (p : ℕ) (hτ : τ ≠ 0) : (((2 + (p + 1)).factorial : ℝ)⁻¹) * τ ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (pow_ne_zero 2 hτ)
  refine ⟨A, 1, H, 1, v_next, hIOM, ?_, ?_, ?_, ?_⟩
  · rw [exp_smul_saadSidjeMatrix_inl_inr, one_pow, one_mul, shift3_phiSeries_last_entry]
    norm_num [Nat.factorial]
  · rw [exp_smul_saadSidjeMatrix_inl_inr, one_pow, one_mul, shift3_phiSeries_last_entry]
    norm_num [Nat.factorial]
  · intro τ p hτ
    have hcoeff_ne : τ *
        (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1) ⟨2, by decide⟩ ≠ 0 := by
      rw [hval]; exact mul_ne_zero hτ (hfac_ne τ p hτ)
    refine ⟨by rw [krylovPhiErrorEst_def]; simpa [one_mul, mul_one] using abs_pos.mpr hcoeff_ne,
      fun heq ↦ ?_⟩
    have h0 := congr_fun (sub_eq_zero.mpr heq) 0
    rw [krylovPhiCorrectedApprox_sub_krylovPhiApprox] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hv0, one_mul, mul_one] at h0
    exact hcoeff_ne h0
  · intro τ p hτ0 hτ1 heq
    rw [hIOM.isArnoldiRelation.krylovPhiApprox_lifting_eq_corrected 1 τ p,
      krylovPhiCorrectedApprox_def] at heq
    have h0 := congr_fun (add_left_cancel heq) 0
    simp only [Pi.smul_apply, smul_eq_mul, hv0, mul_one, one_mul] at h0
    change τ * (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1) ⟨2, by decide⟩ =
      (NumericalAnalysis.phiSeries (p + 1) (τ • H) *ᵥ Pi.single 0 1) ⟨2, by decide⟩ at h0
    rw [hval] at h0
    have hmul : (τ - 1) * ((((2 + (p + 1)).factorial : ℝ)⁻¹) * τ ^ 2) = 0 := by linarith
    exact (sub_ne_zero.mpr hτ1) ((mul_eq_zero.mp hmul).resolve_right (hfac_ne τ p hτ0))
end Witnesses

end Matrix
