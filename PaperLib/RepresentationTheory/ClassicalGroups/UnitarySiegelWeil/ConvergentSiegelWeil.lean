module

public import PaperLib.AlgebraicGeometry.ShimuraVariety.HigherTheta.HermitianSiegel
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelWeil.HermitianWittOrbits
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Tactic.FinCases

/-!
# Convergent-Range Unitary Siegel--Weil Foundations and Siegel Parabolic Action

Paper-independent algebraic, representation-theoretic, and arithmetic foundations for the unitary
dual pair $(U(V), U(n, n))$ in the Weil convergent range ($r_V = 0$ or $m - r_V > n$).

## Main definitions

* `PaperLib.UnitarySiegelWeil.IsWeilConvergent`,
  `PaperLib.UnitarySiegelWeil.siegelWeilBasePoint`,
  `PaperLib.UnitarySiegelWeil.siegelWeilDualBasePoint`,
  `PaperLib.UnitarySiegelWeil.siegelWeilRegimeKappa`:
  Weil's convergence criterion, holomorphic basepoints $s_0 = (m - n)/2$ and $s_0^* = (n - m)/2$,
  and boundary multiplicity $\kappa(m, n) \in \{1, 2\}$.
* `PaperLib.UnitarySiegelWeil.sigmaConjTranspose`, `PaperLib.UnitarySiegelWeil.skewHermitianJ`,
  `PaperLib.UnitarySiegelWeil.SplitUnitaryGroup`, `PaperLib.UnitarySiegelWeil.SiegelParabolic`,
  `PaperLib.UnitarySiegelWeil.siegelLeviHom`, `PaperLib.UnitarySiegelWeil.siegelUnipotentHom`,
  `PaperLib.UnitarySiegelWeil.siegelWeylElem`:
  split skew-Hermitian unitary group $U(n, n)(R)$ and Siegel parabolic $P_n = M_n \ltimes N_n$.
* `PaperLib.UnitarySiegelWeil.rightMulTuple`, `PaperLib.UnitarySiegelWeil.parabolicWeilLeviAct`,
  `PaperLib.UnitarySiegelWeil.parabolicWeilUnipotentAct`,
  `PaperLib.UnitarySiegelWeil.isometryActTuple`, `PaperLib.UnitarySiegelWeil.thetaFiniteSum`:
  parabolic Weil representation action on $V^n$-functions and finite theta sums.
* `PaperLib.UnitarySiegelWeil.quadNeg3`, `PaperLib.UnitarySiegelWeil.conjNeg3`,
  `PaperLib.UnitarySiegelWeil.diagHermitianSpace`, `PaperLib.UnitarySiegelWeil.sig11Space`,
  `PaperLib.UnitarySiegelWeil.sig21Space`:
  diagonal Hermitian spaces over $\mathbb{Q}(\sqrt{-3})$ on `UnitaryShimura.HermitianSpace`.

## Main results

* `PaperLib.UnitarySiegelWeil.siegelParabolic_eq_levi_mul_unipotent`,
  `PaperLib.UnitarySiegelWeil.splitUnitaryGroup_one_bruhat`:
  semidirect Levi-unipotent factorization and Bruhat decomposition of $U(1, 1)(E)$.
* `PaperLib.UnitarySiegelWeil.parabolicWeilLeviAct_parabolicWeilUnipotentAct`,
  `PaperLib.UnitarySiegelWeil.thetaFiniteSum_isometryActTuple`:
  exact parabolic Weil intertwining and $U(V)$-invariance of finite theta sums.
* `PaperLib.UnitarySiegelWeil.sig21Space_isWeilConvergent_u11`:
  arithmetic verification of $U(2, 1) \times U(1, 1)$ ($m = 3, r_V = 1, n = 1$).

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87.
* S. Gelbart, I. Piatetski-Shapiro, and S. Rallis, *Explicit Constructions of Automorphic
  L-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004), 241–277.
-/

public section

noncomputable section

open LinearMap Matrix Module
open scoped NNReal

namespace PaperLib.UnitarySiegelWeil

/-! ### 1. Weil Convergence Criterion and Siegel--Weil Basepoints -/

section WeilConvergence

/-- **Weil Convergence Criterion**: the averaged unitary theta integral
$I(g, \phi) = \int_{[U(V)]} \Theta(g, h; \phi)\,dh$ for $(U(V), U(n, n))$ with
$\dim_E V = m$ and Witt index $r_V$ converges absolutely for all Schwartz--Bruhat functions
whenever $V$ is anisotropic ($r_V = 0$) or $m - r_V > n$. -/
@[expose]
def IsWeilConvergent (m r_V n : ℕ) : Prop :=
  r_V = 0 ∨ n < m - r_V

/-- Definitional unfolding of `IsWeilConvergent`. -/
theorem isWeilConvergent_def (m r_V n : ℕ) :
    IsWeilConvergent m r_V n = (r_V = 0 ∨ n < m - r_V) := rfl

/-- Pointwise characterization of `IsWeilConvergent`. -/
@[grind =]
theorem isWeilConvergent_iff {m r_V n : ℕ} :
    IsWeilConvergent m r_V n ↔ r_V = 0 ∨ n < m - r_V := Iff.rfl

/-- Anisotropic Hermitian spaces ($r_V = 0$) are always in the Weil convergent range. -/
theorem isWeilConvergent_of_anisotropic (m n : ℕ) : IsWeilConvergent m 0 n :=
  Or.inl rfl

/-- Every dual pair with $m > 2n$ lies in the Weil convergent range since $2 r_V \le m$ forces
$m - r_V \ge m/2 > n$. -/
theorem isWeilConvergent_of_two_mul_lt {m r_V n : ℕ} (hr : 2 * r_V ≤ m) (hmn : 2 * n < m) :
    IsWeilConvergent m r_V n := by
  right
  omega

/-- Split boundary sharpness: when $m = 2n$ with $n > 0$ and $r_V = n$ (maximally split
Hermitian space), $m - r_V = n \not> n$, so Weil's convergence criterion fails. -/
theorem not_isWeilConvergent_split_boundary {n : ℕ} (hn : 0 < n) :
    ¬ IsWeilConvergent (2 * n) n n := by
  rw [isWeilConvergent_iff]
  push Not
  exact ⟨hn.ne', by omega⟩

/-- The holomorphic Siegel--Weil evaluation point $s_0 = (m - n)/2 \in \mathbb{C}$ for the
Siegel Eisenstein series on $U(n, n)$. -/
@[expose]
def siegelWeilBasePoint (m n : ℕ) : ℂ := ((m : ℂ) - (n : ℂ)) / 2

theorem siegelWeilBasePoint_def (m n : ℕ) :
    siegelWeilBasePoint m n = ((m : ℂ) - (n : ℂ)) / 2 := rfl

/-- The dual complementary-range point $s_0^* = (n - m)/2 \in \mathbb{C}$ where $E(g, s, f_\phi)$
has at most a simple pole for $m \le n$. -/
@[expose]
def siegelWeilDualBasePoint (m n : ℕ) : ℂ := ((n : ℂ) - (m : ℂ)) / 2

theorem siegelWeilDualBasePoint_def (m n : ℕ) :
    siegelWeilDualBasePoint m n = ((n : ℂ) - (m : ℂ)) / 2 := rfl

theorem siegelWeilDualBasePoint_eq_neg (m n : ℕ) :
    siegelWeilDualBasePoint m n = -siegelWeilBasePoint m n := by
  simp only [siegelWeilDualBasePoint, siegelWeilBasePoint]
  ring

@[simp]
theorem siegelWeilBasePoint_self (n : ℕ) : siegelWeilBasePoint n n = 0 := by
  simp [siegelWeilBasePoint]

theorem re_siegelWeilBasePoint_gt_half_of_two_mul_lt {m n : ℕ} (h : 2 * n < m) :
    (n : ℝ) / 2 < (siegelWeilBasePoint m n).re := by
  simp only [siegelWeilBasePoint, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re]
  have hm : (2 * n : ℝ) < m := by exact_mod_cast h
  linarith

/-- The boundary multiplicity constant $\kappa(m, n) \in \{1, 2\}$ in the unitary Siegel--Weil
formula: $\kappa = 2$ at the edge cases $m = 2n$ and $m = n$, and $\kappa = 1$ strictly inside the
convergent range $m > 2n$. -/
@[expose]
def siegelWeilRegimeKappa (m n : ℕ) : ℝ :=
  if m = 2 * n ∨ m = n then 2 else 1

theorem siegelWeilRegimeKappa_def (m n : ℕ) :
    siegelWeilRegimeKappa m n = if m = 2 * n ∨ m = n then 2 else 1 := rfl

theorem siegelWeilRegimeKappa_of_two_mul_lt {m n : ℕ} (h : 2 * n < m) :
    siegelWeilRegimeKappa m n = 1 := by
  simp only [siegelWeilRegimeKappa]
  exact ite_eq_right_iff.mpr fun hbad ↦ False.elim (by omega)

theorem siegelWeilRegimeKappa_boundary_two_mul (n : ℕ) :
    siegelWeilRegimeKappa (2 * n) n = 2 := by
  simp [siegelWeilRegimeKappa]

theorem siegelWeilRegimeKappa_self (n : ℕ) :
    siegelWeilRegimeKappa n n = 2 := by
  simp [siegelWeilRegimeKappa]

end WeilConvergence

/-! ### 2. Split Skew-Hermitian Group $U(n, n)$ and Siegel Parabolic $P_n = M_n \ltimes N_n$ -/

section SplitUnitaryAndParabolic

/-- Conjugate transpose $M^* = (M^\sigma)^T$ with respect to a ring endomorphism $\sigma$. -/
@[expose]
def sigmaConjTranspose {R ι κ : Type*} [NonAssocSemiring R] (σ : R →+* R) (M : Matrix ι κ R) :
    Matrix κ ι R :=
  (M.map σ)ᵀ

@[simp, grind =]
theorem sigmaConjTranspose_apply {R ι κ : Type*} [NonAssocSemiring R] (σ : R →+* R)
    (M : Matrix ι κ R) (i : κ) (j : ι) :
    sigmaConjTranspose σ M i j = σ (M j i) := rfl

theorem sigmaConjTranspose_one {R ι : Type*} [DecidableEq ι] [Semiring R] (σ : R →+* R) :
    sigmaConjTranspose σ (1 : Matrix ι ι R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [sigmaConjTranspose_apply, Matrix.one_apply, h, eq_comm]

theorem sigmaConjTranspose_zero {R ι κ : Type*} [Semiring R] (σ : R →+* R) :
    sigmaConjTranspose σ (0 : Matrix ι κ R) = 0 := by
  ext i j; simp [sigmaConjTranspose_apply]

theorem sigmaConjTranspose_add {R ι κ : Type*} [Semiring R] (σ : R →+* R)
    (A B : Matrix ι κ R) :
    sigmaConjTranspose σ (A + B) = sigmaConjTranspose σ A + sigmaConjTranspose σ B := by
  ext i j; simp [sigmaConjTranspose_apply]

theorem sigmaConjTranspose_neg {R ι κ : Type*} [Ring R] (σ : R →+* R) (A : Matrix ι κ R) :
    sigmaConjTranspose σ (-A) = -sigmaConjTranspose σ A := by
  ext i j; simp [sigmaConjTranspose_apply]

theorem sigmaConjTranspose_mul {R ι κ μ : Type*} [Fintype κ] [CommSemiring R] (σ : R →+* R)
    (A : Matrix ι κ R) (B : Matrix κ μ R) :
    sigmaConjTranspose σ (A * B) = sigmaConjTranspose σ B * sigmaConjTranspose σ A := by
  ext i j
  simp only [sigmaConjTranspose_apply, Matrix.mul_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem sigmaConjTranspose_involutive {R ι κ : Type*} [NonAssocSemiring R] {σ : R →+* R}
    (hσ : Function.Involutive σ) (M : Matrix ι κ R) :
    sigmaConjTranspose σ (sigmaConjTranspose σ M) = M := by
  ext i j
  simp [sigmaConjTranspose_apply, hσ _]

/-- Predicate that a square matrix $b \in M_n(R)$ is $\sigma$-Hermitian ($b^* = b$). -/
@[expose]
def IsSigmaHermitianMatrix {R : Type*} [NonAssocSemiring R] (σ : R →+* R) {n : ℕ}
    (b : Matrix (Fin n) (Fin n) R) : Prop :=
  sigmaConjTranspose σ b = b

theorem isSigmaHermitianMatrix_def {R : Type*} [NonAssocSemiring R] (σ : R →+* R) {n : ℕ}
    (b : Matrix (Fin n) (Fin n) R) :
    IsSigmaHermitianMatrix σ b = (sigmaConjTranspose σ b = b) := rfl

@[simp, grind =]
theorem isSigmaHermitianMatrix_iff {R : Type*} [NonAssocSemiring R] (σ : R →+* R) {n : ℕ}
    {b : Matrix (Fin n) (Fin n) R} :
    IsSigmaHermitianMatrix σ b ↔ sigmaConjTranspose σ b = b := Iff.rfl

/-- The additive subgroup $\mathrm{Herm}_n(R, \sigma)$ of $\sigma$-Hermitian $n \times n$
matrices. -/
@[expose]
def HermitianMatrixSubgroup (R : Type*) [Ring R] (σ : R →+* R) (n : ℕ) :
    AddSubgroup (Matrix (Fin n) (Fin n) R) where
  carrier := {b | IsSigmaHermitianMatrix σ b}
  add_mem' {a b} ha hb := by
    change sigmaConjTranspose σ (a + b) = a + b
    rw [sigmaConjTranspose_add, ha, hb]
  zero_mem' := sigmaConjTranspose_zero σ
  neg_mem' {a} ha := by
    change sigmaConjTranspose σ (-a) = -a
    rw [sigmaConjTranspose_neg, ha]

@[simp, grind =]
theorem mem_hermitianMatrixSubgroup_iff {R : Type*} [Ring R] {σ : R →+* R} {n : ℕ}
    {b : Matrix (Fin n) (Fin n) R} :
    b ∈ HermitianMatrixSubgroup R σ n ↔ sigmaConjTranspose σ b = b := Iff.rfl

/-- Canonical split skew-Hermitian form $J_n = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$
on $R^{n \oplus n}$. -/
@[expose]
def skewHermitianJ (R : Type*) [Ring R] (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 1 (-1) 0

@[simp]
theorem skewHermitianJ_sq (R : Type*) [Ring R] (n : ℕ) :
    skewHermitianJ R n * skewHermitianJ R n = -1 := by
  rw [skewHermitianJ, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- The split skew-Hermitian unitary group $U(n, n)(R) \le \mathrm{GL}_{2n}(R)$ preserving
$J_n$: matrices $g$ satisfying $g^* J_n g = J_n$. -/
@[expose]
def SplitUnitaryGroup (R : Type*) [CommRing R] (σ : R →+* R) (n : ℕ) :
    Subgroup (GL (Fin n ⊕ Fin n) R) where
  carrier := {g | sigmaConjTranspose σ g.1 * skewHermitianJ R n * g.1 = skewHermitianJ R n}
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change sigmaConjTranspose σ (g₁.1 * g₂.1) * skewHermitianJ R n * (g₁.1 * g₂.1) =
      skewHermitianJ R n
    rw [sigmaConjTranspose_mul]
    calc sigmaConjTranspose σ g₂.1 * sigmaConjTranspose σ g₁.1 * skewHermitianJ R n *
          (g₁.1 * g₂.1)
        = sigmaConjTranspose σ g₂.1 * (sigmaConjTranspose σ g₁.1 * skewHermitianJ R n * g₁.1) *
          g₂.1 := by simp only [Matrix.mul_assoc]
      _ = sigmaConjTranspose σ g₂.1 * skewHermitianJ R n * g₂.1 := by rw [hg₁]
      _ = skewHermitianJ R n := hg₂
  one_mem' := by
    change sigmaConjTranspose σ (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *
      skewHermitianJ R n * 1 = skewHermitianJ R n
    rw [sigmaConjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' {g} hg := by
    change sigmaConjTranspose σ (g⁻¹).1 * skewHermitianJ R n * (g⁻¹).1 = skewHermitianJ R n
    have hinv_s : sigmaConjTranspose σ (g⁻¹).1 * sigmaConjTranspose σ g.1 = 1 := by
      rw [← sigmaConjTranspose_mul, g.mul_inv, sigmaConjTranspose_one]
    calc sigmaConjTranspose σ (g⁻¹).1 * skewHermitianJ R n * (g⁻¹).1
        = sigmaConjTranspose σ (g⁻¹).1 *
            (sigmaConjTranspose σ g.1 * skewHermitianJ R n * g.1) * (g⁻¹).1 := by rw [hg]
      _ = (sigmaConjTranspose σ (g⁻¹).1 * sigmaConjTranspose σ g.1) * skewHermitianJ R n *
            (g.1 * (g⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = skewHermitianJ R n := by rw [hinv_s, g.mul_inv, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =]
theorem mem_splitUnitaryGroup_iff {R : Type*} [CommRing R] {σ : R →+* R} {n : ℕ}
    {g : GL (Fin n ⊕ Fin n) R} :
    g ∈ SplitUnitaryGroup R σ n ↔
      sigmaConjTranspose σ g.1 * skewHermitianJ R n * g.1 = skewHermitianJ R n := Iff.rfl

/-- Bridge to `PaperLib.Matrix.IsSplitSkewUnitary` (`HermitianSiegel`) over $\mathbb{C}$:
`g ∈ SplitUnitaryGroup ℂ (starRingEnd ℂ) n` matches $g^* (-J) g = -J$. -/
theorem mem_splitUnitaryGroup_complex_iff {n : ℕ} {g : GL (Fin n ⊕ Fin n) ℂ} :
    g ∈ SplitUnitaryGroup ℂ (starRingEnd ℂ) n ↔ PaperLib.Matrix.IsSplitSkewUnitary g.1 := by
  rw [mem_splitUnitaryGroup_iff, PaperLib.Matrix.isSplitSkewUnitary_iff_neg_J]
  have hJ : skewHermitianJ ℂ n = -Matrix.J (Fin n) ℂ := by
    rw [skewHermitianJ, Matrix.J]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
  have hct : sigmaConjTranspose (starRingEnd ℂ) g.1 = g.1ᴴ := rfl
  rw [hJ, hct]

/-- Block inverse formula in $U(n, n)$: $g \in U(n, n) \implies g^{-1} = -J_n g^* J_n$. -/
theorem inv_eq_neg_J_mul_sigmaConjTranspose_mul_J {R : Type*} [CommRing R] {σ : R →+* R}
    {n : ℕ} {g : SplitUnitaryGroup R σ n} :
    (g.1⁻¹ : GL (Fin n ⊕ Fin n) R).1 =
      -(skewHermitianJ R n * sigmaConjTranspose σ g.1.1 * skewHermitianJ R n) := by
  have hg : sigmaConjTranspose σ g.1.1 * skewHermitianJ R n * g.1.1 = skewHermitianJ R n := g.2
  have hleft :
      -(skewHermitianJ R n * sigmaConjTranspose σ g.1.1 * skewHermitianJ R n) * g.1.1 = 1 := by
    calc -(skewHermitianJ R n * sigmaConjTranspose σ g.1.1 * skewHermitianJ R n) * g.1.1
        = -(skewHermitianJ R n * (sigmaConjTranspose σ g.1.1 * skewHermitianJ R n * g.1.1)) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(skewHermitianJ R n * skewHermitianJ R n) := by rw [hg]
      _ = 1 := by rw [skewHermitianJ_sq, neg_neg]
  calc (g.1⁻¹ : GL (Fin n ⊕ Fin n) R).1
      = 1 * (g.1⁻¹).1 := (Matrix.one_mul _).symm
    _ = (-(skewHermitianJ R n * sigmaConjTranspose σ g.1.1 * skewHermitianJ R n) * g.1.1) *
          (g.1⁻¹).1 := by rw [hleft]
    _ = -(skewHermitianJ R n * sigmaConjTranspose σ g.1.1 * skewHermitianJ R n) *
          (g.1.1 * (g.1⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = -(skewHermitianJ R n * sigmaConjTranspose σ g.1.1 * skewHermitianJ R n) := by
          rw [g.1.mul_inv, Matrix.mul_one]

/-- The Siegel parabolic subgroup $P_n \le U(n, n)$ consisting of block upper-triangular
matrices ($C = 0$). -/
@[expose]
def SiegelParabolic (R : Type*) [CommRing R] (σ : R →+* R) (n : ℕ) :
    Subgroup (SplitUnitaryGroup R σ n) where
  carrier := {g | g.1.1.toBlocks₂₁ = 0}
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change (g₁.1.1 * g₂.1.1).toBlocks₂₁ = 0
    have h₁ :
        g₁.1.1 = Matrix.fromBlocks g₁.1.1.toBlocks₁₁ g₁.1.1.toBlocks₁₂ 0 g₁.1.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks g₁.1.1, hg₁]
    have h₂ :
        g₂.1.1 = Matrix.fromBlocks g₂.1.1.toBlocks₁₁ g₂.1.1.toBlocks₁₂ 0 g₂.1.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks g₂.1.1, hg₂]
    rw [h₁, h₂, Matrix.fromBlocks_multiply]
    simp [Matrix.toBlocks_fromBlocks₂₁]
  one_mem' := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).toBlocks₂₁ = 0
    ext i j; simp [Matrix.toBlocks₂₁]
  inv_mem' {g} hg := by
    change (g.1⁻¹ : GL (Fin n ⊕ Fin n) R).1.toBlocks₂₁ = 0
    rw [inv_eq_neg_J_mul_sigmaConjTranspose_mul_J]
    have h₁ :
        g.1.1 = Matrix.fromBlocks g.1.1.toBlocks₁₁ g.1.1.toBlocks₁₂ 0 g.1.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks g.1.1, hg]
    have hct : sigmaConjTranspose σ g.1.1 =
        Matrix.fromBlocks (sigmaConjTranspose σ g.1.1.toBlocks₁₁) 0
          (sigmaConjTranspose σ g.1.1.toBlocks₁₂) (sigmaConjTranspose σ g.1.1.toBlocks₂₂) := by
      rw [h₁]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [sigmaConjTranspose_apply]
    rw [hct, skewHermitianJ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext i j
    simp [Matrix.toBlocks₂₁, Matrix.fromBlocks_apply₂₁]

@[simp, grind =]
theorem mem_siegelParabolic_iff {R : Type*} [CommRing R] {σ : R →+* R} {n : ℕ}
    {g : SplitUnitaryGroup R σ n} :
    g ∈ SiegelParabolic R σ n ↔ g.1.1.toBlocks₂₁ = 0 := Iff.rfl

/-- The Siegel Levi embedding $m : \mathrm{GL}_n(R) \hookrightarrow U(n, n)(R)$, sending
$a \mapsto \mathrm{diag}(a, (a^*)^{-1})$. -/
@[expose]
def siegelLeviHom (R : Type*) [CommRing R] (σ : R →+* R) (hσ : Function.Involutive σ) (n : ℕ) :
    GL (Fin n) R →* SplitUnitaryGroup R σ n where
  toFun a :=
    let aStar : GL (Fin n) R :=
      { val := sigmaConjTranspose σ a.1
        inv := sigmaConjTranspose σ (a⁻¹).1
        val_inv := by rw [← sigmaConjTranspose_mul, a.inv_mul, sigmaConjTranspose_one]
        inv_val := by rw [← sigmaConjTranspose_mul, a.mul_inv, sigmaConjTranspose_one] }
    let aStarInv := aStar⁻¹
    ⟨{ val := Matrix.fromBlocks a.1 0 0 aStarInv.1
       inv := Matrix.fromBlocks (a⁻¹).1 0 0 aStar.1
       val_inv := by
         rw [Matrix.fromBlocks_multiply]
         simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
         rw [a.mul_inv, aStar.inv_mul, Matrix.fromBlocks_one]
       inv_val := by
         rw [Matrix.fromBlocks_multiply]
         simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
         rw [a.inv_mul, aStar.mul_inv, Matrix.fromBlocks_one] },
     by
       change sigmaConjTranspose σ (Matrix.fromBlocks a.1 0 0 aStarInv.1) * skewHermitianJ R n *
         Matrix.fromBlocks a.1 0 0 aStarInv.1 = skewHermitianJ R n
       have hct : sigmaConjTranspose σ (Matrix.fromBlocks a.1 0 0 aStarInv.1) =
           Matrix.fromBlocks (sigmaConjTranspose σ a.1) 0 0
             (sigmaConjTranspose σ aStarInv.1) := by
         ext i j
         rcases i with i | i <;> rcases j with j | j <;>
           simp [sigmaConjTranspose_apply]
       have h1 : sigmaConjTranspose σ a.1 * aStarInv.1 = 1 := aStar.mul_inv
       have hstar : sigmaConjTranspose σ aStarInv.1 = (a⁻¹).1 := by
         have ha : aStarInv.1 = sigmaConjTranspose σ (a⁻¹).1 := rfl
         rw [ha, sigmaConjTranspose_involutive hσ]
       have h2 : -(sigmaConjTranspose σ aStarInv.1 * a.1) = -1 := by
         rw [hstar, a.inv_mul]
       rw [hct, skewHermitianJ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
       simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
         Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, h1, h2]⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0
      (sigmaConjTranspose σ (1 : Matrix (Fin n) (Fin n) R)) = 1
    rw [sigmaConjTranspose_one]
    simp [Matrix.fromBlocks_one]
  map_mul' a b := by
    apply Subtype.ext; apply Units.ext
    have hmul : sigmaConjTranspose σ ((a * b)⁻¹).1 =
        sigmaConjTranspose σ (a⁻¹).1 * sigmaConjTranspose σ (b⁻¹).1 := by
      have hinv : ((a * b)⁻¹).1 = (b⁻¹).1 * (a⁻¹).1 := by
        rw [_root_.mul_inv_rev]; rfl
      rw [hinv, sigmaConjTranspose_mul]
    change Matrix.fromBlocks (a * b).1 0 0 (sigmaConjTranspose σ ((a * b)⁻¹).1) =
      Matrix.fromBlocks a.1 0 0 (sigmaConjTranspose σ (a⁻¹).1) *
        Matrix.fromBlocks b.1 0 0 (sigmaConjTranspose σ (b⁻¹).1)
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.val_mul]

theorem siegelLeviHom_apply {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {n : ℕ} (a : GL (Fin n) R) :
    (siegelLeviHom R σ hσ n a).1.1 =
      Matrix.fromBlocks a.1 0 0 (sigmaConjTranspose σ (a⁻¹).1) := rfl

theorem siegelLeviHom_mem_siegelParabolic {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {n : ℕ} (a : GL (Fin n) R) :
    siegelLeviHom R σ hσ n a ∈ SiegelParabolic R σ n := by
  rw [mem_siegelParabolic_iff, siegelLeviHom_apply, Matrix.toBlocks_fromBlocks₂₁]

/-- The Siegel unipotent radical embedding $n : \mathrm{Herm}_n(R, \sigma) \hookrightarrow
U(n, n)(R)$, sending a $\sigma$-Hermitian matrix $b$ to
$\begin{pmatrix} I_n & b \\ 0 & I_n \end{pmatrix}$. -/
@[expose]
def siegelUnipotentHom (R : Type*) [CommRing R] (σ : R →+* R) (n : ℕ) :
    Multiplicative (HermitianMatrixSubgroup R σ n) →* SplitUnitaryGroup R σ n where
  toFun b :=
    let bM : Matrix (Fin n) (Fin n) R := (Multiplicative.toAdd b).1
    ⟨{ val := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) bM 0
         (1 : Matrix (Fin n) (Fin n) R)
       inv := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (-bM) 0
         (1 : Matrix (Fin n) (Fin n) R)
       val_inv := by
         rw [Matrix.fromBlocks_multiply]
         simp [Matrix.fromBlocks_one]
       inv_val := by
         rw [Matrix.fromBlocks_multiply]
         simp [Matrix.fromBlocks_one] },
     by
       have hb : sigmaConjTranspose σ bM = bM := (Multiplicative.toAdd b).2
       change sigmaConjTranspose σ (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) bM 0
           (1 : Matrix (Fin n) (Fin n) R)) *
         skewHermitianJ R n * Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) bM 0
           (1 : Matrix (Fin n) (Fin n) R) = skewHermitianJ R n
       have hct : sigmaConjTranspose σ (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) bM 0
             (1 : Matrix (Fin n) (Fin n) R)) =
           Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 bM
             (1 : Matrix (Fin n) (Fin n) R) := by
         have hct0 : sigmaConjTranspose σ (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) bM 0
               (1 : Matrix (Fin n) (Fin n) R)) =
             Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 (sigmaConjTranspose σ bM)
               (1 : Matrix (Fin n) (Fin n) R) := by
           ext i j
           rcases i with i | i <;> rcases j with j | j <;>
             simp [sigmaConjTranspose_apply, Matrix.one_apply, eq_comm]
         rw [hct0, hb]
       rw [hct, skewHermitianJ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
       simp⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0
      (1 : Matrix (Fin n) (Fin n) R) = 1
    simp [Matrix.fromBlocks_one]
  map_mul' b₁ b₂ := by
    apply Subtype.ext; apply Units.ext
    change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R)
        ((Multiplicative.toAdd b₁).1 + (Multiplicative.toAdd b₂).1) 0
        (1 : Matrix (Fin n) (Fin n) R) =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (Multiplicative.toAdd b₁).1 0
          (1 : Matrix (Fin n) (Fin n) R) *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (Multiplicative.toAdd b₂).1 0
          (1 : Matrix (Fin n) (Fin n) R)
    rw [Matrix.fromBlocks_multiply]
    simp [add_comm]

theorem siegelUnipotentHom_apply {R : Type*} [CommRing R] {σ : R →+* R} {n : ℕ}
    (b : HermitianMatrixSubgroup R σ n) :
    (siegelUnipotentHom R σ n (Multiplicative.ofAdd b)).1.1 =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) b.1 0
        (1 : Matrix (Fin n) (Fin n) R) := rfl

theorem siegelUnipotentHom_mem_siegelParabolic {R : Type*} [CommRing R] {σ : R →+* R} {n : ℕ}
    (b : Multiplicative (HermitianMatrixSubgroup R σ n)) :
    siegelUnipotentHom R σ n b ∈ SiegelParabolic R σ n := by
  rw [mem_siegelParabolic_iff]
  change (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R)
    (Multiplicative.toAdd b).1 0 (1 : Matrix (Fin n) (Fin n) R)).toBlocks₂₁ = 0
  rw [Matrix.toBlocks_fromBlocks₂₁]

/-- Exact Levi conjugation law in the Siegel parabolic $P_n = M_n \ltimes N_n$:
$m(a) n(b) m(a)^{-1} = n(a b a^*)$. -/
theorem siegelLevi_conj_siegelUnipotent {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {n : ℕ} (a : GL (Fin n) R)
    (b : HermitianMatrixSubgroup R σ n) :
    siegelLeviHom R σ hσ n a * siegelUnipotentHom R σ n (Multiplicative.ofAdd b) *
        (siegelLeviHom R σ hσ n a)⁻¹ =
      siegelUnipotentHom R σ n (Multiplicative.ofAdd ⟨a.1 * b.1 * sigmaConjTranspose σ a.1, by
        rw [mem_hermitianMatrixSubgroup_iff, sigmaConjTranspose_mul, sigmaConjTranspose_mul,
          sigmaConjTranspose_involutive hσ, b.2, Matrix.mul_assoc]⟩) := by
  apply Subtype.ext; apply Units.ext
  have hinv : ((siegelLeviHom R σ hσ n a)⁻¹).1.1 =
      Matrix.fromBlocks (a⁻¹).1 0 0 (sigmaConjTranspose σ a.1) := by
    have h := siegelLeviHom_apply hσ a⁻¹
    simpa [inv_inv, map_inv] using h
  change (siegelLeviHom R σ hσ n a).1.1 *
      (siegelUnipotentHom R σ n (Multiplicative.ofAdd b)).1.1 *
      ((siegelLeviHom R σ hσ n a)⁻¹).1.1 =
    (siegelUnipotentHom R σ n _).1.1
  rw [siegelLeviHom_apply, siegelUnipotentHom_apply, hinv, siegelUnipotentHom_apply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, a.mul_inv]
  have h22 : sigmaConjTranspose σ (a⁻¹).1 * sigmaConjTranspose σ a.1 = 1 := by
    rw [← sigmaConjTranspose_mul, a.mul_inv, sigmaConjTranspose_one]
  rw [h22]

/-- The canonical Siegel Weyl element $w_n = J_n \in U(n, n)(R)$. -/
@[expose]
def siegelWeylElem (R : Type*) [CommRing R] (σ : R →+* R) (n : ℕ) : SplitUnitaryGroup R σ n :=
  ⟨{ val := skewHermitianJ R n
     inv := -skewHermitianJ R n
     val_inv := by rw [Matrix.mul_neg, skewHermitianJ_sq, neg_neg]
     inv_val := by rw [Matrix.neg_mul, skewHermitianJ_sq, neg_neg] },
   by
     change sigmaConjTranspose σ (skewHermitianJ R n) * skewHermitianJ R n *
       skewHermitianJ R n = skewHermitianJ R n
     have hct : sigmaConjTranspose σ (skewHermitianJ R n) = -skewHermitianJ R n := by
       rw [skewHermitianJ]
       ext i j
       rcases i with i | i <;> rcases j with j | j <;>
         simp [sigmaConjTranspose_apply, Matrix.one_apply]
       · by_cases hij : i = j <;> simp [hij, eq_comm]
       · by_cases hij : i = j <;> simp [hij, eq_comm]
     rw [hct, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, skewHermitianJ_sq,
       Matrix.mul_neg, Matrix.mul_one, neg_neg]⟩

theorem siegelWeylElem_not_mem_siegelParabolic {R : Type*} [CommRing R] [Nontrivial R]
    {σ : R →+* R} {n : ℕ} (hn : 0 < n) :
    siegelWeylElem R σ n ∉ SiegelParabolic R σ n := by
  intro hmem
  rw [mem_siegelParabolic_iff] at hmem
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hmem
  have hw : (siegelWeylElem R σ n).1.1.toBlocks₂₁ = (-1 : Matrix (Fin n) (Fin n) R) := by
    ext i j; simp [siegelWeylElem, skewHermitianJ, Matrix.toBlocks₂₁]
  rw [hw] at h00
  simp at h00

/-- **Siegel Parabolic Levi-Unipotent Factorization**: every element $p \in P_n(R)$ factors as
$p = m(a)\, n(b)$ for a unique $a \in \mathrm{GL}_n(R)$ and $b \in \mathrm{Herm}_n(R, \sigma)$. -/
theorem siegelParabolic_eq_levi_mul_unipotent {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {n : ℕ} {p : SplitUnitaryGroup R σ n}
    (hp : p ∈ SiegelParabolic R σ n) :
    ∃ (a : GL (Fin n) R) (b : HermitianMatrixSubgroup R σ n),
      p = siegelLeviHom R σ hσ n a * siegelUnipotentHom R σ n (Multiplicative.ofAdd b) := by
  have hp_inv : p⁻¹ ∈ SiegelParabolic R σ n := (SiegelParabolic R σ n).inv_mem hp
  let A := p.1.1.toBlocks₁₁
  let B := p.1.1.toBlocks₁₂
  let D := p.1.1.toBlocks₂₂
  let A' := (p⁻¹).1.1.toBlocks₁₁
  let B' := (p⁻¹).1.1.toBlocks₁₂
  let D' := (p⁻¹).1.1.toBlocks₂₂
  have hp_blk : p.1.1 = Matrix.fromBlocks A B 0 D := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks p.1.1, mem_siegelParabolic_iff.mp hp]
  have hpi_blk : (p⁻¹).1.1 = Matrix.fromBlocks A' B' 0 D' := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (p⁻¹).1.1, mem_siegelParabolic_iff.mp hp_inv]
  have h11_one : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have hAA' : A * A' = 1 := by
    have hmul : p.1.1 * (p⁻¹).1.1 = 1 := p.1.mul_inv
    rw [hp_blk, hpi_blk, Matrix.fromBlocks_multiply] at hmul
    have h11 := congrArg Matrix.toBlocks₁₁ hmul
    simpa [Matrix.toBlocks_fromBlocks₁₁, h11_one] using h11
  have hA'A : A' * A = 1 := by
    have hmul : (p⁻¹).1.1 * p.1.1 = 1 := p.1.inv_mul
    rw [hp_blk, hpi_blk, Matrix.fromBlocks_multiply] at hmul
    have h11 := congrArg Matrix.toBlocks₁₁ hmul
    simpa [Matrix.toBlocks_fromBlocks₁₁, h11_one] using h11
  let a : GL (Fin n) R := ⟨A, A', hAA', hA'A⟩
  have hunit : sigmaConjTranspose σ p.1.1 * skewHermitianJ R n * p.1.1 = skewHermitianJ R n := p.2
  have hp_ct : sigmaConjTranspose σ p.1.1 =
      Matrix.fromBlocks (sigmaConjTranspose σ A) 0
        (sigmaConjTranspose σ B) (sigmaConjTranspose σ D) := by
    rw [hp_blk]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [sigmaConjTranspose_apply]
  rw [hp_ct, hp_blk, skewHermitianJ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    at hunit
  have h12 : sigmaConjTranspose σ A * D = 1 := by
    have h := congrArg Matrix.toBlocks₁₂ hunit
    simpa [Matrix.toBlocks_fromBlocks₁₂] using h
  have h22 : -(sigmaConjTranspose σ D * B) + sigmaConjTranspose σ B * D = 0 := by
    have h := congrArg Matrix.toBlocks₂₂ hunit
    simpa [Matrix.toBlocks_fromBlocks₂₂] using h
  have hD_eq : D = sigmaConjTranspose σ A' := by
    calc D = 1 * D := (Matrix.one_mul D).symm
      _ = (sigmaConjTranspose σ A' * sigmaConjTranspose σ A) * D := by
        rw [← sigmaConjTranspose_mul, hAA', sigmaConjTranspose_one]
      _ = sigmaConjTranspose σ A' * (sigmaConjTranspose σ A * D) := Matrix.mul_assoc _ _ _
      _ = sigmaConjTranspose σ A' := by rw [h12, Matrix.mul_one]
  have hb_herm : A' * B ∈ HermitianMatrixSubgroup R σ n := by
    rw [mem_hermitianMatrixSubgroup_iff, sigmaConjTranspose_mul, ← hD_eq]
    have hBD : sigmaConjTranspose σ B * D = sigmaConjTranspose σ D * B :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h22)
    rw [hBD, hD_eq, sigmaConjTranspose_involutive hσ]
  refine ⟨a, ⟨A' * B, hb_herm⟩, ?_⟩
  apply Subtype.ext; apply Units.ext
  change p.1.1 = (siegelLeviHom R σ hσ n a).1.1 *
    (siegelUnipotentHom R σ n (Multiplicative.ofAdd ⟨A' * B, hb_herm⟩)).1.1
  rw [hp_blk, siegelLeviHom_apply, siegelUnipotentHom_apply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
  simp only [add_zero, zero_add]
  have hA : a.1 = A := rfl
  have hAinv : (a⁻¹).1 = A' := rfl
  rw [hA, hAinv, ← Matrix.mul_assoc, hAA', Matrix.one_mul, hD_eq]

/-- **Bruhat Decomposition for $U(1, 1)$**: over any field $E$, $U(1, 1)(E)$ partitions into
the Siegel parabolic $P_1(E)$ and the big Bruhat cell $P_1(E) w_1 N_1(E)$: no element of $P_1(E)$
belongs to $P_1(E) w_1 N_1(E)$, and every $g \notin P_1(E)$ factors uniquely as
$g = p \cdot w_1 \cdot n(b)$ with $p \in P_1(E)$ and $b \in \mathrm{Herm}_1(E, \sigma)$. -/
theorem splitUnitaryGroup_one_bruhat {E : Type*} [Field E] {σ : E →+* E}
    (g : SplitUnitaryGroup E σ 1) :
    (g ∈ SiegelParabolic E σ 1 →
      ¬ ∃ (p : SiegelParabolic E σ 1) (b : HermitianMatrixSubgroup E σ 1),
        g = p.1 * siegelWeylElem E σ 1 *
          siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b)) ∧
    (g ∉ SiegelParabolic E σ 1 →
      ∃! p : SiegelParabolic E σ 1 × HermitianMatrixSubgroup E σ 1,
        g = p.1.1 * siegelWeylElem E σ 1 *
          siegelUnipotentHom E σ 1 (Multiplicative.ofAdd p.2)) := by
  have hcell_not_mem : ∀ (p : SiegelParabolic E σ 1) (b : HermitianMatrixSubgroup E σ 1),
      p.1 * siegelWeylElem E σ 1 * siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b) ∉
        SiegelParabolic E σ 1 := by
    intro p b hmem
    rw [mem_siegelParabolic_iff] at hmem
    have hp_inv : p.1⁻¹ ∈ SiegelParabolic E σ 1 := (SiegelParabolic E σ 1).inv_mem p.2
    let p₁₁ := p.1.1.1.toBlocks₁₁
    let p₁₂ := p.1.1.1.toBlocks₁₂
    let p₂₂ := p.1.1.1.toBlocks₂₂
    let q₁₁ := (p.1⁻¹).1.1.toBlocks₁₁
    let q₁₂ := (p.1⁻¹).1.1.toBlocks₁₂
    let q₂₂ := (p.1⁻¹).1.1.toBlocks₂₂
    have hp_blk : p.1.1.1 = Matrix.fromBlocks p₁₁ p₁₂ 0 p₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks p.1.1.1, mem_siegelParabolic_iff.mp p.2]
    have hq_blk : (p.1⁻¹).1.1 = Matrix.fromBlocks q₁₁ q₁₂ 0 q₂₂ := by
      conv_lhs =>
        rw [← Matrix.fromBlocks_toBlocks (p.1⁻¹).1.1, mem_siegelParabolic_iff.mp hp_inv]
    have h22_one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) E).toBlocks₂₂ = 1 := by
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    have hpq22 : p₂₂ * q₂₂ = 1 := by
      have hmul : p.1.1.1 * (p.1⁻¹).1.1 = 1 := p.1.1.mul_inv
      rw [hp_blk, hq_blk, Matrix.fromBlocks_multiply] at hmul
      simpa [Matrix.toBlocks_fromBlocks₂₂, h22_one] using congrArg Matrix.toBlocks₂₂ hmul
    have hblk : (p.1 * siegelWeylElem E σ 1 *
        siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b)).1.1 =
        Matrix.fromBlocks (-p₁₂) (p₁₁ - p₁₂ * b.1) (-p₂₂) (-p₂₂ * b.1) := by
      change p.1.1.1 * skewHermitianJ E 1 *
          (siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b)).1.1 = _
      rw [hp_blk, skewHermitianJ, siegelUnipotentHom_apply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp [sub_eq_add_neg, add_comm]
    rw [hblk, Matrix.toBlocks_fromBlocks₂₁, neg_eq_zero] at hmem
    rw [hmem, Matrix.zero_mul] at hpq22
    exact zero_ne_one (congrFun (congrFun hpq22 0) 0)
  refine ⟨fun hg ⟨p, b, hEq⟩ ↦ hcell_not_mem p b (hEq ▸ hg), fun hg_not ↦ ?_⟩
  let A := g.1.1.toBlocks₁₁
  let B := g.1.1.toBlocks₁₂
  let C := g.1.1.toBlocks₂₁
  let D := g.1.1.toBlocks₂₂
  have hC : C ≠ 0 := by
    intro h0
    exact hg_not (mem_siegelParabolic_iff.mpr h0)
  have hc₀ : C 0 0 ≠ 0 := by
    intro h0
    apply hC
    ext i j
    fin_cases i; fin_cases j
    exact h0
  let Cinv : Matrix (Fin 1) (Fin 1) E := Matrix.of fun _ _ ↦ (C 0 0)⁻¹
  have hCCinv : C * Cinv = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Cinv, mul_inv_cancel₀ hc₀]
  have _hCinvC : Cinv * C = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Cinv, inv_mul_cancel₀ hc₀]
  let bM : Matrix (Fin 1) (Fin 1) E := Cinv * D
  have hg_dual : g.1.1 * skewHermitianJ E 1 * sigmaConjTranspose σ g.1.1 = skewHermitianJ E 1 := by
    have h1 : g.1.1 * (-(skewHermitianJ E 1 * sigmaConjTranspose σ g.1.1 *
        skewHermitianJ E 1)) = 1 := by
      rw [← inv_eq_neg_J_mul_sigmaConjTranspose_mul_J (g := g)]
      exact g.1.mul_inv
    have h2 := congrArg (· * skewHermitianJ E 1) h1
    simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      skewHermitianJ_sq, Matrix.mul_one, neg_neg] at h2
    rwa [← Matrix.mul_assoc] at h2
  have hg_blk : g.1.1 = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks g.1.1).symm
  have hg_ct : sigmaConjTranspose σ g.1.1 =
      Matrix.fromBlocks (sigmaConjTranspose σ A) (sigmaConjTranspose σ C)
        (sigmaConjTranspose σ B) (sigmaConjTranspose σ D) := by
    rw [hg_blk]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [sigmaConjTranspose_apply]
  rw [hg_ct, hg_blk, skewHermitianJ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    at hg_dual
  have h22_dual : -(D * sigmaConjTranspose σ C) + C * sigmaConjTranspose σ D = 0 := by
    have h := congrArg Matrix.toBlocks₂₂ hg_dual
    simpa [Matrix.toBlocks_fromBlocks₂₂] using h
  have h00_dual : C 0 0 * σ (D 0 0) = D 0 0 * σ (C 0 0) := by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) E ↦ M 0 0) h22_dual
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, sigmaConjTranspose_apply, Matrix.zero_apply]
      at h00
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h00)
  have hb_herm : bM ∈ HermitianMatrixSubgroup E σ 1 := by
    rw [mem_hermitianMatrixSubgroup_iff]
    ext i j
    fin_cases i; fin_cases j
    simp only [sigmaConjTranspose_apply, bM, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Cinv, Matrix.of_apply, map_mul, map_inv₀]
    have hσc : σ (C 0 0) ≠ 0 := (map_ne_zero σ).mpr hc₀
    field_simp [hc₀, hσc]
    change σ (D 0 0) * C 0 0 = σ (C 0 0) * D 0 0
    rw [mul_comm, h00_dual, mul_comm]
  let b : HermitianMatrixSubgroup E σ 1 := ⟨bM, hb_herm⟩
  let n_b := siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b)
  let p0 : SplitUnitaryGroup E σ 1 := g * n_b⁻¹ * (siegelWeylElem E σ 1)⁻¹
  have hp0_mem : p0 ∈ SiegelParabolic E σ 1 := by
    rw [mem_siegelParabolic_iff]
    have hninv : (n_b⁻¹).1.1 = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) E) (-bM) 0 1 := by
      have hsub : (n_b⁻¹ : SplitUnitaryGroup E σ 1) =
          siegelUnipotentHom E σ 1 (Multiplicative.ofAdd (-b)) := by
        rw [← map_inv]; rfl
      rw [hsub, siegelUnipotentHom_apply]
      rfl
    have hwinv : ((siegelWeylElem E σ 1)⁻¹).1.1 =
        Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) E) (-1) 1 0 := by
      change (-skewHermitianJ E 1) = _
      rw [skewHermitianJ]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp
    change (g.1.1 * (n_b⁻¹).1.1 * ((siegelWeylElem E σ 1)⁻¹).1.1).toBlocks₂₁ = 0
    rw [hg_blk, hninv, hwinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₂₁]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
    change C * (-bM) + D = 0
    rw [Matrix.mul_neg, show C * bM = D by rw [← Matrix.mul_assoc, hCCinv, Matrix.one_mul]]
    exact neg_add_cancel D
  refine ⟨(⟨p0, hp0_mem⟩, b), ?_, ?_⟩
  · change g = p0 * siegelWeylElem E σ 1 * n_b
    simp only [p0, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨⟨p', hp'⟩, b'⟩ hEq
    have hdiff : (p'⁻¹ * p0) * siegelWeylElem E σ 1 =
        siegelWeylElem E σ 1 * siegelUnipotentHom E σ 1 (Multiplicative.ofAdd (b' - b)) := by
      have hEq' : p0 * siegelWeylElem E σ 1 * n_b =
          p' * siegelWeylElem E σ 1 * siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b') := by
        calc p0 * siegelWeylElem E σ 1 * n_b = g := by
              simp only [p0, mul_assoc, inv_mul_cancel, mul_one]
          _ = p' * siegelWeylElem E σ 1 *
                siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b') := hEq
      have hnb : siegelUnipotentHom E σ 1 (Multiplicative.ofAdd (b' - b)) =
          siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b') * n_b⁻¹ := by
        rw [ofAdd_sub, map_div, div_eq_mul_inv]
      rw [hnb, mul_assoc]
      calc p'⁻¹ * (p0 * siegelWeylElem E σ 1)
          = p'⁻¹ * (p0 * siegelWeylElem E σ 1 * n_b) * n_b⁻¹ := by
              simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = p'⁻¹ * (p' * siegelWeylElem E σ 1 *
              siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b')) * n_b⁻¹ := by rw [hEq']
        _ = siegelWeylElem E σ 1 *
              (siegelUnipotentHom E σ 1 (Multiplicative.ofAdd b') * n_b⁻¹) := by
              simp only [mul_assoc, inv_mul_cancel_left]
    let q : SplitUnitaryGroup E σ 1 := p'⁻¹ * p0
    have hq_mem : q ∈ SiegelParabolic E σ 1 :=
      (SiegelParabolic E σ 1).mul_mem ((SiegelParabolic E σ 1).inv_mem hp') hp0_mem
    have h22_eq := congrArg (fun x : SplitUnitaryGroup E σ 1 ↦ x.1.1.toBlocks₂₂) hdiff
    have hq_blk : q.1.1 =
        Matrix.fromBlocks q.1.1.toBlocks₁₁ q.1.1.toBlocks₁₂ 0 q.1.1.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks q.1.1, mem_siegelParabolic_iff.mp hq_mem]
    have hLHS : (q * siegelWeylElem E σ 1).1.1.toBlocks₂₂ = 0 := by
      change (q.1.1 * skewHermitianJ E 1).toBlocks₂₂ = 0
      rw [hq_blk, skewHermitianJ, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂]
      simp
    have hRHS : (siegelWeylElem E σ 1 *
        siegelUnipotentHom E σ 1 (Multiplicative.ofAdd (b' - b))).1.1.toBlocks₂₂ = -(b' - b).1 := by
      change (skewHermitianJ E 1 *
          (siegelUnipotentHom E σ 1 (Multiplicative.ofAdd (b' - b))).1.1).toBlocks₂₂ = _
      rw [skewHermitianJ, siegelUnipotentHom_apply, Matrix.fromBlocks_multiply,
        Matrix.toBlocks_fromBlocks₂₂]
      simp
    change _ = _ at h22_eq
    rw [hLHS, hRHS, eq_comm, neg_eq_zero] at h22_eq
    have hb_eq : b' = b := sub_eq_zero.mp (Subtype.ext h22_eq)
    subst hb_eq
    have hp_eq : p' = p0 := by
      calc p' = p' * siegelWeylElem E σ 1 * n_b * (n_b⁻¹ * (siegelWeylElem E σ 1)⁻¹) := by
            simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
        _ = g * (n_b⁻¹ * (siegelWeylElem E σ 1)⁻¹) := by rw [← hEq]
        _ = p0 := by rw [← mul_assoc]
    subst hp_eq
    rfl

end SplitUnitaryAndParabolic

/-! ### 3. Parabolic Weil Representation Action on $V^n \to \mathbb{C}$ and Theta Invariance -/

section ParabolicWeil

variable {E : Type*} [Field E] {σ : E →+* E}
variable {V : Type*} [AddCommGroup V] [Module E V]

/-- Right $\mathrm{GL}_n(E)$-action $(x \cdot a)_i = \sum_j a_{ji} x_j$ on tuples $x \in V^n$. -/
@[expose]
def rightMulTuple {n : ℕ} (a : Matrix (Fin n) (Fin n) E) (x : Fin n → V) : Fin n → V :=
  fun i ↦ ∑ j : Fin n, a j i • x j

@[simp, grind =]
theorem rightMulTuple_apply {n : ℕ} (a : Matrix (Fin n) (Fin n) E) (x : Fin n → V) (i : Fin n) :
    rightMulTuple a x i = ∑ j : Fin n, a j i • x j := rfl

theorem rightMulTuple_eq_tupleAction {n : ℕ} (a : Matrix (Fin n) (Fin n) E) (x : Fin n → V) :
    rightMulTuple a x = PaperLib.Matrix.tupleAction x a := rfl

@[simp]
theorem rightMulTuple_one {n : ℕ} (x : Fin n → V) :
    rightMulTuple (1 : Matrix (Fin n) (Fin n) E) x = x := by
  ext i
  simp [rightMulTuple_apply, Matrix.one_apply]

theorem rightMulTuple_mul {n : ℕ} (a b : Matrix (Fin n) (Fin n) E) (x : Fin n → V) :
    rightMulTuple (a * b) x = rightMulTuple b (rightMulTuple a x) := by
  ext i
  simp only [rightMulTuple_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Gram matrix covariance under right multiplication by $a \in M_n(E)$:
$\beta(x \cdot a) = a^* \beta(x) a$. -/
theorem gramMatrixTuple_rightMulTuple {n : ℕ} (B : V →ₛₗ[σ] V →ₗ[E] E)
    (a : Matrix (Fin n) (Fin n) E) (x : Fin n → V) :
    gramMatrixTuple B (rightMulTuple a x) =
      sigmaConjTranspose σ a * gramMatrixTuple B x * a := by
  ext i j
  simp only [gramMatrixTuple_apply, rightMulTuple_apply, Matrix.mul_apply,
    sigmaConjTranspose_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Parabolic Weil representation action of the Levi factor $m(a) \in M_n(E)$ on
$\Phi : V^n \to \mathbb{C}$, parameterized by the determinant character $\chi$ and modulus
$|\det a|$ raised to $m_V / 2$. -/
@[expose]
def parabolicWeilLeviAct {n : ℕ} (m_V : ℕ) (χ : Eˣ →* ℂˣ) (absDet : Eˣ →* ℝ≥0ˣ)
    (a : GL (Fin n) E) (Φ : (Fin n → V) → ℂ) (x : Fin n → V) : ℂ :=
  (χ a.det : ℂ) * ((absDet a.det : ℝ) : ℂ) ^ ((m_V : ℂ) / 2) * Φ (rightMulTuple a.1 x)

@[simp]
theorem parabolicWeilLeviAct_one {n : ℕ} (m_V : ℕ) (χ : Eˣ →* ℂˣ) (absDet : Eˣ →* ℝ≥0ˣ)
    (Φ : (Fin n → V) → ℂ) :
    parabolicWeilLeviAct m_V χ absDet (1 : GL (Fin n) E) Φ = Φ := by
  ext x
  simp [parabolicWeilLeviAct]

theorem parabolicWeilLeviAct_mul {n : ℕ} (m_V : ℕ) (χ : Eˣ →* ℂˣ) (absDet : Eˣ →* ℝ≥0ˣ)
    (a₁ a₂ : GL (Fin n) E) (Φ : (Fin n → V) → ℂ) :
    parabolicWeilLeviAct m_V χ absDet (a₁ * a₂) Φ =
      parabolicWeilLeviAct m_V χ absDet a₁ (parabolicWeilLeviAct m_V χ absDet a₂ Φ) := by
  ext x
  have hdet : (a₁ * a₂).det = a₁.det * a₂.det := map_mul Matrix.GeneralLinearGroup.det a₁ a₂
  simp only [parabolicWeilLeviAct, hdet, map_mul, Units.val_mul, NNReal.coe_mul,
    Complex.ofReal_mul, rightMulTuple_mul]
  have h1 : 0 ≤ (absDet a₁.det : ℝ) := NNReal.coe_nonneg _
  have h2 : 0 ≤ (absDet a₂.det : ℝ) := NNReal.coe_nonneg _
  rw [Complex.mul_cpow_ofReal_nonneg h1 h2]
  ring

/-- Parabolic Weil representation action of a unipotent element $n(b)$ ($b \in M_n(E)$) via an
additive character $\psi : E \to \mathbb{C}$:
$(\omega(n(b))\Phi)(x) = \psi(\mathrm{tr}(b \beta(x)))\, \Phi(x)$. -/
@[expose]
def parabolicWeilUnipotentAct {n : ℕ} (ψ : E → ℂ) (B : V →ₛₗ[σ] V →ₗ[E] E)
    (b : Matrix (Fin n) (Fin n) E) (Φ : (Fin n → V) → ℂ) (x : Fin n → V) : ℂ :=
  ψ (Matrix.trace (b * gramMatrixTuple B x)) * Φ x

theorem parabolicWeilUnipotentAct_zero {n : ℕ} {ψ : E → ℂ} (hψ0 : ψ 0 = 1)
    (B : V →ₛₗ[σ] V →ₗ[E] E) (Φ : (Fin n → V) → ℂ) :
    parabolicWeilUnipotentAct ψ B (0 : Matrix (Fin n) (Fin n) E) Φ = Φ := by
  ext x
  simp [parabolicWeilUnipotentAct, hψ0]

theorem parabolicWeilUnipotentAct_add {n : ℕ} {ψ : E → ℂ}
    (hψ_add : ∀ u v : E, ψ (u + v) = ψ u * ψ v)
    (B : V →ₛₗ[σ] V →ₗ[E] E) (b₁ b₂ : Matrix (Fin n) (Fin n) E) (Φ : (Fin n → V) → ℂ) :
    parabolicWeilUnipotentAct ψ B (b₁ + b₂) Φ =
      parabolicWeilUnipotentAct ψ B b₁ (parabolicWeilUnipotentAct ψ B b₂ Φ) := by
  ext x
  simp only [parabolicWeilUnipotentAct, Matrix.add_mul, Matrix.trace_add, hψ_add]
  ring

/-- **Parabolic Weil Compatibility Law**: the Levi and unipotent actions satisfy the exact
semidirect-product intertwining $\omega(m(a)) \omega(n(b)) \Phi =
\omega(n(a b a^*)) \omega(m(a)) \Phi$. -/
theorem parabolicWeilLeviAct_parabolicWeilUnipotentAct {n : ℕ} (m_V : ℕ) (χ : Eˣ →* ℂˣ)
    (absDet : Eˣ →* ℝ≥0ˣ) (ψ : E → ℂ) (B : V →ₛₗ[σ] V →ₗ[E] E)
    (a : GL (Fin n) E) (b : Matrix (Fin n) (Fin n) E) (Φ : (Fin n → V) → ℂ) :
    parabolicWeilLeviAct m_V χ absDet a (parabolicWeilUnipotentAct ψ B b Φ) =
      parabolicWeilUnipotentAct ψ B (a.1 * b * sigmaConjTranspose σ a.1)
        (parabolicWeilLeviAct m_V χ absDet a Φ) := by
  ext x
  simp only [parabolicWeilLeviAct, parabolicWeilUnipotentAct, gramMatrixTuple_rightMulTuple]
  have htr : Matrix.trace (b * (sigmaConjTranspose σ a.1 * gramMatrixTuple B x * a.1)) =
      Matrix.trace (a.1 * b * sigmaConjTranspose σ a.1 * gramMatrixTuple B x) := by
    calc Matrix.trace (b * (sigmaConjTranspose σ a.1 * gramMatrixTuple B x * a.1))
        = Matrix.trace ((b * sigmaConjTranspose σ a.1 * gramMatrixTuple B x) * a.1) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (a.1 * (b * sigmaConjTranspose σ a.1 * gramMatrixTuple B x)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (a.1 * b * sigmaConjTranspose σ a.1 * gramMatrixTuple B x) := by
          simp only [Matrix.mul_assoc]
  rw [htr]
  ring

/-- Left action of the isometry group $U(V, B)$ on functions $\Phi : V^n \to \mathbb{C}$ by
$(h \cdot \Phi)(x) = \Phi(h^{-1} x)$. -/
@[expose]
def isometryActTuple {n : ℕ} {B : V →ₛₗ[σ] V →ₗ[E] E} (h : sesqIsometryGroup B)
    (Φ : (Fin n → V) → ℂ) (x : Fin n → V) : ℂ :=
  Φ (fun i ↦ ((h⁻¹ : sesqIsometryGroup B) : V ≃ₗ[E] V) (x i))

theorem isometryActTuple_comm_rightMulTuple {n : ℕ} (g : V ≃ₗ[E] V)
    (a : Matrix (Fin n) (Fin n) E) (x : Fin n → V) :
    (fun i ↦ g (rightMulTuple a x i)) = rightMulTuple a (fun j ↦ g (x j)) := by
  ext i
  simp [rightMulTuple_apply, map_sum, map_smul]

theorem isometryActTuple_comm_levi {n : ℕ} (m_V : ℕ) (χ : Eˣ →* ℂˣ) (absDet : Eˣ →* ℝ≥0ˣ)
    {B : V →ₛₗ[σ] V →ₗ[E] E} (h : sesqIsometryGroup B) (a : GL (Fin n) E)
    (Φ : (Fin n → V) → ℂ) :
    isometryActTuple h (parabolicWeilLeviAct m_V χ absDet a Φ) =
      parabolicWeilLeviAct m_V χ absDet a (isometryActTuple h Φ) := by
  ext x
  simp only [isometryActTuple, parabolicWeilLeviAct]
  rw [isometryActTuple_comm_rightMulTuple]

theorem isometryActTuple_comm_unipotent {n : ℕ} (ψ : E → ℂ) {B : V →ₛₗ[σ] V →ₗ[E] E}
    (h : sesqIsometryGroup B) (b : Matrix (Fin n) (Fin n) E) (Φ : (Fin n → V) → ℂ) :
    isometryActTuple h (parabolicWeilUnipotentAct ψ B b Φ) =
      parabolicWeilUnipotentAct ψ B b (isometryActTuple h Φ) := by
  ext x
  simp only [isometryActTuple, parabolicWeilUnipotentAct, gramMatrixTuple_smul]

/-- Finite theta sum $\Theta_S(\Phi) = \sum_{x \in S} \Phi(x)$ over a finite subset
$S \subseteq V^n$. -/
@[expose]
def thetaFiniteSum {n : ℕ} (S : Finset (Fin n → V)) (Φ : (Fin n → V) → ℂ) : ℂ :=
  ∑ x ∈ S, Φ x

/-- $U(V, B)$-invariance of finite theta sums $\Theta_S(h \cdot \Phi) = \Theta_S(\Phi)$ whenever
$S \subseteq V^n$ is stable under $U(V, B)$. -/
theorem thetaFiniteSum_isometryActTuple {n : ℕ} {B : V →ₛₗ[σ] V →ₗ[E] E}
    {S : Finset (Fin n → V)} (h : sesqIsometryGroup B)
    (hS : ∀ x ∈ S, (fun i ↦ ((h⁻¹ : sesqIsometryGroup B) : V ≃ₗ[E] V) (x i)) ∈ S)
    (Φ : (Fin n → V) → ℂ) :
    thetaFiniteSum S (isometryActTuple h Φ) = thetaFiniteSum S Φ := by
  classical
  let f : (Fin n → V) → (Fin n → V) :=
    fun x i ↦ ((h⁻¹ : sesqIsometryGroup B) : V ≃ₗ[E] V) (x i)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    ext i
    exact ((h⁻¹ : sesqIsometryGroup B) : V ≃ₗ[E] V).injective (congrFun hxy i)
  have hmap : S.image f = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hS x hx
    · rw [Finset.card_image_of_injective S hf_inj]
  change ∑ x ∈ S, Φ (f x) = ∑ x ∈ S, Φ x
  rw [← Finset.sum_image (f := Φ) (fun x _ y _ hxy ↦ hf_inj hxy), hmap]

end ParabolicWeil

/-! ### 4. Diagonal Hermitian Spaces over $\mathbb{Q}(\sqrt{-3})$ and $U(2, 1) \times U(1, 1)$
Witness -/

section DiagonalHermitianSpaces

/-- The imaginary quadratic field $K = \mathbb{Q}(\sqrt{-3})$. -/
abbrev quadNeg3 : Type := QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0

/-- Complex conjugation on $\mathbb{Q}(\sqrt{-3})$, sending $\sqrt{-3} \mapsto -\sqrt{-3}$. -/
def conjNeg3 : quadNeg3 ≃ₐ[ℚ] quadNeg3 :=
  NumberField.quadraticConj (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -(3 : ℕ)))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -(3 : ℕ)))

/-- `conjNeg3` is a nontrivial $\mathbb{Q}$-automorphism of $\mathbb{Q}(\sqrt{-3})$. -/
theorem conjNeg3_ne_one : conjNeg3 ≠ 1 :=
  NumberField.quadraticConj_ne_one
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -(3 : ℕ)))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -(3 : ℕ)))

/-- `conjNeg3` is an involution on $\mathbb{Q}(\sqrt{-3})$. -/
theorem conjNeg3_involutive : Function.Involutive conjNeg3 :=
  NumberField.quadraticConj_involutive
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -(3 : ℕ)))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -(3 : ℕ)))

/-- Generator identities in $\mathbb{Q}(\sqrt{-3})$ for $\omega = \sqrt{-3}$: $\omega^2 = -3$ and
$\overline{\omega} = -\omega$. -/
theorem quadNeg3_omega_props :
    let δ : quadNeg3 := QuadraticAlgebra.omega
    δ ^ 2 = algebraMap ℚ quadNeg3 (-3 : ℚ) ∧ conjNeg3 δ = -δ := by
  let θ :=
    NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -(3 : ℕ)))
  have hθ : (θ : quadNeg3) = QuadraticAlgebra.omega := NumberField.algebraMap_integralSqrt _
  refine ⟨?_, ?_⟩
  · rw [QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -(3 : ℕ)),
      IsScalarTower.algebraMap_apply ℤ ℚ quadNeg3]
    norm_num
  · rw [← hθ]
    exact NumberField.quadraticConj_gen
      (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -(3 : ℕ)))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -(3 : ℕ)))

/-- Diagonal Hermitian space on `Fin n → K` with form $\sum_i \varepsilon_i x_i \sigma(y_i)$ for
unit signs $\varepsilon : \mathrm{Fin}\,n \to \{\pm 1\}$. -/
@[expose]
def diagHermitianSpace {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K)
    (hσ : Function.Involutive σ) {n : ℕ} (sgn : Fin n → ℤˣ) :
    UnitaryShimura.HermitianSpace K σ (Fin n → K) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i : Fin n, ((sgn i : ℤ) : K) * x i * σ (y i)
          map_add' := fun y₁ y₂ ↦ by
            simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a y ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ((sgn i : ℤ) : K) * x i * (σ a * σ (y i)) =
              σ a * (((sgn i : ℤ) : K) * x i * σ (y i))
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        change (∑ i, ((sgn i : ℤ) : K) * (x₁ i + x₂ i) * σ (y i)) =
          (∑ i, ((sgn i : ℤ) : K) * x₁ i * σ (y i)) +
            (∑ i, ((sgn i : ℤ) : K) * x₂ i * σ (y i))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun a x ↦ by
        ext y
        change (∑ i, ((sgn i : ℤ) : K) * (a * x i) * σ (y i)) =
          a * (∑ i, ((sgn i : ℤ) : K) * x i * σ (y i))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  symm := fun x y ↦ by
    change (∑ i, ((sgn i : ℤ) : K) * y i * σ (x i)) =
      σ (∑ i, ((sgn i : ℤ) : K) * x i * σ (y i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, map_intCast, hσ (y i)]
    ring
  nondegenerate := fun x hx ↦ by
    ext i
    have hi := hx (Pi.single i (1 : K))
    change ∑ j, ((sgn j : ℤ) : K) * x j * σ ((Pi.single i (1 : K) : Fin n → K) j) = 0 at hi
    rw [Finset.sum_eq_single i] at hi
    · rw [Pi.single_eq_same, map_one, mul_one] at hi
      have hsgn : ((sgn i : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (sgn i) with h | h <;> rw [h] <;> simp
      exact (mul_eq_zero.mp hi).resolve_left hsgn
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim

@[simp, grind =]
theorem diagHermitianSpace_form {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K)
    (hσ : Function.Involutive σ) {n : ℕ} (sgn : Fin n → ℤˣ) (x y : Fin n → K) :
    (diagHermitianSpace σ hσ sgn).form x y = ∑ i : Fin n, ((sgn i : ℤ) : K) * x i * σ (y i) :=
  rfl

/-- Concrete signature-$(1, 1)$ Hermitian space over $\mathbb{Q}(\sqrt{-3})$ with diagonal form
$x_0 \overline{y_0} - x_1 \overline{y_1}$. -/
@[expose]
def sig11Space : UnitaryShimura.HermitianSpace quadNeg3 conjNeg3 (Fin 2 → quadNeg3) :=
  diagHermitianSpace conjNeg3 conjNeg3_involutive ![1, -1]

theorem sig11Space_def :
    sig11Space = diagHermitianSpace conjNeg3 conjNeg3_involutive ![1, -1] := rfl

/-- Concrete signature-$(2, 1)$ Hermitian space over $\mathbb{Q}(\sqrt{-3})$ with diagonal form
$x_0 \overline{y_0} + x_1 \overline{y_1} - x_2 \overline{y_2}$. -/
@[expose]
def sig21Space : UnitaryShimura.HermitianSpace quadNeg3 conjNeg3 (Fin 3 → quadNeg3) :=
  diagHermitianSpace conjNeg3 conjNeg3_involutive ![1, 1, -1]

theorem sig21Space_def :
    sig21Space = diagHermitianSpace conjNeg3 conjNeg3_involutive ![1, 1, -1] := rfl

/-- Concrete $U(2, 1) \times U(1, 1)$ convergent-range witness on `sig21Space` over
$E = \mathbb{Q}(\sqrt{-3})$ ($m = 3$, Witt index $r_V = 1$, $n = 1$, basepoint $s_0 = 1$,
$\kappa = 1$, and isotropic vector `![1, 0, 1]` together with nondegenerate value $\beta = 7$). -/
theorem sig21Space_isWeilConvergent_u11 :
    let B := sesqFormOfHermitianSpace sig21Space
    let v₀ : Fin 3 → quadNeg3 := ![1, 0, 1]
    Module.finrank quadNeg3 (Fin 3 → quadNeg3) = 3 ∧
      B v₀ v₀ = 0 ∧ v₀ ≠ 0 ∧
      hermitianWittIndex B = 1 ∧
      IsWeilConvergent 3 (hermitianWittIndex B) 1 ∧
      siegelWeilBasePoint 3 1 = 1 ∧
      siegelWeilRegimeKappa 3 1 = 1 ∧
      ∃ x : Fin 1 → (Fin 3 → quadNeg3),
        gramMatrixTuple B x = !![algebraMap ℚ quadNeg3 7] := by
  let B := sesqFormOfHermitianSpace sig21Space
  let v₀ : Fin 3 → quadNeg3 := ![1, 0, 1]
  have hv₀_iso : B v₀ v₀ = 0 := by
    change sig21Space.form v₀ v₀ = 0
    rw [sig21Space_def, diagHermitianSpace_form, Fin.sum_univ_three]
    simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [v₀] at h
  have hr_ge : 1 ≤ hermitianWittIndex B := by
    let S := Submodule.span quadNeg3 ({v₀} : Set (Fin 3 → quadNeg3))
    have hS_iso : S.IsTotallyIsotropic B := by
      rw [Submodule.isTotallyIsotropic_iff]
      intro x hx y hy
      rw [Submodule.mem_span_singleton] at hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
        hv₀_iso, mul_zero]
    have hS_dim : Module.finrank quadNeg3 S = 1 :=
      finrank_span_singleton hv₀_ne
    rw [← hS_dim]
    exact finrank_le_hermitianWittIndex hS_iso
  have hr_le : 2 * hermitianWittIndex B ≤
      Module.finrank quadNeg3 (Fin 3 → quadNeg3) :=
    two_mul_hermitianWittIndex_le_finrank conjNeg3_involutive
      (nondegenerate_sesqFormOfHermitianSpace sig21Space)
  have hfin : Module.finrank quadNeg3 (Fin 3 → quadNeg3) = 3 :=
    Module.finrank_fin_fun quadNeg3
  have hr_eq : hermitianWittIndex B = 1 := by omega
  have hconv : IsWeilConvergent 3 (hermitianWittIndex B) 1 := by
    rw [hr_eq, isWeilConvergent_iff]
    right; omega
  have hs0 : siegelWeilBasePoint 3 1 = 1 := by
    simp only [siegelWeilBasePoint]
    norm_num
  have hkap : siegelWeilRegimeKappa 3 1 = 1 := siegelWeilRegimeKappa_of_two_mul_lt (by norm_num)
  let w : Fin 3 → quadNeg3 := ![2, 2, 1]
  have hw_val : B w w = algebraMap ℚ quadNeg3 7 := by
    change sig21Space.form w w = algebraMap ℚ quadNeg3 7
    rw [sig21Space_def, diagHermitianSpace_form, Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, map_ofNat, map_one]
    rw [← map_ofNat (algebraMap ℚ quadNeg3) 7]
    norm_num
  refine ⟨hfin, hv₀_iso, hv₀_ne, hr_eq, hconv, hs0, hkap, fun _ ↦ w, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i; fin_cases j
  exact hw_val

end DiagonalHermitianSpaces

end PaperLib.UnitarySiegelWeil

end
