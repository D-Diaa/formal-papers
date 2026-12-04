module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bruhat Constant-Term Calculus for Unitary Siegel Eisenstein Series

This module develops the classical Bruhat double-coset filtration, partial Hecke $L$-ratio
intertwining calculus, Langlands central exponent shifts, and constant-term decomposition of
Siegel Eisenstein series $E(h, s, f)$ on quasi-split unitary groups $U(m, m)(\mathbb{A}_F)$ along
every standard maximal parabolic subgroup $P_r = M_r N_r$ ($1 \le r \le m$) associated to a
quadratic extension $E/F$ with quadratic character $\omega_{E/F}$, following Kudla and Rallis
(1994, Sections 1 and 2) and Tan (1999, Section 2, Proposition 2.2).

## Main results

1. Concrete skew-Hermitian forms $J_m$, Siegel Levi and Hermitian unipotent blocks, maximal
   parabolic Levi embeddings $M_r \cong \mathrm{GL}_r \times U(m - r, m - r)$ guarded by
   $r \le m$, and reindexed concrete realizations on $4 \times 4$ and $6 \times 6$ matrices for
   $U(2, 2)$ and $U(3, 3)$.
2. Explicit Bruhat double-coset representatives $w_k \in U(m, m)$ ($0 \le k \le r \le m$),
   unitarity, skew-unitarity, trace separation of the $r + 1$ double cosets, isotropic flag
   intersection dimensions, and exact $F$-dimension identities for $N_r = N_{r, k}^+ \rtimes
   N_{r, k}^-$ and parabolic stabilizers $P_r^{(k)} = M_{r, k} \ltimes N_{r, k}^+$.
3. Partial Hecke $L$-series supplies, stage-by-stage multiplicative cocycle laws, telescoping
   longest-element factorization $C_{m - r + k}^S = C_{m - r}^S \cdot c_{m, r, k}^S$, Siegel and
   Klingen specializations, holomorphy on punctured non-polar domains, and exact local Euler
   factor evaluations of unramified Gindikin-Karpelevich root products.
4. Unnormalized and $\delta_{P_r}^{1/2}$-normalized Langlands central exponents $\Lambda_{r, k}(s)$
   along $A_{M_r}$, Weyl-Jacobian decomposition, functional-equation symmetry $(k, s) \mapsto
   (r - k, -s)$, and square-integrability negativity criteria across residual poles.
5. Linear constant-term summation $E_{P_r}(h, s, f) = \sum_{k = 0}^r \mathcal{E}_{r, k}(h, s,
   M_{w_k}(s) f)$ on finite-dimensional section modules, boundary cell splitting, residue
   collapse to the deepest Bruhat cell $k = r$, and concrete non-scalar ground evaluations on
   $U(2, 2)$ ($r = 1, 2$) and $U(3, 3)$ ($r = 1, 2, 3$).
-/

@[expose] public section

namespace NumberTheory.Automorphic.ParabolicSiegelTerm

open Complex Finset Matrix
open scoped BigOperators Topology

/-! ### 1. Skew-Hermitian Forms, Siegel Blocks, and Maximal Parabolic Levi Embeddings -/

section SkewHermitianAndParabolicLevi

/-- The standard split skew-Hermitian $2m \times 2m$ block matrix
$J_m = \begin{pmatrix} 0 & I_m \\ -I_m & 0 \end{pmatrix}$ over a commutative ring $R$. -/
def skewForm (R : Type*) [CommRing R] (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- Definitional block unfolding of the split skew-Hermitian form $J_m$. -/
theorem skewForm_def (R : Type*) [CommRing R] (m : ℕ) :
    skewForm R m = Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) 1 (-1) 0 := rfl
/-- Conjugate-transpose skew-symmetry $J_m^{\mathrm{H}} = -J_m$ over any star ring $R$. -/
@[scoped simp] theorem skewForm_conjTranspose {R : Type*} [CommRing R] [StarRing R] (m : ℕ) :
    (skewForm R m)ᴴ = -skewForm R m := by
  rw [skewForm_def, fromBlocks_conjTranspose, fromBlocks_neg]
  simp
/-- Square identity $J_m^2 = -I_{2m}$ for the split skew-Hermitian form $J_m$. -/
@[scoped simp] theorem skewForm_mul_self {R : Type*} [CommRing R] (m : ℕ) :
    skewForm R m * skewForm R m = -1 := by
  rw [skewForm_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp
/-- Left inverse relation $(-J_m) J_m = I_{2m}$ over every commutative ring. -/
theorem neg_skewForm_mul_self {R : Type*} [CommRing R] (m : ℕ) :
    -skewForm R m * skewForm R m = 1 := by rw [neg_mul, skewForm_mul_self, neg_neg]
/-- Right inverse relation $J_m (-J_m) = I_{2m}$ over every commutative ring. -/
theorem mul_neg_skewForm_self {R : Type*} [CommRing R] (m : ℕ) :
    skewForm R m * (-skewForm R m) = 1 := by rw [mul_neg, skewForm_mul_self, neg_neg]
/-- Reindexed $4 \times 4$ split skew-Hermitian matrix $J_{2, 2}$ for $U(2, 2)$. -/
def skewFormFour (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  (skewForm R 2).submatrix (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm
/-- Reindexed $6 \times 6$ split skew-Hermitian matrix $J_{3, 3}$ for $U(3, 3)$. -/
def skewFormSix (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  (skewForm R 3).submatrix (finSumFinEquiv (m := 3) (n := 3)).symm
    (finSumFinEquiv (m := 3) (n := 3)).symm
/-- Square identity $J_{2, 2}^2 = -I_4$ for the $4 \times 4$ form of $U(2, 2)$. -/
theorem skewFormFour_mul_self {R : Type*} [CommRing R] :
    skewFormFour R * skewFormFour R = -1 := by
  rw [skewFormFour, submatrix_mul_equiv, skewForm_mul_self]
  ext i j
  simp [Matrix.one_apply]
/-- Square identity $J_{3, 3}^2 = -I_6$ for the $6 \times 6$ form of $U(3, 3)$. -/
theorem skewFormSix_mul_self {R : Type*} [CommRing R] : skewFormSix R * skewFormSix R = -1 := by
  rw [skewFormSix, submatrix_mul_equiv, skewForm_mul_self]
  ext i j
  simp [Matrix.one_apply]
/-- Skew-Hermitian unitary preservation predicate $g^{\mathrm{H}} J_m g = J_m$ defining
$U(m, m)(R)$. -/
def IsSkewUnitary {R : Type*} [CommRing R] [StarRing R] (m : ℕ)
    (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) : Prop :=
  gᴴ * skewForm R m * g = skewForm R m
/-- Definitional unfolding of the skew-Hermitian unitary predicate $g^{\mathrm{H}} J_m g = J_m$. -/
theorem isSkewUnitary_def {R : Type*} [CommRing R] [StarRing R] (m : ℕ)
    (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    IsSkewUnitary m g ↔ gᴴ * skewForm R m * g = skewForm R m := Iff.rfl
/-- The identity matrix $I_{2m}$ belongs to $U(m, m)(R)$. -/
@[scoped simp] theorem isSkewUnitary_one {R : Type*} [CommRing R] [StarRing R] (m : ℕ) :
    IsSkewUnitary m (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) := by
  rw [isSkewUnitary_def]
  simp
/-- Multiplicative closure of $U(m, m)(R)$: if $g_1$ and $g_2$ preserve $J_m$, so does $g_1 g_2$. -/
theorem isSkewUnitary_mul {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R}
    (hg₁ : IsSkewUnitary m g₁) (hg₂ : IsSkewUnitary m g₂) :
    IsSkewUnitary m (g₁ * g₂) := by
  rw [isSkewUnitary_def] at hg₁ hg₂ ⊢
  calc
    (g₁ * g₂)ᴴ * skewForm R m * (g₁ * g₂)
        = g₂ᴴ * (g₁ᴴ * skewForm R m * g₁) * g₂ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = g₂ᴴ * skewForm R m * g₂ := by rw [hg₁]
    _ = skewForm R m := hg₂
/-- The longest Siegel Weyl element $J_m$ preserves $J_m$. -/
theorem isSkewUnitary_skewForm {R : Type*} [CommRing R] [StarRing R] (m : ℕ) :
    IsSkewUnitary m (skewForm R m) := by
  rw [isSkewUnitary_def, skewForm_conjTranspose, neg_mul, skewForm_mul_self, neg_neg, one_mul]
/-- Standard Siegel Levi block matrix
$m_S(a, b) = \begin{pmatrix} a & 0 \\ 0 & b^{\mathrm{H}} \end{pmatrix}$ in $M_{2m}(R)$. -/
def siegelLevi {R : Type*} [CommRing R] [StarRing R] (m : ℕ) (a b : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := Matrix.fromBlocks a 0 0 bᴴ
/-- Identity specialization $m_S(I_m, I_m) = I_{2m}$ for the Siegel Levi embedding. -/
@[scoped simp] theorem siegelLevi_one {R : Type*} [CommRing R] [StarRing R] (m : ℕ) :
    siegelLevi m (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by
  rw [siegelLevi, conjTranspose_one, fromBlocks_one]
/-- Contragredient multiplication law $m_S(a_1, b_1) m_S(a_2, b_2) = m_S(a_1 a_2, b_2 b_1)$ for
Siegel Levi blocks. -/
theorem siegelLevi_mul {R : Type*} [CommRing R] [StarRing R] (m : ℕ)
    (a₁ b₁ a₂ b₂ : Matrix (Fin m) (Fin m) R) :
    siegelLevi m a₁ b₁ * siegelLevi m a₂ b₂ = siegelLevi m (a₁ * a₂) (b₂ * b₁) := by
  rw [siegelLevi, siegelLevi, siegelLevi, fromBlocks_multiply, conjTranspose_mul]
  simp
/-- Every Siegel Levi block $m_S(a, b)$ with $b a = I_m$ belongs to $U(m, m)(R)$. -/
theorem isSkewUnitary_siegelLevi {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {a b : Matrix (Fin m) (Fin m) R} (hba : b * a = 1) :
    IsSkewUnitary m (siegelLevi m a b) := by
  have habH : aᴴ * bᴴ = 1 := by rw [← conjTranspose_mul, hba, conjTranspose_one]
  rw [isSkewUnitary_def, siegelLevi, skewForm_def, fromBlocks_conjTranspose,
    conjTranspose_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp [habH, hba]
/-- Standard Siegel unipotent block matrix
$n_S(u) = \begin{pmatrix} I_m & u \\ 0 & I_m \end{pmatrix}$ in $M_{2m}(R)$. -/
def siegelUnip {R : Type*} [CommRing R] (m : ℕ) (u : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := Matrix.fromBlocks 1 u 0 1
/-- Zero unipotent parameter yields the identity matrix $n_S(0) = I_{2m}$. -/
@[scoped simp] theorem siegelUnip_zero {R : Type*} [CommRing R] (m : ℕ) :
    siegelUnip m (0 : Matrix (Fin m) (Fin m) R) = 1 := by rw [siegelUnip, fromBlocks_one]
/-- Additive group law $n_S(u_1) n_S(u_2) = n_S(u_1 + u_2)$ on the Siegel unipotent radical. -/
theorem siegelUnip_add {R : Type*} [CommRing R] (m : ℕ) (u₁ u₂ : Matrix (Fin m) (Fin m) R) :
    siegelUnip m u₁ * siegelUnip m u₂ = siegelUnip m (u₁ + u₂) := by
  rw [siegelUnip, siegelUnip, siegelUnip, fromBlocks_multiply]
  simp [add_comm]
/-- Exact characterization of Siegel unipotent elements in $U(m, m)(R)$: $n_S(u)$ preserves $J_m$
if and only if $u^{\mathrm{H}} = u$ ($u$ is Hermitian). -/
theorem isSkewUnitary_siegelUnip_iff {R : Type*} [CommRing R] [StarRing R] (m : ℕ)
    (u : Matrix (Fin m) (Fin m) R) :
    IsSkewUnitary m (siegelUnip m u) ↔ uᴴ = u := by
  rw [isSkewUnitary_def, siegelUnip, skewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, mul_zero, add_zero, mul_one, zero_mul,
    zero_add, one_mul, neg_mul, fromBlocks_inj, true_and]
  rw [neg_add_eq_zero]
  exact eq_comm
/-- Exact Levi conjugation law $m_S(a, b) n_S(u) m_S(b, a) = n_S(a u a^{\mathrm{H}})$ when
$a b = I_m$. -/
theorem siegelLevi_conj_siegelUnip {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {a b u : Matrix (Fin m) (Fin m) R} (hab : a * b = 1) :
    siegelLevi m a b * siegelUnip m u * siegelLevi m b a = siegelUnip m (a * u * aᴴ) := by
  have hbaH : bᴴ * aᴴ = 1 := by rw [← conjTranspose_mul, hab, conjTranspose_one]
  rw [siegelLevi, siegelUnip, siegelLevi, siegelUnip, fromBlocks_multiply, fromBlocks_multiply]
  simp [hab, hbaH, Matrix.mul_assoc]
/-- Canonical index equivalence splitting $\mathrm{Fin}\,m$ into $\mathrm{Fin}\,r \oplus
\mathrm{Fin}(m - r)$ under $r \le m$. -/
def parabolicHalfEquiv (m r : ℕ) (hr : r ≤ m) : Fin r ⊕ Fin (m - r) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
/-- Full polarized index equivalence $(\mathrm{Fin}\,r \oplus \mathrm{Fin}(m - r)) \oplus
(\mathrm{Fin}\,r \oplus \mathrm{Fin}(m - r)) \simeq \mathrm{Fin}\,m \oplus \mathrm{Fin}\,m$. -/
def parabolicIndexEquiv (m r : ℕ) (hr : r ≤ m) :
    (Fin r ⊕ Fin (m - r)) ⊕ (Fin r ⊕ Fin (m - r)) ≃ Fin m ⊕ Fin m :=
  Equiv.sumCongr (parabolicHalfEquiv m r hr) (parabolicHalfEquiv m r hr)
/-- Reindexing the split skew-Hermitian form along $P_r$ recovers $J_m$. -/
theorem reindex_parabolic_skewForm {R : Type*} [CommRing R] (m r : ℕ) (hr : r ≤ m) :
    Matrix.reindex (parabolicIndexEquiv m r hr) (parabolicIndexEquiv m r hr)
      (Matrix.fromBlocks (0 : Matrix (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (m - r)) R) 1 (-1) 0) =
      skewForm R m := by
  ext i j
  rcases i with i₁ | i₂
  · rcases j with j₁ | j₂
    · simp [skewForm, parabolicIndexEquiv]
    · simp [skewForm, parabolicIndexEquiv, Matrix.one_apply]
  · rcases j with j₁ | j₂
    · simp [skewForm, parabolicIndexEquiv, Matrix.one_apply]
    · simp [skewForm, parabolicIndexEquiv]
/-- Unreindexed $4 \times 4$ block Levi matrix of $M_r \cong \mathrm{GL}_r \times U(m - r, m - r)$
built from $(a, b^{\mathrm{H}})$ on $\mathrm{Fin}\,r$ and four $(m - r) \times (m - r)$ blocks. -/
def rawParabolicLevi {R : Type*} [CommRing R] [StarRing R] (q r : ℕ)
    (a b : Matrix (Fin r) (Fin r) R) (h₁₁ h₁₂ h₂₁ h₂₂ : Matrix (Fin q) (Fin q) R) :
    Matrix ((Fin r ⊕ Fin q) ⊕ (Fin r ⊕ Fin q)) ((Fin r ⊕ Fin q) ⊕ (Fin r ⊕ Fin q)) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks a 0 0 h₁₁) (Matrix.fromBlocks 0 0 0 h₁₂)
    (Matrix.fromBlocks 0 0 0 h₂₁) (Matrix.fromBlocks bᴴ 0 0 h₂₂)
/-- Concrete maximal parabolic Levi matrix $m_r(a, b, h_0) \in M_{2m}(R)$ embedding
$\mathrm{GL}_r \times U(m - r, m - r)$ into $U(m, m)$ for $r \le m$. -/
def parabolicLevi {R : Type*} [CommRing R] [StarRing R] (m r : ℕ) (hr : r ≤ m)
    (a b : Matrix (Fin r) (Fin r) R)
    (h₁₁ h₁₂ h₂₁ h₂₂ : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.reindex (parabolicIndexEquiv m r hr) (parabolicIndexEquiv m r hr)
    (rawParabolicLevi (m - r) r a b h₁₁ h₁₂ h₂₁ h₂₂)
/-- Identity specialization $m_r(I_r, I_r, I_{2(m - r)}) = I_{2m}$ for maximal parabolic Levi
blocks. -/
@[scoped simp]
theorem parabolicLevi_one {R : Type*} [CommRing R] [StarRing R] (m r : ℕ) (hr : r ≤ m) :
    parabolicLevi m r hr (1 : Matrix (Fin r) (Fin r) R) 1 1 0 0 1 = 1 := by
  have hraw : rawParabolicLevi (m - r) r (1 : Matrix (Fin r) (Fin r) R) 1 1 0 0 1 = 1 := by
    rw [rawParabolicLevi, conjTranspose_one, fromBlocks_one, fromBlocks_zero, fromBlocks_one]
  rw [parabolicLevi, hraw]
  ext i j
  simp [Matrix.one_apply]
/-- Block product formula showing maximal parabolic Levi matrices respect the direct product group
law of $\mathrm{GL}_r \times U(m - r, m - r)$. -/
theorem parabolicLevi_mul {R : Type*} [CommRing R] [StarRing R] (m r : ℕ) (hr : r ≤ m)
    (a₁ b₁ a₂ b₂ : Matrix (Fin r) (Fin r) R)
    (x₁₁ x₁₂ x₂₁ x₂₂ y₁₁ y₁₂ y₂₁ y₂₂ : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    parabolicLevi m r hr a₁ b₁ x₁₁ x₁₂ x₂₁ x₂₂ *
      parabolicLevi m r hr a₂ b₂ y₁₁ y₁₂ y₂₁ y₂₂ =
      parabolicLevi m r hr (a₁ * a₂) (b₂ * b₁)
        (x₁₁ * y₁₁ + x₁₂ * y₂₁) (x₁₁ * y₁₂ + x₁₂ * y₂₂)
        (x₂₁ * y₁₁ + x₂₂ * y₂₁) (x₂₁ * y₁₂ + x₂₂ * y₂₂) := by
  simp only [parabolicLevi, reindex_apply, submatrix_mul_equiv]
  congr 1
  simp [rawParabolicLevi, fromBlocks_multiply, fromBlocks_add, conjTranspose_mul]
/-- Every maximal parabolic Levi block $m_r(a, b, h_0)$ with $b a = I_r$ and
$h_0 = \begin{pmatrix} h_{11} & h_{12} \\ h_{21} & h_{22} \end{pmatrix} \in U(m - r, m - r)(R)$
belongs to $U(m, m)(R)$. -/
theorem isSkewUnitary_parabolicLevi {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    (hr : r ≤ m) {a b : Matrix (Fin r) (Fin r) R}
    {h₁₁ h₁₂ h₂₁ h₂₂ : Matrix (Fin (m - r)) (Fin (m - r)) R} (hba : b * a = 1)
    (hh₀ : IsSkewUnitary (m - r) (Matrix.fromBlocks h₁₁ h₁₂ h₂₁ h₂₂)) :
    IsSkewUnitary m (parabolicLevi m r hr a b h₁₁ h₁₂ h₂₁ h₂₂) := by
  have habH : aᴴ * bᴴ = 1 := by rw [← conjTranspose_mul, hba, conjTranspose_one]
  rw [isSkewUnitary_def, skewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply] at hh₀
  simp only [mul_zero, mul_one, mul_neg, neg_mul, add_zero, zero_add, fromBlocks_inj] at hh₀
  rcases hh₀ with ⟨hh₁, hh₂, hh₃, hh₄⟩
  rw [isSkewUnitary_def, ← reindex_parabolic_skewForm m r hr, parabolicLevi]
  simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  congr 1
  have h0 : (0 : Matrix (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (m - r)) R) = fromBlocks 0 0 0 0 :=
    fromBlocks_zero.symm
  have h1 : (1 : Matrix (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (m - r)) R) = fromBlocks 1 0 0 1 :=
    fromBlocks_one.symm
  rw [h0, h1, fromBlocks_neg]
  simp [rawParabolicLevi, fromBlocks_conjTranspose, conjTranspose_conjTranspose,
    fromBlocks_multiply, fromBlocks_add, habH, hba, hh₁, hh₂, hh₃, hh₄]

end SkewHermitianAndParabolicLevi

/-! ### 2. Bruhat Double-Coset Representatives and Unipotent Radical Filtrations -/

section BruhatDoubleCosets

/-- Three-way coordinate equivalence $(\mathrm{Fin}(r - k) \oplus \mathrm{Fin}\,k) \oplus
\mathrm{Fin}(m - r) \simeq \mathrm{Fin}\,m$ under $r \le m$ and $k \le r$. -/
def bruhatHalfEquiv (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    (Fin (r - k) ⊕ Fin k) ⊕ Fin (m - r) ≃ Fin m :=
  (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk)))
    (Equiv.refl (Fin (m - r)))).trans (parabolicHalfEquiv m r hr)
/-- Diagonal rank-$k$ projection matrix on $(\mathrm{Fin}(r - k) \oplus \mathrm{Fin}\,k) \oplus
\mathrm{Fin}(m - r)$ selecting the $k$ reflected isotropic basis coordinates. -/
def rawBruhatProj (R : Type*) [CommRing R] (q d k : ℕ) :
    Matrix ((Fin d ⊕ Fin k) ⊕ Fin q) ((Fin d ⊕ Fin k) ⊕ Fin q) R :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 1) 0 0 0
/-- Diagonal rank-$k$ projection matrix on $\mathrm{Fin}\,m$ under $r \le m$ and $k \le r$. -/
def bruhatProj (R : Type*) [CommRing R] (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.reindex (bruhatHalfEquiv m r k hr hk) (bruhatHalfEquiv m r k hr hk)
    (rawBruhatProj R (m - r) (r - k) k)
/-- Idempotence $P^2 = P$ of the rank-$k$ Bruhat projection. -/
theorem bruhatProj_mul_self {R : Type*} [CommRing R] (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    bruhatProj R m r k hr hk * bruhatProj R m r k hr hk = bruhatProj R m r k hr hk := by
  simp only [bruhatProj, reindex_apply, submatrix_mul_equiv]
  congr 1
  simp [rawBruhatProj, fromBlocks_multiply]
/-- Self-adjointness $P^{\mathrm{H}} = P$ of the rank-$k$ Bruhat projection. -/
theorem bruhatProj_conjTranspose {R : Type*} [CommRing R] [StarRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    (bruhatProj R m r k hr hk)ᴴ = bruhatProj R m r k hr hk := by
  simp only [bruhatProj, reindex_apply, conjTranspose_submatrix]
  congr 1
  simp [rawBruhatProj, fromBlocks_conjTranspose]
/-- Trace of the rank-$k$ Bruhat projection over any commutative ring $R$ equals $(k : R)$. -/
theorem trace_bruhatProj {R : Type*} [CommRing R] (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    Matrix.trace (bruhatProj R m r k hr hk) = (k : R) := by
  unfold bruhatProj Matrix.trace Matrix.diag
  simp only [reindex_apply, submatrix_apply]
  have hcomp := Equiv.sum_comp (bruhatHalfEquiv m r k hr hk).symm
    (fun x ↦ rawBruhatProj R (m - r) (r - k) k x x)
  rw [hcomp]
  simp [rawBruhatProj, Fintype.sum_sum_type]
/-- Concrete Bruhat double-coset representative $w_k \in U(m, m)(R)$ for
$P_S \backslash U(m, m) / P_r$ ($0 \le k \le r \le m$). -/
def bruhatRep (R : Type*) [CommRing R] (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.fromBlocks
    (1 - bruhatProj R m r k hr hk) (bruhatProj R m r k hr hk)
    (-bruhatProj R m r k hr hk) (1 - bruhatProj R m r k hr hk)
private theorem bruhatProj_orth_left {R : Type*} [CommRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    (1 - bruhatProj R m r k hr hk) * bruhatProj R m r k hr hk = 0 := by
  rw [sub_mul, one_mul, bruhatProj_mul_self, sub_self]

private theorem bruhatProj_orth_right {R : Type*} [CommRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    bruhatProj R m r k hr hk * (1 - bruhatProj R m r k hr hk) = 0 := by
  rw [mul_sub, mul_one, bruhatProj_mul_self, sub_self]

private theorem bruhatProj_sq_add {R : Type*} [CommRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    (1 - bruhatProj R m r k hr hk) * (1 - bruhatProj R m r k hr hk) +
      bruhatProj R m r k hr hk * bruhatProj R m r k hr hk = 1 := by
  rw [sub_mul, one_mul, bruhatProj_orth_right, sub_zero, bruhatProj_mul_self, sub_add_cancel]

private theorem bruhatProj_add_sq {R : Type*} [CommRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    bruhatProj R m r k hr hk * bruhatProj R m r k hr hk +
      (1 - bruhatProj R m r k hr hk) * (1 - bruhatProj R m r k hr hk) = 1 := by
  rw [add_comm, bruhatProj_sq_add]

/-- Unitarity $w_k^{\mathrm{H}} w_k = I_{2m}$ of every Bruhat representative $w_k$. -/
theorem conjTranspose_mul_bruhatRep {R : Type*} [CommRing R] [StarRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    (bruhatRep R m r k hr hk)ᴴ * bruhatRep R m r k hr hk = 1 := by
  rw [bruhatRep, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_neg,
    bruhatProj_conjTranspose, mul_neg, neg_mul, neg_neg, bruhatProj_orth_left,
    bruhatProj_orth_right, neg_zero, add_zero, bruhatProj_sq_add, bruhatProj_add_sq]
  exact fromBlocks_one
/-- Right unitarity $w_k w_k^{\mathrm{H}} = I_{2m}$ of every Bruhat representative $w_k$. -/
theorem mul_conjTranspose_bruhatRep {R : Type*} [CommRing R] [StarRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    bruhatRep R m r k hr hk * (bruhatRep R m r k hr hk)ᴴ = 1 := by
  rw [bruhatRep, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_neg,
    bruhatProj_conjTranspose, mul_neg, neg_mul, neg_neg, bruhatProj_orth_left,
    bruhatProj_orth_right, neg_zero, zero_add, bruhatProj_sq_add, bruhatProj_add_sq]
  exact fromBlocks_one
/-- Skew-Hermitian unitarity $w_k \in U(m, m)(R)$ for every $0 \le k \le r \le m$. -/
theorem isSkewUnitary_bruhatRep {R : Type*} [CommRing R] [StarRing R]
    (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    IsSkewUnitary m (bruhatRep R m r k hr hk) := by
  rw [isSkewUnitary_def, bruhatRep, skewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_neg,
    bruhatProj_conjTranspose, mul_zero, mul_one, mul_neg, neg_mul, neg_neg, zero_add, add_zero,
    bruhatProj_orth_left, bruhatProj_orth_right, neg_zero, bruhatProj_add_sq]
  rw [← neg_add, bruhatProj_sq_add]
/-- Boundary identity $w_0 = I_{2m}$ for the trivial Bruhat cell $k = 0$. -/
@[scoped simp] theorem bruhatRep_zero {R : Type*} [CommRing R] (m r : ℕ) (hr : r ≤ m) :
    bruhatRep R m r 0 hr (Nat.zero_le r) = 1 := by
  have hP0 : bruhatProj R m r 0 hr (Nat.zero_le r) = 0 := by
    ext i j
    simp only [bruhatProj, reindex_apply, submatrix_apply, Matrix.zero_apply]
    rcases (bruhatHalfEquiv m r 0 hr (Nat.zero_le r)).symm i with (ia | ib) | ic
    · rcases (bruhatHalfEquiv m r 0 hr (Nat.zero_le r)).symm j with (ja | jb) | jc
      · rfl
      · exact False.elim (Nat.not_lt_zero jb.1 jb.2)
      · rfl
    · exact False.elim (Nat.not_lt_zero ib.1 ib.2)
    · rcases (bruhatHalfEquiv m r 0 hr (Nat.zero_le r)).symm j with (ja | jb) | jc
      · rfl
      · exact False.elim (Nat.not_lt_zero jb.1 jb.2)
      · rfl
  rw [bruhatRep, hP0, sub_zero, neg_zero, fromBlocks_one]
/-- Deepest Siegel Bruhat cell $w_m = J_m$ when $r = m$ and $k = m$. -/
theorem bruhatRep_siegel_top {R : Type*} [CommRing R] (m : ℕ) :
    bruhatRep R m m m le_rfl le_rfl = skewForm R m := by
  have hPm : bruhatProj R m m m le_rfl le_rfl = 1 := by
    ext i j
    simp only [bruhatProj, reindex_apply, submatrix_apply]
    rcases h₁ : (bruhatHalfEquiv m m m le_rfl le_rfl).symm i with (ia | ib) | ic
    · exact False.elim (Nat.not_lt_zero ia.1 (Nat.sub_self m ▸ ia.2))
    · rcases h₂ : (bruhatHalfEquiv m m m le_rfl le_rfl).symm j with (ja | jb) | jc
      · exact False.elim (Nat.not_lt_zero ja.1 (Nat.sub_self m ▸ ja.2))
      · have hij : (ib = jb) ↔ (i = j) := by
          constructor
          · intro heq
            apply (bruhatHalfEquiv m m m le_rfl le_rfl).symm.injective
            rw [h₁, h₂, heq]
          · intro heq
            subst heq
            rw [h₁] at h₂
            exact Sum.inr.inj (Sum.inl.inj h₂)
        simp [rawBruhatProj, Matrix.one_apply, hij]
      · exact False.elim (Nat.not_lt_zero jc.1 (Nat.sub_self m ▸ jc.2))
    · exact False.elim (Nat.not_lt_zero ic.1 (Nat.sub_self m ▸ ic.2))
  rw [bruhatRep, skewForm_def, hPm, sub_self]
/-- Exact trace formula $\mathrm{tr}(w_k) = 2(m - k)$ over any commutative ring $R$. -/
theorem trace_bruhatRep {R : Type*} [CommRing R] (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ r) :
    Matrix.trace (bruhatRep R m r k hr hk) = 2 * ((m : R) - (k : R)) := by
  have htrP := trace_bruhatProj (R := R) m r k hr hk
  unfold Matrix.trace Matrix.diag at htrP ⊢
  rw [bruhatRep, Fintype.sum_sum_type]
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply, ite_true,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, htrP]
  ring
/-- Injectivity of the $r + 1$ Bruhat representative matrices $k \mapsto w_k$ over $\mathbb{C}$. -/
theorem bruhatRep_injective_fin {m r : ℕ} (hr : r ≤ m) :
    Function.Injective (fun k : Fin (r + 1) ↦
      bruhatRep ℂ m r k.1 hr (Nat.le_of_lt_succ k.2)) := by
  intro k₁ k₂ hmat
  have htr := congrArg Matrix.trace hmat
  rw [trace_bruhatRep, trace_bruhatRep] at htr
  have hsub := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) htr
  have hcast : (k₁.1 : ℂ) = (k₂.1 : ℂ) := by linear_combination -hsub
  exact Fin.ext (Nat.cast_injective hcast)
/-- Trace of the unprojected isotropic block $I_m - P_{r, k}$ over $\mathbb{Z}$ recovers the number
$(r - k) + (m - r)$ of basis vectors remaining in the Siegel isotropic $m$-plane $X_m$. -/
theorem trace_compl_bruhatProj {m r k : ℕ} (hr : r ≤ m) (hk : k ≤ r) :
    Matrix.trace ((1 : Matrix (Fin m) (Fin m) ℤ) - bruhatProj ℤ m r k hr hk) =
      ((r - k : ℕ) : ℤ) + ((m - r : ℕ) : ℤ) := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, trace_bruhatProj]
  zify [hr, hk]
  ring
/-- Total $F$-dimension $r^2 + 4r(m - r)$ of the unipotent radical $N_r$ of $P_r = M_r N_r$. -/
def unipDim (m r : ℤ) : ℤ := r ^ 2 + 4 * r * (m - r)
/-- $F$-dimension $k^2 + 2k(m - r)$ of the Bruhat transverse unipotent subgroup $N_{r, k}^-$. -/
def minusRadDim (m r k : ℤ) : ℤ := k ^ 2 + 2 * k * (m - r)
/-- $F$-dimension $(r^2 - k^2) + (4r - 2k)(m - r)$ of the stabilized subgroup $N_{r, k}^+$. -/
def plusRadDim (m r k : ℤ) : ℤ := (r ^ 2 - k ^ 2) + (4 * r - 2 * k) * (m - r)
/-- Exact integer semidirect dimension decomposition $\dim_F N_{r, k}^- + \dim_F N_{r, k}^+ =
\dim_F N_r$. -/
theorem minusRadDim_add_plusRadDim (m r k : ℤ) :
    minusRadDim m r k + plusRadDim m r k = unipDim m r := by
  unfold minusRadDim plusRadDim unipDim
  ring
/-- Guarded natural-number semidirect dimension identity for $N_r = N_{r, k}^+ \rtimes N_{r, k}^-$
under $r \le m$ and $k \le r$. -/
theorem nat_unip_semidirect_dim {m r k : ℕ} (hr : r ≤ m) (hk : k ≤ r) :
    (k ^ 2 + 2 * k * (m - r)) + ((r - k) * (r + k) + (2 * (r - k) + 2 * r) * (m - r)) =
      r ^ 2 + 4 * r * (m - r) := by
  zify [hr, hk]
  ring
/-- Guarded natural-number dimension partition of $U(m, m)$ into $\mathrm{GL}_r(E) \times
U(m - r, m - r)$ and $N_r \oplus N_r^{\mathrm{opp}}$. -/
theorem nat_parabolic_bruhat_dim {m r : ℕ} (hr : r ≤ m) :
    2 * r ^ 2 + 4 * (m - r) ^ 2 + 2 * (r ^ 2 + 4 * r * (m - r)) = 4 * m ^ 2 := by
  zify [hr]
  ring
/-- Guarded natural-number orbit-stabilizer dimension identity $\dim_F M_{r, k} + \dim_F N_{r, k}^+
+ \dim_F(P_S \cdot U_k) = 3m^2 = \dim_F P_S$. -/
theorem nat_siegel_orbit_stabilizer_dim {m r k : ℕ} (hr : r ≤ m) (hk : k ≤ r) :
    (2 * (r - k) ^ 2 + 2 * r * k + 3 * (m - r) ^ 2) +
      ((r - k) * (r + k) + (2 * (r - k) + 2 * r) * (m - r)) +
      (2 * (r - k) * (m - r + k) + 4 * k * (m - r) + k ^ 2) = 3 * m ^ 2 := by
  zify [hr, hk]
  ring
/-- Vanishing of $N_{r, k}^-$ at $k = 0$ and strict positivity for $1 \le k$ when $r \le m$. -/
theorem nat_minusRadDim_pos_iff {m r k : ℕ} (hr : r ≤ m) :
    0 < k ^ 2 + 2 * k * (m - r) ↔ 1 ≤ k := by
  constructor
  · intro hpos
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hpos
    · exact hkpos
  · intro hk
    have hsq : 1 ≤ k ^ 2 := by nlinarith
    have hsub : m - r + r = m := Nat.sub_add_cancel hr
    omega

end BruhatDoubleCosets

/-! ### 3. Partial Hecke L-Ratio Calculus and Unramified Euler Factors -/

section HeckeRatioCalculus

/-- Partial Hecke $L$-series supply carrying evaluation $L^S(z, \ell)$ at $z \in \mathbb{C}$ and
quadratic character exponent $\ell \in \mathbb{N}$, together with the splitting parity
$\kappa \in \mathbb{N}$ of $\chi|_{\mathbb{A}_F^\times} = \omega^\kappa$. -/
structure HeckeSeries where
  /-- Partial Hecke $L$-value $L^S(z, \ell)$ at $z \in \mathbb{C}$ and character power $\ell$. -/
  eval : ℂ → ℕ → ℂ
  /-- Splitting parity $\kappa \in \mathbb{N}$ of the Siegel inducing character. -/
  splitting : ℕ
/-- Shifted evaluation $L^S(z, \kappa + \ell)$ incorporating the splitting parity of $H$. -/
def HeckeSeries.evalAt (H : HeckeSeries) (z : ℂ) (shift : ℕ) : ℂ := H.eval z (H.splitting + shift)
/-- Quadratic character periodicity predicate $L^S(z, \ell + 2) = L^S(z, \ell)$ reflecting
$\omega_{E/F}^2 = 1$. -/
def IsQuadraticPeriodic (H : HeckeSeries) : Prop := ∀ (z : ℂ) (ℓ : ℕ), H.eval z (ℓ + 2) = H.eval z ℓ
/-- Periodicity of shifted Hecke evaluation with period $2$ in the shift index. -/
theorem HeckeSeries.evalAt_add_two {H : HeckeSeries} (hper : IsQuadraticPeriodic H)
    (z : ℂ) (shift : ℕ) : H.evalAt z (shift + 2) = H.evalAt z shift := by
  rw [HeckeSeries.evalAt, HeckeSeries.evalAt, ← Nat.add_assoc]
  exact hper z (H.splitting + shift)
/-- Numerator spectral argument $2s + r - 2k + 1 + i$ at the $i$-th rank-one unipotent stage. -/
def stageNumArg (r k i : ℕ) (s : ℂ) : ℂ := 2 * s + (r : ℂ) - 2 * (k : ℂ) + 1 + (i : ℂ)
/-- First denominator spectral argument $2s + m - 2k + 1 + 2i$ at the $i$-th rank-one stage. -/
def stageDenArg (m k i : ℕ) (s : ℂ) : ℂ := 2 * s + (m : ℂ) - 2 * (k : ℂ) + 1 + 2 * (i : ℂ)
/-- Single rank-one stage Hecke $L$-ratio
$\frac{L^S(z_i, \omega^\kappa)\,L^S(z_i, \omega^{\kappa + 1})}{L^S(w_i, \omega^{\kappa + 1})\,
L^S(w_i + 1, \omega^\kappa)}$ at stage $i$. -/
noncomputable def stageFactor (H : HeckeSeries) (m r k i : ℕ) (s : ℂ) : ℂ :=
  (H.evalAt (stageNumArg r k i s) 0 * H.evalAt (stageNumArg r k i s) 1) /
    (H.evalAt (stageDenArg m k i s) 1 * H.evalAt (stageDenArg m k i s + 1) 0)
/-- Rank-$k$ Bruhat intertwining partial Hecke $L$-ratio $c_{m, r, k}^S(s)$ along $P_r$ on
$U(m, m)$ (Tan 1999, Proposition 2.2). -/
noncomputable def bruhatRatio (H : HeckeSeries) (m r k : ℕ) (s : ℂ) : ℂ :=
  ∏ i : Fin k, stageFactor H m r k i.1 s
/-- Longest Siegel Weyl element partial Hecke $L$-ratio
$C_n^S(z) = \prod_{j = 0}^{n - 1} \frac{L^S(z - n + 1 + j, \omega^{\kappa + j})}{L^S(z + n - j,
\omega^{\kappa + j})}$ on $U(n, n)$. -/
noncomputable def longestRatio (H : HeckeSeries) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j : Fin n, H.evalAt (z - (n : ℂ) + 1 + (j.1 : ℂ)) j.1 /
    H.evalAt (z + (n : ℂ) - (j.1 : ℂ)) j.1
/-- Non-polar punctured regularity predicate for the denominators of $c_{m, r, k}^S(s)$. -/
def IsStageRegular (H : HeckeSeries) (m k : ℕ) (s : ℂ) : Prop :=
  ∀ i : Fin k, H.evalAt (stageDenArg m k i.1 s) 1 ≠ 0 ∧ H.evalAt (stageDenArg m k i.1 s + 1) 0 ≠ 0
/-- Nonvanishing regularity predicate for numerator and denominator factors of $C_n^S(z)$. -/
def IsLongestNonzero (H : HeckeSeries) (n : ℕ) (z : ℂ) : Prop :=
  ∀ j : Fin n,
    H.evalAt (z - (n : ℂ) + 1 + (j.1 : ℂ)) j.1 ≠ 0 ∧
      H.evalAt (z + (n : ℂ) - (j.1 : ℂ)) j.1 ≠ 0
/-- Empty product normalization $c_{m, r, 0}^S(s) = 1$ at the identity Bruhat cell $k = 0$. -/
@[scoped simp]
theorem bruhatRatio_zero (H : HeckeSeries) (m r : ℕ) (s : ℂ) : bruhatRatio H m r 0 s = 1 :=
  Fin.prod_univ_zero _
/-- Empty product normalization $C_0^S(z) = 1$ at rank $n = 0$. -/
@[scoped simp] theorem longestRatio_zero (H : HeckeSeries) (z : ℂ) : longestRatio H 0 z = 1 :=
  Fin.prod_univ_zero _
/-- Nonvanishing of $C_n^S(z)$ whenever all numerator and denominator factors are nonzero. -/
theorem longestRatio_ne_zero {H : HeckeSeries} {n : ℕ} {z : ℂ}
    (hnz : IsLongestNonzero H n z) : longestRatio H n z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero (hnz j).1 (hnz j).2
/-- Exact stage-by-stage multiplicative cocycle for $c_{m, r, k_1 + k_2}^S(s)$ across $k_1 + k_2$
rank-one steps ($k_1 \le r$, $k_2 \le r$, $k_2 \le m$). -/
theorem bruhatRatio_add (H : HeckeSeries) {m r k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ r) (hk₂ : k₂ ≤ r) (hm₂ : k₂ ≤ m) (s : ℂ) :
    bruhatRatio H m r (k₁ + k₂) s =
      bruhatRatio H (m - k₂) (r - k₂) k₁ (s - (k₂ : ℂ) / 2) *
        bruhatRatio H m (r - k₁) k₂ s := by
  rw [bruhatRatio, Fin.prod_univ_add, bruhatRatio, bruhatRatio]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [stageFactor, stageNumArg, stageDenArg, Nat.cast_add,
      Nat.cast_sub hk₂, Nat.cast_sub hm₂, Fin.val_castAdd]
    have hn : 2 * s + (r : ℂ) - 2 * ((k₁ : ℂ) + (k₂ : ℂ)) + 1 + (i.1 : ℂ) =
        2 * (s - (k₂ : ℂ) / 2) + ((r : ℂ) - (k₂ : ℂ)) - 2 * (k₁ : ℂ) + 1 + (i.1 : ℂ) := by ring
    have hd : 2 * s + (m : ℂ) - 2 * ((k₁ : ℂ) + (k₂ : ℂ)) + 1 + 2 * (i.1 : ℂ) =
        2 * (s - (k₂ : ℂ) / 2) + ((m : ℂ) - (k₂ : ℂ)) - 2 * (k₁ : ℂ) + 1 + 2 * (i.1 : ℂ) := by
      ring
    rw [hn, hd]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [stageFactor, stageNumArg, stageDenArg, Nat.cast_add,
      Nat.cast_sub hk₁, Fin.val_natAdd]
    have hn : 2 * s + (r : ℂ) - 2 * ((k₁ : ℂ) + (k₂ : ℂ)) + 1 + ((k₁ : ℂ) + (j.1 : ℂ)) =
        2 * s + ((r : ℂ) - (k₁ : ℂ)) - 2 * (k₂ : ℂ) + 1 + (j.1 : ℂ) := by ring
    have hd : 2 * s + (m : ℂ) - 2 * ((k₁ : ℂ) + (k₂ : ℂ)) + 1 + 2 * ((k₁ : ℂ) + (j.1 : ℂ)) =
        2 * s + (m : ℂ) - 2 * (k₂ : ℂ) + 1 + 2 * (j.1 : ℂ) := by ring
    rw [hn, hd]
private theorem parity_pair_mul {H : HeckeSeries} (hper : IsQuadraticPeriodic H) (z : ℂ) (n : ℕ) :
    H.evalAt z n * H.evalAt z (n + 1) = H.evalAt z 0 * H.evalAt z 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [H.evalAt_add_two hper z n, mul_comm, ih]
/-- Single-step telescoping recurrence for the longest Siegel $L$-ratio $C_{n + 1}^S(z)$ on
$U(n + 1, n + 1)$ under quadratic periodicity and nonvanishing denominators. -/
theorem longestRatio_succ {H : HeckeSeries} (hper : IsQuadraticPeriodic H) (n : ℕ) (z : ℂ)
    (hden : ∀ j : Fin n, H.evalAt (z - 1 + (n : ℂ) - (j.1 : ℂ)) j.1 ≠ 0)
    (hd₀ : H.evalAt (z + (n : ℂ) + 1) 0 ≠ 0) (hd₁ : H.evalAt (z + (n : ℂ)) 1 ≠ 0) :
    longestRatio H (n + 1) z =
      longestRatio H n (z - 1) *
        ((H.evalAt z 0 * H.evalAt z 1) /
          (H.evalAt (z + (n : ℂ)) 1 * H.evalAt (z + (n : ℂ) + 1) 0)) := by
  rcases n with _ | m
  · rw [longestRatio, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, longestRatio_zero, one_mul]
    simp only [Nat.cast_zero, add_zero] at hd₁
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add, add_zero,
      sub_zero, sub_add_cancel]
    rw [mul_comm (H.evalAt z 0) (H.evalAt z 1),
      mul_div_mul_left (H.evalAt z 0) (H.evalAt (z + 1) 0) hd₁]
  · rw [longestRatio, longestRatio, Finset.prod_div_distrib, Finset.prod_div_distrib]
    have hnum : (∏ x : Fin (m + 1 + 1),
        H.evalAt (z - ((m + 1 + 1 : ℕ) : ℂ) + 1 + (x.1 : ℂ)) x.1) =
        (∏ j : Fin (m + 1),
          H.evalAt (z - 1 - ((m + 1 : ℕ) : ℂ) + 1 + (j.1 : ℂ)) j.1) * H.evalAt z (m + 1) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      · simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
    have hden_lhs : (∏ x : Fin (m + 1 + 1),
        H.evalAt (z + ((m + 1 + 1 : ℕ) : ℂ) - (x.1 : ℂ)) x.1) =
        H.evalAt (z + ((m + 1 : ℕ) : ℂ) + 1) 0 * H.evalAt (z + ((m + 1 : ℕ) : ℂ)) 1 *
          ∏ i : Fin m, H.evalAt (z - 1 + ((m + 1 : ℕ) : ℂ) - (i.1 : ℂ)) i.1 := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
      congr 1
      · congr 1
        · simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
          congr 1
          ring
        · simp only [Fin.val_succ, Fin.val_zero, zero_add, Nat.cast_add, Nat.cast_one]
          congr 1
          ring
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have hp := H.evalAt_add_two hper (z + ((m : ℂ) + 1 + 1) - ((i.1 : ℂ) + 1 + 1)) i.1
        rw [show i.1 + 1 + 1 = i.1 + 2 from rfl, hp]
        congr 1
        ring
    have hden_rhs : (∏ j : Fin (m + 1),
        H.evalAt (z - 1 + ((m + 1 : ℕ) : ℂ) - (j.1 : ℂ)) j.1) =
        (∏ i : Fin m, H.evalAt (z - 1 + ((m + 1 : ℕ) : ℂ) - (i.1 : ℂ)) i.1) * H.evalAt z m := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hprod_nz : (∏ i : Fin m, H.evalAt (z - 1 + ((m + 1 : ℕ) : ℂ) - (i.1 : ℂ)) i.1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i.castSucc
    have hm_nz : H.evalAt z m ≠ 0 := by
      have hlast := hden (Fin.last m)
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at hlast
      convert hlast using 2
      ring
    rw [hnum, hden_lhs, hden_rhs, div_mul_div_comm]
    rw [div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hd₀ hd₁) hprod_nz)
      (mul_ne_zero (mul_ne_zero hprod_nz hm_nz) (mul_ne_zero hd₁ hd₀))]
    rw [← parity_pair_mul hper z m]
    ring
/-- Tan Proposition 2.2 factorization: the longest Siegel $L$-ratio of rank $m - r + k$ at
$2s + r - k$ equals the rank-$(m - r)$ longest Siegel $L$-ratio at $2s + r - 2k$ multiplied by
$c_{m, r, k}^S(s)$. -/
theorem longestRatio_parabolic_mul {H : HeckeSeries} (hper : IsQuadraticPeriodic H)
    {m r k : ℕ} (hr : r ≤ m) (hk : k ≤ r) (s : ℂ)
    (hden : ∀ (i : Fin k) (j : Fin (m - r + i.1)),
      H.evalAt (stageNumArg r k i.1 s - 1 + ((m - r + i.1 : ℕ) : ℂ) - (j.1 : ℂ)) j.1 ≠ 0)
    (hreg : IsStageRegular H m k s) :
    longestRatio H (m - r + k) (2 * s + (r : ℂ) - (k : ℂ)) =
      longestRatio H (m - r) (2 * s + (r : ℂ) - 2 * (k : ℂ)) * bruhatRatio H m r k s := by
  induction k generalizing s with
  | zero => simp only [Nat.add_zero, Nat.cast_zero, sub_zero, mul_zero, bruhatRatio_zero, mul_one]
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_succ_le hk
    have hstep_den : ∀ j : Fin (m - r + k),
        H.evalAt ((2 * s + (r : ℂ) - ((k + 1 : ℕ) : ℂ)) - 1 +
          ((m - r + k : ℕ) : ℂ) - (j.1 : ℂ)) j.1 ≠ 0 := fun j ↦ by
      convert hden (Fin.last k) j using 2
      simp only [stageNumArg, Fin.val_last, Nat.cast_add, Nat.cast_one]
      ring
    have hd₀ : H.evalAt ((2 * s + (r : ℂ) - ((k + 1 : ℕ) : ℂ)) +
        ((m - r + k : ℕ) : ℂ) + 1) 0 ≠ 0 := by
      convert (hreg (Fin.last k)).2 using 2
      simp only [stageDenArg, Fin.val_last, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr]
      ring
    have hd₁ : H.evalAt ((2 * s + (r : ℂ) - ((k + 1 : ℕ) : ℂ)) +
        ((m - r + k : ℕ) : ℂ)) 1 ≠ 0 := by
      convert (hreg (Fin.last k)).1 using 2
      simp only [stageDenArg, Fin.val_last, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr]
      ring
    have hden_prev : ∀ (i : Fin k) (j : Fin (m - r + i.1)),
        H.evalAt (stageNumArg r k i.1 (s - 1) - 1 +
          ((m - r + i.1 : ℕ) : ℂ) - (j.1 : ℂ)) j.1 ≠ 0 := fun i j ↦ by
      convert hden i.castSucc j using 2
      simp only [stageNumArg, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have hreg_prev : IsStageRegular H m k (s - 1) := fun i ↦ by
      refine ⟨?_, ?_⟩
      · convert (hreg i.castSucc).1 using 2
        simp only [stageDenArg, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      · convert (hreg i.castSucc).2 using 2
        simp only [stageDenArg, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
    rw [show m - r + (k + 1) = (m - r + k) + 1 by omega]
    rw [longestRatio_succ hper (m - r + k) (2 * s + (r : ℂ) - ((k + 1 : ℕ) : ℂ)) hstep_den hd₀ hd₁]
    have harg₁ : 2 * s + (r : ℂ) - ((k + 1 : ℕ) : ℂ) - 1 = 2 * (s - 1) + (r : ℂ) - (k : ℂ) := by
      push_cast
      ring
    have harg₂ : 2 * (s - 1) + (r : ℂ) - 2 * (k : ℂ) = 2 * s + (r : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [harg₁, ih hk_le (s - 1) hden_prev hreg_prev, harg₂, mul_assoc]
    congr 1
    symm
    rw [bruhatRatio, Fin.prod_univ_castSucc, bruhatRatio]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [stageFactor, stageNumArg, stageDenArg, Fin.val_castSucc,
        Nat.cast_add, Nat.cast_one]
      have hn : 2 * s + (r : ℂ) - 2 * ((k : ℂ) + 1) + 1 + (i.1 : ℂ) =
          2 * (s - 1) + (r : ℂ) - 2 * (k : ℂ) + 1 + (i.1 : ℂ) := by ring
      have hd : 2 * s + (m : ℂ) - 2 * ((k : ℂ) + 1) + 1 + 2 * (i.1 : ℂ) =
          2 * (s - 1) + (m : ℂ) - 2 * (k : ℂ) + 1 + 2 * (i.1 : ℂ) := by ring
      rw [hn, hd]
    · simp only [stageFactor, stageNumArg, stageDenArg, Fin.val_last,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub hr]
      have hn : 2 * s + (r : ℂ) - 2 * ((k : ℂ) + 1) + 1 + (k : ℂ) =
          2 * s + (r : ℂ) - ((k : ℂ) + 1) := by ring
      have hd : 2 * s + (m : ℂ) - 2 * ((k : ℂ) + 1) + 1 + 2 * (k : ℂ) =
          2 * s + (r : ℂ) - ((k : ℂ) + 1) + ((m : ℂ) - (r : ℂ) + (k : ℂ)) := by ring
      rw [hn, hd]
/-- Quotient form of Tan Proposition 2.2 when the rank-$(m - r)$ longest Siegel $L$-ratio is
nonzero. -/
theorem bruhatRatio_eq_longest_div {H : HeckeSeries} (hper : IsQuadraticPeriodic H)
    {m r k : ℕ} (hr : r ≤ m) (hk : k ≤ r) (s : ℂ)
    (hden : ∀ (i : Fin k) (j : Fin (m - r + i.1)),
      H.evalAt (stageNumArg r k i.1 s - 1 + ((m - r + i.1 : ℕ) : ℂ) - (j.1 : ℂ)) j.1 ≠ 0)
    (hreg : IsStageRegular H m k s)
    (hbase : longestRatio H (m - r) (2 * s + (r : ℂ) - 2 * (k : ℂ)) ≠ 0) :
    bruhatRatio H m r k s =
      longestRatio H (m - r + k) (2 * s + (r : ℂ) - (k : ℂ)) /
        longestRatio H (m - r) (2 * s + (r : ℂ) - 2 * (k : ℂ)) := by
  rw [longestRatio_parabolic_mul hper hr hk s hden hreg, mul_div_cancel_left₀ _ hbase]
/-- Siegel parabolic specialization ($r = m$) of Tan Proposition 2.2: along $P_m$, the rank-$k$
Bruhat $L$-ratio collapses directly to $\prod_{j = 0}^{k - 1} \frac{L^S(2s + m - 2k + 1 + j,
\omega^{\kappa + j})}{L^S(2s + m - j, \omega^{\kappa + j})}$. -/
theorem bruhatRatio_siegel_eq {H : HeckeSeries} (hper : IsQuadraticPeriodic H)
    {m k : ℕ} (hk : k ≤ m) (s : ℂ)
    (hden : ∀ (i : Fin k) (j : Fin i.1),
      H.evalAt (stageNumArg m k i.1 s - 1 + (i.1 : ℂ) - (j.1 : ℂ)) j.1 ≠ 0)
    (hreg : IsStageRegular H m k s) :
    bruhatRatio H m m k s =
      ∏ j : Fin k, H.evalAt (2 * s + (m : ℂ) - 2 * (k : ℂ) + 1 + (j.1 : ℂ)) j.1 /
        H.evalAt (2 * s + (m : ℂ) - (j.1 : ℂ)) j.1 := by
  have hden' : ∀ (i : Fin k) (j : Fin (m - m + i.1)),
      H.evalAt (stageNumArg m k i.1 s - 1 + ((m - m + i.1 : ℕ) : ℂ) - (j.1 : ℂ)) j.1 ≠ 0 := by
    intro i j
    simpa only [Nat.sub_self, zero_add, Fin.val_cast] using hden i (Fin.cast (by omega) j)
  have hfac := longestRatio_parabolic_mul hper (le_rfl : m ≤ m) hk s hden' hreg
  simp only [Nat.sub_self, zero_add, longestRatio_zero, one_mul] at hfac
  rw [← hfac, longestRatio]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hn : 2 * s + (m : ℂ) - (k : ℂ) - (k : ℂ) + 1 + (j.1 : ℂ) =
      2 * s + (m : ℂ) - 2 * (k : ℂ) + 1 + (j.1 : ℂ) := by ring
  have hd : 2 * s + (m : ℂ) - (k : ℂ) + (k : ℂ) - (j.1 : ℂ) =
      2 * s + (m : ℂ) - (j.1 : ℂ) := by ring
  rw [hn, hd]
/-- Klingen parabolic specialization ($r = 1, k = 1$): the nontrivial Klingen Bruhat cell on
$U(m, m)$ has $L$-ratio $\frac{L^S(2s, \omega^\kappa)\,L^S(2s, \omega^{\kappa + 1})}{L^S(2s + m - 1,
\omega^{\kappa + 1})\,L^S(2s + m, \omega^\kappa)}$. -/
theorem bruhatRatio_klingen_one (H : HeckeSeries) (m : ℕ) (s : ℂ) : bruhatRatio H m 1 1 s =
      (H.evalAt (2 * s) 0 * H.evalAt (2 * s) 1) /
        (H.evalAt (2 * s + (m : ℂ) - 1) 1 * H.evalAt (2 * s + (m : ℂ)) 0) := by
  rw [bruhatRatio, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  simp only [stageFactor, stageNumArg, stageDenArg, Fin.val_zero, Nat.cast_zero, Nat.cast_one]
  have hn : 2 * s + 1 - 2 * 1 + 1 + 0 = 2 * s := by ring
  have hd₁ : 2 * s + (m : ℂ) - 2 * 1 + 1 + 2 * 0 = 2 * s + (m : ℂ) - 1 := by ring
  have hd₂ : 2 * s + (m : ℂ) - 1 + 1 = 2 * s + (m : ℂ) := by ring
  rw [hn, hd₁, hd₂]
private theorem diffAt_finProd {n : ℕ} {f : Fin n → ℂ → ℂ} {s : ℂ}
    (hf : ∀ i : Fin n, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun w ↦ ∏ i : Fin n, f i w) s := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact differentiableAt_const 1
  | succ n ih =>
    have hstep : (fun w ↦ ∏ i : Fin (n + 1), f i w) =
        fun w ↦ f 0 w * ∏ j : Fin n, f j.succ w := by
      ext w
      exact Fin.prod_univ_succ (fun i ↦ f i w)
    rw [hstep]
    exact (hf 0).mul (ih fun j ↦ hf j.succ)
/-- Holomorphy of $c_{m, r, k}^S$ at $s \in \mathbb{C}$ on the punctured non-polar domain where all
stage denominators are nonzero and shifted Hecke evaluations are complex-differentiable. -/
theorem differentiableAt_bruhatRatio {H : HeckeSeries} (m r k : ℕ) {s : ℂ}
    (hdiff₀ : ∀ z : ℂ, DifferentiableAt ℂ (fun w ↦ H.evalAt w 0) z)
    (hdiff₁ : ∀ z : ℂ, DifferentiableAt ℂ (fun w ↦ H.evalAt w 1) z)
    (hreg : IsStageRegular H m k s) :
    DifferentiableAt ℂ (fun w ↦ bruhatRatio H m r k w) s := by
  unfold bruhatRatio
  refine diffAt_finProd fun i ↦ ?_
  unfold stageFactor
  have hlin_n : DifferentiableAt ℂ (fun w ↦ stageNumArg r k i.1 w) s := by
    unfold stageNumArg
    fun_prop
  have hlin_d : DifferentiableAt ℂ (fun w ↦ stageDenArg m k i.1 w) s := by
    unfold stageDenArg
    fun_prop
  have hlin_d1 := hlin_d.add (differentiableAt_const 1)
  have hn₀ := (hdiff₀ (stageNumArg r k i.1 s)).comp s hlin_n
  have hn₁ := (hdiff₁ (stageNumArg r k i.1 s)).comp s hlin_n
  have hd₁ := (hdiff₁ (stageDenArg m k i.1 s)).comp s hlin_d
  have hd₀ := (hdiff₀ (stageDenArg m k i.1 s + 1)).comp s hlin_d1
  exact (hn₀.mul hn₁).div (hd₁.mul hd₀) (mul_ne_zero (hreg i).1 (hreg i).2)
/-- Unramified local Gindikin-Karpelevich root product $\prod_{\alpha \in I} (1 - q^{-1}
\chi(\alpha)) / (1 - \chi(\alpha))$ over a finite root inversion set $I$. -/
noncomputable def localRootProduct {Φ : Type*} (I : Finset Φ) (q : ℂ) (χ : Φ → ℂ) : ℂ :=
  ∏ α ∈ I, (1 - q⁻¹ * χ α) / (1 - χ α)
/-- Multiplicativity of the local Gindikin-Karpelevich root product across disjoint finite sets. -/
theorem localRootProduct_disjUnion {Φ : Type*} (I₁ I₂ : Finset Φ) (hdisj : Disjoint I₁ I₂)
    (q : ℂ) (χ : Φ → ℂ) :
    localRootProduct (Finset.disjUnion I₁ I₂ hdisj) q χ =
      localRootProduct I₁ q χ * localRootProduct I₂ q χ :=
  Finset.prod_disjUnion hdisj
/-- Local unramified Euler Hecke factor supply $L_v(z, \ell) = (1 - \varepsilon_v^{\ell \bmod 2}
q_v^{-z})^{-1}$ at residue cardinality $q \in \mathbb{N}$ and splitting sign $\varepsilon \in
\mathbb{C}$. -/
noncomputable def eulerSeries (q : ℕ) (ε : ℂ) (κ : ℕ) : HeckeSeries where
  eval z ℓ := (1 - ε ^ (ℓ % 2) * (q : ℂ) ^ (-z))⁻¹
  splitting := κ
/-- Quadratic periodicity of every local unramified Euler Hecke supply. -/
theorem isQuadraticPeriodic_eulerSeries (q : ℕ) (ε : ℂ) (κ : ℕ) :
    IsQuadraticPeriodic (eulerSeries q ε κ) := fun z ℓ ↦ by simp [eulerSeries]
/-- Strict contraction $\|\varepsilon^{\ell \bmod 2} q^{-z}\| < 1$ and nonvanishing of $1 -
\varepsilon^{\ell \bmod 2} q^{-z}$ in the right half-plane $\mathrm{Re}(z) > 0$ when $q \ge 2$ and
$\|\varepsilon\| = 1$. -/
theorem euler_denom_ne_zero {q : ℕ} (hq : 2 ≤ q) {ε : ℂ} (hε : ‖ε‖ = 1)
    {z : ℂ} (hz : 0 < z.re) (ℓ : ℕ) :
    1 - ε ^ (ℓ % 2) * (q : ℂ) ^ (-z) ≠ 0 := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq_gt_one
  have hq_nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_lt : ‖ε ^ (ℓ % 2) * (q : ℂ) ^ (-z)‖ < 1 := by
    rw [norm_mul, norm_pow, hε, one_pow, one_mul, Complex.cpow_def_of_ne_zero hq_nz,
      Complex.norm_exp, show (q : ℂ) = ((q : ℝ) : ℂ) from (Complex.ofReal_natCast q).symm,
      ← Complex.ofReal_log hq_pos.le, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.neg_re, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (Real.log_pos hq_gt_one) (neg_lt_zero.mpr hz)
  intro hsub
  have hnorm_eq : (1 : ℝ) = ‖ε ^ (ℓ % 2) * (q : ℂ) ^ (-z)‖ := by
    simpa using congrArg norm (sub_eq_zero.mp hsub)
  linarith
/-- Nonvanishing of local Euler Hecke evaluation for $q \ge 2$, $\|\varepsilon\| = 1$, and
$\mathrm{Re}(z) > 0$. -/
theorem eulerSeries_evalAt_ne_zero {q : ℕ} (hq : 2 ≤ q) {ε : ℂ} (hε : ‖ε‖ = 1)
    (κ : ℕ) {z : ℂ} (hz : 0 < z.re) (shift : ℕ) :
    (eulerSeries q ε κ).evalAt z shift ≠ 0 :=
  inv_ne_zero (euler_denom_ne_zero hq hε hz (κ + shift))
/-- Unramified Gindikin-Karpelevich singleton identity: on $\{\alpha\}$ with coroot
evaluation $\chi(\alpha) = \varepsilon^{(\kappa + \ell) \bmod 2} q^{-z}$ ($q \ge 2$), the local
root factor equals the Euler ratio $L_v(z, \kappa + \ell) / L_v(z + 1, \kappa + \ell)$. -/
theorem localRootProduct_singleton_eq {Φ : Type*} (α : Φ) {q : ℕ} (hq : 2 ≤ q)
    (ε : ℂ) (κ ℓ : ℕ) (z : ℂ)
    (χ : Φ → ℂ) (hχ : χ α = ε ^ ((κ + ℓ) % 2) * (q : ℂ) ^ (-z)) :
    localRootProduct ({α} : Finset Φ) (q : ℂ) χ =
      (eulerSeries q ε κ).evalAt z ℓ / (eulerSeries q ε κ).evalAt (z + 1) ℓ := by
  have hq_nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (q : ℂ)⁻¹ * (q : ℂ) ^ (-z) = (q : ℂ) ^ (-(z + 1)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq_nz]
    congr 1
    ring
  rw [localRootProduct, Finset.prod_singleton, hχ,
    HeckeSeries.evalAt, HeckeSeries.evalAt, eulerSeries]
  have hmul : (q : ℂ)⁻¹ * (ε ^ ((κ + ℓ) % 2) * (q : ℂ) ^ (-z)) =
      ε ^ ((κ + ℓ) % 2) * (q : ℂ) ^ (-(z + 1)) := by
    calc
      (q : ℂ)⁻¹ * (ε ^ ((κ + ℓ) % 2) * (q : ℂ) ^ (-z))
          = ε ^ ((κ + ℓ) % 2) * ((q : ℂ)⁻¹ * (q : ℂ) ^ (-z)) := by ring
      _ = ε ^ ((κ + ℓ) % 2) * (q : ℂ) ^ (-(z + 1)) := by rw [hcpow]
  rw [hmul, inv_div_inv]
/-- Two-element coroot character encoding the pair of parity shifts at stage $i$. -/
noncomputable def stageCorootChar (q : ℕ) (ε : ℂ) (κ r k i : ℕ) (s : ℂ) : Fin 2 → ℂ
  | 0 => ε ^ ((κ + 0) % 2) * (q : ℂ) ^ (-stageNumArg r k i s)
  | 1 => ε ^ ((κ + 1) % 2) * (q : ℂ) ^ (-stageNumArg r k i s)
/-- Exact rank-one Siegel Gindikin-Karpelevich identity: for $m = 1, r = 1, k = 1$, the local
coroot factor at index $0 \in \mathrm{Fin}\,2$ equals $c_{1, 1, 1}^{(q)}(s)$ for $\mathrm{Re}(s) >
0$, $q \ge 2$, and $\|\varepsilon\| = 1$. -/
theorem localRootProduct_rank_one_eq {q : ℕ} (hq : 2 ≤ q) {ε : ℂ} (hε : ‖ε‖ = 1)
    (κ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    localRootProduct ({(0 : Fin 2)} : Finset (Fin 2)) (q : ℂ)
      (stageCorootChar q ε κ 1 1 0 s) =
      bruhatRatio (eulerSeries q ε κ) 1 1 1 s := by
  rw [localRootProduct_singleton_eq (0 : Fin 2) hq ε κ 0 (stageNumArg 1 1 0 s) _ rfl]
  rw [bruhatRatio_klingen_one, Nat.cast_one]
  have hnum_eq : stageNumArg 1 1 0 s = 2 * s := by
    unfold stageNumArg
    ring
  have hd_eq : (2 : ℂ) * s + 1 - 1 = 2 * s := by ring
  have h2s : 0 < (2 * s).re := by
    simp only [Complex.mul_re]
    norm_num
    linarith
  have h1_nz := eulerSeries_evalAt_ne_zero hq hε κ h2s 1
  rw [hnum_eq, hd_eq, mul_comm ((eulerSeries q ε κ).evalAt (2 * s) 1),
    mul_div_mul_right _ _ h1_nz]
/-- Closed ground producer 1 for $L$-series supplies: unramified split local Euler factor at
$q = 2$ ($\varepsilon = +1$, even splitting parity $\kappa = 0$). -/
noncomputable def splitTwoSeries : HeckeSeries := eulerSeries 2 1 0
/-- Closed ground producer 2 for $L$-series supplies: unramified inert CM local Euler factor at
$q = 3$ ($\varepsilon = -1$, odd splitting parity $\kappa = 1$). -/
noncomputable def inertThreeSeries : HeckeSeries := eulerSeries 3 (-1) 1
/-- Both ground Hecke supplies satisfy quadratic periodicity and carry distinct splitting parities
($0 \ne 1$). -/
theorem splitTwo_inertThree_distinct : IsQuadraticPeriodic splitTwoSeries ∧
      IsQuadraticPeriodic inertThreeSeries ∧
      splitTwoSeries.splitting ≠ inertThreeSeries.splitting :=
  ⟨isQuadraticPeriodic_eulerSeries 2 1 0, isQuadraticPeriodic_eulerSeries 3 (-1) 1, by decide⟩
/-- Closed ground stage-regularity of $H_{\mathrm{split}, 2}$ at $(m, k, s) = (2, 1, 2)$. -/
theorem isStageRegular_splitTwo : IsStageRegular splitTwoSeries 2 1 2 := fun i ↦ by
  fin_cases i
  refine ⟨eulerSeries_evalAt_ne_zero (by decide) norm_one 0 ?_ 1,
    eulerSeries_evalAt_ne_zero (by decide) norm_one 0 ?_ 0⟩
  · simp [stageDenArg]
    norm_num
  · simp [stageDenArg]
    norm_num
/-- Closed ground longest-ratio regularity of $H_{\mathrm{split}, 2}$ at $(n, z) = (1, 2)$. -/
theorem isLongestNonzero_splitTwo : IsLongestNonzero splitTwoSeries 1 2 := fun j ↦ by
  fin_cases j
  refine ⟨eulerSeries_evalAt_ne_zero (by decide) norm_one 0 ?_ 0,
    eulerSeries_evalAt_ne_zero (by decide) norm_one 0 ?_ 0⟩
  · norm_num
  · norm_num
/-- Exact rational ground evaluation of the Klingen Bruhat $L$-ratio on $U(2, 2)$ at $q = 2$ and
$s = 2$: $c_{2, 1, 1}^{(2)}(2) = \frac{217}{200}$. -/
theorem bruhatRatio_splitTwo_u22 : bruhatRatio splitTwoSeries 2 1 1 2 = (217 : ℂ) / 200 := by
  rw [bruhatRatio_klingen_one]
  simp only [splitTwoSeries, HeckeSeries.evalAt, eulerSeries, zero_add, Nat.cast_ofNat]
  have h4 : (2 : ℂ) ^ (-(2 * (2 : ℂ))) = (1 : ℂ) / 16 := by
    rw [show -(2 * (2 : ℂ)) = ((-4 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have h5 : (2 : ℂ) ^ (-(2 * (2 : ℂ) + (2 : ℂ) - 1)) = (1 : ℂ) / 32 := by
    rw [show -(2 * (2 : ℂ) + (2 : ℂ) - 1) = ((-5 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have h6 : (2 : ℂ) ^ (-(2 * (2 : ℂ) + (2 : ℂ))) = (1 : ℂ) / 64 := by
    rw [show -(2 * (2 : ℂ) + (2 : ℂ)) = ((-6 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  rw [h4, h5, h6]
  norm_num
/-- Exact rational ground evaluation of the rank-$1$ Siegel Bruhat $L$-ratio on $U(2, 2)$ at
inert prime $q = 3$ and $s = 1$: $c_{2, 2, 1}^{(3)}(1) = \frac{41}{42}$. -/
theorem bruhatRatio_inertThree_u22 : bruhatRatio inertThreeSeries 2 2 1 1 = (41 : ℂ) / 42 := by
  rw [bruhatRatio, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  simp only [inertThreeSeries, stageFactor, stageNumArg, stageDenArg, HeckeSeries.evalAt,
    eulerSeries, Fin.val_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h3 : (3 : ℂ) ^ (-(2 * (1 : ℂ) + 2 - 2 * 1 + 1 + 0)) = (1 : ℂ) / 27 := by
    rw [show -(2 * (1 : ℂ) + 2 - 2 * 1 + 1 + 0) = ((-3 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have h3' : (3 : ℂ) ^ (-(2 * (1 : ℂ) + 2 - 2 * 1 + 1 + 2 * 0)) = (1 : ℂ) / 27 := by
    rw [show -(2 * (1 : ℂ) + 2 - 2 * 1 + 1 + 2 * 0) = ((-3 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast]
    norm_num
  have h4 : (3 : ℂ) ^ (-(2 * (1 : ℂ) + 2 - 2 * 1 + 1 + 2 * 0 + 1)) = (1 : ℂ) / 81 := by
    rw [show -(2 * (1 : ℂ) + 2 - 2 * 1 + 1 + 2 * 0 + 1) = ((-4 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast]
    norm_num
  rw [h3, h3', h4]
  norm_num

end HeckeRatioCalculus

/-! ### 4. Langlands Central Exponents Along Maximal Parabolic Centers -/

section LanglandsExponents

/-- Unnormalized $|t|_E$-exponent $(r - 2k)s + \frac{mr}{2} - k(r - k)$ along the central split
torus $A_{M_r} = \{m_r(t I_r, I_{2(m - r)})\}$ in the $k$-th Bruhat constant-term summand. -/
noncomputable def rawLeviExp (m r k : ℕ) (s : ℂ) : ℂ :=
  ((r : ℂ) - 2 * (k : ℂ)) * s + (m : ℂ) * (r : ℂ) / 2 - (k : ℂ) * ((r : ℂ) - (k : ℂ))
/-- Half-modular character $|t|_E$-exponent $\frac{r(2m - r)}{2}$ of $\delta_{P_r}^{1/2}$ on
$m_r(t I_r, I_{2(m - r)})$. -/
noncomputable def modHalfExp (m r : ℕ) : ℂ := (r : ℂ) * (2 * (m : ℂ) - (r : ℂ)) / 2
/-- $\delta_{P_r}^{1/2}$-normalized Langlands central exponent
$\Lambda_{r, k}(s) = (r - 2k)s - \frac{r(m - r)}{2} - k(r - k)$ governing $L^2$-convergence along
$A_{M_r}$. -/
noncomputable def langlandsExp (m r k : ℕ) (s : ℂ) : ℂ :=
  ((r : ℂ) - 2 * (k : ℂ)) * s - (r : ℂ) * ((m : ℂ) - (r : ℂ)) / 2 -
    (k : ℂ) * ((r : ℂ) - (k : ℂ))
/-- Real part $\mathrm{Re}\,\Lambda_{r, k}(s)$ of the normalized Langlands central exponent. -/
noncomputable def langlandsReal (m r k : ℕ) (s : ℂ) : ℝ := (langlandsExp m r k s).re
/-- Exact algebraic derivation of the unnormalized central exponent as the sum of the Weyl-twisted
Siegel Levi exponent $(r - 2k)(s + m / 2)$ and the $N_{r, k}^-$ conjugation Jacobian
$k(m - r + k)$. -/
theorem rawLeviExp_eq_weyl_add_jac (m r k : ℕ) (s : ℂ) :
    ((r : ℂ) - 2 * (k : ℂ)) * (s + (m : ℂ) / 2) +
      (k : ℂ) * ((m : ℂ) - (r : ℂ) + (k : ℂ)) = rawLeviExp m r k s := by
  unfold rawLeviExp
  ring
/-- Subtracting the half-modular shift from the unnormalized central exponent yields the
normalized Langlands exponent $\Lambda_{r, k}(s)$. -/
theorem rawLeviExp_sub_modHalfExp (m r k : ℕ) (s : ℂ) :
    rawLeviExp m r k s - modHalfExp m r = langlandsExp m r k s := by
  unfold rawLeviExp modHalfExp langlandsExp
  ring
/-- At $s = -m / 2$ (constant induced section), the $k = 0$ unnormalized central exponent vanishes
along every maximal parabolic $P_r$. -/
theorem rawLeviExp_zero_neg_half (m r : ℕ) : rawLeviExp m r 0 (-(m : ℂ) / 2) = 0 := by
  unfold rawLeviExp
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  ring
/-- At the top Siegel pole $s = m / 2$, the deepest Bruhat cell $k = r$ has vanishing unnormalized
central exponent along every maximal parabolic $P_r$. -/
theorem rawLeviExp_top_pos_half (m r : ℕ) : rawLeviExp m r r ((m : ℂ) / 2) = 0 := by
  unfold rawLeviExp
  ring
/-- Functional-equation reflection symmetry $\Lambda_{r, r - k}(-s) = \Lambda_{r, k}(s)$ pairing
Bruhat cell $k$ at $s$ with Bruhat cell $r - k$ at $-s$ ($k \le r$). -/
theorem langlandsExp_reflect {m r k : ℕ} (hk : k ≤ r) (s : ℂ) :
    langlandsExp m r (r - k) (-s) = langlandsExp m r k s := by
  unfold langlandsExp
  rw [Nat.cast_sub hk]
  ring
/-- Explicit real-part formula for $\mathrm{Re}\,\Lambda_{r, k}(s)$ in terms of $\mathrm{Re}(s)$. -/
@[scoped simp] theorem langlandsReal_eq (m r k : ℕ) (s : ℂ) :
    langlandsReal m r k s =
      ((r : ℝ) - 2 * (k : ℝ)) * s.re - (r : ℝ) * ((m : ℝ) - (r : ℝ)) / 2 -
        (k : ℝ) * ((r : ℝ) - (k : ℝ)) := by
  simp only [langlandsReal, langlandsExp, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.div_ofNat_re, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero]
/-- Langlands square-integrability at the top pole $s = m / 2$: for every $1 \le r \le m$, the
surviving deepest Bruhat cell $k = r$ satisfies $\mathrm{Re}\,\Lambda_{r, r}(m / 2) < 0$. -/
theorem langlandsReal_top_pole_neg {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    langlandsReal m r r ((m : ℂ) / 2) < 0 := by
  rw [langlandsReal_eq]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm_real : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
  have hre : (((m : ℂ) / 2)).re = (m : ℝ) / 2 := by simp [Complex.div_ofNat_re]
  rw [hre]
  nlinarith
/-- General Langlands negativity criterion in the upper-half Bruhat range $r \le 2k$ ($1 \le k \le
r \le m$) for every spectral parameter with $\mathrm{Re}(s) > 0$. -/
theorem langlandsReal_upper_cell_neg {m r k : ℕ} (hr : r ≤ m) (hk : k ≤ r)
    (hk1 : 1 ≤ k) (hupper : r ≤ 2 * k) {s : ℂ} (hs : 0 < s.re) :
    langlandsReal m r k s < 0 := by
  rw [langlandsReal_eq]
  have hrm : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr
  have hkr : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have h2k : (r : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hupper
  by_cases heq : r = 2 * k
  · subst heq
    push_cast at hrm ⊢
    nlinarith
  · have hlt : (r : ℝ) < 2 * (k : ℝ) := lt_of_le_of_ne h2k (by exact_mod_cast heq)
    nlinarith
/-- Strip negativity criterion covering all cells $1 \le k \le r \le m$ whenever
$(r - 2k)\,\mathrm{Re}(s) < \frac{r(m - r)}{2} + k(r - k)$. -/
theorem langlandsReal_lt_zero_of_bound (m r k : ℕ) {s : ℂ}
    (hbound : ((r : ℝ) - 2 * (k : ℝ)) * s.re <
      (r : ℝ) * ((m : ℝ) - (r : ℝ)) / 2 + (k : ℝ) * ((r : ℝ) - (k : ℝ))) :
    langlandsReal m r k s < 0 := by
  rw [langlandsReal_eq]
  linarith
/-- Uniform Langlands negativity on $U(2, 2)$ at the Speh residual point $s = 1 / 2$: every
positive-rank Bruhat cell ($k \ge 1$) along $P_1$ and $P_2$ has Langlands exponent $-1 < 0$. -/
theorem langlandsReal_u22_half : langlandsReal 2 1 1 (1 / 2 : ℂ) = -1 ∧
      langlandsReal 2 2 1 (1 / 2 : ℂ) = -1 ∧
      langlandsReal 2 2 2 (1 / 2 : ℂ) = -1 := by
  simp only [langlandsReal_eq]
  have hre : ((1 : ℂ) / 2).re = (1 : ℝ) / 2 := by norm_num
  rw [hre]
  norm_num
/-- Uniform Langlands negativity on $U(3, 3)$ at $s = 1$: every positive-rank Bruhat cell
($1 \le k \le r \le 3$) satisfies $\mathrm{Re}\,\Lambda_{r, k}(1) < 0$. -/
theorem langlandsReal_u33_one_neg {r k : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    langlandsReal 3 r k 1 < 0 := by
  apply langlandsReal_lt_zero_of_bound
  simp only [Complex.one_re]
  have hcases : (r = 1 ∧ k = 1) ∨ (r = 2 ∧ k = 1) ∨ (r = 2 ∧ k = 2) ∨
      (r = 3 ∧ k = 1) ∨ (r = 3 ∧ k = 2) ∨ (r = 3 ∧ k = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end LanglandsExponents

/-! ### 5. Constant-Term Summation, Multi-Residue Collapse, and Ground Evaluations -/

section ConstantTermDecomposition

/-- Bundled Siegel Eisenstein constant-term section structure on a finite-dimensional section
module $\mathbb{C}^d$, combining the unitary rank $m$, maximal parabolic index $r$, partial Hecke
series $L^S$, normalized Bruhat intertwining operators $M^{\mathrm{norm}}_{w_k}(s)$, and Levi
Eisenstein evaluation functionals $\mathcal{E}_{r, k}(h, s, -)$. -/
structure EisensteinSection (d : ℕ) where
  /-- Witt rank $m$ of the quasi-split unitary group $U(m, m)$. -/
  rank : ℕ
  /-- Standard maximal parabolic index $r$ ($1 \le r \le m$) of $P_r = M_r N_r$. -/
  parabolic : ℕ
  /-- Partial Hecke $L$-series and splitting parity governing Bruhat $L$-ratios. -/
  hecke : HeckeSeries
  /-- Normalized $k$-th Bruhat intertwiner $M^{\mathrm{norm}}_{w_k}(s)$ on $\mathbb{C}^d$. -/
  intertwiner : ℕ → ℂ → ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
  /-- $k$-th Levi Eisenstein functional $\mathcal{E}_{r, k}(h, s, -)$ on $\mathbb{C}^d$. -/
  leviEval : ℕ → ℂ → ((Fin d → ℂ) →ₗ[ℂ] ℂ)
/-- Unnormalized $k$-th Bruhat intertwining operator
$M_{w_k}(s) = c_{m, r, k}^S(s) \cdot M^{\mathrm{norm}}_{w_k}(s)$ on $\mathbb{C}^d$. -/
noncomputable def EisensteinSection.unnormOp {d : ℕ} (S : EisensteinSection d)
    (k : ℕ) (s : ℂ) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  bruhatRatio S.hecke S.rank S.parabolic k s • S.intertwiner k s
/-- Linear functional $f \mapsto \mathcal{E}_{r, k}(h, s, M_{w_k}(s) f)$ of the $k$-th Bruhat
constant-term summand. -/
noncomputable def EisensteinSection.bruhatMap {d : ℕ} (S : EisensteinSection d)
    (k : ℕ) (s : ℂ) : (Fin d → ℂ) →ₗ[ℂ] ℂ := (S.leviEval k s).comp (S.unnormOp k s)
/-- Pointwise evaluation $\mathcal{E}_{r, k}(h, s, M_{w_k}(s) f)$ of the $k$-th Bruhat summand. -/
noncomputable def EisensteinSection.bruhatTerm {d : ℕ} (S : EisensteinSection d)
    (k : ℕ) (s : ℂ) (f : Fin d → ℂ) : ℂ := S.bruhatMap k s f
/-- Bundled $\mathbb{C}$-linear constant-term functional
$f \mapsto E_{P_r}(h, s, f) = \sum_{k = 0}^r \mathcal{E}_{r, k}(h, s, M_{w_k}(s) f)$. -/
noncomputable def EisensteinSection.constantTermMap {d : ℕ} (S : EisensteinSection d)
    (s : ℂ) : (Fin d → ℂ) →ₗ[ℂ] ℂ := ∑ k : Fin (S.parabolic + 1), S.bruhatMap k.1 s
/-- Constant term $E_{P_r}(h, s, f) = \sum_{k = 0}^r \mathcal{E}_{r, k}(h, s, M_{w_k}(s) f)$ of
the Siegel Eisenstein series along $P_r$. -/
noncomputable def EisensteinSection.constantTerm {d : ℕ} (S : EisensteinSection d)
    (s : ℂ) (f : Fin d → ℂ) : ℂ := ∑ k : Fin (S.parabolic + 1), S.bruhatTerm k.1 s f
/-- $\delta_{P_r}^{-1/2}$-normalized constant term shifted along the split center $z(t) \in A_{M_r}$
($t > 0$, $|t|_E = t^2$), weighting the $k$-th Bruhat summand by $t^{2 \Lambda_{r, k}(s)}$. -/
noncomputable def EisensteinSection.centralShiftTerm {d : ℕ} (S : EisensteinSection d)
    (t : ℝ) (s : ℂ) (f : Fin d → ℂ) : ℂ :=
  ∑ k : Fin (S.parabolic + 1),
    ((t : ℂ) ^ (2 * langlandsExp S.rank S.parabolic k.1 s)) * S.bruhatTerm k.1 s f
/-- At $t = 1$, the central-shifted constant term coincides with $E_{P_r}(h, s, f)$. -/
theorem EisensteinSection.centralShiftTerm_one {d : ℕ} (S : EisensteinSection d)
    (s : ℂ) (f : Fin d → ℂ) : S.centralShiftTerm 1 s f = S.constantTerm s f := by
  simp [EisensteinSection.centralShiftTerm, EisensteinSection.constantTerm]
/-- Non-scalar Bruhat intertwining predicate requiring $M^{\mathrm{norm}}_{w_0}(s) = \mathrm{id}$
and genuine non-scalarity of the deepest Bruhat intertwiner $k = r$. -/
def IsGenuineIntertwiner {d : ℕ} (S : EisensteinSection d) : Prop :=
  (∀ (s : ℂ) (v : Fin d → ℂ), S.intertwiner 0 s v = v) ∧
    ∀ (s c : ℂ), ∃ v : Fin d → ℂ, S.intertwiner S.parabolic s v ≠ c • v
/-- Full well-posedness predicate on finite-dimensional Eisenstein sections, exercising all five
fields of $S$ ($1 \le r \le m$, quadratic periodicity, non-scalarity, and nontriviality). -/
def IsWellPosedSection {d : ℕ} (S : EisensteinSection d) : Prop :=
  IsQuadraticPeriodic S.hecke ∧ IsGenuineIntertwiner S ∧
    ∃ (s : ℂ) (f : Fin d → ℂ),
      S.parabolic ∈ Finset.Icc 1 S.rank ∧
        S.leviEval S.parabolic s (S.intertwiner S.parabolic s f) ≠ 0
/-- Agreement between pointwise constant-term evaluation and the bundled linear functional. -/
theorem EisensteinSection.constantTerm_eq_map {d : ℕ} (S : EisensteinSection d)
    (s : ℂ) (f : Fin d → ℂ) : S.constantTerm s f = S.constantTermMap s f := by
  rw [EisensteinSection.constantTerm, EisensteinSection.constantTermMap, LinearMap.sum_apply]
  rfl
/-- Additivity of the constant term $E_{P_r}(h, s, f_1 + f_2) = E_{P_r}(h, s, f_1) +
E_{P_r}(h, s, f_2)$ in the section $f$. -/
theorem EisensteinSection.constantTerm_add {d : ℕ} (S : EisensteinSection d)
    (s : ℂ) (f₁ f₂ : Fin d → ℂ) :
    S.constantTerm s (f₁ + f₂) = S.constantTerm s f₁ + S.constantTerm s f₂ := by
  rw [S.constantTerm_eq_map, S.constantTerm_eq_map, S.constantTerm_eq_map, map_add]
/-- Complex linearity $E_{P_r}(h, s, c \cdot f) = c \cdot E_{P_r}(h, s, f)$ in the section $f$. -/
theorem EisensteinSection.constantTerm_smul {d : ℕ} (S : EisensteinSection d)
    (s c : ℂ) (f : Fin d → ℂ) : S.constantTerm s (c • f) = c * S.constantTerm s f := by
  rw [S.constantTerm_eq_map, S.constantTerm_eq_map, map_smul, smul_eq_mul]
/-- Vanishing of the constant term on the zero section. -/
@[scoped simp]
theorem EisensteinSection.constantTerm_zero {d : ℕ} (S : EisensteinSection d) (s : ℂ) :
    S.constantTerm s 0 = 0 := by rw [S.constantTerm_eq_map, map_zero]
/-- At the identity Bruhat cell $k = 0$, the summand reduces directly to $\mathcal{E}_{r, 0}(h, s,
f)$. -/
theorem EisensteinSection.bruhatTerm_zero_eq {d : ℕ} {S : EisensteinSection d}
    (hgen : IsGenuineIntertwiner S) (s : ℂ) (f : Fin d → ℂ) :
    S.bruhatTerm 0 s f = S.leviEval 0 s f := by
  rw [EisensteinSection.bruhatTerm, EisensteinSection.bruhatMap, LinearMap.comp_apply,
    EisensteinSection.unnormOp, LinearMap.smul_apply, bruhatRatio_zero, one_smul, hgen.1 s f]
/-- Decomposition of $E_{P_r}(h, s, f)$ into the identity cell $k = 0$ plus the $r$ positive-rank
intertwined Bruhat summands ($1 \le k \le r$). -/
theorem EisensteinSection.constantTerm_split_zero {d : ℕ} {S : EisensteinSection d}
    (hgen : IsGenuineIntertwiner S) (s : ℂ) (f : Fin d → ℂ) :
    S.constantTerm s f =
      S.leviEval 0 s f + ∑ k : Fin S.parabolic, S.bruhatTerm (k.1 + 1) s f := by
  rw [EisensteinSection.constantTerm, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, S.bruhatTerm_zero_eq hgen]
/-- Decomposition of $E_{P_r}(h, s, f)$ into the lower Bruhat filtration ($0 \le k < r$) plus the
deepest Siegel-Levi reflection summand $k = r$. -/
theorem EisensteinSection.constantTerm_split_top {d : ℕ} (S : EisensteinSection d)
    (s : ℂ) (f : Fin d → ℂ) :
    S.constantTerm s f =
      (∑ k : Fin S.parabolic, S.bruhatTerm k.1 s f) + S.bruhatTerm S.parabolic s f := by
  rw [EisensteinSection.constantTerm, Fin.sum_univ_castSucc]
  rfl
/-- Top-pole residue collapse along $P_r$: if an additive residue functional $R$ vanishes on all
lower Bruhat summands $0 \le k < r$, then $R(E_{P_r}(\cdot, f)) = R(\mathcal{E}_{r, r}(\cdot,
M_{w_r}(\cdot) f))$. -/
theorem EisensteinSection.residue_collapse_top {d : ℕ} (S : EisensteinSection d)
    (R : (ℂ → ℂ) →+ ℂ) (f : Fin d → ℂ)
    (hvanish : ∀ k : Fin (S.parabolic + 1), k ≠ Fin.last S.parabolic →
      R (fun s ↦ S.bruhatTerm k.1 s f) = 0) :
    R (fun s ↦ S.constantTerm s f) = R (fun s ↦ S.bruhatTerm S.parabolic s f) := by
  have hfn : (fun s ↦ S.constantTerm s f) =
      ∑ k : Fin (S.parabolic + 1), fun s ↦ S.bruhatTerm k.1 s f := by
    ext s
    rw [Finset.sum_apply]
    rfl
  rw [hfn, map_sum]
  exact Finset.sum_eq_single (Fin.last S.parabolic) (fun k _ hk ↦ hvanish k hk)
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ (Fin.last S.parabolic))))
private theorem diffAt_finSum {n : ℕ} {f : Fin n → ℂ → ℂ} {s : ℂ}
    (hf : ∀ i : Fin n, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun w ↦ ∑ i : Fin n, f i w) s := by
  induction n with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact differentiableAt_const 0
  | succ n ih =>
    have hstep : (fun w ↦ ∑ i : Fin (n + 1), f i w) =
        fun w ↦ f 0 w + ∑ j : Fin n, f j.succ w := by
      ext w
      exact Fin.sum_univ_succ (fun i ↦ f i w)
    rw [hstep]
    exact (hf 0).add (ih fun j ↦ hf j.succ)
/-- Holomorphy of $E_{P_r}(h, s, f)$ at $s \in \mathbb{C}$ whenever all Bruhat $L$-ratios are
stage-regular at $s$ and the normalized Levi-intertwiner matrix entries are complex-differentiable
at $s$. -/
theorem EisensteinSection.differentiableAt_constantTerm {d : ℕ} (S : EisensteinSection d)
    {s : ℂ} (f : Fin d → ℂ)
    (hdiff₀ : ∀ z : ℂ, DifferentiableAt ℂ (fun w ↦ S.hecke.evalAt w 0) z)
    (hdiff₁ : ∀ z : ℂ, DifferentiableAt ℂ (fun w ↦ S.hecke.evalAt w 1) z)
    (hreg : ∀ k : Fin (S.parabolic + 1), IsStageRegular S.hecke S.rank k.1 s)
    (hnorm : ∀ k : Fin (S.parabolic + 1),
      DifferentiableAt ℂ (fun w ↦ S.leviEval k.1 w (S.intertwiner k.1 w f)) s) :
    DifferentiableAt ℂ (fun w ↦ S.constantTerm w f) s := by
  unfold EisensteinSection.constantTerm
  refine diffAt_finSum fun k ↦ ?_
  have hscalar : ∀ w : ℂ, S.bruhatTerm k.1 w f =
      bruhatRatio S.hecke S.rank S.parabolic k.1 w *
        S.leviEval k.1 w (S.intertwiner k.1 w f) := fun w ↦ by
    simp [EisensteinSection.bruhatTerm, EisensteinSection.bruhatMap, EisensteinSection.unnormOp]
  simp only [hscalar]
  exact (differentiableAt_bruhatRatio S.rank S.parabolic k.1 hdiff₀ hdiff₁ (hreg k)).mul (hnorm k)
/-- Non-scalar Weyl swap-shearing endomorphism $(v_0, v_1) \mapsto (v_1 + s v_0,\, v_0 - s v_1)$
on $\mathbb{C}^2$. -/
def weylSwapMap2 (s : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1 + s * v 0, v 0 - s * v 1]
  map_add' v w := by
    ext i
    fin_cases i
    · simp [Matrix.cons_val_zero]
      ring
    · simp [Matrix.cons_val_one]
      ring
  map_smul' c v := by
    ext i
    fin_cases i
    · simp [Matrix.cons_val_zero]
      ring
    · simp [Matrix.cons_val_one]
      ring
/-- Non-scalar distinct-eigenvalue reflection $(v_0, v_1) \mapsto (2 v_0 + v_1,\, -v_1)$ on
$\mathbb{C}^2$ representing the deepest $U(2, 2)$ Siegel Weyl reflection. -/
def siegelReflect2 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![2 * v 0 + v 1, -v 1]
  map_add' v w := by
    ext i
    fin_cases i
    · simp [Matrix.cons_val_zero]
      ring
    · simp [Matrix.cons_val_one]
      ring
  map_smul' c v := by
    ext i
    fin_cases i
    · simp [Matrix.cons_val_zero]
      ring
    · simp [Matrix.cons_val_one]
/-- Non-scalar Weyl reversal endomorphism $(v_0, v_1, v_2) \mapsto (v_2,\, (1 + s) v_1,\, v_0)$
on $\mathbb{C}^3$ for $U(3, 3)$ section spaces. -/
def weylReverseMap3 (s : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v 2, (1 + s) * v 1, v 0]
  map_add' v w := by
    ext i
    fin_cases i
    · simp
    · simp [mul_add]
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
    · simp [mul_left_comm]
    · simp
/-- Linear weighted coordinate summation $(v_0, v_1) \mapsto v_0 + 2 v_1$ on $\mathbb{C}^2$. -/
def leviWeight2 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 0 + 2 * v 1
  map_add' v w := by
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Linear weighted coordinate summation $(v_0, v_1, v_2) \mapsto v_0 + 2 v_1 + 3 v_2$ on
$\mathbb{C}^3$. -/
def leviWeight3 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 0 + 2 * v 1 + 3 * v 2
  map_add' v w := by
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Closed ground producer 1 on $\mathbb{C}^2$: Klingen parabolic $P_1$ ($m = 2, r = 1$, $2$
Bruhat summands) on $U(2, 2)$ with split $q = 2$ Euler factor. -/
noncomputable def u22KlingenSection : EisensteinSection 2 where
  rank := 2
  parabolic := 1
  hecke := splitTwoSeries
  intertwiner k s := if k = 0 then LinearMap.id else weylSwapMap2 s
  leviEval _ _ := leviWeight2
/-- Closed ground producer 2 on $\mathbb{C}^2$: Siegel parabolic $P_2$ ($m = 2, r = 2$, $3$
Bruhat summands) on $U(2, 2)$ with inert $q = 3$ Euler factor. -/
noncomputable def u22SiegelSection : EisensteinSection 2 where
  rank := 2
  parabolic := 2
  hecke := inertThreeSeries
  intertwiner k s :=
    if k = 0 then LinearMap.id else if k = 1 then weylSwapMap2 s else siegelReflect2
  leviEval _ _ := leviWeight2
/-- Closed ground producer 1 on $\mathbb{C}^3$: intermediate parabolic $P_2$ ($m = 3, r = 2$,
$3$ Bruhat summands) on $U(3, 3)$ with split $q = 2$ Euler factor. -/
noncomputable def u33MidSection : EisensteinSection 3 where
  rank := 3
  parabolic := 2
  hecke := splitTwoSeries
  intertwiner k s := if k = 0 then LinearMap.id else weylReverseMap3 ((k : ℂ) * s)
  leviEval _ _ := leviWeight3
/-- Closed ground producer 2 on $\mathbb{C}^3$: Siegel parabolic $P_3$ ($m = 3, r = 3$, $4$
Bruhat summands) on $U(3, 3)$ with inert $q = 3$ Euler factor. -/
noncomputable def u33SiegelSection : EisensteinSection 3 where
  rank := 3
  parabolic := 3
  hecke := inertThreeSeries
  intertwiner k s := if k = 0 then LinearMap.id else weylReverseMap3 s
  leviEval _ _ := leviWeight3
/-- Genuine non-scalarity of the Weyl swap-shearing map on $\mathbb{C}^2$ for all $s, c \in
\mathbb{C}$. -/
theorem weylSwapMap2_nonscalar (s c : ℂ) : ∃ v : Fin 2 → ℂ, weylSwapMap2 s v ≠ c • v := by
  refine ⟨![1, 0], fun heq ↦ ?_⟩
  have h1 := congrFun heq 1
  simp [weylSwapMap2] at h1
/-- Genuine non-scalarity of the deepest Siegel reflection on $\mathbb{C}^2$. -/
theorem siegelReflect2_nonscalar (c : ℂ) : ∃ v : Fin 2 → ℂ, siegelReflect2 v ≠ c • v := by
  by_cases hc : c = 2
  · refine ⟨![0, 1], fun heq ↦ ?_⟩
    have h1 := congrFun heq 1
    rw [hc] at h1
    simp [siegelReflect2] at h1
    norm_num at h1
  · refine ⟨![1, 0], fun heq ↦ ?_⟩
    have h0 := congrFun heq 0
    simp [siegelReflect2] at h0
    exact hc h0.symm
/-- Genuine non-scalarity of the Weyl reversal map on $\mathbb{C}^3$ for all $s, c \in
\mathbb{C}$. -/
theorem weylReverseMap3_nonscalar (s c : ℂ) : ∃ v : Fin 3 → ℂ, weylReverseMap3 s v ≠ c • v := by
  refine ⟨![1, 0, 0], fun heq ↦ ?_⟩
  have h2 := congrFun heq 2
  simp [weylReverseMap3] at h2
/-- Well-posedness of both $U(2, 2)$ ground sections with distinct parabolic indices ($1 \ne 2$). -/
theorem u22_sections_wellPosed : IsWellPosedSection u22KlingenSection ∧
      IsWellPosedSection u22SiegelSection ∧
      u22KlingenSection.parabolic ≠ u22SiegelSection.parabolic := by
  refine ⟨?_, ?_, by decide⟩
  · refine ⟨isQuadraticPeriodic_eulerSeries 2 1 0, ?_, ⟨0, ![1, 0], by decide, ?_⟩⟩
    · exact ⟨fun s v ↦ by simp [u22KlingenSection], fun s c ↦ by
        simpa [u22KlingenSection] using weylSwapMap2_nonscalar s c⟩
    · simp [u22KlingenSection, weylSwapMap2, leviWeight2]
  · refine ⟨isQuadraticPeriodic_eulerSeries 3 (-1) 1, ?_, ⟨0, ![1, 0], by decide, ?_⟩⟩
    · exact ⟨fun s v ↦ by simp [u22SiegelSection], fun s c ↦ by
        simpa [u22SiegelSection] using siegelReflect2_nonscalar c⟩
    · simp [u22SiegelSection, siegelReflect2, leviWeight2]
/-- Closed ground non-scalar intertwiner witness for the $U(2, 2)$ Klingen section. -/
theorem isGenuineIntertwiner_u22Klingen : IsGenuineIntertwiner u22KlingenSection :=
  u22_sections_wellPosed.1.2.1
/-- Well-posedness of both $U(3, 3)$ ground sections with distinct parabolic indices ($2 \ne 3$). -/
theorem u33_sections_wellPosed : IsWellPosedSection u33MidSection ∧
      IsWellPosedSection u33SiegelSection ∧
      u33MidSection.parabolic ≠ u33SiegelSection.parabolic := by
  refine ⟨?_, ?_, by decide⟩
  · refine ⟨isQuadraticPeriodic_eulerSeries 2 1 0, ?_,
      ⟨0, ![1, 0, 0], by decide, ?_⟩⟩
    · exact ⟨fun s v ↦ by simp [u33MidSection], fun s c ↦ by
        simpa [u33MidSection] using weylReverseMap3_nonscalar (2 * s) c⟩
    · simp [u33MidSection, weylReverseMap3, leviWeight3]
  · refine ⟨isQuadraticPeriodic_eulerSeries 3 (-1) 1, ?_,
      ⟨0, ![1, 0, 0], by decide, ?_⟩⟩
    · exact ⟨fun s v ↦ by simp [u33SiegelSection], fun s c ↦ by
        simpa [u33SiegelSection] using weylReverseMap3_nonscalar s c⟩
    · simp [u33SiegelSection, weylReverseMap3, leviWeight3]
/-- Closed rational evaluation of the full Klingen constant term $E_{P_1}(h, 2, e_0)$ on $U(2, 2)$
summing the untwisted cell $k = 0$ ($= 1$) and the Weyl-sheared cell $k = 1$
($= 4 \cdot \frac{217}{200}$), yielding $\frac{267}{50}$. -/
theorem u22Klingen_constantTerm_eval :
    u22KlingenSection.constantTerm 2 ![1, 0] = (267 : ℂ) / 50 := by
  rw [u22KlingenSection.constantTerm_split_zero u22_sections_wellPosed.1.2.1]
  have hsum : (∑ k : Fin u22KlingenSection.parabolic,
      u22KlingenSection.bruhatTerm (k.1 + 1) 2 ![1, 0]) =
      u22KlingenSection.bruhatTerm 1 2 ![1, 0] := by
    change (∑ k : Fin (0 + 1), u22KlingenSection.bruhatTerm (k.1 + 1) 2 ![1, 0]) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  have h0 : u22KlingenSection.leviEval 0 2 ![1, 0] = 1 := by simp [u22KlingenSection, leviWeight2]
  have h1 : u22KlingenSection.bruhatTerm 1 2 ![1, 0] =
      bruhatRatio splitTwoSeries 2 1 1 2 * 4 := by
    simp [EisensteinSection.bruhatTerm, EisensteinSection.bruhatMap, EisensteinSection.unnormOp,
      u22KlingenSection, weylSwapMap2, leviWeight2]
    ring
  rw [hsum, h0, h1, bruhatRatio_splitTwo_u22]
  norm_num

end ConstantTermDecomposition

end NumberTheory.Automorphic.ParabolicSiegelTerm

end
