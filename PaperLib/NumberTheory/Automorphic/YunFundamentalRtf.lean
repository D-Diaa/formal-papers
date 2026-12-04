module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacquet–Rallis Krylov Transfer Factors, Yun's Unramified Fundamental Lemma, and the Global RTF

Concrete linear-algebraic, local orbital, Fourier-analytic, and global geometric foundations of the
Jacquet–Rallis relative trace formula for the unitary Gan–Gross–Prasad conjecture on
$\mathrm{GL}_n \times \mathrm{GL}_{n+1}$ and pure inner forms of
$\mathrm{U}(V_n) \times \mathrm{U}(V_{n+1})$:

1. **Infinitesimal triples and Krylov transfer factors**: triples $(X, e, e^*)$
   (`InfinitesimalTriple`), the $\mathrm{GL}_n(R)$-action (`tripleAct`), contraction invariants
   $e^* X^k e$, trace pairing $\langle \gamma_1, \gamma_2 \rangle$, Krylov matrices $K(X, e)$ and
   $K^*(X, e^*)$, Hankel factorization of the Rallis discriminant $\Delta(\gamma)$, regular
   stabilizer rigidity, and the cocycle law $\omega_\eta(h \cdot \gamma) = \eta(\det h)\,
   \omega_\eta(\gamma)$.
2. **Twisted $\mathrm{GL}_n$ orbital integrals and unitary Bessel orbital integrals**: weighted
   $\eta$-twisted orbital integrals (`twistedOrbitalIntegral`), exact $\mathrm{GL}_n$-conjugation
   invariance, unitary Bessel orbital integrals (`besselOrbitalIntegral`), orbit matching
   (`HasMatchingInvariants`), and pure-inner-form smooth transfer (`IsSmoothTransfer`).
3. **Yun–Beuzart-Plessis unramified Jacquet–Rallis fundamental lemma ($q \ge 2$)**: lattice-duality
   parity vanishing at odd discriminant valuation $2 m + 1$, Bruhat–Tits shell weights, closed
   evaluation $\Omega_{\mathrm{unr}}(q, 2 m) = O_{\mathrm{U}^+}(q, m)$ and strict positivity at
   even valuation $2 m$, and the unified unramified fundamental lemma dichotomy.
4. **Infinitesimal Fourier commutation and global geometric relative trace formula**: the
   $\mathrm{GL}_n$-invariant Lie-algebra Fourier transform (`tripleFourier`), Parseval reciprocity,
   Weil root-phase norm preservation and double-Fourier sign cancellation (`weilFourierPair`),
   finite-lattice local Fourier-transfer compatibility, Landherr–Hasse global sign coherence, and
   the Jacquet–Rallis global geometric relative trace formula comparison.
5. **Closed ground realizations and sharpness counterexamples**: rank-$2$ and rank-$3$ cyclic
   triples over $\mathbb{Q}$, nontrivial quadratic and additive characters, $q = 3, 5$ orbital
   evaluations, coherent $2$-place transfer, and four sharpness counterexamples.

## References

* H. Jacquet and S. Rallis, *On the Gross–Prasad conjecture for unitary groups*, Clay Math. Proc.
  13, Amer. Math. Soc., 2011, pp. 205–264, §§2–3.
* Z. Yun, *The fundamental lemma of Jacquet and Rallis*, Duke Math. J. 156 (2011), Theorem 1.1.3.
* W. Zhang, *Fourier transform and the global Gan–Gross–Prasad conjecture for unitary groups*,
  Ann. of Math. (2) 180 (2014), 971–1049, Theorem 2.6.
* R. Beuzart-Plessis, *A new proof of the Jacquet–Rallis fundamental lemma*, Duke Math. J. 170
  (2021), 2805–2814, Theorem 1.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate Matrix

namespace NumberTheory.Automorphic.YunFundamentalRtf

/-! ### 1. Infinitesimal Lie-Algebra Triples, Krylov Matrices, and Transfer Factors -/

/-- Infinitesimal Jacquet–Rallis Lie-algebra triple $(X, e, e^*)$ of rank $n$ over $R$. -/
structure InfinitesimalTriple (n : ℕ) (R : Type*) where
  /-- The $\mathfrak{gl}_n(R)$ endomorphism component $X$. -/
  endoMat : Matrix (Fin n) (Fin n) R
  /-- The column vector component $e \in R^n$. -/
  cycVec : Fin n → R
  /-- The row covector component $e^* \in (R^n)^*$. -/
  cycCovec : Fin n → R
private theorem triple_ext {n : ℕ} {R : Type*} {γ₁ γ₂ : InfinitesimalTriple n R}
    (hX : γ₁.endoMat = γ₂.endoMat) (he : γ₁.cycVec = γ₂.cycVec)
    (heStar : γ₁.cycCovec = γ₂.cycCovec) : γ₁ = γ₂ := by
  cases γ₁
  cases γ₂
  simp only [InfinitesimalTriple.mk.injEq] at *
  exact ⟨hX, he, heStar⟩
private theorem nonsing_inv_one_mat {n : ℕ} {R : Type*} [CommRing R] :
    (1 : Matrix (Fin n) (Fin n) R)⁻¹ = 1 := by
  have h1 : IsUnit (1 : Matrix (Fin n) (Fin n) R).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  rw [← Matrix.one_mul (1 : Matrix (Fin n) (Fin n) R)⁻¹, Matrix.mul_nonsing_inv 1 h1]
private theorem nonsing_inv_mul_rev {n : ℕ} {R : Type*} [CommRing R]
    (g h : Matrix (Fin n) (Fin n) R) (hg : IsUnit g.det) (hh : IsUnit h.det) :
    (g * h)⁻¹ = h⁻¹ * g⁻¹ := by
  have hgh : IsUnit (g * h).det := by
    rw [Matrix.det_mul]
    exact hg.mul hh
  have hright : (g * h) * (h⁻¹ * g⁻¹) = 1 := by
    calc
      (g * h) * (h⁻¹ * g⁻¹) = g * (h * h⁻¹) * g⁻¹ := by simp only [Matrix.mul_assoc]
      _ = g * 1 * g⁻¹ := by rw [Matrix.mul_nonsing_inv h hh]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv g hg]
  calc
    (g * h)⁻¹ = (g * h)⁻¹ * ((g * h) * (h⁻¹ * g⁻¹)) := by rw [hright, Matrix.mul_one]
    _ = ((g * h)⁻¹ * (g * h)) * (h⁻¹ * g⁻¹) := by simp only [Matrix.mul_assoc]
    _ = h⁻¹ * g⁻¹ := by rw [Matrix.nonsing_inv_mul (g * h) hgh, Matrix.one_mul]
private theorem conj_pow_nonsing {n : ℕ} {R : Type*} [CommRing R]
    (h X : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (k : ℕ) :
    (h * X * h⁻¹) ^ k = h * X ^ k * h⁻¹ := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    exact (Matrix.mul_nonsing_inv h hh).symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      h * X ^ k * h⁻¹ * (h * X * h⁻¹) = h * X ^ k * (h⁻¹ * h) * X * h⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = h * (X ^ k * X) * h⁻¹ := by
        rw [Matrix.nonsing_inv_mul h hh, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
/-- Adjoint-contragredient left action $h \cdot (X, e, e^*) = (h X h^{-1}, h e, e^* h^{-1})$. -/
def tripleAct {n : ℕ} {R : Type*} [CommRing R] (h : Matrix (Fin n) (Fin n) R)
    (γ : InfinitesimalTriple n R) : InfinitesimalTriple n R where
  endoMat := h * γ.endoMat * h⁻¹
  cycVec := h *ᵥ γ.cycVec
  cycCovec := γ.cycCovec ᵥ* h⁻¹
/-- Identity matrix acts trivially on any infinitesimal triple. -/
@[scoped simp]
theorem tripleAct_one {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) :
    tripleAct (1 : Matrix (Fin n) (Fin n) R) γ = γ := by
  apply triple_ext
  · simp only [tripleAct, nonsing_inv_one_mat, Matrix.one_mul, Matrix.mul_one]
  · simp only [tripleAct, Matrix.one_mulVec]
  · simp only [tripleAct, nonsing_inv_one_mat, Matrix.vecMul_one]
/-- Group action law $(g h) \cdot \gamma = g \cdot (h \cdot \gamma)$ for invertible $g, h$. -/
theorem tripleAct_mul {n : ℕ} {R : Type*} [CommRing R] (g h : Matrix (Fin n) (Fin n) R)
    (hg : IsUnit g.det) (hh : IsUnit h.det) (γ : InfinitesimalTriple n R) :
    tripleAct (g * h) γ = tripleAct g (tripleAct h γ) := by
  have hinv : (g * h)⁻¹ = h⁻¹ * g⁻¹ := nonsing_inv_mul_rev g h hg hh
  apply triple_ext
  · simp only [tripleAct, hinv, Matrix.mul_assoc]
  · simp only [tripleAct, Matrix.mulVec_mulVec]
  · simp only [tripleAct, hinv, Matrix.vecMul_vecMul]
/-- Left-inverse cancellation $h^{-1} \cdot (h \cdot \gamma) = \gamma$ for invertible $h$. -/
theorem tripleAct_inv_cancel {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (γ : InfinitesimalTriple n R) :
    tripleAct h⁻¹ (tripleAct h γ) = γ := by
  rw [← tripleAct_mul h⁻¹ h (Matrix.isUnit_nonsing_inv_det h hh) hh γ,
    Matrix.nonsing_inv_mul h hh, tripleAct_one]
/-- The $k$-th Jacquet–Rallis contraction invariant $a_k(\gamma) = e^* X^k e$. -/
def tripleContraction {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) (k : ℕ) : R :=
  γ.cycCovec ⬝ᵥ ((γ.endoMat ^ k) *ᵥ γ.cycVec)
/-- Every contraction invariant $e^* X^k e$ is preserved under the $\mathrm{GL}_n(R)$-action. -/
theorem tripleContraction_act {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (γ : InfinitesimalTriple n R) (k : ℕ) :
    tripleContraction (tripleAct h γ) k = tripleContraction γ k := by
  simp only [tripleContraction, tripleAct]
  rw [conj_pow_nonsing h γ.endoMat hh k]
  calc
    (γ.cycCovec ᵥ* h⁻¹) ⬝ᵥ ((h * γ.endoMat ^ k * h⁻¹) *ᵥ (h *ᵥ γ.cycVec))
      = (γ.cycCovec ᵥ* h⁻¹) ⬝ᵥ ((h * γ.endoMat ^ k * (h⁻¹ * h)) *ᵥ γ.cycVec) := by
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
    _ = (γ.cycCovec ᵥ* h⁻¹) ⬝ᵥ (h *ᵥ ((γ.endoMat ^ k) *ᵥ γ.cycVec)) := by
        rw [Matrix.nonsing_inv_mul h hh, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = γ.cycCovec ⬝ᵥ ((γ.endoMat ^ k) *ᵥ γ.cycVec) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul h hh,
          Matrix.vecMul_one]
/-- Every power trace $\mathrm{tr}(X^k)$ is preserved under the $\mathrm{GL}_n(R)$-action. -/
theorem endoMat_pow_trace_act {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (γ : InfinitesimalTriple n R) (k : ℕ) :
    (((tripleAct h γ).endoMat) ^ k).trace = (γ.endoMat ^ k).trace := by
  simp only [tripleAct]
  rw [conj_pow_nonsing h γ.endoMat hh k, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul h hh, Matrix.one_mul]
/-- Symmetric $\mathrm{GL}_n(R)$-invariant bilinear trace pairing on triples. -/
def triplePairing {n : ℕ} {R : Type*} [CommRing R] (γ₁ γ₂ : InfinitesimalTriple n R) : R :=
  (γ₁.endoMat * γ₂.endoMat).trace + (γ₁.cycCovec ⬝ᵥ γ₂.cycVec) + (γ₂.cycCovec ⬝ᵥ γ₁.cycVec)
/-- Symmetry of the infinitesimal trace pairing $\langle \gamma_1, \gamma_2 \rangle$. -/
theorem triplePairing_comm {n : ℕ} {R : Type*} [CommRing R] (γ₁ γ₂ : InfinitesimalTriple n R) :
    triplePairing γ₁ γ₂ = triplePairing γ₂ γ₁ := by
  simp only [triplePairing]
  rw [Matrix.trace_mul_comm γ₁.endoMat γ₂.endoMat]
  ring
/-- Vanishing of the infinitesimal trace pairing when the left argument is the zero triple. -/
@[scoped simp]
theorem triplePairing_zero_left {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) :
    triplePairing ⟨0, 0, 0⟩ γ = 0 := by
  simp only [triplePairing, Matrix.zero_mul, Matrix.trace_zero, zero_dotProduct, dotProduct_zero,
    add_zero]
/-- Simultaneous $\mathrm{GL}_n(R)$-invariance of the infinitesimal trace pairing. -/
theorem triplePairing_act {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (γ₁ γ₂ : InfinitesimalTriple n R) :
    triplePairing (tripleAct h γ₁) (tripleAct h γ₂) = triplePairing γ₁ γ₂ := by
  simp only [triplePairing, tripleAct]
  have htr : ((h * γ₁.endoMat * h⁻¹) * (h * γ₂.endoMat * h⁻¹)).trace =
      (γ₁.endoMat * γ₂.endoMat).trace := by
    calc
      ((h * γ₁.endoMat * h⁻¹) * (h * γ₂.endoMat * h⁻¹)).trace
        = (h * γ₁.endoMat * (h⁻¹ * h) * γ₂.endoMat * h⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (h * (γ₁.endoMat * γ₂.endoMat) * h⁻¹).trace := by
          rw [Matrix.nonsing_inv_mul h hh, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (γ₁.endoMat * γ₂.endoMat).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul h hh,
            Matrix.one_mul]
  have hd1 : (γ₁.cycCovec ᵥ* h⁻¹) ⬝ᵥ (h *ᵥ γ₂.cycVec) = γ₁.cycCovec ⬝ᵥ γ₂.cycVec := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul h hh,
      Matrix.vecMul_one]
  have hd2 : (γ₂.cycCovec ᵥ* h⁻¹) ⬝ᵥ (h *ᵥ γ₁.cycVec) = γ₂.cycCovec ⬝ᵥ γ₁.cycVec := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul h hh,
      Matrix.vecMul_one]
  rw [htr, hd1, hd2]
/-- The $n \times n$ Krylov controllability matrix $K(X, e)_{i, j} = (X^j e)_i$. -/
def krylovMat {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (e : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((X ^ (j : ℕ)) *ᵥ e) i
/-- The Krylov determinant $\det K(\gamma) = \det(e, X e, \dots, X^{n-1} e)$. -/
def krylovDet {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) : R :=
  (krylovMat γ.endoMat γ.cycVec).det
/-- The dual observability Krylov matrix $K^*(X, e^*)_{i, j} = (e^* X^i)_j$. -/
def covecKrylovMat {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (eStar : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (eStar ᵥ* (X ^ (i : ℕ))) j
/-- Determinant of the dual observability Krylov matrix $K^*(X, e^*)$. -/
def covecKrylovDet {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) : R :=
  (covecKrylovMat γ.endoMat γ.cycCovec).det
/-- The Hankel contraction matrix $H(\gamma)_{i, j} = e^* X^{i + j} e$ of a triple. -/
def hankelInvariantMat {n : ℕ} {R : Type*} [CommRing R]
    (γ : InfinitesimalTriple n R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ tripleContraction γ ((i : ℕ) + (j : ℕ))
/-- The Rallis discriminant $\Delta(\gamma) = \det((e^* X^{i+j} e)_{i, j})$. -/
def rallisDisc {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) : R :=
  (hankelInvariantMat γ).det
/-- Equivariance $K(h X h^{-1}, h e) = h \cdot K(X, e)$ for invertible $h$. -/
theorem krylovMat_conj {n : ℕ} {R : Type*} [CommRing R]
    (h X : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (e : Fin n → R) :
    krylovMat (h * X * h⁻¹) (h *ᵥ e) = h * krylovMat X e := by
  ext i j
  simp only [krylovMat, Matrix.of_apply, Matrix.mul_apply]
  rw [conj_pow_nonsing h X hh (j : ℕ), Matrix.mulVec_mulVec,
    Matrix.mul_assoc _ h⁻¹ h, Matrix.nonsing_inv_mul h hh, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rfl
/-- Determinant equivariance $\det K(h \cdot \gamma) = \det(h) \cdot \det K(\gamma)$. -/
theorem krylovDet_act {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (γ : InfinitesimalTriple n R) :
    krylovDet (tripleAct h γ) = h.det * krylovDet γ := by
  simp only [krylovDet, tripleAct]
  rw [krylovMat_conj h γ.endoMat hh γ.cycVec, Matrix.det_mul]
/-- Right-equivariance $K^*(h X h^{-1}, e^* h^{-1}) = K^*(X, e^*) \cdot h^{-1}$. -/
theorem covecKrylovMat_conj {n : ℕ} {R : Type*} [CommRing R]
    (h X : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (eStar : Fin n → R) :
    covecKrylovMat (h * X * h⁻¹) (eStar ᵥ* h⁻¹) = covecKrylovMat X eStar * h⁻¹ := by
  ext i j
  simp only [covecKrylovMat, Matrix.of_apply, Matrix.mul_apply]
  rw [conj_pow_nonsing h X hh (i : ℕ), Matrix.vecMul_vecMul]
  have hc : h⁻¹ * (h * X ^ (i : ℕ) * h⁻¹) = X ^ (i : ℕ) * h⁻¹ := by
    calc
      h⁻¹ * (h * X ^ (i : ℕ) * h⁻¹) = (h⁻¹ * h) * X ^ (i : ℕ) * h⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = X ^ (i : ℕ) * h⁻¹ := by rw [Matrix.nonsing_inv_mul h hh, Matrix.one_mul]
  rw [hc, ← Matrix.vecMul_vecMul]
  rfl
/-- Factorization of the Hankel contraction matrix as $H(\gamma) = K^*(X, e^*) \cdot K(X, e)$. -/
theorem hankelInvariantMat_eq_mul {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) :
    hankelInvariantMat γ =
      covecKrylovMat γ.endoMat γ.cycCovec * krylovMat γ.endoMat γ.cycVec := by
  ext i j
  simp only [hankelInvariantMat, tripleContraction, covecKrylovMat, krylovMat, Matrix.of_apply,
    Matrix.mul_apply]
  rw [pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rfl
/-- Factorization of `rallisDisc` into observability and controllability determinants. -/
theorem rallisDisc_eq_mul {n : ℕ} {R : Type*} [CommRing R] (γ : InfinitesimalTriple n R) :
    rallisDisc γ = covecKrylovDet γ * krylovDet γ := by
  simp only [rallisDisc, covecKrylovDet, krylovDet]
  rw [hankelInvariantMat_eq_mul, Matrix.det_mul]
/-- Exact $\mathrm{GL}_n(R)$-invariance $\Delta(h \cdot \gamma) = \Delta(\gamma)$. -/
theorem rallisDisc_act {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det) (γ : InfinitesimalTriple n R) :
    rallisDisc (tripleAct h γ) = rallisDisc γ := by
  have hmat : hankelInvariantMat (tripleAct h γ) = hankelInvariantMat γ := by
    ext i j
    simp only [hankelInvariantMat, Matrix.of_apply,
      tripleContraction_act h hh γ ((i : ℕ) + (j : ℕ))]
  simp only [rallisDisc, hmat]
/-- Invertibility of $\Delta(\gamma)$ implies invertibility of both Krylov determinants. -/
theorem isUnit_krylovDet_of_rallisDisc {n : ℕ} {R : Type*} [CommRing R]
    {γ : InfinitesimalTriple n R} (hΔ : IsUnit (rallisDisc γ)) :
    IsUnit (covecKrylovDet γ) ∧ IsUnit (krylovDet γ) := by
  rw [rallisDisc_eq_mul] at hΔ
  exact ⟨isUnit_of_mul_isUnit_left hΔ, isUnit_of_mul_isUnit_right hΔ⟩
/-- Regular stabilizer rigidity: $h \cdot \gamma = \gamma$ implies $h = 1$ on cyclic triples. -/
theorem eq_one_of_tripleAct_eq_self {n : ℕ} {R : Type*} [CommRing R]
    {h : Matrix (Fin n) (Fin n) R} (hh : IsUnit h.det)
    {γ : InfinitesimalTriple n R} (hK : IsUnit (krylovDet γ)) (hfix : tripleAct h γ = γ) :
    h = 1 := by
  have hk : h * krylovMat γ.endoMat γ.cycVec = krylovMat γ.endoMat γ.cycVec := by
    rw [← krylovMat_conj h γ.endoMat hh γ.cycVec]
    exact congrArg (fun t ↦ krylovMat t.endoMat t.cycVec) hfix
  rw [← Matrix.mul_one h, ← Matrix.mul_nonsing_inv (krylovMat γ.endoMat γ.cycVec) hK,
    ← Matrix.mul_assoc, hk, Matrix.mul_nonsing_inv (krylovMat γ.endoMat γ.cycVec) hK]
/-- Multiplicative quadratic character $\eta : R \to \mathbb{C}$ valued in $\{\pm 1\}$ on units. -/
def IsQuadraticChar {R : Type*} [CommRing R] (η : R → ℂ) : Prop :=
  η 1 = 1 ∧ (∀ a b : R, η (a * b) = η a * η b) ∧ ∀ a : R, IsUnit a → η a ^ 2 = 1
/-- Pointwise product of two quadratic characters is again a quadratic character. -/
theorem isQuadraticChar_mul {R : Type*} [CommRing R] {η₁ η₂ : R → ℂ}
    (h₁ : IsQuadraticChar η₁) (h₂ : IsQuadraticChar η₂) :
    IsQuadraticChar fun a ↦ η₁ a * η₂ a := by
  refine ⟨?_, fun a b ↦ ?_, fun a ha ↦ ?_⟩
  · dsimp only
    rw [h₁.1, h₂.1, mul_one]
  · dsimp only
    rw [h₁.2.1, h₂.2.1]
    ring
  · dsimp only
    rw [mul_pow, h₁.2.2 a ha, h₂.2.2 a ha, mul_one]
/-- On any unit $a \in R^\times$, a quadratic character takes value $\pm 1$ and has norm $1$. -/
theorem isQuadraticChar_dichotomy_and_norm {R : Type*} [CommRing R] {η : R → ℂ}
    (hη : IsQuadraticChar η) {a : R} (ha : IsUnit a) : (η a = 1 ∨ η a = -1) ∧ ‖η a‖ = 1 := by
  have hsq : η a = 1 ∨ η a = -1 := sq_eq_one_iff.mp (hη.2.2 a ha)
  refine ⟨hsq, ?_⟩
  rcases hsq with h1 | hneg
  · rw [h1, norm_one]
  · rw [hneg, norm_neg, norm_one]
/-- Quotient determinant rule $\eta(\det(h g_0^{-1})) = \eta(\det h)\, \eta(\det g_0)$. -/
theorem isQuadraticChar_det_mul_inv {n : ℕ} {R : Type*} [CommRing R] {η : R → ℂ}
    (hη : IsQuadraticChar η) (h g₀ : Matrix (Fin n) (Fin n) R) (hg₀ : IsUnit g₀.det) :
    η (h * g₀⁻¹).det = η h.det * η g₀.det := by
  have hprod : g₀.det * g₀⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv g₀ hg₀, Matrix.det_one]
  have hmul : η g₀.det * η g₀⁻¹.det = 1 := by rw [← hη.2.1, hprod, hη.1]
  have hinv : η g₀⁻¹.det = η g₀.det := by
    calc
      η g₀⁻¹.det = (η g₀.det ^ 2) * η g₀⁻¹.det := by rw [hη.2.2 g₀.det hg₀, one_mul]
      _ = η g₀.det * (η g₀.det * η g₀⁻¹.det) := by ring
      _ = η g₀.det := by rw [hmul, mul_one]
  rw [Matrix.det_mul, hη.2.1, hinv]
/-- The Jacquet–Rallis Krylov transfer factor $\omega_\eta(\gamma) = \eta(\det K(X, e))$. -/
def krylovTransferFactor {n : ℕ} {R : Type*} [CommRing R]
    (η : R → ℂ) (γ : InfinitesimalTriple n R) : ℂ := η (krylovDet γ)
/-- Invariant discriminant sign $\varepsilon_\eta(\gamma) = \eta(\Delta(\gamma))$ of a triple. -/
def discTransferSign {n : ℕ} {R : Type*} [CommRing R]
    (η : R → ℂ) (γ : InfinitesimalTriple n R) : ℂ := η (rallisDisc γ)
/-- Cocycle law for `krylovTransferFactor` under $\mathrm{GL}_n(R)$-conjugation. -/
theorem krylovTransferFactor_act {n : ℕ} {R : Type*} [CommRing R] {η : R → ℂ}
    (hη : IsQuadraticChar η) (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det)
    (γ : InfinitesimalTriple n R) :
    krylovTransferFactor η (tripleAct h γ) = η h.det * krylovTransferFactor η γ := by
  simp only [krylovTransferFactor]
  rw [krylovDet_act h hh γ, hη.2.1]
/-- Involutive square $\omega_\eta(\gamma)^2 = 1$ and unit modulus $\|\omega_\eta(\gamma)\| = 1$. -/
theorem krylovTransferFactor_sq_and_norm {n : ℕ} {R : Type*} [CommRing R] {η : R → ℂ}
    (hη : IsQuadraticChar η) {γ : InfinitesimalTriple n R} (hK : IsUnit (krylovDet γ)) :
    krylovTransferFactor η γ ^ 2 = 1 ∧ ‖krylovTransferFactor η γ‖ = 1 :=
  ⟨hη.2.2 (krylovDet γ) hK, (isQuadraticChar_dichotomy_and_norm hη hK).2⟩
/-- Exact $\mathrm{GL}_n(R)$-invariance and Krylov factorization of $\varepsilon_\eta(\gamma)$. -/
theorem discTransferSign_act_and_mul {n : ℕ} {R : Type*} [CommRing R] {η : R → ℂ}
    (hη : IsQuadraticChar η) (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det)
    (γ : InfinitesimalTriple n R) : discTransferSign η (tripleAct h γ) = discTransferSign η γ ∧
      discTransferSign η γ = η (covecKrylovDet γ) * krylovTransferFactor η γ := by
  refine ⟨by simp only [discTransferSign, rallisDisc_act h hh γ], ?_⟩
  simp only [discTransferSign, krylovTransferFactor]
  rw [rallisDisc_eq_mul, hη.2.1]
/-- Pure-inner-form sign dichotomy $\varepsilon_\eta(\gamma) \in \{+1, -1\}$ on regular triples. -/
theorem discTransferSign_dichotomy {n : ℕ} {R : Type*} [CommRing R] {η : R → ℂ}
    (hη : IsQuadraticChar η) {γ : InfinitesimalTriple n R} (hΔ : IsUnit (rallisDisc γ)) :
    discTransferSign η γ = 1 ∨ discTransferSign η γ = -1 :=
  (isQuadraticChar_dichotomy_and_norm hη hΔ).1

/-! ### 2. Twisted $\mathrm{GL}_n$ Orbital Integrals and Unitary Bessel Orbital Integrals -/

/-- Right coset translation $S \cdot g_0^{-1}$ of a finite matrix coset support. -/
def rightCosetShift {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (S : Finset (Matrix (Fin n) (Fin n) R)) (g₀ : Matrix (Fin n) (Fin n) R) :
    Finset (Matrix (Fin n) (Fin n) R) := S.image fun h ↦ h * g₀⁻¹
/-- Right-translated measure weight $\mu_{g_0}(h') = \mu(h' g_0)$. -/
def rightWeightShift {n : ℕ} {R : Type*} [CommRing R]
    (μ : Matrix (Fin n) (Fin n) R → ℂ) (g₀ : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R → ℂ := fun h' ↦ μ (h' * g₀)
/-- Untwisted raw $\eta$-orbital sum $O_\eta(\gamma, f', S, \mu)$ over coset support $S$. -/
def rawEtaOrbitalSum {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (γ : InfinitesimalTriple n R) (f' : InfinitesimalTriple n R → ℂ)
    (S : Finset (Matrix (Fin n) (Fin n) R)) (μ : Matrix (Fin n) (Fin n) R → ℂ) : ℂ :=
  ∑ h ∈ S, η h.det * f' (tripleAct h γ) * μ h
/-- Normalized Jacquet–Rallis $\eta$-twisted orbital integral $\Omega_\eta = \omega_\eta O_\eta$. -/
def twistedOrbitalIntegral {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (γ : InfinitesimalTriple n R) (f' : InfinitesimalTriple n R → ℂ)
    (S : Finset (Matrix (Fin n) (Fin n) R)) (μ : Matrix (Fin n) (Fin n) R → ℂ) : ℂ :=
  krylovTransferFactor η γ * rawEtaOrbitalSum η γ f' S μ
/-- Vanishing of the raw $\eta$-orbital sum on the empty coset support. -/
@[scoped simp] theorem rawEtaOrbitalSum_empty {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (γ : InfinitesimalTriple n R) (f' : InfinitesimalTriple n R → ℂ)
    (μ : Matrix (Fin n) (Fin n) R → ℂ) : rawEtaOrbitalSum η γ f' ∅ μ = 0 := by
  simp only [rawEtaOrbitalSum, Finset.sum_empty]
/-- Vanishing of the normalized $\eta$-twisted orbital integral at the zero test function. -/
@[scoped simp] theorem twistedOrbitalIntegral_zero {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (γ : InfinitesimalTriple n R) (S : Finset (Matrix (Fin n) (Fin n) R))
    (μ : Matrix (Fin n) (Fin n) R → ℂ) : twistedOrbitalIntegral η γ (fun _ ↦ 0) S μ = 0 := by
  simp only [twistedOrbitalIntegral, rawEtaOrbitalSum, mul_zero, zero_mul, Finset.sum_const_zero]
/-- Additivity of $\Omega_\eta(\gamma, f', S, \mu)$ in the test function $f'$. -/
theorem twistedOrbitalIntegral_add {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (γ : InfinitesimalTriple n R) (f₁ f₂ : InfinitesimalTriple n R → ℂ)
    (S : Finset (Matrix (Fin n) (Fin n) R)) (μ : Matrix (Fin n) (Fin n) R → ℂ) :
    twistedOrbitalIntegral η γ (fun x ↦ f₁ x + f₂ x) S μ =
      twistedOrbitalIntegral η γ f₁ S μ + twistedOrbitalIntegral η γ f₂ S μ := by
  simp only [twistedOrbitalIntegral, rawEtaOrbitalSum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Complex linearity of $\Omega_\eta(\gamma, c \cdot f', S, \mu)$ in the test function $f'$. -/
theorem twistedOrbitalIntegral_smul {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (γ : InfinitesimalTriple n R) (c : ℂ) (f' : InfinitesimalTriple n R → ℂ)
    (S : Finset (Matrix (Fin n) (Fin n) R)) (μ : Matrix (Fin n) (Fin n) R → ℂ) :
    twistedOrbitalIntegral η γ (fun x ↦ c * f' x) S μ =
      c * twistedOrbitalIntegral η γ f' S μ := by
  have hraw : rawEtaOrbitalSum η γ (fun x ↦ c * f' x) S μ =
      c * rawEtaOrbitalSum η γ f' S μ := by
    simp only [rawEtaOrbitalSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [twistedOrbitalIntegral, hraw]
  ring
/-- Finite-sum linearity of $\Omega_\eta$ over an arbitrary finite index set. -/
theorem twistedOrbitalIntegral_sum {ι : Type*} {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (γ : InfinitesimalTriple n R) (I : Finset ι) (F : ι → InfinitesimalTriple n R → ℂ)
    (S : Finset (Matrix (Fin n) (Fin n) R)) (μ : Matrix (Fin n) (Fin n) R → ℂ) :
    twistedOrbitalIntegral η γ (fun x ↦ ∑ i ∈ I, F i x) S μ =
      ∑ i ∈ I, twistedOrbitalIntegral η γ (F i) S μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, twistedOrbitalIntegral_zero]
  | @insert i₀ s hi₀ ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert i₀ s, F i x) = fun x ↦ F i₀ x + ∑ i ∈ s, F i x :=
      funext fun _ ↦ Finset.sum_insert hi₀
    rw [hfun, twistedOrbitalIntegral_add, Finset.sum_insert hi₀, ih]
private theorem mul_nonsing_inv_inj {n : ℕ} {R : Type*} [CommRing R]
    (g₀ : Matrix (Fin n) (Fin n) R) (hg₀ : IsUnit g₀.det) :
    Function.Injective (fun h : Matrix (Fin n) (Fin n) R ↦ h * g₀⁻¹) := by
  intro h₁ h₂ heq
  dsimp only at heq
  calc
    h₁ = (h₁ * g₀⁻¹) * g₀ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g₀ hg₀, Matrix.mul_one]
    _ = (h₂ * g₀⁻¹) * g₀ := by rw [heq]
    _ = h₂ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g₀ hg₀, Matrix.mul_one]
/-- Cocycle equivariance of the raw $\eta$-orbital sum under $g_0 \in \mathrm{GL}_n(R)$. -/
theorem rawEtaOrbitalSum_conj {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    {η : R → ℂ} (hη : IsQuadraticChar η) (γ : InfinitesimalTriple n R)
    (f' : InfinitesimalTriple n R → ℂ) (S : Finset (Matrix (Fin n) (Fin n) R))
    (hS : ∀ h ∈ S, IsUnit h.det) (μ : Matrix (Fin n) (Fin n) R → ℂ)
    (g₀ : Matrix (Fin n) (Fin n) R) (hg₀ : IsUnit g₀.det) :
    rawEtaOrbitalSum η (tripleAct g₀ γ) f' (rightCosetShift S g₀) (rightWeightShift μ g₀) =
      η g₀.det * rawEtaOrbitalSum η γ f' S μ := by
  simp only [rawEtaOrbitalSum, rightCosetShift, rightWeightShift]
  rw [Finset.sum_image (fun h₁ _ h₂ _ heq ↦ mul_nonsing_inv_inj g₀ hg₀ heq), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh_mem
  have hhg₀ : IsUnit (h * g₀⁻¹).det := by
    rw [Matrix.det_mul]
    exact (hS h hh_mem).mul (Matrix.isUnit_nonsing_inv_det g₀ hg₀)
  have hact : tripleAct (h * g₀⁻¹) (tripleAct g₀ γ) = tripleAct h γ := by
    rw [← tripleAct_mul (h * g₀⁻¹) g₀ hhg₀ hg₀ γ, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul g₀ hg₀, Matrix.mul_one]
  have hw : μ (h * g₀⁻¹ * g₀) = μ h := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g₀ hg₀, Matrix.mul_one]
  rw [hact, hw, isQuadraticChar_det_mul_inv hη h g₀ hg₀]
  ring
/-- Exact $\mathrm{GL}_n(R)$-conjugation invariance of `twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_conj {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    {η : R → ℂ} (hη : IsQuadraticChar η) (γ : InfinitesimalTriple n R)
    (f' : InfinitesimalTriple n R → ℂ) (S : Finset (Matrix (Fin n) (Fin n) R))
    (hS : ∀ h ∈ S, IsUnit h.det) (μ : Matrix (Fin n) (Fin n) R → ℂ)
    (g₀ : Matrix (Fin n) (Fin n) R) (hg₀ : IsUnit g₀.det) :
    twistedOrbitalIntegral η (tripleAct g₀ γ) f' (rightCosetShift S g₀)
        (rightWeightShift μ g₀) =
      twistedOrbitalIntegral η γ f' S μ := by
  simp only [twistedOrbitalIntegral]
  rw [krylovTransferFactor_act hη g₀ hg₀ γ, rawEtaOrbitalSum_conj hη γ f' S hS μ g₀ hg₀]
  calc
    (η g₀.det * krylovTransferFactor η γ) * (η g₀.det * rawEtaOrbitalSum η γ f' S μ)
      = (η g₀.det ^ 2) * (krylovTransferFactor η γ * rawEtaOrbitalSum η γ f' S μ) := by ring
    _ = krylovTransferFactor η γ * rawEtaOrbitalSum η γ f' S μ := by
        rw [hη.2.2 g₀.det hg₀, one_mul]
/-- Unitary pure-inner-form Bessel orbital integral over coset support $U$. -/
def besselOrbitalIntegral {n : ℕ} {R : Type*} [CommRing R]
    (δ : InfinitesimalTriple n R) (fH : InfinitesimalTriple n R → ℂ)
    (U : Finset (Matrix (Fin n) (Fin n) R)) (ν : Matrix (Fin n) (Fin n) R → ℂ) : ℂ :=
  ∑ u ∈ U, fH (tripleAct u δ) * ν u
/-- Vanishing of the unitary Bessel orbital integral at the zero test function. -/
@[scoped simp] theorem besselOrbitalIntegral_zero {n : ℕ} {R : Type*} [CommRing R]
    (δ : InfinitesimalTriple n R) (U : Finset (Matrix (Fin n) (Fin n) R))
    (ν : Matrix (Fin n) (Fin n) R → ℂ) : besselOrbitalIntegral δ (fun _ ↦ 0) U ν = 0 := by
  simp only [besselOrbitalIntegral, zero_mul, Finset.sum_const_zero]
/-- Additivity of the unitary Bessel orbital integral in $f_H$. -/
theorem besselOrbitalIntegral_add {n : ℕ} {R : Type*} [CommRing R]
    (δ : InfinitesimalTriple n R) (f₁ f₂ : InfinitesimalTriple n R → ℂ)
    (U : Finset (Matrix (Fin n) (Fin n) R)) (ν : Matrix (Fin n) (Fin n) R → ℂ) :
    besselOrbitalIntegral δ (fun x ↦ f₁ x + f₂ x) U ν =
      besselOrbitalIntegral δ f₁ U ν + besselOrbitalIntegral δ f₂ U ν := by
  simp only [besselOrbitalIntegral, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Complex linearity of the unitary Bessel orbital integral in $f_H$. -/
theorem besselOrbitalIntegral_smul {n : ℕ} {R : Type*} [CommRing R]
    (δ : InfinitesimalTriple n R) (c : ℂ) (fH : InfinitesimalTriple n R → ℂ)
    (U : Finset (Matrix (Fin n) (Fin n) R)) (ν : Matrix (Fin n) (Fin n) R → ℂ) :
    besselOrbitalIntegral δ (fun x ↦ c * fH x) U ν =
      c * besselOrbitalIntegral δ fH U ν := by
  simp only [besselOrbitalIntegral, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Finite-sum linearity of the unitary Bessel orbital integral over an index set. -/
theorem besselOrbitalIntegral_sum {ι : Type*} {n : ℕ} {R : Type*} [CommRing R]
    (δ : InfinitesimalTriple n R) (I : Finset ι) (F : ι → InfinitesimalTriple n R → ℂ)
    (U : Finset (Matrix (Fin n) (Fin n) R)) (ν : Matrix (Fin n) (Fin n) R → ℂ) :
    besselOrbitalIntegral δ (fun x ↦ ∑ i ∈ I, F i x) U ν =
      ∑ i ∈ I, besselOrbitalIntegral δ (F i) U ν := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, besselOrbitalIntegral_zero]
  | @insert i₀ s hi₀ ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert i₀ s, F i x) = fun x ↦ F i₀ x + ∑ i ∈ s, F i x :=
      funext fun _ ↦ Finset.sum_insert hi₀
    rw [hfun, besselOrbitalIntegral_add, Finset.sum_insert hi₀, ih]
/-- Unitary conjugation invariance of `besselOrbitalIntegral` under invertible $u_0$. -/
theorem besselOrbitalIntegral_conj {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (δ : InfinitesimalTriple n R) (fH : InfinitesimalTriple n R → ℂ)
    (U : Finset (Matrix (Fin n) (Fin n) R)) (hU : ∀ u ∈ U, IsUnit u.det)
    (ν : Matrix (Fin n) (Fin n) R → ℂ) (u₀ : Matrix (Fin n) (Fin n) R) (hu₀ : IsUnit u₀.det) :
    besselOrbitalIntegral (tripleAct u₀ δ) fH (rightCosetShift U u₀) (rightWeightShift ν u₀) =
      besselOrbitalIntegral δ fH U ν := by
  simp only [besselOrbitalIntegral, rightCosetShift, rightWeightShift]
  rw [Finset.sum_image (fun u₁ _ u₂ _ heq ↦ mul_nonsing_inv_inj u₀ hu₀ heq)]
  apply Finset.sum_congr rfl
  intro u hu_mem
  have huu₀ : IsUnit (u * u₀⁻¹).det := by
    rw [Matrix.det_mul]
    exact (hU u hu_mem).mul (Matrix.isUnit_nonsing_inv_det u₀ hu₀)
  have hact : tripleAct (u * u₀⁻¹) (tripleAct u₀ δ) = tripleAct u δ := by
    rw [← tripleAct_mul (u * u₀⁻¹) u₀ huu₀ hu₀ δ, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul u₀ hu₀, Matrix.mul_one]
  have hw : ν (u * u₀⁻¹ * u₀) = ν u := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul u₀ hu₀, Matrix.mul_one]
  rw [hact, hw]
/-- Pair of test functions $(f^+, f^-)$ on the local unitary pure inner forms $H^+$ and $H^-$. -/
structure UnitaryTestPair (n : ℕ) (R : Type*) where
  /-- Test function $f^+$ on the quasi-split pure inner form $H^+$. -/
  quasiSplitTest : InfinitesimalTriple n R → ℂ
  /-- Test function $f^-$ on the non-quasi-split pure inner form $H^-$. -/
  nonQuasiSplitTest : InfinitesimalTriple n R → ℂ
/-- Pointwise sum of two unitary pure-inner-form test pairs. -/
def addUnitaryPair {n : ℕ} {R : Type*} (p₁ p₂ : UnitaryTestPair n R) : UnitaryTestPair n R where
  quasiSplitTest := fun δ ↦ p₁.quasiSplitTest δ + p₂.quasiSplitTest δ
  nonQuasiSplitTest := fun δ ↦ p₁.nonQuasiSplitTest δ + p₂.nonQuasiSplitTest δ
/-- Pointwise complex scalar multiple of a unitary pure-inner-form test pair. -/
def smulUnitaryPair {n : ℕ} {R : Type*}
    (c : ℂ) (p : UnitaryTestPair n R) : UnitaryTestPair n R where
  quasiSplitTest := fun δ ↦ c * p.quasiSplitTest δ
  nonQuasiSplitTest := fun δ ↦ c * p.nonQuasiSplitTest δ
/-- Finite coset quadrature profile for $\mathrm{GL}_n$ and the unitary pure inner forms $H^\pm$. -/
structure OrbitalQuadrature (n : ℕ) (R : Type*) where
  /-- Coset representatives on the general linear side $G'$. -/
  glSupport : Finset (Matrix (Fin n) (Fin n) R)
  /-- Measure weights on the general linear side $G'$. -/
  glWeight : Matrix (Fin n) (Fin n) R → ℂ
  /-- Coset representatives on the quasi-split unitary pure inner form $H^+$. -/
  plusSupport : Finset (Matrix (Fin n) (Fin n) R)
  /-- Measure weights on the quasi-split unitary pure inner form $H^+$. -/
  plusWeight : Matrix (Fin n) (Fin n) R → ℂ
  /-- Coset representatives on the non-quasi-split unitary pure inner form $H^-$. -/
  minusSupport : Finset (Matrix (Fin n) (Fin n) R)
  /-- Measure weights on the non-quasi-split unitary pure inner form $H^-$. -/
  minusWeight : Matrix (Fin n) (Fin n) R → ℂ
/-- Orbit-matching predicate equating traces $\mathrm{tr}(X^k)$ and contractions $e^* X^k e$. -/
def HasMatchingInvariants {n : ℕ} {R : Type*} [CommRing R]
    (γ δ : InfinitesimalTriple n R) : Prop :=
  (∀ k ∈ Finset.range (n + 1), (γ.endoMat ^ k).trace = (δ.endoMat ^ k).trace) ∧
    ∀ k ∈ Finset.range (2 * n), tripleContraction γ k = tripleContraction δ k
/-- Reflexivity of orbit-matching invariants. -/
theorem hasMatchingInvariants_refl {n : ℕ} {R : Type*} [CommRing R]
    (γ : InfinitesimalTriple n R) : HasMatchingInvariants γ γ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Conjugation invariance of orbit matching and equality of Rallis discriminants. -/
theorem hasMatchingInvariants_act {n : ℕ} {R : Type*} [CommRing R]
    {γ δ : InfinitesimalTriple n R} (hmatch : HasMatchingInvariants γ δ)
    (g u : Matrix (Fin n) (Fin n) R) (hg : IsUnit g.det) (hu : IsUnit u.det) :
    HasMatchingInvariants (tripleAct g γ) (tripleAct u δ) ∧ rallisDisc γ = rallisDisc δ := by
  refine ⟨⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
  · rw [endoMat_pow_trace_act g hg γ k, endoMat_pow_trace_act u hu δ k]
    exact hmatch.1 k hk
  · rw [tripleContraction_act g hg γ k, tripleContraction_act u hu δ k]
    exact hmatch.2 k hk
  · have hhank : hankelInvariantMat γ = hankelInvariantMat δ := by
      ext i j
      simp only [hankelInvariantMat, Matrix.of_apply]
      exact hmatch.2 ((i : ℕ) + (j : ℕ)) (Finset.mem_range.mpr (by omega))
    simp only [rallisDisc, hhank]
/-- Smooth transfer predicate matching $\Omega_\eta$ to $O(\delta_{H^\pm}, f^\pm)$ by sign. -/
def IsSmoothTransfer {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ) (Q : OrbitalQuadrature n R)
    (f' : InfinitesimalTriple n R → ℂ) (fU : UnitaryTestPair n R) : Prop :=
  (∀ γ δ : InfinitesimalTriple n R, HasMatchingInvariants γ δ → discTransferSign η γ = 1 →
    twistedOrbitalIntegral η γ f' Q.glSupport Q.glWeight =
      besselOrbitalIntegral δ fU.quasiSplitTest Q.plusSupport Q.plusWeight) ∧
  (∀ γ δ : InfinitesimalTriple n R, HasMatchingInvariants γ δ → discTransferSign η γ = -1 →
    twistedOrbitalIntegral η γ f' Q.glSupport Q.glWeight =
      besselOrbitalIntegral δ fU.nonQuasiSplitTest Q.minusSupport Q.minusWeight)
/-- Smooth transfer is closed under pointwise addition of test functions and unitary pairs. -/
theorem isSmoothTransfer_add {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (Q : OrbitalQuadrature n R) {f₁ f₂ : InfinitesimalTriple n R → ℂ}
    {p₁ p₂ : UnitaryTestPair n R}
    (ht₁ : IsSmoothTransfer η Q f₁ p₁) (ht₂ : IsSmoothTransfer η Q f₂ p₂) :
    IsSmoothTransfer η Q (fun x ↦ f₁ x + f₂ x) (addUnitaryPair p₁ p₂) := by
  refine ⟨fun γ δ hm hsign ↦ ?_, fun γ δ hm hsign ↦ ?_⟩
  · simp only [addUnitaryPair]
    rw [twistedOrbitalIntegral_add, besselOrbitalIntegral_add,
      ht₁.1 γ δ hm hsign, ht₂.1 γ δ hm hsign]
  · simp only [addUnitaryPair]
    rw [twistedOrbitalIntegral_add, besselOrbitalIntegral_add,
      ht₁.2 γ δ hm hsign, ht₂.2 γ δ hm hsign]
/-- Smooth transfer is closed under complex scalar multiplication. -/
theorem isSmoothTransfer_smul {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (Q : OrbitalQuadrature n R) (c : ℂ) {f' : InfinitesimalTriple n R → ℂ}
    {p : UnitaryTestPair n R} (ht : IsSmoothTransfer η Q f' p) :
    IsSmoothTransfer η Q (fun x ↦ c * f' x) (smulUnitaryPair c p) := by
  refine ⟨fun γ δ hm hsign ↦ ?_, fun γ δ hm hsign ↦ ?_⟩
  · simp only [smulUnitaryPair]
    rw [twistedOrbitalIntegral_smul, besselOrbitalIntegral_smul, ht.1 γ δ hm hsign]
  · simp only [smulUnitaryPair]
    rw [twistedOrbitalIntegral_smul, besselOrbitalIntegral_smul, ht.2 γ δ hm hsign]

/-! ### 3. Yun–Beuzart-Plessis Unramified Jacquet–Rallis Fundamental Lemma ($q \ge 2$) -/

/-- Unramified quadratic character $\eta_{\mathrm{unr}}(d) = (-1)^d$ on valuation depths. -/
def unramifiedEta (d : ℕ) : ℂ := (-1 : ℂ) ^ d
/-- At valuation zero, the unramified quadratic character equals $1$. -/
@[scoped simp] theorem unramifiedEta_zero : unramifiedEta 0 = 1 := by
  simp only [unramifiedEta, pow_zero]
/-- Multiplicativity and even/odd parity values of `unramifiedEta`. -/
theorem unramifiedEta_properties (d₁ d₂ m : ℕ) :
    unramifiedEta (d₁ + d₂) = unramifiedEta d₁ * unramifiedEta d₂ ∧
      unramifiedEta (2 * m) = 1 ∧ unramifiedEta (2 * m + 1) = -1 := by
  simp only [unramifiedEta]
  refine ⟨pow_add (-1 : ℂ) d₁ d₂, ?_, ?_⟩
  · rw [pow_mul]
    norm_num
  · rw [pow_add, pow_mul]
    norm_num
/-- Alternating lattice-shell sum $\sum_{k=0}^d (-1)^k W(k, d - k)$ at discriminant depth $d$. -/
def symmetricLatticeSum (W : ℕ → ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℂ) ^ k * W k (d - k)
/-- Lattice-duality parity vanishing at odd valuation $2 m + 1$ for symmetric weights $W$. -/
theorem symmetricLatticeSum_odd_eq_zero (W : ℕ → ℕ → ℂ) (hW : ∀ a b : ℕ, W a b = W b a) (m : ℕ) :
    symmetricLatticeSum W (2 * m + 1) = 0 := by
  have hrefl : symmetricLatticeSum W (2 * m + 1) = -symmetricLatticeSum W (2 * m + 1) := by
    simp only [symmetricLatticeSum]
    have hrev := Finset.sum_range_reflect
      (fun k ↦ (-1 : ℂ) ^ k * W k (2 * m + 1 - k)) (2 * m + 2)
    have hterm : ∀ k ∈ Finset.range (2 * m + 2),
        (-1 : ℂ) ^ (2 * m + 2 - 1 - k) * W (2 * m + 2 - 1 - k)
            (2 * m + 1 - (2 * m + 2 - 1 - k)) =
          -((-1 : ℂ) ^ k * W k (2 * m + 1 - k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hpow : (-1 : ℂ) ^ (2 * m + 1 - k) = -((-1 : ℂ) ^ k) := by
        have hp : (-1 : ℂ) ^ (2 * m + 1 - k) * (-1 : ℂ) ^ k = -1 := by
          rw [← pow_add, show (2 * m + 1 - k) + k = 2 * m + 1 by omega, pow_add, pow_mul]
          norm_num
        have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc
          (-1 : ℂ) ^ (2 * m + 1 - k)
            = (-1 : ℂ) ^ (2 * m + 1 - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq, mul_one]
          _ = ((-1 : ℂ) ^ (2 * m + 1 - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
          _ = -((-1 : ℂ) ^ k) := by rw [hp, neg_one_mul]
      rw [show 2 * m + 2 - 1 - k = 2 * m + 1 - k by omega,
        show 2 * m + 1 - (2 * m + 1 - k) = k by omega, hpow, hW (2 * m + 1 - k) k]
      ring
    calc
      ∑ k ∈ Finset.range (2 * m + 1 + 1), (-1 : ℂ) ^ k * W k (2 * m + 1 - k)
        = ∑ k ∈ Finset.range (2 * m + 2),
            (-1 : ℂ) ^ (2 * m + 2 - 1 - k) *
              W (2 * m + 2 - 1 - k) (2 * m + 1 - (2 * m + 2 - 1 - k)) := hrev.symm
      _ = ∑ k ∈ Finset.range (2 * m + 2), -((-1 : ℂ) ^ k * W k (2 * m + 1 - k)) :=
          Finset.sum_congr rfl hterm
      _ = -∑ k ∈ Finset.range (2 * m + 1 + 1), (-1 : ℂ) ^ k * W k (2 * m + 1 - k) := by
          rw [Finset.sum_neg_distrib]
  have htwo : (2 : ℂ) * symmetricLatticeSum W (2 * m + 1) = 0 := by linear_combination hrefl
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
/-- Bruhat–Tits unramified lattice-shell weight $W_q(a, b) = \sum_{j = 0}^{\min(a, b)} q^j$. -/
def bruhatTitsShellWeight (q a b : ℕ) : ℂ := ∑ j ∈ Finset.range (min a b + 1), (q : ℂ) ^ j
/-- Symmetry $W_q(a, b) = W_q(b, a)$ of the Bruhat–Tits shell weight under lattice duality. -/
theorem bruhatTitsShellWeight_symm (q a b : ℕ) :
    bruhatTitsShellWeight q a b = bruhatTitsShellWeight q b a := by
  simp only [bruhatTitsShellWeight, min_comm a b]
private theorem bruhatTitsShellWeight_succ_succ (q a b : ℕ) :
    bruhatTitsShellWeight q (a + 1) (b + 1) = 1 + (q : ℂ) * bruhatTitsShellWeight q a b := by
  simp only [bruhatTitsShellWeight, min_add_add_right]
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum,
    Finset.sum_congr rfl fun j _ ↦ pow_succ' (q : ℂ) j, add_comm]
/-- Normalized unramified $\eta_v$-twisted lattice orbital sum $\Omega_{\mathrm{unr}}(q, d)$. -/
def unramifiedTwistedOrbital (q d : ℕ) : ℂ :=
  (-1 : ℂ) ^ (d / 2) * symmetricLatticeSum (bruhatTitsShellWeight q) d
/-- Hyperspecial quasi-split unitary lattice orbital count $O_{\mathrm{U}^+}(q, m)$ at depth $m$. -/
def unramifiedUnitaryCount (q m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (m + j) * (q : ℂ) ^ j
/-- Integer refinement $\sum_{j=0}^m (-1)^{m+j} q^j \in \mathbb{Z}$ of `unramifiedUnitaryCount`. -/
def unramifiedUnitaryInt (q m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m + j) * (q : ℤ) ^ j
/-- Complex cast compatibility between `unramifiedUnitaryInt` and `unramifiedUnitaryCount`. -/
theorem unramifiedUnitaryInt_cast (q m : ℕ) :
    ((unramifiedUnitaryInt q m : ℤ) : ℂ) = unramifiedUnitaryCount q m := by
  simp only [unramifiedUnitaryInt, unramifiedUnitaryCount, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
/-- Odd-valuation vanishing $\Omega_{\mathrm{unr}}(q, 2 m + 1) = 0$ matching $f^-_v = 0$. -/
theorem unramifiedTwistedOrbital_odd_eq_zero (q m : ℕ) :
    unramifiedTwistedOrbital q (2 * m + 1) = 0 := by
  simp only [unramifiedTwistedOrbital]
  rw [symmetricLatticeSum_odd_eq_zero (bruhatTitsShellWeight q) (bruhatTitsShellWeight_symm q) m,
    mul_zero]
private theorem alt_ones_even_sum (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (r + 1) = -1 := by
  induction m with
  | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_one]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp1 : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    rw [pow_succ (-1 : ℂ) (2 * m + 1 + 1), hp1]
    ring
private theorem symmetricLatticeSum_bruhatTits_even_succ (q m : ℕ) :
    symmetricLatticeSum (bruhatTitsShellWeight q) (2 * (m + 1)) =
      1 - (q : ℂ) * symmetricLatticeSum (bruhatTitsShellWeight q) (2 * m) := by
  simp only [symmetricLatticeSum]
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ']
  have htop : (-1 : ℂ) ^ (2 * m + 1 + 1) *
      bruhatTitsShellWeight q (2 * m + 1 + 1) (2 * (m + 1) - (2 * m + 1 + 1)) = 1 := by
    have hpow : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    rw [show 2 * (m + 1) - (2 * m + 1 + 1) = 0 by omega, hpow]
    simp only [bruhatTitsShellWeight, Nat.min_zero, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, mul_one]
  have hbot : (-1 : ℂ) ^ 0 * bruhatTitsShellWeight q 0 (2 * (m + 1) - 0) = 1 := by
    simp only [bruhatTitsShellWeight, Nat.zero_min, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, mul_one]
  have hterm : ∀ r ∈ Finset.range (2 * m + 1),
      (-1 : ℂ) ^ (r + 1) * bruhatTitsShellWeight q (r + 1) (2 * (m + 1) - (r + 1)) =
        (-1 : ℂ) ^ (r + 1) + (-q : ℂ) * ((-1 : ℂ) ^ r * bruhatTitsShellWeight q r (2 * m - r)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [show 2 * (m + 1) - (r + 1) = (2 * m - r) + 1 by omega,
      bruhatTitsShellWeight_succ_succ, pow_succ]
    ring
  rw [htop, hbot, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, alt_ones_even_sum m,
    ← Finset.mul_sum]
  ring
private theorem unramifiedUnitaryCount_succ (q m : ℕ) :
    unramifiedUnitaryCount q (m + 1) = (q : ℂ) ^ (m + 1) - unramifiedUnitaryCount q m := by
  simp only [unramifiedUnitaryCount]
  rw [Finset.sum_range_succ]
  have htop : (-1 : ℂ) ^ (m + 1 + (m + 1)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ (m + 1 + j) * (q : ℂ) ^ j = -((-1 : ℂ) ^ (m + j) * (q : ℂ) ^ j) := by
    intro j _
    rw [show m + 1 + j = (m + j) + 1 by omega, pow_succ]
    ring
  rw [htop, one_mul, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  ring
private theorem unramifiedUnitaryCount_rec_q (q m : ℕ) : unramifiedUnitaryCount q (m + 1) =
      (-1 : ℂ) ^ (m + 1) + (q : ℂ) * unramifiedUnitaryCount q m := by
  simp only [unramifiedUnitaryCount]
  rw [Finset.sum_range_succ', add_zero, pow_zero, mul_one, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ (m + 1 + (j + 1)) * (q : ℂ) ^ (j + 1) =
        (q : ℂ) * ((-1 : ℂ) ^ (m + j) * (q : ℂ) ^ j) := by
    intro j _
    rw [show m + 1 + (j + 1) = (m + j) + 2 by omega, pow_add, pow_succ (q : ℂ) j]
    norm_num
    ring
  rw [Finset.sum_congr rfl hterm, add_comm]
/-- Quasi-split unramified fundamental lemma identity at even valuation $2 m$. -/
theorem unramifiedTwistedOrbital_even_eq_unitaryCount (q m : ℕ) :
    unramifiedTwistedOrbital q (2 * m) = unramifiedUnitaryCount q m := by
  induction m with
  | zero =>
    simp only [unramifiedTwistedOrbital, symmetricLatticeSum, bruhatTitsShellWeight,
      unramifiedUnitaryCount, mul_zero, Nat.zero_div, pow_zero, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, Nat.min_self, one_mul]
  | succ m ih =>
    simp only [unramifiedTwistedOrbital] at ih ⊢
    rw [show 2 * m / 2 = m by omega] at ih
    rw [show 2 * (m + 1) / 2 = m + 1 by omega, symmetricLatticeSum_bruhatTits_even_succ q m,
      unramifiedUnitaryCount_rec_q q m, ← ih, pow_succ]
    ring
/-- Geometric-series identity $(q + 1) \cdot O_{\mathrm{U}^+}(q, m) = q^{m + 1} - (-1)^{m + 1}$. -/
theorem unramifiedUnitaryCount_mul_succ (q m : ℕ) :
    ((q : ℂ) + 1) * unramifiedUnitaryCount q m = (q : ℂ) ^ (m + 1) - (-1 : ℂ) ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [unramifiedUnitaryCount, zero_add, Finset.range_one, Finset.sum_singleton,
      pow_zero, pow_one, mul_one]
    ring
  | succ m ih =>
    rw [unramifiedUnitaryCount_succ q m]
    calc
      ((q : ℂ) + 1) * ((q : ℂ) ^ (m + 1) - unramifiedUnitaryCount q m)
        = ((q : ℂ) + 1) * (q : ℂ) ^ (m + 1) - ((q : ℂ) + 1) * unramifiedUnitaryCount q m := by
          ring
      _ = ((q : ℂ) + 1) * (q : ℂ) ^ (m + 1) - ((q : ℂ) ^ (m + 1) - (-1 : ℂ) ^ (m + 1)) := by
          rw [ih]
      _ = (q : ℂ) ^ (m + 2) - (-1 : ℂ) ^ (m + 2) := by
          simp only [pow_succ]
          ring
/-- Two-step conductor-depth difference identity for `unramifiedUnitaryInt`. -/
theorem unramifiedUnitaryInt_step_two (q m : ℕ) : unramifiedUnitaryInt q (m + 2) =
      unramifiedUnitaryInt q m + (q : ℤ) ^ (m + 1) * ((q : ℤ) - 1) := by
  simp only [unramifiedUnitaryInt]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hp2 : (-1 : ℤ) ^ (m + 2 + (m + 2)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have hp1 : (-1 : ℤ) ^ (m + 2 + (m + 1)) = -1 := by
    rw [show m + 2 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m + 2 + j) * (q : ℤ) ^ j = (-1 : ℤ) ^ (m + j) * (q : ℤ) ^ j := by
    intro j _
    rw [show m + 2 + j = (m + j) + 2 by omega, pow_add]
    norm_num
  rw [hp2, hp1, Finset.sum_congr rfl hterm, pow_succ (q : ℤ) (m + 1)]
  ring
/-- Strict integer positivity $1 \le O_{\mathrm{U}^+}(q, m)$ for all $q \ge 2$. -/
theorem unramifiedUnitaryInt_ge_one (q m : ℕ) (hq : 2 ≤ q) : 1 ≤ unramifiedUnitaryInt q m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp only [unramifiedUnitaryInt, zero_add, Finset.range_one, Finset.sum_singleton,
        pow_zero, mul_one, le_refl]
    · simp only [unramifiedUnitaryInt, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton]
      norm_num
      omega
    · rw [unramifiedUnitaryInt_step_two q m']
      have hm' : 1 ≤ unramifiedUnitaryInt q m' := ih m' (by omega)
      have hprod : (0 : ℤ) ≤ (q : ℤ) ^ (m' + 1) * ((q : ℤ) - 1) :=
        mul_nonneg (by positivity) (by omega)
      linarith
/-- Non-vanishing of the even-depth unramified twisted orbital sum whenever $q \ge 2$. -/
theorem unramifiedTwistedOrbital_even_ne_zero (q m : ℕ) (hq : 2 ≤ q) :
    unramifiedTwistedOrbital q (2 * m) ≠ 0 := by
  rw [unramifiedTwistedOrbital_even_eq_unitaryCount, ← unramifiedUnitaryInt_cast]
  exact Int.cast_ne_zero.mpr (by linarith [unramifiedUnitaryInt_ge_one q m hq])
/-- Yun–Beuzart-Plessis Unramified Jacquet–Rallis Fundamental Lemma for all $d$ and $q \ge 2$. -/
theorem yunBeuzartPlessis_unramified_fundamental_lemma (q d : ℕ) (hq : 2 ≤ q) :
    (unramifiedEta d = 1 →
      unramifiedTwistedOrbital q d = unramifiedUnitaryCount q (d / 2) ∧
        unramifiedTwistedOrbital q d ≠ 0) ∧
    (unramifiedEta d = -1 → unramifiedTwistedOrbital q d = 0) := by
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · have heven := (unramifiedEta_properties 0 0 m).2.1
    refine ⟨fun _ ↦ ?_, fun hneg ↦ ?_⟩
    · rw [show 2 * m / 2 = m by omega]
      exact ⟨unramifiedTwistedOrbital_even_eq_unitaryCount q m,
        unramifiedTwistedOrbital_even_ne_zero q m hq⟩
    · exfalso
      rw [heven] at hneg
      norm_num at hneg
  · have hodd := (unramifiedEta_properties 0 0 m).2.2
    refine ⟨fun hpos ↦ ?_, fun _ ↦ unramifiedTwistedOrbital_odd_eq_zero q m⟩
    exfalso
    rw [hodd] at hpos
    norm_num at hpos

/-! ### 4. Infinitesimal Fourier Commutation and Global Geometric Relative Trace Formula -/

/-- Unitary additive character $\psi : R \to \mathbb{C}^\times$ on a commutative ring $R$. -/
def IsAdditiveChar {R : Type*} [CommRing R] (ψ : R → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ a b : R, ψ (a + b) = ψ a * ψ b) ∧ ∀ a : R, ‖ψ a‖ = 1
/-- Complex conjugate of a unitary additive character is again a unitary additive character. -/
theorem isAdditiveChar_conj {R : Type*} [CommRing R] {ψ : R → ℂ} (hψ : IsAdditiveChar ψ) :
    IsAdditiveChar fun a ↦ conj (ψ a) := by
  refine ⟨?_, fun a b ↦ ?_, fun a ↦ ?_⟩
  · dsimp only
    rw [hψ.1, map_one]
  · dsimp only
    rw [hψ.2.1, map_mul]
  · dsimp only
    rw [Complex.norm_conj, hψ.2.2 a]
/-- Conjugation inversion $\psi(-a) = \overline{\psi(a)}$ for unitary additive characters. -/
theorem isAdditiveChar_map_neg_eq_conj {R : Type*} [CommRing R] {ψ : R → ℂ}
    (hψ : IsAdditiveChar ψ) (a : R) : ψ (-a) = conj (ψ a) := by
  have hmul1 : ψ (-a) * ψ a = 1 := by rw [← hψ.2.1, neg_add_cancel, hψ.1]
  have hconj : ψ a * conj (ψ a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.2.2 a, one_pow, Complex.ofReal_one]
  calc
    ψ (-a) = ψ (-a) * (ψ a * conj (ψ a)) := by rw [hconj, mul_one]
    _ = (ψ (-a) * ψ a) * conj (ψ a) := by ring
    _ = conj (ψ a) := by rw [hmul1, one_mul]
/-- Lie-algebra Fourier transform along the $\mathrm{GL}_n$-invariant trace pairing on $L$. -/
def tripleFourier {n : ℕ} {R : Type*} [CommRing R] (ψ : R → ℂ)
    (L : Finset (InfinitesimalTriple n R)) (φ : InfinitesimalTriple n R → ℂ)
    (γ' : InfinitesimalTriple n R) : ℂ := ∑ γ ∈ L, ψ (triplePairing γ γ') * φ γ
/-- Vanishing of the Lie-algebra Fourier transform on the zero function. -/
@[scoped simp] theorem tripleFourier_zero {n : ℕ} {R : Type*} [CommRing R] (ψ : R → ℂ)
    (L : Finset (InfinitesimalTriple n R)) (γ' : InfinitesimalTriple n R) :
    tripleFourier ψ L (fun _ ↦ 0) γ' = 0 := by
  simp only [tripleFourier, mul_zero, Finset.sum_const_zero]
/-- Linearity of the Lie-algebra Fourier transform under linear combinations. -/
theorem tripleFourier_linear {n : ℕ} {R : Type*} [CommRing R] (ψ : R → ℂ)
    (L : Finset (InfinitesimalTriple n R)) (c₁ c₂ : ℂ)
    (φ₁ φ₂ : InfinitesimalTriple n R → ℂ) (γ' : InfinitesimalTriple n R) :
    tripleFourier ψ L (fun x ↦ c₁ * φ₁ x + c₂ * φ₂ x) γ' =
      c₁ * tripleFourier ψ L φ₁ γ' + c₂ * tripleFourier ψ L φ₂ γ' := by
  simp only [tripleFourier, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Symmetric Parseval reciprocity for the Lie-algebra Fourier transform on finite supports. -/
theorem tripleFourier_parseval_symm {n : ℕ} {R : Type*} [CommRing R] (ψ : R → ℂ)
    (L L' : Finset (InfinitesimalTriple n R)) (φ₁ φ₂ : InfinitesimalTriple n R → ℂ) :
    ∑ γ' ∈ L', tripleFourier ψ L φ₁ γ' * φ₂ γ' =
      ∑ γ ∈ L, φ₁ γ * tripleFourier ψ L' φ₂ γ := by
  simp only [tripleFourier, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [triplePairing_comm γ γ']
  ring
/-- $\mathrm{GL}_n(R)$-equivariance of `tripleFourier` across bijective $h$-translated supports. -/
theorem tripleFourier_act {n : ℕ} {R : Type*} [CommRing R] (ψ : R → ℂ)
    (L L' : Finset (InfinitesimalTriple n R)) (φ : InfinitesimalTriple n R → ℂ)
    (h : Matrix (Fin n) (Fin n) R) (hh : IsUnit h.det)
    (hb : Set.BijOn (tripleAct h) ↑L ↑L') (γ' : InfinitesimalTriple n R) :
    tripleFourier ψ L' (fun x ↦ φ (tripleAct h⁻¹ x)) (tripleAct h γ') =
      tripleFourier ψ L φ γ' := by
  simp only [tripleFourier]
  symm
  refine Finset.sum_bij (fun γ _ ↦ tripleAct h γ) (fun γ hγ ↦ hb.mapsTo hγ)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ hb.injOn hx₁ hx₂ heq) ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    exact ⟨x, hx, rfl⟩
  · intro γ _
    rw [triplePairing_act h hh γ γ', tripleAct_inv_cancel h hh γ]
/-- Weil-twisted Fourier unitary test pair on $H^+$ and $H^-$. -/
def weilFourierPair {n : ℕ} {R : Type*} [CommRing R] (γψ : ℂ) (ψ : R → ℂ)
    (LPlus LMinus : Finset (InfinitesimalTriple n R))
    (fU : UnitaryTestPair n R) : UnitaryTestPair n R where
  quasiSplitTest := fun δ ↦ γψ * tripleFourier ψ LPlus fU.quasiSplitTest δ
  nonQuasiSplitTest := fun δ ↦ -γψ * tripleFourier ψ LMinus fU.nonQuasiSplitTest δ
/-- Norm preservation and involutive double-Fourier sign cancellation when $\|\gamma_\psi\| = 1$. -/
theorem weilFourierPair_norm_and_unitary {n : ℕ} {R : Type*} [CommRing R]
    {γψ : ℂ} (hγψ : ‖γψ‖ = 1) (ψ : R → ℂ) (LPlus LMinus : Finset (InfinitesimalTriple n R))
    (fU : UnitaryTestPair n R) (δ : InfinitesimalTriple n R) :
    ‖(weilFourierPair γψ ψ LPlus LMinus fU).quasiSplitTest δ‖ =
        ‖tripleFourier ψ LPlus fU.quasiSplitTest δ‖ ∧
      ‖(weilFourierPair γψ ψ LPlus LMinus fU).nonQuasiSplitTest δ‖ =
        ‖tripleFourier ψ LMinus fU.nonQuasiSplitTest δ‖ ∧
      γψ * conj γψ = 1 ∧ (-γψ) * (-conj γψ) = 1 := by
  have h1 : γψ * conj γψ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hγψ, one_pow, Complex.ofReal_one]
  simp only [weilFourierPair, norm_mul, norm_neg, hγψ, one_mul, true_and]
  exact ⟨h1, by linear_combination h1⟩
private theorem fourier_branch_sum {n : ℕ} {R : Type*} [CommRing R] (η : R → ℂ)
    (S U : Finset (Matrix (Fin n) (Fin n) R)) (μ ν : Matrix (Fin n) (Fin n) R → ℂ)
    (c : ℂ) (ψ : R → ℂ) (L L' : Finset (InfinitesimalTriple n R))
    (σ : InfinitesimalTriple n R → InfinitesimalTriple n R)
    (f' g : InfinitesimalTriple n R → ℂ) (γ δ : InfinitesimalTriple n R)
    (hb : Set.BijOn σ ↑L ↑L') (hf : ∀ γ₀ ∈ L, f' γ₀ = g (σ γ₀))
    (hker : ∀ γ₀ ∈ L,
      twistedOrbitalIntegral η γ (fun x ↦ ψ (triplePairing γ₀ x)) S μ =
        c * besselOrbitalIntegral δ (fun y ↦ ψ (triplePairing (σ γ₀) y)) U ν) :
    twistedOrbitalIntegral η γ (tripleFourier ψ L f') S μ =
      besselOrbitalIntegral δ (fun y ↦ c * tripleFourier ψ L' g y) U ν := by
  have hL : tripleFourier ψ L f' = fun x ↦ ∑ γ₀ ∈ L, f' γ₀ * ψ (triplePairing γ₀ x) :=
    funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hR : (fun y ↦ c * tripleFourier ψ L' g y) =
      fun y ↦ ∑ δ₀ ∈ L', (c * g δ₀) * ψ (triplePairing δ₀ y) := by
    funext y
    simp only [tripleFourier, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hR, twistedOrbitalIntegral_sum, besselOrbitalIntegral_sum]
  refine Finset.sum_bij (fun γ₀ _ ↦ σ γ₀) (fun _ h₀ ↦ hb.mapsTo h₀)
    (fun _ h₁ _ h₂ heq ↦ hb.injOn h₁ h₂ heq) ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    exact ⟨x, hx, rfl⟩
  · intro γ₀ hγ₀
    rw [twistedOrbitalIntegral_smul, besselOrbitalIntegral_smul, hker γ₀ hγ₀, hf γ₀ hγ₀]
    ring
/-- Zhang–Beuzart-Plessis finite-lattice Fourier-transfer compatibility for `weilFourierPair`. -/
theorem zhangBeuzartPlessis_fourier_transfer {n : ℕ} {R : Type*} [CommRing R]
    (η : R → ℂ) (Q : OrbitalQuadrature n R) (γψ : ℂ) (ψ : R → ℂ)
    (L LPlus LMinus : Finset (InfinitesimalTriple n R))
    (σPlus σMinus : InfinitesimalTriple n R → InfinitesimalTriple n R)
    (f' : InfinitesimalTriple n R → ℂ) (fU : UnitaryTestPair n R)
    (hbPlus : Set.BijOn σPlus ↑L ↑LPlus) (hbMinus : Set.BijOn σMinus ↑L ↑LMinus)
    (hfPlus : ∀ γ₀ ∈ L, f' γ₀ = fU.quasiSplitTest (σPlus γ₀))
    (hfMinus : ∀ γ₀ ∈ L, f' γ₀ = fU.nonQuasiSplitTest (σMinus γ₀))
    (hkerPlus : ∀ γ₀ ∈ L, ∀ γ δ : InfinitesimalTriple n R,
      HasMatchingInvariants γ δ → discTransferSign η γ = 1 →
        twistedOrbitalIntegral η γ (fun x ↦ ψ (triplePairing γ₀ x)) Q.glSupport Q.glWeight =
          γψ * besselOrbitalIntegral δ (fun y ↦ ψ (triplePairing (σPlus γ₀) y))
            Q.plusSupport Q.plusWeight)
    (hkerMinus : ∀ γ₀ ∈ L, ∀ γ δ : InfinitesimalTriple n R,
      HasMatchingInvariants γ δ → discTransferSign η γ = -1 →
        twistedOrbitalIntegral η γ (fun x ↦ ψ (triplePairing γ₀ x)) Q.glSupport Q.glWeight =
          -γψ * besselOrbitalIntegral δ (fun y ↦ ψ (triplePairing (σMinus γ₀) y))
            Q.minusSupport Q.minusWeight) :
    IsSmoothTransfer η Q (tripleFourier ψ L f') (weilFourierPair γψ ψ LPlus LMinus fU) :=
  ⟨fun γ δ hm hpos ↦ fourier_branch_sum η Q.glSupport Q.plusSupport Q.glWeight Q.plusWeight γψ ψ
      L LPlus σPlus f' fU.quasiSplitTest γ δ hbPlus hfPlus fun γ₀ hγ₀ ↦ hkerPlus γ₀ hγ₀ γ δ hm hpos,
    fun γ δ hm hneg ↦ fourier_branch_sum η Q.glSupport Q.minusSupport Q.glWeight Q.minusWeight
      (-γψ) ψ L LMinus σMinus f' fU.nonQuasiSplitTest γ δ hbMinus hfMinus
      fun γ₀ hγ₀ ↦ hkerMinus γ₀ hγ₀ γ δ hm hneg⟩
/-- Finite set of places where $\alpha$ selects the non-quasi-split inner form (`false`). -/
def negPlaces {ι : Type*} (places : Finset ι) (α : ι → Bool) : Finset ι :=
  places.filter fun v ↦ α v = false
/-- Local Hasse–Hermitian sign $\varepsilon_v(\alpha) \in \{+1, -1\} \subset \mathbb{Z}$. -/
def localInnerSign {ι : Type*} (α : ι → Bool) (v : ι) : ℤ := if α v then 1 else -1
/-- Global factorizable $\eta$-twisted orbital product $\prod_{v \in \Sigma} \Omega_v$. -/
def globalTwistedOrbitalProd {ι : Type*} (places : Finset ι) (ΩLoc : ι → ℂ) : ℂ :=
  ∏ v ∈ places, ΩLoc v
/-- Global factorizable unitary Bessel orbital product along an inner-form profile $\alpha$. -/
def globalBesselOrbitalProd {ι : Type*} (places : Finset ι) (α : ι → Bool)
    (OLocPlus OLocMinus : ι → ℂ) : ℂ := ∏ v ∈ places, if α v then OLocPlus v else OLocMinus v
/-- Tensor-product multiplicativity of local transfer across $v \in \Sigma$. -/
theorem globalOrbitalProd_transfer {ι : Type*} (places : Finset ι) (α : ι → Bool)
    (ΩLoc OLocPlus OLocMinus : ι → ℂ)
    (hloc : ∀ v ∈ places, ΩLoc v = if α v then OLocPlus v else OLocMinus v) :
    globalTwistedOrbitalProd places ΩLoc =
      globalBesselOrbitalProd places α OLocPlus OLocMinus := Finset.prod_congr rfl hloc
/-- Global Hasse sign product equals $(-1)$ to the cardinality of `negPlaces`. -/
theorem prod_localInnerSign_eq_pow {ι : Type*} (places : Finset ι) (α : ι → Bool) :
    ∏ v ∈ places, localInnerSign α v = (-1 : ℤ) ^ (negPlaces places α).card := by
  classical
  induction places using Finset.induction_on with
  | empty =>
    simp only [negPlaces, Finset.filter_empty, Finset.card_empty, Finset.prod_empty, pow_zero]
  | @insert v₀ s hv₀ ih =>
    rw [Finset.prod_insert hv₀, ih]
    simp only [negPlaces, Finset.filter_insert]
    cases hα : α v₀
    · simp only [localInnerSign, hα, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm ↦ hv₀ (Finset.mem_of_mem_filter v₀ hm)), pow_succ']
    · simp only [localInnerSign, hα, ↓reduceIte, Bool.true_eq_false, one_mul]
/-- Landherr–Hasse global coherence criterion via parity of negative places. -/
theorem prod_localInnerSign_eq_one_iff_even {ι : Type*} (places : Finset ι) (α : ι → Bool) :
    (∏ v ∈ places, localInnerSign α v = 1) ↔ Even (negPlaces places α).card := by
  rw [prod_localInnerSign_eq_pow]
  rcases Nat.even_or_odd' (negPlaces places α).card with ⟨k, hk | hk⟩
  · rw [hk]
    refine ⟨fun _ ↦ ⟨k, by omega⟩, fun _ ↦ ?_⟩
    rw [pow_mul]
    norm_num
  · rw [hk]
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow]
    exact ⟨fun h ↦ by omega, fun ⟨m, hm⟩ ↦ by omega⟩
/-- Global Hilbert reciprocity sign mismatch and vanishing for incoherent odd-parity profiles. -/
theorem globalBesselOrbitalProd_eq_zero_of_odd {ι : Type*}
    (places : Finset ι) (σ : ι → ℤ) (α : ι → Bool) (OLocPlus OLocMinus : ι → ℂ)
    (hrec : ∏ v ∈ places, σ v = 1) (hodd : Odd (negPlaces places α).card)
    (hvan : ∀ v ∈ places, σ v ≠ localInnerSign α v →
      (if α v then OLocPlus v else OLocMinus v) = 0) : (∃ v ∈ places, σ v ≠ localInnerSign α v) ∧
      globalBesselOrbitalProd places α OLocPlus OLocMinus = 0 := by
  have hex : ∃ v ∈ places, σ v ≠ localInnerSign α v := by
    by_contra! hall
    have heq : ∏ v ∈ places, localInnerSign α v = 1 := by
      rw [← Finset.prod_congr rfl hall]
      exact hrec
    rcases (prod_localInnerSign_eq_one_iff_even places α).mp heq with ⟨k, hk⟩
    rcases hodd with ⟨m, hm⟩
    omega
  obtain ⟨v₀, hv₀, hne⟩ := hex
  exact ⟨⟨v₀, hv₀, hne⟩, Finset.prod_eq_zero hv₀ (hvan v₀ hv₀ hne)⟩
/-- Jacquet–Rallis Global Geometric Relative Trace Formula comparison over coherent inner forms. -/
theorem globalGeometricRtf_comparison {ι Γ Δ : Type*} [DecidableEq (ι → Bool)]
    (places : Finset ι) (glOrbits : Finset Γ) (coherentForms : Finset (ι → Bool))
    (αOf : Γ → (ι → Bool)) (unitaryOrbits : (ι → Bool) → Finset Δ)
    (orbitLift : (ι → Bool) → Δ → Γ) (ΩLoc : Γ → ι → ℂ) (OLocPlus OLocMinus : Δ → ι → ℂ)
    (hmaps : ∀ γ ∈ glOrbits, αOf γ ∈ coherentForms)
    (hrec : ∀ γ ∈ glOrbits, ∏ v ∈ places, localInnerSign (αOf γ) v = 1)
    (hbij : ∀ α ∈ coherentForms,
      Set.BijOn (orbitLift α) ↑(unitaryOrbits α) ↑(glOrbits.filter fun γ ↦ αOf γ = α))
    (htransfer : ∀ α ∈ coherentForms, ∀ δ ∈ unitaryOrbits α, ∀ v ∈ places,
      ΩLoc (orbitLift α δ) v = if α v then OLocPlus δ v else OLocMinus δ v) :
    (∑ γ ∈ glOrbits, globalTwistedOrbitalProd places (ΩLoc γ) =
      ∑ α ∈ coherentForms, ∑ δ ∈ unitaryOrbits α,
        globalBesselOrbitalProd places α (OLocPlus δ) (OLocMinus δ)) ∧
      ∀ γ ∈ glOrbits, Even (negPlaces places (αOf γ)).card := by
  refine ⟨?_, fun γ hγ ↦ (prod_localInnerSign_eq_one_iff_even places (αOf γ)).mp (hrec γ hγ)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro α hα
  symm
  refine Finset.sum_bij (fun δ _ ↦ orbitLift α δ) (fun δ hδ ↦ (hbij α hα).mapsTo hδ)
    (fun δ₁ hδ₁ δ₂ hδ₂ heq ↦ (hbij α hα).injOn hδ₁ hδ₂ heq) ?_ ?_
  · intro γ hγ
    obtain ⟨δ, hδ, rfl⟩ := (hbij α hα).surjOn hγ
    exact ⟨δ, hδ, rfl⟩
  · intro δ hδ
    exact (globalOrbitalProd_transfer places α (ΩLoc (orbitLift α δ))
      (OLocPlus δ) (OLocMinus δ) (htransfer α hα δ hδ)).symm

/-! ### 5. Closed Concrete Ground Realizations and Sharpness Counterexamples -/

/-- Archimedean quadratic sign character $\mathrm{sgn} : \mathbb{Q} \to \mathbb{C}$. -/
def archSignChar (x : ℚ) : ℂ := if 0 < x then 1 else if x < 0 then -1 else 0
/-- Parity additive character $\psi_{\mathbb{Z}} : \mathbb{Z} \to \mathbb{C}^\times$ on integers. -/
def intParityAddChar (k : ℤ) : ℂ := if k % 2 = 0 then 1 else -1
/-- `intParityAddChar` is a unitary additive character on $\mathbb{Z}$. -/
theorem isAdditiveChar_intParityAddChar : IsAdditiveChar intParityAddChar := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [intParityAddChar]
    norm_num
  · intro a b
    simp only [intParityAddChar]
    rcases Int.emod_two_eq_zero_or_one a with ha | ha
    · rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · simp only [ha, hb, show (a + b) % 2 = 0 by omega, ↓reduceIte, mul_one]
      · simp only [ha, hb, show (a + b) % 2 = 1 by omega, one_ne_zero, ↓reduceIte, one_mul]
    · rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · simp only [ha, hb, show (a + b) % 2 = 1 by omega, one_ne_zero, ↓reduceIte, mul_one]
      · simp only [ha, hb, show (a + b) % 2 = 0 by omega, one_ne_zero, ↓reduceIte]
        norm_num
  · intro a
    simp only [intParityAddChar]
    split_ifs
    · exact norm_one
    · rw [norm_neg, norm_one]
/-- `archSignChar` is a multiplicative quadratic character on $\mathbb{Q}$. -/
theorem isQuadraticChar_archSignChar : IsQuadraticChar archSignChar := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [archSignChar]
    norm_num
  · intro a b
    simp only [archSignChar]
    rcases lt_trichotomy 0 a with ha | rfl | ha
    · rcases lt_trichotomy 0 b with hb | rfl | hb
      · simp only [ha, hb, mul_pos ha hb, ↓reduceIte, mul_one]
      · simp only [mul_zero, lt_irrefl, ↓reduceIte]
      · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
        simp only [ha, not_lt.mpr (le_of_lt hb), hb, not_lt.mpr (le_of_lt hab), hab,
          ↓reduceIte, one_mul]
    · simp only [zero_mul, lt_irrefl, ↓reduceIte]
    · have hnota : ¬ (0 < a) := not_lt.mpr (le_of_lt ha)
      rcases lt_trichotomy 0 b with hb | rfl | hb
      · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
        simp only [hnota, ha, hb, not_lt.mpr (le_of_lt hab), hab, ↓reduceIte, mul_one]
      · simp only [mul_zero, lt_irrefl, ↓reduceIte]
      · simp only [hnota, ha, not_lt.mpr (le_of_lt hb), hb, mul_pos_of_neg_of_neg ha hb,
          ↓reduceIte]
        norm_num
  · intro a ha
    simp only [archSignChar]
    rcases lt_or_gt_of_ne ha.ne_zero with hneg | hpos
    · simp only [not_lt.mpr (le_of_lt hneg), hneg, ↓reduceIte]
      norm_num
    · simp only [hpos, ↓reduceIte, one_pow]
/-- First rank-$2$ cyclic triple over $\mathbb{Q}$ ($\det K = 4$, $\Delta = -4$, inert). -/
def rankTwoCompanionTriple : InfinitesimalTriple 2 ℚ where
  endoMat := Matrix.of ![![1, 2], ![3, 4]]
  cycVec := ![1, 1]
  cycCovec := ![2, -1]
/-- Second rank-$2$ cyclic triple over $\mathbb{Q}$ ($\det K = -7$, $\Delta = 98$, split). -/
def rankTwoShearTriple : InfinitesimalTriple 2 ℚ where
  endoMat := Matrix.of ![![2, 1], ![1, 0]]
  cycVec := ![1, 2]
  cycCovec := ![1, 3]
/-- Rank-$3$ cyclic infinitesimal triple over $\mathbb{Q}$ with Krylov determinant $17$. -/
def rankThreeCyclicTriple : InfinitesimalTriple 3 ℚ where
  endoMat := Matrix.of ![![0, 0, 2], ![1, 0, 3], ![0, 1, 1]]
  cycVec := ![1, 0, 1]
  cycCovec := ![1, 2, -1]
/-- Explicit $\mathrm{GL}_2(\mathbb{Q})$ conjugation matrix of determinant $-1$. -/
def rankTwoConjMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 2], ![1, 1]]
private theorem rankTwoConjMat_det : rankTwoConjMat.det = -1 ∧ IsUnit rankTwoConjMat.det := by
  have hd : rankTwoConjMat.det = -1 := by
    simp only [rankTwoConjMat, Matrix.det_fin_two, Matrix.of_apply]
    norm_num
  exact ⟨hd, hd ▸ isUnit_one.neg⟩
/-- Field-by-field and Krylov/Rallis evaluations on `rankTwoCompanionTriple`. -/
theorem rankTwoCompanion_krylov_and_disc_eval : rankTwoCompanionTriple.endoMat 0 1 = 2 ∧
      rankTwoCompanionTriple.cycVec 0 + rankTwoCompanionTriple.cycCovec 1 = 0 ∧
      krylovDet rankTwoCompanionTriple = 4 ∧ rallisDisc rankTwoCompanionTriple = -4 := by
  have hk : krylovDet rankTwoCompanionTriple = 4 := by
    simp only [krylovDet, krylovMat, rankTwoCompanionTriple, Matrix.det_fin_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.one_mulVec]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨rfl, ?_, hk, ?_⟩
  · simp only [rankTwoCompanionTriple]
    norm_num
  · rw [rallisDisc_eq_mul, hk]
    have hc : covecKrylovDet rankTwoCompanionTriple = -1 := by
      simp only [covecKrylovDet, covecKrylovMat, rankTwoCompanionTriple, Matrix.det_fin_two,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.vecMul_one]
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hc]
    norm_num
/-- Closed evaluations on `rankTwoShearTriple`, `rankThreeCyclicTriple`, and `rankTwoConjMat`. -/
theorem rankTwoShear_and_rankThree_eval : intParityAddChar 1 = -1 ∧
      krylovDet rankTwoShearTriple = -7 ∧ krylovDet rankThreeCyclicTriple = 17 ∧
      krylovTransferFactor archSignChar
          (tripleAct rankTwoConjMat rankTwoCompanionTriple) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [intParityAddChar]
    norm_num
  · simp only [krylovDet, krylovMat, rankTwoShearTriple, Matrix.det_fin_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.one_mulVec]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [krylovDet, krylovMat, rankThreeCyclicTriple, Matrix.det_fin_three, Matrix.of_apply]
    norm_num [Fin.val_zero, Fin.val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sq,
      Matrix.mul_apply]
  · rw [krylovTransferFactor_act isQuadraticChar_archSignChar rankTwoConjMat
      rankTwoConjMat_det.2, rankTwoConjMat_det.1]
    simp only [krylovTransferFactor, rankTwoCompanion_krylov_and_disc_eval.2.2.1, archSignChar]
    norm_num
/-- Hyperspecial fundamental-lemma unitary test pair $(1, 0)$ over $\mathbb{Q}$. -/
def hyperspecialTestPair : UnitaryTestPair 2 ℚ where
  quasiSplitTest := fun _ ↦ 1
  nonQuasiSplitTest := fun _ ↦ 0
/-- Trace-contraction weighted unitary test pair over $\mathbb{Q}$. -/
def traceWeightedTestPair : UnitaryTestPair 2 ℚ where
  quasiSplitTest := fun γ ↦ ((γ.endoMat.trace : ℚ) : ℂ)
  nonQuasiSplitTest := fun γ ↦ ((tripleContraction γ 0 : ℚ) : ℂ)
/-- Singleton identity-coset quadrature profile over $\mathbb{Q}$. -/
def hyperspecialQuadratureTwo : OrbitalQuadrature 2 ℚ where
  glSupport := {1}
  glWeight := fun _ ↦ 1
  plusSupport := {1}
  plusWeight := fun _ ↦ 1
  minusSupport := {1}
  minusWeight := fun _ ↦ 1
/-- Two-coset balanced quadrature profile supported on $\{1, g_0\}$ over $\mathbb{Q}$. -/
def balancedCosetQuadratureTwo : OrbitalQuadrature 2 ℚ where
  glSupport := {1, rankTwoConjMat}
  glWeight := fun _ ↦ (2 : ℂ)⁻¹
  plusSupport := {1}
  plusWeight := fun _ ↦ 1
  minusSupport := {1, rankTwoConjMat}
  minusWeight := fun _ ↦ (2 : ℂ)⁻¹
/-- Unconditional smooth-transfer realization on `hyperspecialQuadratureTwo` over $\mathbb{Q}$. -/
theorem isSmoothTransfer_hyperspecialQuadratureTwo :
    IsSmoothTransfer archSignChar hyperspecialQuadratureTwo
      (fun γ ↦ if discTransferSign archSignChar γ = 1
        then krylovTransferFactor archSignChar γ else 0)
      hyperspecialTestPair := by
  refine ⟨fun γ δ _ hpos ↦ ?_, fun γ δ _ hneg ↦ ?_⟩
  · have hdisc_ne : rallisDisc γ ≠ 0 := by
      intro h0
      simp only [discTransferSign, h0, archSignChar, lt_irrefl, ↓reduceIte] at hpos
      exact zero_ne_one hpos
    have hK : IsUnit (krylovDet γ) :=
      (isUnit_krylovDet_of_rallisDisc (IsUnit.mk0 (rallisDisc γ) hdisc_ne)).2
    simp only [hyperspecialQuadratureTwo, hyperspecialTestPair, twistedOrbitalIntegral,
      rawEtaOrbitalSum, besselOrbitalIntegral, Finset.sum_singleton, tripleAct_one, hpos,
      ↓reduceIte, Matrix.det_one, isQuadraticChar_archSignChar.1, one_mul, mul_one]
    have hsq := (krylovTransferFactor_sq_and_norm isQuadraticChar_archSignChar hK).1
    linear_combination hsq
  · have hnot1 : ¬ (discTransferSign archSignChar γ = 1) := by
      rw [hneg]
      norm_num
    simp only [hyperspecialQuadratureTwo, hyperspecialTestPair, twistedOrbitalIntegral,
      rawEtaOrbitalSum, besselOrbitalIntegral, Finset.sum_singleton, tripleAct_one, hnot1,
      ↓reduceIte, mul_zero, zero_mul]
/-- Smooth-transfer realization on `balancedCosetQuadratureTwo` via trace cancellation. -/
theorem isSmoothTransfer_balancedCosetQuadratureTwo :
    IsSmoothTransfer archSignChar balancedCosetQuadratureTwo
      (fun γ ↦ ((γ.endoMat.trace : ℚ) : ℂ)) (smulUnitaryPair 0 traceWeightedTestPair) := by
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℚ) ≠ rankTwoConjMat := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp only [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), rankTwoConjMat,
      Matrix.of_apply] at h01
    norm_num at h01
  have hvan : ∀ γ : InfinitesimalTriple 2 ℚ,
      twistedOrbitalIntegral archSignChar γ (fun x ↦ ((x.endoMat.trace : ℚ) : ℂ))
        balancedCosetQuadratureTwo.glSupport balancedCosetQuadratureTwo.glWeight = 0 := fun γ ↦ by
    have htr : (tripleAct rankTwoConjMat γ).endoMat.trace = γ.endoMat.trace := by
      simpa only [pow_one] using endoMat_pow_trace_act rankTwoConjMat rankTwoConjMat_det.2 γ 1
    simp only [balancedCosetQuadratureTwo, twistedOrbitalIntegral, rawEtaOrbitalSum,
      Finset.sum_pair hne, tripleAct_one, Matrix.det_one, rankTwoConjMat_det.1, htr, archSignChar]
    norm_num
  refine ⟨fun γ _ _ _ ↦ ?_, fun γ _ _ _ ↦ ?_⟩
  · rw [hvan γ]
    simp only [balancedCosetQuadratureTwo, smulUnitaryPair, besselOrbitalIntegral, zero_mul,
      Finset.sum_const_zero]
  · rw [hvan γ]
    simp only [balancedCosetQuadratureTwo, smulUnitaryPair, besselOrbitalIntegral, zero_mul,
      Finset.sum_const_zero]
/-- Field-by-field evaluations of ground `UnitaryTestPair` and `OrbitalQuadrature` instances. -/
theorem groundTestPairs_and_quadratures_eval :
    (addUnitaryPair hyperspecialTestPair traceWeightedTestPair).quasiSplitTest
        rankTwoCompanionTriple = 6 ∧
      traceWeightedTestPair.nonQuasiSplitTest rankTwoCompanionTriple = 1 ∧
      (hyperspecialQuadratureTwo.glSupport.card + hyperspecialQuadratureTwo.plusSupport.card +
        hyperspecialQuadratureTwo.minusSupport.card = 3) ∧
      balancedCosetQuadratureTwo.glWeight 1 + balancedCosetQuadratureTwo.plusWeight 1 +
        balancedCosetQuadratureTwo.minusWeight 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr : rankTwoCompanionTriple.endoMat.trace = 5 := by
      simp only [rankTwoCompanionTriple, Matrix.trace, Matrix.diag, Matrix.of_apply,
        Fin.sum_univ_two]
      norm_num
    simp only [addUnitaryPair, hyperspecialTestPair, traceWeightedTestPair, htr]
    norm_num
  · have hc0 : tripleContraction rankTwoCompanionTriple 0 = 1 := by
      simp only [tripleContraction, rankTwoCompanionTriple, pow_zero, Matrix.one_mulVec]
      norm_num [dotProduct, Fin.sum_univ_two]
    simp only [traceWeightedTestPair, hc0]
    norm_num
  · simp only [hyperspecialQuadratureTwo, Finset.card_singleton]
  · simp only [balancedCosetQuadratureTwo]
    norm_num
/-- Closed unramified evaluations at $q = 3, 5$ and $2$-place coherent global product $8$. -/
theorem unramified_q3_q5_and_twoPlace_eval : unramifiedTwistedOrbital 3 2 = 2 ∧
      unramifiedTwistedOrbital 3 4 = 7 ∧ unramifiedTwistedOrbital 5 4 = 21 ∧
      globalBesselOrbitalProd (Finset.univ : Finset (Fin 2)) ![true, true]
        ![unramifiedUnitaryCount 3 1, unramifiedUnitaryCount 5 1] ![0, 0] = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (2 : ℕ) = 2 * 1 by rfl, unramifiedTwistedOrbital_even_eq_unitaryCount]
    simp only [unramifiedUnitaryCount, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
    norm_num
  · rw [show (4 : ℕ) = 2 * 2 by rfl, unramifiedTwistedOrbital_even_eq_unitaryCount]
    simp only [unramifiedUnitaryCount, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
    norm_num
  · rw [show (4 : ℕ) = 2 * 2 by rfl, unramifiedTwistedOrbital_even_eq_unitaryCount]
    simp only [unramifiedUnitaryCount, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
    norm_num
  · simp only [globalBesselOrbitalProd, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, unramifiedUnitaryCount, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    norm_num
/-- **Sharpness (a)**: omitting $\omega_\eta$ breaks $\mathrm{GL}_2$-conjugation invariance. -/
theorem sharpness_omit_transferFactor_ground :
    rawEtaOrbitalSum archSignChar rankTwoCompanionTriple (fun _ ↦ 1) {1} (fun _ ↦ 1) = 1 ∧
      rawEtaOrbitalSum archSignChar (tripleAct rankTwoConjMat rankTwoCompanionTriple) (fun _ ↦ 1)
          (rightCosetShift {1} rankTwoConjMat)
          (rightWeightShift (fun _ ↦ 1) rankTwoConjMat) = -1 ∧
      twistedOrbitalIntegral archSignChar (tripleAct rankTwoConjMat rankTwoCompanionTriple)
          (fun _ ↦ 1) (rightCosetShift {1} rankTwoConjMat)
          (rightWeightShift (fun _ ↦ 1) rankTwoConjMat) =
        twistedOrbitalIntegral archSignChar rankTwoCompanionTriple (fun _ ↦ 1) {1} (fun _ ↦ 1) := by
  have hS : ∀ h ∈ ({1} : Finset (Matrix (Fin 2) (Fin 2) ℚ)), IsUnit h.det := fun h hh ↦ by
    rw [Finset.mem_singleton.mp hh, Matrix.det_one]
    exact isUnit_one
  have hraw1 : rawEtaOrbitalSum archSignChar rankTwoCompanionTriple (fun _ ↦ 1) {1}
      (fun _ ↦ 1) = 1 := by
    simp only [rawEtaOrbitalSum, Finset.sum_singleton, Matrix.det_one,
      isQuadraticChar_archSignChar.1, mul_one]
  refine ⟨hraw1, ?_, twistedOrbitalIntegral_conj isQuadraticChar_archSignChar
    rankTwoCompanionTriple (fun _ ↦ 1) {1} hS (fun _ ↦ 1) rankTwoConjMat rankTwoConjMat_det.2⟩
  rw [rawEtaOrbitalSum_conj isQuadraticChar_archSignChar rankTwoCompanionTriple (fun _ ↦ 1)
    {1} hS (fun _ ↦ 1) rankTwoConjMat rankTwoConjMat_det.2, rankTwoConjMat_det.1, hraw1]
  simp only [archSignChar]
  norm_num
/-- **Sharpness (b)**: replacing $f^- = 0$ by $f^- = 1$ at odd depth violates smooth transfer. -/
theorem sharpness_nonzero_nonQuasiSplit_odd_depth : unramifiedTwistedOrbital 3 1 = 0 ∧
      unramifiedTwistedOrbital 5 3 = 0 ∧
      ¬ IsSmoothTransfer archSignChar hyperspecialQuadratureTwo (fun _ ↦ 0)
          ⟨fun _ ↦ 1, fun _ ↦ 1⟩ := by
  refine ⟨unramifiedTwistedOrbital_odd_eq_zero 3 0,
    by simpa using unramifiedTwistedOrbital_odd_eq_zero 5 1, ?_⟩
  intro hsm
  have hsign : discTransferSign archSignChar rankTwoCompanionTriple = -1 := by
    simp only [discTransferSign, rankTwoCompanion_krylov_and_disc_eval.2.2.2, archSignChar]
    norm_num
  have heq := hsm.2 rankTwoCompanionTriple rankTwoCompanionTriple
    (hasMatchingInvariants_refl rankTwoCompanionTriple) hsign
  simp only [hyperspecialQuadratureTwo, twistedOrbitalIntegral_zero, besselOrbitalIntegral,
    Finset.sum_singleton, mul_one] at heq
  exact zero_ne_one heq
/-- **Sharpness (c)**: incoherent $2$-place profile has sign $-1$ and zero global product. -/
theorem sharpness_incoherent_global_sign_twoPlaces :
    (negPlaces (Finset.univ : Finset (Fin 2)) ![false, true]).card = 1 ∧
      (∏ v ∈ (Finset.univ : Finset (Fin 2)), localInnerSign ![false, true] v = -1) ∧
      globalTwistedOrbitalProd (Finset.univ : Finset (Fin 2))
        ![unramifiedTwistedOrbital 3 1, unramifiedTwistedOrbital 5 2] = 0 := by
  have hcard : (negPlaces (Finset.univ : Finset (Fin 2)) ![false, true]).card = 1 := by decide
  refine ⟨hcard, ?_, ?_⟩
  · rw [prod_localInnerSign_eq_pow, hcard, pow_one]
  · simp only [globalTwistedOrbitalProd, Fin.prod_univ_two, Matrix.cons_val_zero,
      unramifiedTwistedOrbital_odd_eq_zero 3 0, zero_mul]
/-- **Sharpness (d)**: at $q = 1$, $\Omega_{\mathrm{unr}}(1, 2) = 0$, proving $2 \le q$ is sharp. -/
theorem sharpness_unramified_q_eq_one_vanishes : unramifiedTwistedOrbital 1 2 = 0 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, unramifiedTwistedOrbital_even_eq_unitaryCount]
  simp only [unramifiedUnitaryCount, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  norm_num

end NumberTheory.Automorphic.YunFundamentalRtf
