module

public import PaperLib.AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit
public import PaperLib.Meta.Linters
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Ball Uniformization and Analytic Kudla–Rapoport Special Divisors

Let $V_{\mathbb{C}} = \mathbb{C}^{d + 1}$ ($d \ge 1$) carry the signature-$(d, 1)$ Hermitian form
$$H_{d, 1}(z, w) = \sum_{i = 0}^{d - 1} \overline{z_i}\, w_i - \overline{z_d}\, w_d, \qquad
  Q_{d, 1}(z) = \sum_{i = 0}^{d - 1} |z_i|^2 - |z_d|^2.$$
In the complex analytic theory of unitary Shimura varieties of signature $(d, 1)$ developed by
Kudla and Rapoport and by Bruinier, Howard, Kudla, Rapoport, and Yang, the negative-line period
domain $\mathcal{D}_V = \{ [z] \in \mathbb{P}(V_{\mathbb{C}}) \mid Q_{d, 1}(z) < 0 \}$ is
identified via inhomogeneous coordinates $w_i = z_i z_d^{-1}$ with the open complex unit $d$-ball
$\mathbb{B}^d = \{ w \in \mathbb{C}^d \mid \sum_{i < d} |w_i|^2 < 1 \}$.

This module formalizes the signature-$(d, 1)$ Hermitian space, the $U(d, 1)$ fractional-linear
action and automorphy cocycle, orthogonal positivity on $z^\perp$, the analytic special divisor
dichotomy for $\mathcal{D}_x$, finite-genus complex uniformization quotients, pullback
identification of descended special cycles with $\Gamma_j$-orbit hyperplane unions, closed ground
realizations for $d = 2$ and $d = 3$, and boundary and signature sharpness theorems.

## Main declarations

- `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballHermitianForm`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballHermitianQuad`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballSignatureMatrix`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballIsUnitary`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballDualUnitaryInv`.
- `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballIsNegLine`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballInOpenUnitBall`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballDehomogChart`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballHomogLift`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballAutomorphyFactor`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballMobiusAct`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballAutomorphyFactor_cocycle_and_act`.
- `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaAnalyticDivisor`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaBallDivisor`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaSpecialLine`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaOrthog_pos_of_negLine`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaSpecialDivisor_empty_of_nonpos`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaSpecialDivisor_nonempty_iff_pos`.
- `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.KudlaGenusChart`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.KudlaCycleShell`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaOrbitLattice`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballUniformQuot`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaQuotientDivisor`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaCyclePullback_eq_orbitUnion`.
- `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaPicardGround_verification`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaThreeBallGround_verification`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaIsotropicDivisor_empty_picard`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaTimelikeDivisor_empty_picard`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballPosDefPeriodDomain_empty`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballBoundaryLift_isotropic`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballUnitaryToGl_conj_signatureEndo`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.ballUnitaryConjPel_hodge_splitting`,
  `AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm.kudlaPicardBoost_pappasPel_ground`.

## Source correspondence

- Stephen S. Kudla and Michael Rapoport, *Special cycles on unitary Shimura varieties I.
  Unramified local theory*, J. Reine Angew. Math. **697** (2014), 91–157, Section 3.
- Jan Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and Tonghai Yang,
  *Modularity of generating series of divisors on unitary Shimura varieties*, Astérisque **421**
  (2020), 7–125, Section 2.3 and Proposition 2.3.1.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm

open AlgebraicGeometry.ArakelovGeometry.KottwitzPolyUnit

/-! ### Part 1: Concrete Signature-(d, 1) Hermitian Space and Unitary Group U(d, 1) -/

private theorem ball_star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · simp [Complex.star_def, Complex.normSq_apply]
  · simp [Complex.star_def, Complex.normSq_apply]
    ring

private theorem ball_normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  simp [Complex.star_def, Complex.normSq_apply]

/-- Standard Hermitian sesquilinear pairing of signature `(d, 1)` on `ℂ^(d + 1)`. -/
def ballHermitianForm {d : ℕ} (z w : Fin (d + 1) → ℂ) : ℂ :=
  (∑ i : Fin d, star (z (Fin.castSucc i)) * w (Fin.castSucc i)) -
    star (z (Fin.last d)) * w (Fin.last d)

/-- Real quadratic norm `Q(z) = (∑_{i < d} |z_i|^2) - |z_d|^2` of signature `(d, 1)`. -/
def ballHermitianQuad {d : ℕ} (z : Fin (d + 1) → ℂ) : ℝ :=
  (∑ i : Fin d, Complex.normSq (z (Fin.castSucc i))) - Complex.normSq (z (Fin.last d))

/-- Diagonal entries `(1, ..., 1, -1)` of the signature-`(d, 1)` Hermitian matrix. -/
def ballSignatureDiag (d : ℕ) : Fin (d + 1) → ℂ :=
  Fin.snoc (fun _ : Fin d ↦ (1 : ℂ)) (-1 : ℂ)

/-- Diagonal signature matrix `I_{d, 1} = diag(1, ..., 1, -1)` representing `ballHermitianForm`. -/
def ballSignatureMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal (ballSignatureDiag d)

/-- Predicate asserting `g ∈ U(d, 1)`, meaning `gᴴ * I_{d, 1} * g = I_{d, 1}`. -/
def ballIsUnitary {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : Prop :=
  g.conjTranspose * ballSignatureMatrix d * g = ballSignatureMatrix d

/-- Adjoint unitary inverse `I_{d, 1} * gᴴ * I_{d, 1}` with respect to `ballSignatureMatrix d`. -/
def ballDualUnitaryInv {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  ballSignatureMatrix d * g.conjTranspose * ballSignatureMatrix d

/-- Coordinates of `ballSignatureDiag d`: `1` on `Fin.castSucc i` and `-1` on `Fin.last d`. -/
theorem ballSignatureDiag_values (d : ℕ) :
    (∀ i : Fin d, ballSignatureDiag d (Fin.castSucc i) = 1) ∧
      ballSignatureDiag d (Fin.last d) = -1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp [ballSignatureDiag]
  · simp [ballSignatureDiag]

/-- Conjugate-symmetry `H(w, z) = star (H(z, w))` of `ballHermitianForm`. -/
theorem ballHermitianForm_conj_symm {d : ℕ} (z w : Fin (d + 1) → ℂ) :
    ballHermitianForm w z = star (ballHermitianForm z w) := by
  simp only [ballHermitianForm, star_sub, star_sum, star_mul, star_star, mul_comm]

/-- Sesquilinearity of `ballHermitianForm`: right `ℂ`-linear and left conjugate-linear. -/
theorem ballHermitianForm_sesquilinear {d : ℕ} (a b : ℂ) (x y z w : Fin (d + 1) → ℂ) :
    ballHermitianForm z (a • x + b • y) =
        a * ballHermitianForm z x + b * ballHermitianForm z y ∧
      ballHermitianForm (a • x + b • y) w =
        star a * ballHermitianForm x w + star b * ballHermitianForm y w := by
  have hright : ∀ u : Fin (d + 1) → ℂ,
      ballHermitianForm u (a • x + b • y) =
        a * ballHermitianForm u x + b * ballHermitianForm u y := by
    intro u
    unfold ballHermitianForm
    have hsum :
        (∑ i : Fin d, star (u (Fin.castSucc i)) * ((a • x + b • y) (Fin.castSucc i))) =
          a * (∑ i : Fin d, star (u (Fin.castSucc i)) * x (Fin.castSucc i)) +
            b * (∑ i : Fin d, star (u (Fin.castSucc i)) * y (Fin.castSucc i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨hright z, ?_⟩
  rw [ballHermitianForm_conj_symm, hright w, star_add, star_mul, star_mul]
  rw [← ballHermitianForm_conj_symm w x, ← ballHermitianForm_conj_symm w y]
  ring

/-- Diagonal identity `ballHermitianForm z z = (ballHermitianQuad z : ℂ)`. -/
@[scoped simp]
theorem ballHermitianForm_self_eq_quad {d : ℕ} (z : Fin (d + 1) → ℂ) :
    ballHermitianForm z z = (ballHermitianQuad z : ℂ) := by
  unfold ballHermitianForm ballHermitianQuad
  have hsum : (∑ i : Fin d, star (z (Fin.castSucc i)) * z (Fin.castSucc i)) =
      ∑ i : Fin d, (Complex.normSq (z (Fin.castSucc i)) : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ ball_star_mul_self (z (Fin.castSucc i))
  rw [hsum, ball_star_mul_self]
  push_cast
  rfl

/-- Real and imaginary parts of `ballHermitianForm z z`. -/
theorem ballHermitianForm_self_re_im {d : ℕ} (z : Fin (d + 1) → ℂ) :
    (ballHermitianForm z z).re = ballHermitianQuad z ∧ (ballHermitianForm z z).im = 0 := by
  rw [ballHermitianForm_self_eq_quad]
  exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩

/-- Homogeneous quadratic scaling `Q(c • z) = |c|^2 * Q(z)`. -/
theorem ballHermitianQuad_smul {d : ℕ} (c : ℂ) (z : Fin (d + 1) → ℂ) :
    ballHermitianQuad (c • z) = Complex.normSq c * ballHermitianQuad z := by
  unfold ballHermitianQuad
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
  ring

/-- Involutivity (`I_{d, 1}^2 = 1`) and Hermiticity (`I_{d, 1}ᴴ = I_{d, 1}`). -/
theorem ballSignatureMatrix_sq_and_hermitian (d : ℕ) :
    ballSignatureMatrix d * ballSignatureMatrix d = 1 ∧
      (ballSignatureMatrix d).conjTranspose = ballSignatureMatrix d := by
  refine ⟨?_, ?_⟩
  · rw [ballSignatureMatrix, Matrix.diagonal_mul_diagonal]
    have hdiag :
        (fun i ↦ ballSignatureDiag d i * ballSignatureDiag d i) = fun _ ↦ (1 : ℂ) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [(ballSignatureDiag_values d).2]
      · intro j
        simp [(ballSignatureDiag_values d).1 j]
    rw [hdiag, Matrix.diagonal_one]
  · ext i j
    unfold ballSignatureMatrix
    rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte]
      refine Fin.lastCases ?_ ?_ j
      · simp [(ballSignatureDiag_values d).2]
      · intro k
        simp [(ballSignatureDiag_values d).1 k]
    · have hji : i ≠ j := fun h ↦ hij h.symm
      simp [hij, hji]

/-- Matrix representation `dotProduct (star z) (I_{d, 1}.mulVec w) = ballHermitianForm z w`. -/
theorem ballHermitianForm_eq_dotProduct {d : ℕ} (z w : Fin (d + 1) → ℂ) :
    dotProduct (star z) ((ballSignatureMatrix d).mulVec w) = ballHermitianForm z w := by
  unfold dotProduct ballSignatureMatrix ballHermitianForm
  rw [Fin.sum_univ_castSucc]
  have hmul : ∀ k : Fin (d + 1),
      (Matrix.diagonal (ballSignatureDiag d)).mulVec w k = ballSignatureDiag d k * w k :=
    fun k ↦ Matrix.mulVec_diagonal (ballSignatureDiag d) w k
  have hsum :
      (∑ i : Fin d, (star z) (Fin.castSucc i) *
          (Matrix.diagonal (ballSignatureDiag d)).mulVec w (Fin.castSucc i)) =
        ∑ i : Fin d, star (z (Fin.castSucc i)) * w (Fin.castSucc i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul, (ballSignatureDiag_values d).1 i, one_mul, Pi.star_apply]
  rw [hsum, hmul, (ballSignatureDiag_values d).2, Pi.star_apply]
  ring

private theorem ball_quad_conjTranspose_bilinear {d : ℕ}
    (g M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (z w : Fin (d + 1) → ℂ) :
    dotProduct (star (g.mulVec z)) (M.mulVec (g.mulVec w)) =
      dotProduct (star z) ((g.conjTranspose * M * g).mulVec w) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  have hL :
      (∑ a : Fin (d + 1), (∑ p : Fin (d + 1), star (z p) * star (g a p)) *
          ∑ b : Fin (d + 1), M a b * ∑ q : Fin (d + 1), g b q * w q) =
        ∑ a : Fin (d + 1), ∑ p : Fin (d + 1), ∑ b : Fin (d + 1), ∑ q : Fin (d + 1),
          star (z p) * star (g a p) * M a b * g b q * w q := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hR :
      (∑ p : Fin (d + 1), star (z p) * ∑ q : Fin (d + 1),
          (∑ b : Fin (d + 1), (∑ a : Fin (d + 1), star (g a p) * M a b) * g b q) * w q) =
        ∑ p : Fin (d + 1), ∑ q : Fin (d + 1), ∑ b : Fin (d + 1), ∑ a : Fin (d + 1),
          star (z p) * star (g a p) * M a b * g b q * w q := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc
    (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), ∑ q : Fin (d + 1),
        star (z p) * star (g a p) * M a b * g b q * w q)
      = ∑ b : Fin (d + 1), ∑ a : Fin (d + 1), ∑ q : Fin (d + 1),
          star (z p) * star (g a p) * M a b * g b q * w q := Finset.sum_comm
    _ = ∑ b : Fin (d + 1), ∑ q : Fin (d + 1), ∑ a : Fin (d + 1),
          star (z p) * star (g a p) * M a b * g b q * w q :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ q : Fin (d + 1), ∑ b : Fin (d + 1), ∑ a : Fin (d + 1),
          star (z p) * star (g a p) * M a b * g b q * w q := Finset.sum_comm

private theorem ball_conjTranspose_sig_mul_entry {d : ℕ}
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (p q : Fin (d + 1)) :
    (g.conjTranspose * ballSignatureMatrix d * g) p q =
      ballHermitianForm (fun k ↦ g k p) (fun k ↦ g k q) := by
  rw [← ballHermitianForm_eq_dotProduct]
  unfold dotProduct ballSignatureMatrix
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.diagonal_apply, mul_assoc]

/-- The identity matrix lies in `U(d, 1)`. -/
theorem ballIsUnitary_one (d : ℕ) :
    ballIsUnitary (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  unfold ballIsUnitary
  rw [Matrix.conjTranspose_one, one_mul, mul_one]

/-- Closure of `U(d, 1)` under matrix multiplication. -/
theorem ballUnitary_mul {d : ℕ} {g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg₁ : ballIsUnitary g₁) (hg₂ : ballIsUnitary g₂) :
    ballIsUnitary (g₁ * g₂) := by
  unfold ballIsUnitary at hg₁ hg₂ ⊢
  calc
    (g₁ * g₂).conjTranspose * ballSignatureMatrix d * (g₁ * g₂)
      = g₂.conjTranspose * (g₁.conjTranspose * ballSignatureMatrix d * g₁) * g₂ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = g₂.conjTranspose * ballSignatureMatrix d * g₂ := by rw [hg₁]
    _ = ballSignatureMatrix d := hg₂

/-- Every `g ∈ U(d, 1)` preserves both `ballHermitianForm` and `ballHermitianQuad`. -/
theorem ballUnitary_preserves_form_and_quad {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g)
    (z w : Fin (d + 1) → ℂ) :
    ballHermitianForm (g.mulVec z) (g.mulVec w) = ballHermitianForm z w ∧
      ballHermitianQuad (g.mulVec z) = ballHermitianQuad z := by
  have hform : ∀ u v : Fin (d + 1) → ℂ,
      ballHermitianForm (g.mulVec u) (g.mulVec v) = ballHermitianForm u v := by
    intro u v
    rw [← ballHermitianForm_eq_dotProduct, ← ballHermitianForm_eq_dotProduct]
    rw [ball_quad_conjTranspose_bilinear, hg]
  refine ⟨hform z w, ?_⟩
  rw [← (ballHermitianForm_self_re_im (g.mulVec z)).1, ← (ballHermitianForm_self_re_im z).1]
  rw [hform z z]

/-- Two-sided inverse and unitary group membership of `ballDualUnitaryInv g` for `g ∈ U(d, 1)`. -/
theorem ballUnitary_dualInv_mul {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : ballIsUnitary g) :
    ballDualUnitaryInv g * g = 1 ∧
      g * ballDualUnitaryInv g = 1 ∧
      ballIsUnitary (ballDualUnitaryInv g) := by
  have hsq : ballSignatureMatrix d * ballSignatureMatrix d = 1 :=
    (ballSignatureMatrix_sq_and_hermitian d).1
  have hleft : ballDualUnitaryInv g * g = 1 := by
    unfold ballDualUnitaryInv
    calc
      ballSignatureMatrix d * g.conjTranspose * ballSignatureMatrix d * g
        = ballSignatureMatrix d * (g.conjTranspose * ballSignatureMatrix d * g) := by
          simp only [Matrix.mul_assoc]
      _ = ballSignatureMatrix d * ballSignatureMatrix d := by rw [hg]
      _ = 1 := hsq
  have hright : g * ballDualUnitaryInv g = 1 := mul_eq_one_comm.1 hleft
  have hconj : (ballDualUnitaryInv g).conjTranspose * g.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hright, Matrix.conjTranspose_one]
  refine ⟨hleft, hright, ?_⟩
  unfold ballIsUnitary
  calc
    (ballDualUnitaryInv g).conjTranspose * ballSignatureMatrix d * ballDualUnitaryInv g
      = (ballDualUnitaryInv g).conjTranspose *
          (g.conjTranspose * ballSignatureMatrix d * g) * ballDualUnitaryInv g := by rw [hg]
    _ = ((ballDualUnitaryInv g).conjTranspose * g.conjTranspose) *
          ballSignatureMatrix d * (g * ballDualUnitaryInv g) := by simp only [Matrix.mul_assoc]
    _ = ballSignatureMatrix d := by rw [hconj, hright, one_mul, mul_one]

/-! ### Part 2: Negative-Line Period Domain, Complex d-Ball Chart, and U(d, 1) Möbius Cocycle -/

/-- Negative-cone predicate defining representatives of the period domain `𝒟_V`. -/
def ballIsNegLine {d : ℕ} (z : Fin (d + 1) → ℂ) : Prop :=
  ballHermitianQuad z < 0

/-- Open complex unit `d`-ball predicate `𝔹^d = { w ∈ ℂ^d | ∑_{i < d} |w_i|^2 < 1 }`. -/
def ballInOpenUnitBall {d : ℕ} (w : Fin d → ℂ) : Prop :=
  (∑ i : Fin d, Complex.normSq (w i)) < 1

/-- Every negative vector `z` satisfies `0 < |z_d|^2` and `∑_{i < d} |z_i|^2 < |z_d|^2`. -/
theorem ballNegLine_normSq_last_pos {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : ballIsNegLine z) :
    0 < Complex.normSq (z (Fin.last d)) ∧
      (∑ i : Fin d, Complex.normSq (z (Fin.castSucc i))) <
        Complex.normSq (z (Fin.last d)) := by
  unfold ballIsNegLine ballHermitianQuad at hz
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, Complex.normSq (z (Fin.castSucc i)) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (z (Fin.castSucc i))
  exact ⟨by linarith, by linarith⟩

/-- Timelike coordinate nonvanishing (`z_d ≠ 0`) on the negative-line period domain `𝒟_V`. -/
theorem ballNegLine_last_ne_zero {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : ballIsNegLine z) :
    z (Fin.last d) ≠ 0 := by
  intro hzero
  have hpos := (ballNegLine_normSq_last_pos hz).1
  rw [hzero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Guarded inhomogeneous complex `d`-ball chart `w_i = z_i z_d^{-1}` via `Units.mk0`. -/
noncomputable def ballDehomogChart {d : ℕ} (z : Fin (d + 1) → ℂ) (hz : ballIsNegLine z) :
    Fin d → ℂ :=
  fun i ↦ z (Fin.castSucc i) * (Units.mk0 (z (Fin.last d)) (ballNegLine_last_ne_zero hz)).inv

/-- Homogeneous section `w ↦ (w_0, ..., w_{d - 1}, 1)` lifting `ℂ^d` into `ℂ^(d + 1)`. -/
def ballHomogLift {d : ℕ} (w : Fin d → ℂ) : Fin (d + 1) → ℂ :=
  Fin.snoc w 1

/-- Automorphy factor `j(g, w) = (g · (w, 1))_d` of `g ∈ M_{d + 1}(ℂ)` at `w ∈ ℂ^d`. -/
def ballAutomorphyFactor {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (w : Fin d → ℂ) : ℂ :=
  (g.mulVec (ballHomogLift w)) (Fin.last d)

/-- Spacelike evaluation of `ballHomogLift w` at `Fin.castSucc i`. -/
@[scoped simp]
theorem ballHomogLift_castSucc {d : ℕ} (w : Fin d → ℂ) (i : Fin d) :
    ballHomogLift w (Fin.castSucc i) = w i := by
  simp [ballHomogLift]

/-- Timelike evaluation of `ballHomogLift w` at `Fin.last d`. -/
@[scoped simp]
theorem ballHomogLift_last {d : ℕ} (w : Fin d → ℂ) :
    ballHomogLift w (Fin.last d) = 1 := by
  simp [ballHomogLift]

/-- Quadratic norm identity `Q(w, 1) = (∑_{i < d} |w_i|^2) - 1` on homogeneous lifts. -/
@[scoped simp]
theorem ballHomogLift_quad {d : ℕ} (w : Fin d → ℂ) :
    ballHermitianQuad (ballHomogLift w) = (∑ i : Fin d, Complex.normSq (w i)) - 1 := by
  unfold ballHermitianQuad
  simp

/-- The origin `0 ∈ ℂ^d` lies in `𝔹^d` and `ballHomogLift 0` lies in `𝒟_V`. -/
theorem ballOrigin_in_ball_and_negLine (d : ℕ) :
    ballInOpenUnitBall (0 : Fin d → ℂ) ∧ ballIsNegLine (ballHomogLift (0 : Fin d → ℂ)) := by
  refine ⟨?_, ?_⟩
  · unfold ballInOpenUnitBall
    simp
  · unfold ballIsNegLine
    simp

/-- `w ∈ 𝔹^d` holds if and only if `ballHomogLift w` defines a negative line in `𝒟_V`. -/
theorem ballHomogLift_isNegLine_iff {d : ℕ} (w : Fin d → ℂ) :
    ballIsNegLine (ballHomogLift w) ↔ ballInOpenUnitBall w := by
  unfold ballIsNegLine ballInOpenUnitBall
  rw [ballHomogLift_quad]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `ballDehomogChart z hz` maps every negative vector into the open unit `d`-ball `𝔹^d`. -/
theorem ballDehomogChart_in_ball {d : ℕ} (z : Fin (d + 1) → ℂ) (hz : ballIsNegLine z) :
    ballInOpenUnitBall (ballDehomogChart z hz) := by
  unfold ballInOpenUnitBall ballDehomogChart
  let u : ℂˣ := Units.mk0 (z (Fin.last d)) (ballNegLine_last_ne_zero hz)
  have hu_val : (u : ℂ) = z (Fin.last d) := Units.val_mk0 (ballNegLine_last_ne_zero hz)
  have hu_mul : z (Fin.last d) * u.inv = 1 := by
    rw [← hu_val]
    exact u.val_inv
  have hnorm_mul : Complex.normSq (z (Fin.last d)) * Complex.normSq u.inv = 1 := by
    rw [← map_mul, hu_mul, map_one]
  obtain ⟨hpos, hlt⟩ := ballNegLine_normSq_last_pos hz
  have hprod :
      (∑ i : Fin d, Complex.normSq (z (Fin.castSucc i) * u.inv)) *
          Complex.normSq (z (Fin.last d)) <
        1 * Complex.normSq (z (Fin.last d)) := by
    calc
      (∑ i : Fin d, Complex.normSq (z (Fin.castSucc i) * u.inv)) *
          Complex.normSq (z (Fin.last d))
        = (∑ i : Fin d, Complex.normSq (z (Fin.castSucc i))) *
            (Complex.normSq (z (Fin.last d)) * Complex.normSq u.inv) := by
          simp only [map_mul, ← Finset.sum_mul]
          ring
      _ = ∑ i : Fin d, Complex.normSq (z (Fin.castSucc i)) := by rw [hnorm_mul, mul_one]
      _ < 1 * Complex.normSq (z (Fin.last d)) := by
        rw [one_mul]
        exact hlt
  exact lt_of_mul_lt_mul_right hprod (le_of_lt hpos)

/-- Scaling a negative vector `z` by a complex unit `c : ℂˣ` preserves `ballIsNegLine`. -/
theorem ballNegLine_smul_unit {d : ℕ} (c : ℂˣ) {z : Fin (d + 1) → ℂ} (hz : ballIsNegLine z) :
    ballIsNegLine ((c : ℂ) • z) := by
  unfold ballIsNegLine at hz ⊢
  rw [ballHermitianQuad_smul]
  have hc_ne : (c : ℂ) ≠ 0 := Units.ne_zero c
  have hc_pos : 0 < Complex.normSq (c : ℂ) :=
    lt_of_le_of_ne (Complex.normSq_nonneg (c : ℂ))
      (fun h0 ↦ hc_ne (Complex.normSq_eq_zero.1 h0.symm))
  exact mul_neg_of_pos_of_neg hc_pos hz

/-- Projective `ℂˣ`-scale invariance of the inhomogeneous ball chart `ballDehomogChart`. -/
theorem ballDehomogChart_smul_unit {d : ℕ} (c : ℂˣ) (z : Fin (d + 1) → ℂ)
    (hz : ballIsNegLine z) :
    ballDehomogChart ((c : ℂ) • z) (ballNegLine_smul_unit c hz) = ballDehomogChart z hz := by
  funext i
  unfold ballDehomogChart
  let u₁ : ℂˣ := Units.mk0 (z (Fin.last d)) (ballNegLine_last_ne_zero hz)
  let u₂ : ℂˣ := Units.mk0 (((c : ℂ) • z) (Fin.last d))
    (ballNegLine_last_ne_zero (ballNegLine_smul_unit c hz))
  change ((c : ℂ) • z) (Fin.castSucc i) * u₂.inv = z (Fin.castSucc i) * u₁.inv
  have hu₁ : z (Fin.last d) * u₁.inv = 1 := u₁.val_inv
  have hu₂ : ((c : ℂ) * z (Fin.last d)) * u₂.inv = 1 := u₂.val_inv
  have hc_inv : (c : ℂ) * c.inv = 1 := c.val_inv
  have hinv_eq : u₁.inv * c.inv = u₂.inv := by
    calc
      u₁.inv * c.inv
        = (u₁.inv * c.inv) * (((c : ℂ) * z (Fin.last d)) * u₂.inv) := by rw [hu₂, mul_one]
      _ = (z (Fin.last d) * u₁.inv) * ((c : ℂ) * c.inv) * u₂.inv := by ring
      _ = u₂.inv := by
        rw [hu₁, hc_inv]
        ring
  simp only [Pi.smul_apply, smul_eq_mul, ← hinv_eq]
  calc
    (c : ℂ) * z (Fin.castSucc i) * (u₁.inv * c.inv)
      = z (Fin.castSucc i) * u₁.inv * ((c : ℂ) * c.inv) := by ring
    _ = z (Fin.castSucc i) * u₁.inv := by rw [hc_inv, mul_one]

/-- Projective ray reconstruction `z_d • ballHomogLift (ballDehomogChart z hz) = z`. -/
theorem ballHomogLift_dehomog_ray {d : ℕ} (z : Fin (d + 1) → ℂ) (hz : ballIsNegLine z) :
    z (Fin.last d) • ballHomogLift (ballDehomogChart z hz) = z := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · simp [ballHomogLift]
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul, ballHomogLift_castSucc, ballDehomogChart]
    let u : ℂˣ := Units.mk0 (z (Fin.last d)) (ballNegLine_last_ne_zero hz)
    have hu : z (Fin.last d) * u.inv = 1 := u.val_inv
    calc
      z (Fin.last d) * (z (Fin.castSucc i) * u.inv)
        = z (Fin.castSucc i) * (z (Fin.last d) * u.inv) := by ring
      _ = z (Fin.castSucc i) := by rw [hu, mul_one]

/-- Two-sided chart-section bijection between `𝔹^d` and normalized negative lines (`z_d = 1`). -/
theorem ballDehomogChart_homogLift_bijection {d : ℕ} (w : Fin d → ℂ)
    (hw : ballInOpenUnitBall w) :
    ballDehomogChart (ballHomogLift w) ((ballHomogLift_isNegLine_iff w).2 hw) = w ∧
      ∀ (z : Fin (d + 1) → ℂ) (hz : ballIsNegLine z),
        z (Fin.last d) = 1 → ballHomogLift (ballDehomogChart z hz) = z := by
  refine ⟨?_, fun z hz hlast ↦ ?_⟩
  · funext i
    unfold ballDehomogChart
    let u : ℂˣ := Units.mk0 ((ballHomogLift w) (Fin.last d))
      (ballNegLine_last_ne_zero ((ballHomogLift_isNegLine_iff w).2 hw))
    change (ballHomogLift w) (Fin.castSucc i) * u.inv = w i
    have hu_one : (u : ℂ) = 1 := ballHomogLift_last w
    have hinv_one : u.inv = 1 := by
      have hmul : (u : ℂ) * u.inv = 1 := u.val_inv
      rw [hu_one, one_mul] at hmul
      exact hmul
    rw [ballHomogLift_castSucc, hinv_one, mul_one]
  · have hray := ballHomogLift_dehomog_ray z hz
    rw [hlast, one_smul] at hray
    exact hray

/-- Nonvanishing of the unitary automorphy factor `j(g, w) ≠ 0` for `g ∈ U(d, 1)` and `w ∈ 𝔹^d`. -/
theorem ballAutomorphyFactor_ne_zero {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g)
    {w : Fin d → ℂ} (hw : ballInOpenUnitBall w) :
    ballAutomorphyFactor g w ≠ 0 := by
  apply ballNegLine_last_ne_zero
  unfold ballIsNegLine
  rw [(ballUnitary_preserves_form_and_quad hg (ballHomogLift w) 0).2]
  exact (ballHomogLift_isNegLine_iff w).2 hw

/-- Fractional-linear Möbius action of `g ∈ U(d, 1)` on `w ∈ 𝔹^d` via `ballDehomogChart`. -/
noncomputable def ballMobiusAct {d : ℕ}
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (hg : ballIsUnitary g)
    (w : Fin d → ℂ) (hw : ballInOpenUnitBall w) : Fin d → ℂ :=
  ballDehomogChart (g.mulVec (ballHomogLift w))
    (Eq.mpr (congrArg (· < 0) (ballUnitary_preserves_form_and_quad hg (ballHomogLift w) 0).2)
      ((ballHomogLift_isNegLine_iff w).2 hw))

/-- `ballMobiusAct g hg w hw` lies in `𝔹^d` and lifts via `g · (w, 1) = j(g, w) • (g • w, 1)`. -/
theorem ballMobiusAct_in_ball_and_lift {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g)
    {w : Fin d → ℂ} (hw : ballInOpenUnitBall w) :
    ballInOpenUnitBall (ballMobiusAct g hg w hw) ∧
      g.mulVec (ballHomogLift w) =
        ballAutomorphyFactor g w • ballHomogLift (ballMobiusAct g hg w hw) :=
  ⟨ballDehomogChart_in_ball _ _, (ballHomogLift_dehomog_ray (g.mulVec (ballHomogLift w)) _).symm⟩

/-- Automorphy cocycle `j(g₁ * g₂, w) = j(g₁, g₂ • w) * j(g₂, w)` and associative Möbius action
`(g₁ * g₂) • w = g₁ • (g₂ • w)` for `g₁, g₂ ∈ U(d, 1)` on `𝔹^d`. -/
theorem ballAutomorphyFactor_cocycle_and_act {d : ℕ}
    {g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg₁ : ballIsUnitary g₁) (hg₂ : ballIsUnitary g₂)
    {w : Fin d → ℂ} (hw : ballInOpenUnitBall w) :
    ballAutomorphyFactor (g₁ * g₂) w =
        ballAutomorphyFactor g₁ (ballMobiusAct g₂ hg₂ w hw) * ballAutomorphyFactor g₂ w ∧
      ballMobiusAct (g₁ * g₂) (ballUnitary_mul hg₁ hg₂) w hw =
        ballMobiusAct g₁ hg₁ (ballMobiusAct g₂ hg₂ w hw)
          (ballMobiusAct_in_ball_and_lift hg₂ hw).1 := by
  set w₂ := ballMobiusAct g₂ hg₂ w hw
  have hw₂ : ballInOpenUnitBall w₂ := (ballMobiusAct_in_ball_and_lift hg₂ hw).1
  set w₁₂ := ballMobiusAct g₁ hg₁ w₂ hw₂
  have hlift₂ : g₂.mulVec (ballHomogLift w) = ballAutomorphyFactor g₂ w • ballHomogLift w₂ :=
    (ballMobiusAct_in_ball_and_lift hg₂ hw).2
  have hlift₁ : g₁.mulVec (ballHomogLift w₂) = ballAutomorphyFactor g₁ w₂ • ballHomogLift w₁₂ :=
    (ballMobiusAct_in_ball_and_lift hg₁ hw₂).2
  have hcomp :
      (g₁ * g₂).mulVec (ballHomogLift w) =
        (ballAutomorphyFactor g₁ w₂ * ballAutomorphyFactor g₂ w) • ballHomogLift w₁₂ := by
    rw [← Matrix.mulVec_mulVec, hlift₂, Matrix.mulVec_smul, hlift₁, smul_smul, mul_comm]
  have hcocycle :
      ballAutomorphyFactor (g₁ * g₂) w =
        ballAutomorphyFactor g₁ w₂ * ballAutomorphyFactor g₂ w := by
    change (g₁ * g₂).mulVec (ballHomogLift w) (Fin.last d) =
      ballAutomorphyFactor g₁ w₂ * ballAutomorphyFactor g₂ w
    simpa [ballHomogLift_last] using congr_fun hcomp (Fin.last d)
  refine ⟨hcocycle, ?_⟩
  have hc_ne : ballAutomorphyFactor g₁ w₂ * ballAutomorphyFactor g₂ w ≠ 0 :=
    mul_ne_zero (ballAutomorphyFactor_ne_zero hg₁ hw₂) (ballAutomorphyFactor_ne_zero hg₂ hw)
  let c : ℂˣ := Units.mk0 (ballAutomorphyFactor g₁ w₂ * ballAutomorphyFactor g₂ w) hc_ne
  have hw₁₂ : ballInOpenUnitBall w₁₂ := (ballMobiusAct_in_ball_and_lift hg₁ hw₂).1
  have hneg₁₂ : ballIsNegLine (ballHomogLift w₁₂) := (ballHomogLift_isNegLine_iff w₁₂).2 hw₁₂
  unfold ballMobiusAct
  have hchart_eq :
      ballDehomogChart ((g₁ * g₂).mulVec (ballHomogLift w))
          (by
            unfold ballIsNegLine
            rw [(ballUnitary_preserves_form_and_quad (ballUnitary_mul hg₁ hg₂)
              (ballHomogLift w) 0).2]
            exact (ballHomogLift_isNegLine_iff w).2 hw) =
        ballDehomogChart ((c : ℂ) • ballHomogLift w₁₂) (ballNegLine_smul_unit c hneg₁₂) := by
    funext i
    simp only [ballDehomogChart, hcomp]
    rfl
  rw [hchart_eq, ballDehomogChart_smul_unit c (ballHomogLift w₁₂) hneg₁₂]
  exact (ballDehomogChart_homogLift_bijection w₁₂ hw₁₂).1

/-! ### Part 3: Orthogonal Positivity on z^⊥ and Kudla–Rapoport Analytic Special Divisors -/

private theorem ball_complex_lagrange_cauchy_schwarz {d : ℕ} (u v : Fin d → ℂ) :
    Complex.normSq (∑ i : Fin d, star (u i) * v i) ≤
      (∑ i : Fin d, Complex.normSq (u i)) * (∑ j : Fin d, Complex.normSq (v j)) := by
  have hlagrange :
      (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (u i * v j - u j * v i) : ℝ) =
        2 * (∑ i : Fin d, Complex.normSq (u i)) * (∑ j : Fin d, Complex.normSq (v j)) -
          2 * Complex.normSq (∑ i : Fin d, star (u i) * v i) := by
    have hC :
        ((∑ i : Fin d, ∑ j : Fin d, Complex.normSq (u i * v j - u j * v i) : ℝ) : ℂ) =
          ((2 * (∑ i : Fin d, Complex.normSq (u i)) * (∑ j : Fin d, Complex.normSq (v j)) -
              2 * Complex.normSq (∑ i : Fin d, star (u i) * v i) : ℝ) : ℂ) := by
      push_cast
      simp only [← ball_star_mul_self]
      have hterm :
          (∑ i : Fin d, ∑ j : Fin d, star (u i * v j - u j * v i) * (u i * v j - u j * v i)) =
            (∑ i : Fin d, ∑ j : Fin d, (star (u i) * u i) * (star (v j) * v j)) +
              (∑ i : Fin d, ∑ j : Fin d, (star (u j) * u j) * (star (v i) * v i)) -
              (∑ i : Fin d, ∑ j : Fin d, (u i * star (v i)) * (star (u j) * v j)) -
              (∑ i : Fin d, ∑ j : Fin d, (star (u i) * v i) * (u j * star (v j))) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, star_sub, star_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hA :
          (∑ i : Fin d, ∑ j : Fin d, (star (u i) * u i) * (star (v j) * v j)) =
            (∑ i : Fin d, star (u i) * u i) * (∑ j : Fin d, star (v j) * v j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      have hB :
          (∑ i : Fin d, ∑ j : Fin d, (star (u j) * u j) * (star (v i) * v i)) =
            (∑ i : Fin d, star (u i) * u i) * (∑ j : Fin d, star (v j) * v j) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
      have hD1 :
          (∑ i : Fin d, ∑ j : Fin d, (u i * star (v i)) * (star (u j) * v j)) =
            star (∑ i : Fin d, star (u i) * v i) * (∑ j : Fin d, star (u j) * v j) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_mul, star_star]
        ring
      have hD2 :
          (∑ i : Fin d, ∑ j : Fin d, (star (u i) * v i) * (u j * star (v j))) =
            star (∑ i : Fin d, star (u i) * v i) * (∑ j : Fin d, star (u j) * v j) := by
        rw [Finset.sum_comm]
        have hswap :
            (∑ j : Fin d, ∑ i : Fin d, (star (u i) * v i) * (u j * star (v j))) =
              ∑ j : Fin d, ∑ i : Fin d, (u j * star (v j)) * (star (u i) * v i) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hswap]
        exact hD1
      rw [hterm, hA, hB, hD1, hD2]
      ring
    exact Complex.ofReal_injective hC
  have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (u i * v j - u j * v i) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  linarith

/-- Analytic Kudla–Rapoport special divisor locus
`𝒟_x = { z ∈ ℂ^(d + 1) | Q(z) < 0 ∧ H(x, z) = 0 }`. -/
def kudlaAnalyticDivisor {d : ℕ} (x : Fin (d + 1) → ℂ) : Set (Fin (d + 1) → ℂ) :=
  {z | ballIsNegLine z ∧ ballHermitianForm x z = 0}

/-- Inhomogeneous special divisor locus `{ w ∈ 𝔹^d | H(x, (w, 1)) = 0 }` in `𝔹^d`. -/
def kudlaBallDivisor {d : ℕ} (x : Fin (d + 1) → ℂ) : Set (Fin d → ℂ) :=
  {w | ballInOpenUnitBall w ∧ ballHermitianForm x (ballHomogLift w) = 0}

/-- Explicit orthogonal negative-cone vector constructed from `x ∈ ℂ^(d + 1)`. -/
noncomputable def kudlaSpecialLine {d : ℕ} (x : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  if x (Fin.last d) = 0 then
    Fin.snoc 0 1
  else
    Fin.snoc (fun i : Fin d ↦ x (Fin.castSucc i) * star (x (Fin.last d)))
      ((∑ i : Fin d, Complex.normSq (x (Fin.castSucc i)) : ℝ) : ℂ)

/-- Positive-definiteness of `H_{d, 1}` on `z^⊥` for `z ∈ 𝒟_V`: if `Q(z) < 0`, `H(x, z) = 0`,
and `x ≠ 0`, then `0 < Q(x)`. -/
theorem kudlaOrthog_pos_of_negLine {d : ℕ} {z x : Fin (d + 1) → ℂ}
    (hz : ballIsNegLine z) (hxz : ballHermitianForm x z = 0) (hx : x ≠ 0) :
    0 < ballHermitianQuad x := by
  have heq : (∑ i : Fin d, star (x (Fin.castSucc i)) * z (Fin.castSucc i)) =
      star (x (Fin.last d)) * z (Fin.last d) := sub_eq_zero.1 hxz
  have hcs := ball_complex_lagrange_cauchy_schwarz
    (fun i : Fin d ↦ x (Fin.castSucc i)) (fun i : Fin d ↦ z (Fin.castSucc i))
  rw [heq, map_mul, ball_normSq_star] at hcs
  obtain ⟨hz_pos, hz_lt⟩ := ballNegLine_normSq_last_pos hz
  have hx_sum_nonneg : 0 ≤ ∑ i : Fin d, Complex.normSq (x (Fin.castSucc i)) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (x (Fin.castSucc i))
  by_cases hsum_zero : (∑ i : Fin d, Complex.normSq (x (Fin.castSucc i))) = 0
  · exfalso
    rw [hsum_zero, zero_mul] at hcs
    have hprod_zero :
        Complex.normSq (x (Fin.last d)) * Complex.normSq (z (Fin.last d)) = 0 :=
      le_antisymm hcs (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have hlast_norm_zero : Complex.normSq (x (Fin.last d)) = 0 := by
      rcases mul_eq_zero.1 hprod_zero with h1 | h2
      · exact h1
      · linarith
    have hall_zero :
        ∀ i ∈ (Finset.univ : Finset (Fin d)), Complex.normSq (x (Fin.castSucc i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Complex.normSq_nonneg (x (Fin.castSucc i)))).1 hsum_zero
    apply hx
    funext k
    refine Fin.lastCases (Complex.normSq_eq_zero.1 hlast_norm_zero) ?_ k
    intro i
    exact Complex.normSq_eq_zero.1 (hall_zero i (Finset.mem_univ i))
  · have hx_sum_pos : 0 < ∑ i : Fin d, Complex.normSq (x (Fin.castSucc i)) :=
      lt_of_le_of_ne hx_sum_nonneg (Ne.symm hsum_zero)
    have hstrict :
        Complex.normSq (x (Fin.last d)) * Complex.normSq (z (Fin.last d)) <
          (∑ i : Fin d, Complex.normSq (x (Fin.castSucc i))) *
            Complex.normSq (z (Fin.last d)) :=
      lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left hz_lt hx_sum_pos)
    have hlt_x := lt_of_mul_lt_mul_right hstrict (le_of_lt hz_pos)
    unfold ballHermitianQuad
    linarith

/-- Vanishing of `𝒟_x = ∅` whenever `x ≠ 0` has nonpositive norm `Q(x) ≤ 0`. -/
theorem kudlaSpecialDivisor_empty_of_nonpos {d : ℕ} {x : Fin (d + 1) → ℂ}
    (hx : x ≠ 0) (hm : ballHermitianQuad x ≤ 0) :
    kudlaAnalyticDivisor x = ∅ := by
  ext z
  simp only [kudlaAnalyticDivisor, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hz, hxz⟩
  linarith [kudlaOrthog_pos_of_negLine hz hxz hx]

/-- Whenever `0 < Q(x)`, the explicit vector `kudlaSpecialLine x` lies in `𝒟_x`. -/
theorem kudlaSpecialLine_mem_divisor {d : ℕ} {x : Fin (d + 1) → ℂ}
    (hpos : 0 < ballHermitianQuad x) :
    kudlaSpecialLine x ∈ kudlaAnalyticDivisor x := by
  unfold kudlaSpecialLine kudlaAnalyticDivisor
  by_cases hlast : x (Fin.last d) = 0
  · simp only [hlast, ↓reduceIte, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · unfold ballIsNegLine ballHermitianQuad
      simp
    · unfold ballHermitianForm
      simp [hlast]
  · simp only [hlast, ↓reduceIte, Set.mem_ofPred_eq]
    set S : ℝ := ∑ i : Fin d, Complex.normSq (x (Fin.castSucc i))
    let v : Fin (d + 1) → ℂ :=
      Fin.snoc (fun j : Fin d ↦ x (Fin.castSucc j) * star (x (Fin.last d))) (S : ℂ)
    change ballIsNegLine v ∧ ballHermitianForm x v = 0
    have hL_nonneg : 0 ≤ Complex.normSq (x (Fin.last d)) := Complex.normSq_nonneg _
    have hpos_def : 0 < S - Complex.normSq (x (Fin.last d)) := hpos
    have hS_pos : 0 < S := by linarith
    refine ⟨?_, ?_⟩
    · unfold ballIsNegLine ballHermitianQuad
      have hcast : (∑ i : Fin d, Complex.normSq (v (Fin.castSucc i))) =
          S * Complex.normSq (x (Fin.last d)) := by
        simp only [v, Fin.snoc_castSucc, map_mul, ball_normSq_star, ← Finset.sum_mul]
        rfl
      have hsnoc_last : Complex.normSq (v (Fin.last d)) = S * S := by
        simp [v, Fin.snoc_last, Complex.normSq_ofReal]
      rw [hcast, hsnoc_last]
      have hident : S * Complex.normSq (x (Fin.last d)) - S * S =
          -(S * (S - Complex.normSq (x (Fin.last d)))) := by ring
      rw [hident]
      exact neg_neg_of_pos (mul_pos hS_pos hpos_def)
    · unfold ballHermitianForm
      have hcast_form :
          (∑ i : Fin d, star (x (Fin.castSucc i)) * v (Fin.castSucc i)) =
            (S : ℂ) * star (x (Fin.last d)) := by
        simp only [v, Fin.snoc_castSucc]
        have heach :
            (∑ i : Fin d,
                star (x (Fin.castSucc i)) * (x (Fin.castSucc i) * star (x (Fin.last d)))) =
              (∑ i : Fin d, (Complex.normSq (x (Fin.castSucc i)) : ℂ)) *
                star (x (Fin.last d)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, ball_star_mul_self]
        rw [heach]
        dsimp only [S]
        push_cast
        rfl
      have hv_last : v (Fin.last d) = (S : ℂ) := by simp [v, Fin.snoc_last]
      rw [hcast_form, hv_last]
      ring

/-- Exact analytic special divisor dichotomy: for `x ≠ 0`, `𝒟_x` is nonempty iff `0 < Q(x)`. -/
theorem kudlaSpecialDivisor_nonempty_iff_pos {d : ℕ} {x : Fin (d + 1) → ℂ} (hx : x ≠ 0) :
    (kudlaAnalyticDivisor x).Nonempty ↔ 0 < ballHermitianQuad x :=
  ⟨fun ⟨_, hz, hxz⟩ ↦ kudlaOrthog_pos_of_negLine hz hxz hx,
   fun hpos ↦ ⟨kudlaSpecialLine x, kudlaSpecialLine_mem_divisor hpos⟩⟩

/-- Lift characterization `w ∈ kudlaBallDivisor x ↔ ballHomogLift w ∈ kudlaAnalyticDivisor x`. -/
theorem kudlaBallDivisor_iff_lift {d : ℕ} (x : Fin (d + 1) → ℂ) (w : Fin d → ℂ) :
    w ∈ kudlaBallDivisor x ↔ ballHomogLift w ∈ kudlaAnalyticDivisor x := by
  simp only [kudlaBallDivisor, kudlaAnalyticDivisor, Set.mem_ofPred_eq,
    ballHomogLift_isNegLine_iff]

/-- Nonemptiness of `kudlaBallDivisor x ⊆ 𝔹^d` whenever `0 < Q(x)`. -/
theorem kudlaBallDivisor_nonempty_of_pos {d : ℕ} {x : Fin (d + 1) → ℂ}
    (hpos : 0 < ballHermitianQuad x) :
    (kudlaBallDivisor x).Nonempty := by
  obtain ⟨hz, hxz⟩ := kudlaSpecialLine_mem_divisor hpos
  refine ⟨ballDehomogChart (kudlaSpecialLine x) hz, ballDehomogChart_in_ball _ hz, ?_⟩
  have hray := ballHomogLift_dehomog_ray (kudlaSpecialLine x) hz
  have hne : kudlaSpecialLine x (Fin.last d) ≠ 0 := ballNegLine_last_ne_zero hz
  have hmul :
      kudlaSpecialLine x (Fin.last d) *
        ballHermitianForm x (ballHomogLift (ballDehomogChart (kudlaSpecialLine x) hz)) = 0 := by
    have hlin := (ballHermitianForm_sesquilinear
      (kudlaSpecialLine x (Fin.last d)) 0
      (ballHomogLift (ballDehomogChart (kudlaSpecialLine x) hz)) 0 x 0).1
    simp only [zero_smul, add_zero, zero_mul] at hlin
    rw [← hlin, hray, hxz]
  rcases mul_eq_zero.1 hmul with h0 | hform
  · exact absurd h0 hne
  · exact hform

/-- Unitary `U(d, 1)`-equivariance `g(𝒟_x) = 𝒟_{g x}` of analytic special divisors. -/
theorem kudlaAnalyticDivisor_unitary_image {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g)
    (x : Fin (d + 1) → ℂ) :
    (fun z ↦ g.mulVec z) '' kudlaAnalyticDivisor x = kudlaAnalyticDivisor (g.mulVec x) := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hxz⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold ballIsNegLine at hz ⊢
      rw [(ballUnitary_preserves_form_and_quad hg z 0).2]
      exact hz
    · rw [(ballUnitary_preserves_form_and_quad hg x z).1]
      exact hxz
  · rintro ⟨hw, hxw⟩
    obtain ⟨_, hright, hinv_unit⟩ := ballUnitary_dualInv_mul hg
    let z := (ballDualUnitaryInv g).mulVec w
    have hgz : g.mulVec z = w := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
    refine ⟨z, ⟨?_, ?_⟩, hgz⟩
    · unfold ballIsNegLine at hw ⊢
      dsimp only [z]
      rw [(ballUnitary_preserves_form_and_quad hinv_unit w 0).2]
      exact hw
    · rw [← (ballUnitary_preserves_form_and_quad hg x z).1, hgz]
      exact hxw

/-! ### Part 4: Finite-Genus Complex Uniformization and Special Divisor Pullback -/

/-- Integer-power action `γ^n` (`n : ℤ`) using `ballDualUnitaryInv` for negative exponents. -/
def ballUnitaryZPow {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    ℤ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
  | Int.ofNat k => g ^ k
  | Int.negSucc k => (ballDualUnitaryInv g) ^ (k + 1)

private theorem ballUnitaryZPow_isUnitary_aux {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g) :
    ∀ n : ℤ, ballIsUnitary (ballUnitaryZPow g n) := by
  have hp : ∀ {h : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ},
      ballIsUnitary h → ∀ k : ℕ, ballIsUnitary (h ^ k) := by
    intro h hh k
    induction k with
    | zero =>
      rw [pow_zero]
      exact ballIsUnitary_one d
    | succ m ih =>
      rw [pow_succ]
      exact ballUnitary_mul ih hh
  intro n
  cases n with
  | ofNat k => exact hp hg k
  | negSucc k => exact hp (ballUnitary_dualInv_mul hg).2.2 (k + 1)

private theorem ballUnitaryZPow_succ {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g) (z : ℤ) :
    ballUnitaryZPow g (z + 1) = ballUnitaryZPow g z * g := by
  obtain ⟨hleft, _, _⟩ := ballUnitary_dualInv_mul hg
  cases z with
  | ofNat k => exact pow_succ g k
  | negSucc k =>
    cases k with
    | zero =>
      change (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) = ballDualUnitaryInv g ^ 1 * g
      rw [pow_one, hleft]
    | succ m =>
      have hidx : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [hidx]
      change ballDualUnitaryInv g ^ (m + 1) = ballDualUnitaryInv g ^ (m + 2) * g
      rw [pow_succ (ballDualUnitaryInv g) (m + 1), Matrix.mul_assoc, hleft, mul_one]

private theorem ballUnitaryZPow_pred {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g) (z : ℤ) :
    ballUnitaryZPow g (z - 1) = ballUnitaryZPow g z * ballDualUnitaryInv g := by
  obtain ⟨_, hright, _⟩ := ballUnitary_dualInv_mul hg
  have hstep := ballUnitaryZPow_succ hg (z - 1)
  have hcancel : z - 1 + 1 = z := by omega
  rw [hcancel] at hstep
  rw [hstep, Matrix.mul_assoc, hright, mul_one]

/-- Group homomorphism law `γ^(m + n) = γ^m * γ^n` and unitary invariance for `γ ∈ U(d, 1)`. -/
theorem ballUnitaryZPow_unitary_and_add {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g) (m n : ℤ) :
    ballIsUnitary (ballUnitaryZPow g m) ∧
      ballUnitaryZPow g (m + n) = ballUnitaryZPow g m * ballUnitaryZPow g n := by
  refine ⟨ballUnitaryZPow_isUnitary_aux hg m, ?_⟩
  induction n using Int.induction_on with
  | zero =>
    change ballUnitaryZPow g (m + 0) = ballUnitaryZPow g m * 1
    rw [add_zero, mul_one]
  | succ k ih =>
    have hassoc : m + ((k : ℤ) + 1) = (m + (k : ℤ)) + 1 := by omega
    rw [hassoc, ballUnitaryZPow_succ hg, ih, Matrix.mul_assoc, ← ballUnitaryZPow_succ hg]
  | pred k ih =>
    have hassoc : m + (-(k : ℤ) - 1) = (m + -(k : ℤ)) - 1 := by omega
    have hpred_k : (-(k : ℤ) - 1) = (-(k : ℤ)) - 1 := rfl
    rw [hassoc, ballUnitaryZPow_pred hg, ih, Matrix.mul_assoc, ← ballUnitaryZPow_pred hg, hpred_k]

/-- Finite-genus complex ball uniformization chart across `k` connected components. -/
structure KudlaGenusChart (d k : ℕ) where
  /-- Arithmetic unitary transformation generating the cyclic subgroup on genus component `j`. -/
  genusAct : Fin k → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
  /-- Distinguished inhomogeneous ball base point on genus component `j`. -/
  baseBallPt : Fin k → Fin d → ℂ
  /-- Target Hermitian norm `m` of the special divisor family. -/
  cycleNorm : ℝ

/-- Canonical identity-action inhabited instance on `KudlaGenusChart d k`. -/
scoped instance instKudlaGenusChartInhabited (d k : ℕ) : Inhabited (KudlaGenusChart d k) :=
  ⟨{ genusAct := fun _ ↦ 1
     baseBallPt := fun _ ↦ 0
     cycleNorm := 1 }⟩

/-- Arithmetic admissibility predicate on `KudlaGenusChart d k`. -/
def kudlaIsArithmeticChart {d k : ℕ} (C : KudlaGenusChart d k) : Prop :=
  (∀ j : Fin k, ballIsUnitary (C.genusAct j)) ∧
    (∀ j : Fin k, ballInOpenUnitBall (C.baseBallPt j)) ∧
    0 < C.cycleNorm

/-- Finite-genus special cycle shell extending `KudlaGenusChart d k` by `r` seed vectors. -/
structure KudlaCycleShell (d k r : ℕ) where
  /-- Underlying finite-genus uniformization chart. -/
  chart : KudlaGenusChart d k
  /-- Seed lattice vectors representing `Γ_j`-orbits of fixed Hermitian norm on component `j`. -/
  seedVec : Fin k → Fin r → Fin (d + 1) → ℂ

/-- Predicate asserting an arithmetic chart and nonzero seeds of norm `S.chart.cycleNorm`. -/
def kudlaIsNormedShell {d k r : ℕ} (S : KudlaCycleShell d k r) : Prop :=
  kudlaIsArithmeticChart S.chart ∧
    ∀ (j : Fin k) (s : Fin r),
      S.seedVec j s ≠ 0 ∧ ballHermitianQuad (S.seedVec j s) = S.chart.cycleNorm

/-- `⟨γ_j⟩`-generated lattice shell `Ω_j(S) = { γ_j^n · v_{j, s} | n ∈ ℤ, s ∈ Fin r }`. -/
def kudlaOrbitLattice {d k r : ℕ} (S : KudlaCycleShell d k r) (j : Fin k) :
    Set (Fin (d + 1) → ℂ) :=
  {x | ∃ (n : ℤ) (s : Fin r),
    x = (ballUnitaryZPow (S.chart.genusAct j) n).mulVec (S.seedVec j s)}

/-- Seed membership, `γ_j`-invariance, and norm constancy of `kudlaOrbitLattice S j`. -/
theorem kudlaOrbitLattice_norm_and_invariance {d k r : ℕ} (S : KudlaCycleShell d k r) (j : Fin k)
    (hg : ballIsUnitary (S.chart.genusAct j)) :
    (∀ s : Fin r, S.seedVec j s ∈ kudlaOrbitLattice S j) ∧
      (∀ x ∈ kudlaOrbitLattice S j, (S.chart.genusAct j).mulVec x ∈ kudlaOrbitLattice S j) ∧
      ((∀ s : Fin r, ballHermitianQuad (S.seedVec j s) = S.chart.cycleNorm) →
        ∀ x ∈ kudlaOrbitLattice S j, ballHermitianQuad x = S.chart.cycleNorm) := by
  refine ⟨fun s ↦ ⟨0, s, ?_⟩, ?_, ?_⟩
  · change S.seedVec j s = ((S.chart.genusAct j) ^ 0).mulVec (S.seedVec j s)
    rw [pow_zero, Matrix.one_mulVec]
  · rintro x ⟨n, s, rfl⟩
    refine ⟨n + 1, s, ?_⟩
    have hadd := (ballUnitaryZPow_unitary_and_add hg 1 n).2
    have hone : ballUnitaryZPow (S.chart.genusAct j) 1 = S.chart.genusAct j := pow_one _
    rw [add_comm n 1, hadd, hone, Matrix.mulVec_mulVec]
  · rintro hnorm x ⟨n, s, rfl⟩
    have hn_unit := (ballUnitaryZPow_unitary_and_add hg n 0).1
    rw [(ballUnitary_preserves_form_and_quad hn_unit _ 0).2, hnorm s]

/-- Projective `ℂˣ × ⟨γ⟩`-orbit relation on `{ z : Fin (d + 1) → ℂ // ballIsNegLine z }`. -/
def ballUniformRel {d : ℕ} (γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z₁ z₂ : {z : Fin (d + 1) → ℂ // ballIsNegLine z}) : Prop :=
  ∃ (n : ℤ) (c : ℂˣ), z₁.1 = (c : ℂ) • (ballUnitaryZPow γ n).mulVec z₂.1

/-- For every `γ ∈ U(d, 1)`, `ballUniformRel γ` is an equivalence relation on `𝒟_V`. -/
theorem ballUniformRel_equiv {d : ℕ} {γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hγ : ballIsUnitary γ) :
    Equivalence (ballUniformRel γ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    refine ⟨0, 1, ?_⟩
    change z.1 = (1 : ℂ) • (γ ^ 0).mulVec z.1
    rw [pow_zero, Matrix.one_mulVec, one_smul]
  · rintro z₁ z₂ ⟨n, c, hrel⟩
    let cinv : ℂˣ := ⟨c.inv, c.val, c.inv_val, c.val_inv⟩
    refine ⟨-n, cinv, ?_⟩
    have hmul := (ballUnitaryZPow_unitary_and_add hγ (-n) n).2
    have hzero : ballUnitaryZPow γ 0 = 1 := pow_zero γ
    rw [neg_add_cancel n, hzero] at hmul
    rw [hrel, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← hmul, Matrix.one_mulVec]
    have hcinv : (cinv : ℂ) * (c : ℂ) = 1 := c.inv_val
    rw [hcinv, one_smul]
  · rintro z₁ z₂ z₃ ⟨n₁, c₁, h₁⟩ ⟨n₂, c₂, h₂⟩
    refine ⟨n₁ + n₂, c₁ * c₂, ?_⟩
    have hadd := (ballUnitaryZPow_unitary_and_add hγ n₁ n₂).2
    rw [h₁, h₂, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← hadd]
    rfl

private theorem ball_quot_exact_of_equiv {α : Type*} {r : α → α → Prop}
    (hr : Equivalence r) {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop :=
    Quot.lift (fun y ↦ r a y) fun y₁ y₂ hy ↦
      propext ⟨fun h₁ ↦ hr.trans h₁ hy, fun h₂ ↦ hr.trans h₂ (hr.symm hy)⟩
  have ha : P (Quot.mk r a) := hr.refl a
  rw [h] at ha
  exact ha

/-- Uniformized complex component `Γ_j \ 𝒟_V` as the quotient by `ballUniformRel γ`. -/
def ballUniformQuot {d : ℕ} (γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : Type :=
  Quot (ballUniformRel γ)

/-- Canonical uniformization projection `𝒟_V → Γ_j \ 𝒟_V`. -/
def ballUniformQuotMk {d : ℕ} (γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : {z : Fin (d + 1) → ℂ // ballIsNegLine z}) : ballUniformQuot γ :=
  Quot.mk (ballUniformRel γ) z

/-- Descended special divisor `Z_j(S) ⊆ Γ_j \ 𝒟_V` generated by the `r` seed hyperplanes. -/
def kudlaQuotientDivisor {d k r : ℕ} (S : KudlaCycleShell d k r) (j : Fin k) :
    Set (ballUniformQuot (S.chart.genusAct j)) :=
  {q | ∃ (s : Fin r) (z : {z : Fin (d + 1) → ℂ // ballIsNegLine z}),
    ballHermitianForm (S.seedVec j s) z.1 = 0 ∧
      ballUniformQuotMk (S.chart.genusAct j) z = q}

/-- Pullback identification: the preimage of `kudlaQuotientDivisor S j` under
`ballUniformQuotMk` equals `⋃_{x ∈ Ω_j(S)} 𝒟_x`. -/
theorem kudlaCyclePullback_eq_orbitUnion {d k r : ℕ} (S : KudlaCycleShell d k r) (j : Fin k)
    (hg : ballIsUnitary (S.chart.genusAct j)) :
    ballUniformQuotMk (S.chart.genusAct j) ⁻¹' kudlaQuotientDivisor S j =
      Subtype.val ⁻¹' (⋃ x ∈ kudlaOrbitLattice S j, kudlaAnalyticDivisor x) := by
  let γ := S.chart.genusAct j
  have hequiv : Equivalence (ballUniformRel γ) := ballUniformRel_equiv hg
  ext z
  simp only [Set.mem_preimage, kudlaQuotientDivisor, Set.mem_ofPred_eq, Set.mem_iUnion,
    exists_prop]
  constructor
  · rintro ⟨s, z₀, hz₀_orth, hquot⟩
    obtain ⟨n, c, hzc⟩ := ball_quot_exact_of_equiv hequiv hquot.symm
    let x := (ballUnitaryZPow γ n).mulVec (S.seedVec j s)
    refine ⟨x, ⟨n, s, rfl⟩, z.2, ?_⟩
    have hn_unit := (ballUnitaryZPow_unitary_and_add hg n 0).1
    have hlin := (ballHermitianForm_sesquilinear (c : ℂ) 0
      ((ballUnitaryZPow γ n).mulVec z₀.1) 0 x 0).1
    simp only [zero_smul, add_zero, zero_mul] at hlin
    rw [hzc, hlin]
    dsimp only [x]
    rw [(ballUnitary_preserves_form_and_quad hn_unit (S.seedVec j s) z₀.1).1, hz₀_orth, mul_zero]
  · rintro ⟨x, ⟨n, s, rfl⟩, _, hxz⟩
    have hn_neg_unit := (ballUnitaryZPow_unitary_and_add hg (-n) 0).1
    let z₀_vec := (ballUnitaryZPow γ (-n)).mulVec z.1
    have hz₀_neg : ballIsNegLine z₀_vec := by
      unfold ballIsNegLine
      dsimp only [z₀_vec]
      rw [(ballUnitary_preserves_form_and_quad hn_neg_unit z.1 0).2]
      exact z.2
    have hcancel : (ballUnitaryZPow γ n).mulVec z₀_vec = z.1 := by
      dsimp only [z₀_vec]
      rw [Matrix.mulVec_mulVec, ← (ballUnitaryZPow_unitary_and_add hg n (-n)).2, add_neg_cancel]
      change (γ ^ 0).mulVec z.1 = z.1
      rw [pow_zero, Matrix.one_mulVec]
    refine ⟨s, ⟨z₀_vec, hz₀_neg⟩, ?_, ?_⟩
    · have hn_unit := (ballUnitaryZPow_unitary_and_add hg n 0).1
      rw [← (ballUnitary_preserves_form_and_quad hn_unit (S.seedVec j s) z₀_vec).1, hcancel]
      exact hxz
    · apply Quot.sound
      exact ⟨-n, 1, by simp [z₀_vec, γ]⟩

/-- Quotient special divisor dichotomy for nonpositive vs positive seed norms. -/
theorem kudlaQuotientDivisor_dichotomy {d k r : ℕ} (S : KudlaCycleShell d k r) (j : Fin k) :
    ((∀ s : Fin r, S.seedVec j s ≠ 0 ∧ ballHermitianQuad (S.seedVec j s) ≤ 0) →
        kudlaQuotientDivisor S j = ∅) ∧
      (∀ s : Fin r, 0 < ballHermitianQuad (S.seedVec j s) →
        (kudlaQuotientDivisor S j).Nonempty) := by
  refine ⟨fun hnonpos ↦ ?_, fun s hpos ↦ ?_⟩
  · ext q
    simp only [kudlaQuotientDivisor, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, z, hz_orth, _⟩
    obtain ⟨hne, hle⟩ := hnonpos s
    linarith [kudlaOrthog_pos_of_negLine z.2 hz_orth hne]
  · obtain ⟨hz_neg, hz_orth⟩ := kudlaSpecialLine_mem_divisor hpos
    exact ⟨ballUniformQuotMk (S.chart.genusAct j) ⟨kudlaSpecialLine (S.seedVec j s), hz_neg⟩,
      s, ⟨kudlaSpecialLine (S.seedVec j s), hz_neg⟩, hz_orth, rfl⟩

/-! ### Part 5: Closed Ground Realizations on the Picard 2-Ball (d = 2) and 3-Ball (d = 3) -/

private theorem ball_unitary_of_col_form {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (h : ∀ p q : Fin (d + 1),
      ballHermitianForm (fun k ↦ g k p) (fun k ↦ g k q) = ballSignatureMatrix d p q) :
    ballIsUnitary g := by
  unfold ballIsUnitary
  ext p q
  rw [ball_conjTranspose_sig_mul_entry, h p q]

/-- Explicit Gaussian-integer hyperbolic Lorentz boost in `U(2, 1)(ℤ[i])` on `ℂ^3`. -/
def ballPicardBoostMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![2 * Complex.I, Complex.I, 2 * Complex.I], ![1, 2, 2], ![2, 2, 3]]

/-- Second distinct integral hyperbolic Lorentz boost in `U(2, 1)(ℤ)` on `ℂ^3`. -/
def ballPicardRealBoost : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![2, 1, 2], ![1, 2, 2], ![2, 2, 3]]

/-- Closed `2`-component finite-genus uniformization chart on the Picard `2`-ball (`d = 2`). -/
def kudlaPicardGenusChart : KudlaGenusChart 2 2 where
  genusAct := ![ballPicardBoostMatrix, ballPicardRealBoost]
  baseBallPt := ![0, ![0, 0]]
  cycleNorm := 1

/-- Closed `2`-component special cycle shell of norm `m = 1` on the Picard `2`-ball. -/
def kudlaPicardCycleShell : KudlaCycleShell 2 2 2 where
  chart := kudlaPicardGenusChart
  seedVec := ![![![1, 0, 0], ![1, 1, 1]], ![![0, Complex.I, 0], ![Complex.I, 1, 1]]]

private theorem ball_normSq_I : Complex.normSq Complex.I = 1 := by
  simp [Complex.normSq_apply]

private theorem ball_vec_ne_zero_of_entry {n : ℕ} {v : Fin n → ℂ} (i : Fin n) (hi : v i ≠ 0) :
    v ≠ 0 := fun h ↦ hi (congr_fun h i)

/-- Closed verification of the Picard `2`-ball Lorentz boosts, chart, and cycle shell. -/
theorem kudlaPicardGround_verification :
    ballIsUnitary ballPicardBoostMatrix ∧
      ballIsUnitary ballPicardRealBoost ∧
      kudlaIsArithmeticChart kudlaPicardGenusChart ∧
      kudlaIsNormedShell kudlaPicardCycleShell := by
  have hU1 : ballIsUnitary ballPicardBoostMatrix := by
    apply ball_unitary_of_col_form
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    norm_num [ballHermitianForm, ballPicardBoostMatrix, ballSignatureMatrix, ballSignatureDiag,
      Matrix.diagonal_apply, Fin.sum_univ_two, Fin.snoc, Complex.ext_iff, map_ofNat]
  have hU2 : ballIsUnitary ballPicardRealBoost := by
    apply ball_unitary_of_col_form
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    norm_num [ballHermitianForm, ballPicardRealBoost, ballSignatureMatrix, ballSignatureDiag,
      Matrix.diagonal_apply, Fin.sum_univ_two, Fin.snoc, map_ofNat]
  have harith : kudlaIsArithmeticChart kudlaPicardGenusChart := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, by norm_num [kudlaPicardGenusChart]⟩
    · fin_cases j
      · exact hU1
      · exact hU2
    · fin_cases j
      · exact (ballOrigin_in_ball_and_negLine 2).1
      · norm_num [ballInOpenUnitBall, kudlaPicardGenusChart, Fin.sum_univ_two]
  refine ⟨hU1, hU2, harith, harith, fun j s ↦ ?_⟩
  fin_cases j
  · fin_cases s
    · exact ⟨ball_vec_ne_zero_of_entry 0 (by norm_num [kudlaPicardCycleShell]),
        by norm_num [ballHermitianQuad, kudlaPicardCycleShell, kudlaPicardGenusChart,
          Fin.sum_univ_two]⟩
    · exact ⟨ball_vec_ne_zero_of_entry 0 (by norm_num [kudlaPicardCycleShell]),
        by norm_num [ballHermitianQuad, kudlaPicardCycleShell, kudlaPicardGenusChart,
          Fin.sum_univ_two]⟩
  · fin_cases s
    · exact ⟨ball_vec_ne_zero_of_entry 1 (by norm_num [kudlaPicardCycleShell, Complex.I_ne_zero]),
        by norm_num [ballHermitianQuad, kudlaPicardCycleShell, kudlaPicardGenusChart,
          Fin.sum_univ_two, ball_normSq_I]⟩
    · exact ⟨ball_vec_ne_zero_of_entry 1 (by norm_num [kudlaPicardCycleShell]),
        by norm_num [ballHermitianQuad, kudlaPicardCycleShell, kudlaPicardGenusChart,
          Fin.sum_univ_two, ball_normSq_I]⟩

/-- Closed field-by-field ground evaluation and divisor membership on the Picard `2`-ball. -/
theorem kudlaPicardDivisor_ground_nonempty :
    kudlaPicardGenusChart.cycleNorm = 1 ∧
      ballAutomorphyFactor (kudlaPicardGenusChart.genusAct 0)
          (kudlaPicardGenusChart.baseBallPt 0) = 3 ∧
      ballHermitianQuad (kudlaPicardCycleShell.seedVec 0 1) =
          kudlaPicardCycleShell.chart.cycleNorm ∧
      ballUniformQuotMk (kudlaPicardCycleShell.chart.genusAct 0)
          ⟨ballHomogLift 0, (ballOrigin_in_ball_and_negLine 2).2⟩ ∈
        kudlaQuotientDivisor kudlaPicardCycleShell 0 := by
  refine ⟨rfl, ?_, (kudlaPicardGround_verification.2.2.2.2 0 1).2, ?_⟩
  · unfold ballAutomorphyFactor kudlaPicardGenusChart ballPicardBoostMatrix ballHomogLift
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.snoc]
  · refine ⟨0, ⟨ballHomogLift 0, (ballOrigin_in_ball_and_negLine 2).2⟩, ?_, rfl⟩
    norm_num [ballHermitianForm, kudlaPicardCycleShell, ballHomogLift, Fin.sum_univ_two, Fin.snoc]

/-- Explicit Gaussian-integer hyperbolic Lorentz boost in `U(3, 1)(ℤ[i])` on `ℂ^4`. -/
def ballThreeBallBoostMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![2 * Complex.I, Complex.I, 0, 2 * Complex.I],
      ![1, 2, 0, 2],
      ![0, 0, 1, 0],
      ![2, 2, 0, 3]]

/-- Second distinct integral hyperbolic Lorentz boost in `U(3, 1)(ℤ)` on `ℂ^4`. -/
def ballThreeBallAltBoost : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![1, 0, 0, 0],
      ![0, 2, 1, 2],
      ![0, 1, 2, 2],
      ![0, 2, 2, 3]]

/-- Closed `2`-component finite-genus uniformization chart on the complex `3`-ball (`d = 3`). -/
def kudlaThreeBallGenusChart : KudlaGenusChart 3 2 where
  genusAct := ![ballThreeBallBoostMatrix, ballThreeBallAltBoost]
  baseBallPt := ![0, ![0, 0, 0]]
  cycleNorm := 2

/-- Closed `2`-component special cycle shell of norm `m = 2` on the complex `3`-ball. -/
def kudlaThreeBallCycleShell : KudlaCycleShell 3 2 2 where
  chart := kudlaThreeBallGenusChart
  seedVec :=
    ![![![1, 1, 0, 0], ![1, 1, 1, 1]],
      ![![0, Complex.I, 1, 0], ![Complex.I, 1, 1, 1]]]

/-- Closed verification of the `3`-ball Lorentz boosts, chart, and cycle shell. -/
theorem kudlaThreeBallGround_verification :
    ballIsUnitary ballThreeBallBoostMatrix ∧
      ballIsUnitary ballThreeBallAltBoost ∧
      kudlaIsArithmeticChart kudlaThreeBallGenusChart ∧
      kudlaIsNormedShell kudlaThreeBallCycleShell := by
  have hU1 : ballIsUnitary ballThreeBallBoostMatrix := by
    apply ball_unitary_of_col_form
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    norm_num [ballHermitianForm, ballThreeBallBoostMatrix, ballSignatureMatrix, ballSignatureDiag,
      Matrix.diagonal_apply, Fin.sum_univ_three, Fin.snoc, Complex.ext_iff, map_ofNat]
  have hU2 : ballIsUnitary ballThreeBallAltBoost := by
    apply ball_unitary_of_col_form
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    norm_num [ballHermitianForm, ballThreeBallAltBoost, ballSignatureMatrix, ballSignatureDiag,
      Matrix.diagonal_apply, Fin.sum_univ_three, Fin.snoc, map_ofNat]
  have harith : kudlaIsArithmeticChart kudlaThreeBallGenusChart := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, by norm_num [kudlaThreeBallGenusChart]⟩
    · fin_cases j
      · exact hU1
      · exact hU2
    · fin_cases j
      · exact (ballOrigin_in_ball_and_negLine 3).1
      · norm_num [ballInOpenUnitBall, kudlaThreeBallGenusChart, Fin.sum_univ_three]
  refine ⟨hU1, hU2, harith, harith, fun j s ↦ ?_⟩
  fin_cases j
  · fin_cases s
    · exact ⟨ball_vec_ne_zero_of_entry 0 (by norm_num [kudlaThreeBallCycleShell]),
        by norm_num [ballHermitianQuad, kudlaThreeBallCycleShell, kudlaThreeBallGenusChart,
          Fin.sum_univ_three]⟩
    · exact ⟨ball_vec_ne_zero_of_entry 0 (by norm_num [kudlaThreeBallCycleShell]),
        by norm_num [ballHermitianQuad, kudlaThreeBallCycleShell, kudlaThreeBallGenusChart,
          Fin.sum_univ_three]⟩
  · fin_cases s
    · exact ⟨ball_vec_ne_zero_of_entry 2 (by norm_num [kudlaThreeBallCycleShell]),
        by norm_num [ballHermitianQuad, kudlaThreeBallCycleShell, kudlaThreeBallGenusChart,
          Fin.sum_univ_three, ball_normSq_I]⟩
    · exact ⟨ball_vec_ne_zero_of_entry 1 (by norm_num [kudlaThreeBallCycleShell]),
        by norm_num [ballHermitianQuad, kudlaThreeBallCycleShell, kudlaThreeBallGenusChart,
          Fin.sum_univ_three, ball_normSq_I]⟩

/-- Closed field-by-field ground evaluation and divisor membership on the complex `3`-ball. -/
theorem kudlaThreeBallDivisor_ground_nonempty :
    kudlaThreeBallGenusChart.cycleNorm = 2 ∧
      ballAutomorphyFactor (kudlaThreeBallGenusChart.genusAct 0)
          (kudlaThreeBallGenusChart.baseBallPt 0) = 3 ∧
      ballHermitianQuad (kudlaThreeBallCycleShell.seedVec 0 1) =
          kudlaThreeBallCycleShell.chart.cycleNorm ∧
      ballUniformQuotMk (kudlaThreeBallCycleShell.chart.genusAct 0)
          ⟨ballHomogLift 0, (ballOrigin_in_ball_and_negLine 3).2⟩ ∈
        kudlaQuotientDivisor kudlaThreeBallCycleShell 0 := by
  refine ⟨rfl, ?_, (kudlaThreeBallGround_verification.2.2.2.2 0 1).2, ?_⟩
  · unfold ballAutomorphyFactor kudlaThreeBallGenusChart ballThreeBallBoostMatrix ballHomogLift
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.snoc]
  · refine ⟨0, ⟨ballHomogLift 0, (ballOrigin_in_ball_and_negLine 3).2⟩, ?_, rfl⟩
    norm_num [ballHermitianForm, kudlaThreeBallCycleShell, ballHomogLift, Fin.sum_univ_three,
      Fin.snoc]

/-! ### Part 6: Hypothesis-Sharpness Theorems (Isotropic, Timelike, Definite, and Boundary) -/

/-- Explicit nonzero isotropic vector `(1, 0, 1) ∈ ℂ^3` (`Q = 0`) on the Picard space. -/
def ballPicardIsotropicVec : Fin 3 → ℂ :=
  ![1, 0, 1]

/-- Sharpness at `m = 0`: `ballPicardIsotropicVec` has `Q = 0` and empty divisor `𝒟_x = ∅`. -/
theorem kudlaIsotropicDivisor_empty_picard :
    ballPicardIsotropicVec ≠ 0 ∧
      ballHermitianQuad ballPicardIsotropicVec = 0 ∧
      kudlaAnalyticDivisor ballPicardIsotropicVec = ∅ := by
  have hne : ballPicardIsotropicVec ≠ 0 :=
    ball_vec_ne_zero_of_entry 0 (by norm_num [ballPicardIsotropicVec])
  have hquad : ballHermitianQuad ballPicardIsotropicVec = 0 := by
    norm_num [ballHermitianQuad, ballPicardIsotropicVec, Fin.sum_univ_two]
  exact ⟨hne, hquad, kudlaSpecialDivisor_empty_of_nonpos hne (le_of_eq hquad)⟩

/-- Explicit nonzero timelike vector `(0, 0, 1) ∈ ℂ^3` (`Q = -1 < 0`) on the Picard space. -/
def ballPicardTimelikeVec : Fin 3 → ℂ :=
  ![0, 0, 1]

/-- Sharpness at `m < 0`: `ballPicardTimelikeVec` has `Q = -1` and empty divisor `𝒟_x = ∅`. -/
theorem kudlaTimelikeDivisor_empty_picard :
    ballPicardTimelikeVec ≠ 0 ∧
      ballHermitianQuad ballPicardTimelikeVec = -1 ∧
      kudlaAnalyticDivisor ballPicardTimelikeVec = ∅ := by
  have hne : ballPicardTimelikeVec ≠ 0 :=
    ball_vec_ne_zero_of_entry 2 (by norm_num [ballPicardTimelikeVec])
  have hquad : ballHermitianQuad ballPicardTimelikeVec = -1 := by
    norm_num [ballHermitianQuad, ballPicardTimelikeVec, Fin.sum_univ_two]
  exact ⟨hne, hquad, kudlaSpecialDivisor_empty_of_nonpos hne (by linarith)⟩

/-- Definite signature-`(d + 1, 0)` quadratic norm with `+ |z_d|^2`. -/
def ballPosDefQuad {d : ℕ} (z : Fin (d + 1) → ℂ) : ℝ :=
  (∑ i : Fin d, Complex.normSq (z (Fin.castSucc i))) + Complex.normSq (z (Fin.last d))

/-- Signature sharpness: in definite signature `(d + 1, 0)`, `{ z | Q^+(z) < 0 } = ∅`. -/
theorem ballPosDefPeriodDomain_empty (d : ℕ) :
    (∀ (z : Fin (d + 1) → ℂ), 0 ≤ ballPosDefQuad z) ∧
      {z : Fin (d + 1) → ℂ | ballPosDefQuad z < 0} = ∅ := by
  have hnonneg : ∀ (z : Fin (d + 1) → ℂ), 0 ≤ ballPosDefQuad z := fun z ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  refine ⟨hnonneg, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hlt
  linarith [hnonneg z]

/-- Unit-sphere boundary point `(1, 0) ∈ ∂𝔹^2` where `∑ |w_i|^2 = 1`. -/
def ballPicardBoundaryPt : Fin 2 → ℂ :=
  ![1, 0]

/-- Boundary sharpness at `∂𝔹^2`: `(1, 0, 1)` is nonzero and self-orthogonal (`Q = 0`), exiting
`𝒟_V` and demonstrating failure of orthogonal positivity on isotropic boundary rays. -/
theorem ballBoundaryLift_isotropic :
    ballHermitianQuad (ballHomogLift ballPicardBoundaryPt) = 0 ∧
      ballHermitianForm (ballHomogLift ballPicardBoundaryPt)
          (ballHomogLift ballPicardBoundaryPt) = 0 ∧
      ballHomogLift ballPicardBoundaryPt ≠ 0 ∧
      ¬ ballIsNegLine (ballHomogLift ballPicardBoundaryPt) := by
  have hnorm : (∑ i : Fin 2, Complex.normSq (ballPicardBoundaryPt i)) = 1 := by
    norm_num [ballPicardBoundaryPt, Fin.sum_univ_two]
  have hquad : ballHermitianQuad (ballHomogLift ballPicardBoundaryPt) = 0 := by
    rw [ballHomogLift_quad, hnorm, sub_self]
  have hform :
      ballHermitianForm (ballHomogLift ballPicardBoundaryPt)
        (ballHomogLift ballPicardBoundaryPt) = 0 := by
    rw [ballHermitianForm_self_eq_quad, hquad, Complex.ofReal_zero]
  have hne : ballHomogLift ballPicardBoundaryPt ≠ 0 := by
    intro h
    have h2 := congr_fun h (Fin.last 2)
    rw [ballHomogLift_last] at h2
    exact one_ne_zero h2
  have hnot_neg : ¬ ballIsNegLine (ballHomogLift ballPicardBoundaryPt) := by
    unfold ballIsNegLine
    linarith
  exact ⟨hquad, hform, hne, hnot_neg⟩

/-! ### Part 6: Archimedean PEL-Ball Synthesis with Kottwitz-Pappas Lie Conditions -/

/-- Invertible `GL_{d + 1}(ℂ)` lift of `g ∈ U(d, 1)` with inverse `ballDualUnitaryInv g`. -/
def ballUnitaryToGl {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (hg : ballIsUnitary g) : Matrix.GeneralLinearGroup (Fin (d + 1)) ℂ where
  val := g
  inv := ballDualUnitaryInv g
  val_inv := (ballUnitary_dualInv_mul hg).2.1
  inv_val := (ballUnitary_dualInv_mul hg).1

/-- Unitary conjugation `g * J * g⁻¹_{U(d, 1)}` of an archimedean PEL operator `J`. -/
def ballUnitaryConjPel {d : ℕ} (g J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  g * J * ballDualUnitaryInv g

/-- Any `g ∈ U(d, 1)` (`1 ≤ d`) lifts via `ballUnitaryToGl` to `GL_{d + 1}(ℂ)` and transports
`pappasDiagPelMatrix P (d + 1)` into a `PappasSignatureEndo P` operator via `ballUnitaryConjPel`. -/
theorem ballUnitaryToGl_conj_signatureEndo {d : ℕ} (hd : 1 ≤ d)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g)
    (P : KottwitzPair ℂ) :
    (ballUnitaryToGl g hg).1 * (ballUnitaryToGl g hg)⁻¹.1 = 1 ∧
      PappasSignatureEndo P (ballUnitaryConjPel g (pappasDiagPelMatrix P (d + 1))) := by
  have hgl : ballUnitaryConjPel g (pappasDiagPelMatrix P (d + 1)) =
      (ballUnitaryToGl g hg).1 * pappasDiagPelMatrix P (d + 1) * (ballUnitaryToGl g hg)⁻¹.1 := rfl
  refine ⟨Units.mul_inv (ballUnitaryToGl g hg), ?_⟩
  rw [hgl, pappasSignatureEndo_conj_gl (ballUnitaryToGl g hg)]
  exact (pappasSignatureEndo_diagPelMatrix (by omega) P).2.1

/-- For `1 ≤ d`, `g ∈ U(d, 1)`, an unramified complex CM unit pair `U : KottwitzUnitPair ℂ`, and
`J` satisfying `PappasSignatureEndo (kottwitzUnitToPair U) J`, `ballUnitaryConjPel g J` carries
orthogonal Hodge projectors of traces `1` and `d` reconstructing `ballUnitaryConjPel g J`. -/
theorem ballUnitaryConjPel_hodge_splitting {d : ℕ} (hd : 1 ≤ d)
    {g J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : ballIsUnitary g)
    (U : KottwitzUnitPair ℂ) (hJ : PappasSignatureEndo (kottwitzUnitToPair U) J) :
    (kottwitzMinusProj U (ballUnitaryConjPel g J)).trace = 1 ∧
      (kottwitzPlusProj U (ballUnitaryConjPel g J)).trace = (d : ℂ) ∧
      kottwitzPlusProj U (ballUnitaryConjPel g J) *
          kottwitzMinusProj U (ballUnitaryConjPel g J) = 0 ∧
      U.alpha • kottwitzPlusProj U (ballUnitaryConjPel g J) +
          kottwitzUnitAlphaBar U • kottwitzMinusProj U (ballUnitaryConjPel g J) =
        ballUnitaryConjPel g J := by
  have hgl : ballUnitaryConjPel g J =
      (ballUnitaryToGl g hg).1 * J * (ballUnitaryToGl g hg)⁻¹.1 := rfl
  have hpel : PappasSignatureEndo (kottwitzUnitToPair U) (ballUnitaryConjPel g J) := by
    rw [hgl, pappasSignatureEndo_conj_gl (ballUnitaryToGl g hg)]
    exact hJ
  have htr := kottwitzSplit_traces (by omega : 2 ≤ d + 1) U hpel
  have hplus : (kottwitzPlusProj U (ballUnitaryConjPel g J)).trace = (d : ℂ) := by
    rw [htr.2]
    push_cast
    ring
  exact ⟨htr.1, hplus, (kottwitzSplit_idem_orthog (by omega) U hpel).2.2.1,
    kottwitzSpectral_decomp U (ballUnitaryConjPel g J)⟩

/-- Closed `0`-binder archimedean PEL-ball synthesis on the Picard `2`-ball (`d = 2`): conjugating
the Gaussian CM diagonal model `(i, -i)` by `ballPicardBoostMatrix ∈ U(2, 1)(ℤ[i])` yields a
`PappasSignatureEndo` operator of Kottwitz trace `i` and determinant `i`. -/
theorem kudlaPicardBoost_pappasPel_ground :
    PappasSignatureEndo ({ alpha := Complex.I, alphaBar := -Complex.I } : KottwitzPair ℂ)
      (ballUnitaryConjPel ballPicardBoostMatrix
        (pappasDiagPelMatrix { alpha := Complex.I, alphaBar := -Complex.I } 3)) ∧
      (ballUnitaryConjPel ballPicardBoostMatrix
        (pappasDiagPelMatrix { alpha := Complex.I, alphaBar := -Complex.I } 3)).trace =
        Complex.I ∧
      (ballUnitaryConjPel ballPicardBoostMatrix
        (pappasDiagPelMatrix { alpha := Complex.I, alphaBar := -Complex.I } 3)).det =
        Complex.I := by
  let P : KottwitzPair ℂ := { alpha := Complex.I, alphaBar := -Complex.I }
  let g := ballUnitaryToGl ballPicardBoostMatrix kudlaPicardGround_verification.1
  have hpel : PappasSignatureEndo P
      (ballUnitaryConjPel ballPicardBoostMatrix (pappasDiagPelMatrix P 3)) :=
    (ballUnitaryToGl_conj_signatureEndo (by omega) kudlaPicardGround_verification.1 P).2
  have hinv := kottwitzPolyEndo_trace_det (by omega : 2 ≤ 3)
    (pappasSignatureEndo_diagPelMatrix (by omega : 2 ≤ 3) P).1
  have hgl : ballUnitaryConjPel ballPicardBoostMatrix (pappasDiagPelMatrix P 3) =
      g.1 * pappasDiagPelMatrix P 3 * (g⁻¹).1 := rfl
  have htr : (ballUnitaryConjPel ballPicardBoostMatrix (pappasDiagPelMatrix P 3)).trace =
      Complex.I := by
    rw [hgl, Matrix.trace_mul_comm (g.1 * pappasDiagPelMatrix P 3) (g⁻¹).1, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul, hinv.1]
    dsimp [P]
    ring
  have hdet : (ballUnitaryConjPel ballPicardBoostMatrix (pappasDiagPelMatrix P 3)).det =
      Complex.I := by
    rw [hgl, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
      Matrix.det_one, one_mul, hinv.2.1]
    norm_num [P, Complex.I_sq]
  exact ⟨hpel, htr, hdet⟩

end AlgebraicGeometry.ArakelovGeometry.ComplexBallUnifm

end
