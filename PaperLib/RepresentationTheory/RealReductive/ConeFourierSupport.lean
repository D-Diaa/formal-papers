module

public import Mathlib

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

/-!
# Hermitian Positive-Cone Fourier Support of Oscillator Theta Lifts

This module formalizes the archimedean and global positive-cone Fourier support theorem of
R. Howe and S. Rallis for Siegel-parabolic Fourier coefficients of unitary oscillator theta
series attached to a positive-definite Hermitian space $(V, h)$ of complex dimension $m \ge 2$
and the split unitary group $\mathrm{U}(r, r)$ of genus $r \ge 2$.

Given an $m \times m$ Hermitian Gram matrix $H$ and $X \in M_{m \times r}(\mathbb{C})$, the
sesquilinear moment map $M_H(X) = X^{\mathrm{H}} H X$ governs the unipotent Schrödinger--Weil
action of the Siegel radical $N_r \simeq \mathrm{Her}_r(\mathbb{C})$ via unitary additive characters
$\psi_T(B) = \exp(2 \pi i \, \mathrm{tr}(T B))$. Integrating global theta series against
$\overline{\psi_T}$ over compact abelian unipotent quotients isolates the orbital fiber
$M_H(X) = T$ by character orthogonality and forces every Fourier coefficient $\theta_{\Phi, T}$
to vanish identically outside the rank-bounded Hermitian positive cone
$\{ T \in \mathrm{Her}_r(\mathbb{C}) : T \ge 0 \text{ and } \mathrm{rank}(T) \le \min(m, r) \}$.

## Main declarations

* **Characteristic-zero star decomposition and Hermitian moment map**:
  `hermPart`, `skewPart`, `hermPart_isHerm`, `hermPart_add_skew`, `momentMap`,
  `momentMap_mul_right`, `momentMap_isometry`, `momentMap_isHerm`.
* **Sesquilinear positivity, rank bounds, and the Hermitian cone**:
  `quad_momentMap`, `momentMap_re_nonneg`, `momentMap_posSemidef`, `momentMap_posDef`,
  `momentMap_eq_zero_iff`, `rank_momentMap_le_min`, `rank_momentMap_eq`,
  `IsHermCone`, `IsMomentImage`, `isHermCone_of_image`, `isHermCone_levi_conj`.
* **Siegel parabolic subgroup of $\mathrm{U}(r, r)$ and unipotent characters**:
  `splitForm`, `siegelUnip`, `siegelLevi`, `siegelUnip_unitary_iff`, `siegelLevi_unitary`,
  `siegelLevi_conj_unip`, `im_trace_herm_mul`, `traceChar`, `norm_traceChar_herm`.
* **Schrödinger--Weil oscillator operators and dual isometries**:
  `weilUnip`, `weilLevi`, `weilIsom`, `IsFormIsometry`, `weilLevi_comm_unip`,
  `weilIsom_comm_unip`, `weilIsom_comm_levi`.
* **Compact unipotent character orthogonality and Howe--Rallis cone support**:
  `haar_char_orthog`, `torus_exp_orthog`, `thetaSeries`, `haarThetaInt`, `thetaCoeff`,
  `haarThetaInt_eq_coeff`, `thetaSeries_fourier_sum`, `coeff_zero_outside_cone`,
  `haarInt_zero_outside_cone`, `howe_rallis_cone_support`, `coeff_weilLevi_eq`.
* **Archimedean Gaussian positivity and diagonal rank-$k$ modes**:
  `archGaussian`, `archGaussian_pos`, `archGaussian_lt_one`, `gauss_coeff_zero_eq_one`,
  `rankFrame`, `diagMode`, `momentMap_rankFrame`, `rank_diagMode_eq`, `gauss_coeff_diagMode_pos`.
* **Dual-pair configurations, Siegel packets, ground realizations, and sharpness**:
  `HermitianPair`, `IsDefinitePair`, `SiegelPacket`, `IsAdmissiblePacket`, `packetCoeff`,
  `anisoPair23`, `hermPair34`, `gaussPacket23`, `gaussPacket34`, `indefDiag2`,
  `not_cone_indef2_all`, `not_cone_id3_dim2`, `isImage_gram3_id3`, `indef12_hits_negDef`,
  `upperPos2_re_pos_not_herm`.

## References

* R. Howe (1982), *On a notion of rank for unitary representations of the classical groups*,
  in Harmonic Analysis and Group Representations, C.I.M.E. II Ciclo 1980, Liguori, 223--331,
  Thm. 1.1.
* J.-S. Li (1989), *Singular unitary representations of classical groups*, Invent. Math. 97,
  237--255, Thm. 2.1 and Sec. 5.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.ConeFourierSupport

open scoped Matrix ComplexOrder BigOperators

/-! ### 1. Characteristic-Zero Star Decomposition and Hermitian Moment Map -/

section MomentAlgebra

/-- Hermitian projection $(2)^{-1} (A + A^{\mathrm{H}})$ over a characteristic-zero star field. -/
def hermPart {r : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E]
    (A : Matrix (Fin r) (Fin r) E) : Matrix (Fin r) (Fin r) E :=
  ((Units.mk0 (2 : E) two_ne_zero)⁻¹ : Eˣ).val • (A + Aᴴ)

/-- Skew-Hermitian projection $(2)^{-1} (A - A^{\mathrm{H}})$ over a characteristic-zero star
field. -/
def skewPart {r : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E]
    (A : Matrix (Fin r) (Fin r) E) : Matrix (Fin r) (Fin r) E :=
  ((Units.mk0 (2 : E) two_ne_zero)⁻¹ : Eˣ).val • (A - Aᴴ)

/-- The Hermitian projection `hermPart A` is conjugate-symmetric. -/
theorem hermPart_isHerm {r : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E]
    (A : Matrix (Fin r) (Fin r) E) : (hermPart A).IsHermitian := by
  rw [Matrix.IsHermitian, hermPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  have hstar : star ((Units.mk0 (2 : E) two_ne_zero)⁻¹ : Eˣ).val =
      ((Units.mk0 (2 : E) two_ne_zero)⁻¹ : Eˣ).val := by simp
  rw [hstar]

/-- Every square matrix over a characteristic-zero star field splits as
`hermPart A + skewPart A`. -/
theorem hermPart_add_skew {r : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E]
    (A : Matrix (Fin r) (Fin r) E) : hermPart A + skewPart A = A := by
  have htwo : (2 : E) ≠ 0 := two_ne_zero
  ext i j
  simp only [hermPart, skewPart, Units.val_inv_eq_inv_val, Units.val_mk0, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (2 : E)⁻¹ * (A i j + Aᴴ i j) + (2 : E)⁻¹ * (A i j - Aᴴ i j)
        = (2 : E)⁻¹ * (2 * A i j) := by ring
    _ = ((2 : E)⁻¹ * 2) * A i j := by rw [← mul_assoc]
    _ = A i j := by rw [inv_mul_cancel₀ htwo, one_mul]

/-- A Hermitian matrix over a characteristic-zero star field equals its `hermPart`. -/
theorem hermPart_eq_self {r : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E]
    {A : Matrix (Fin r) (Fin r) E} (hA : A.IsHermitian) : hermPart A = A := by
  have htwo : (2 : E) ≠ 0 := two_ne_zero
  ext i j
  rw [hermPart, Units.val_inv_eq_inv_val, Units.val_mk0, hA.eq, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, ← two_mul, ← mul_assoc, inv_mul_cancel₀ htwo, one_mul]

/-- Sesquilinear moment map $M_H(X) = X^{\mathrm{H}} H X \in M_{r \times r}(E)$ associated to an
ambient $m \times m$ matrix $H$ and an $m \times r$ configuration matrix $X$. -/
def momentMap {m r : ℕ} {E : Type*} [Semiring E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) : Matrix (Fin r) (Fin r) E :=
  Xᴴ * H * X

@[scoped simp]
theorem momentMap_zero_right {m r : ℕ} {E : Type*} [Semiring E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) : momentMap H (0 : Matrix (Fin m) (Fin r) E) = 0 := by
  simp [momentMap]

@[scoped simp]
theorem momentMap_zero_left {m r : ℕ} {E : Type*} [Semiring E] [StarRing E]
    (X : Matrix (Fin m) (Fin r) E) : momentMap (0 : Matrix (Fin m) (Fin m) E) X = 0 := by
  simp [momentMap]

/-- Evaluating the moment map at the identity matrix recovers the Gram matrix `H`. -/
theorem momentMap_one_right {m : ℕ} {E : Type*} [Semiring E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) : momentMap H (1 : Matrix (Fin m) (Fin m) E) = H := by
  simp [momentMap]
/-- Right multiplication of $X$ by $A \in M_{r \times s}(E)$ conjugates the moment map by $A$. -/
theorem momentMap_mul_right {m r s : ℕ} {E : Type*} [Semiring E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) (A : Matrix (Fin r) (Fin s) E) :
    momentMap H (X * A) = Aᴴ * momentMap H X * A := by
  simp only [momentMap, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- Left multiplication by an $H$-isometry $u$ ($u^{\mathrm{H}} H u = H$) leaves `momentMap`
invariant. -/
theorem momentMap_isometry {m r : ℕ} {E : Type*} [Semiring E] [StarRing E]
    {H u : Matrix (Fin m) (Fin m) E} (hu : uᴴ * H * u = H) (X : Matrix (Fin m) (Fin r) E) :
    momentMap H (u * X) = momentMap H X := by
  calc
    momentMap H (u * X) = Xᴴ * (uᴴ * H * u) * X := by
      simp only [momentMap, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = momentMap H X := by rw [hu, momentMap]
/-- The moment map output $X^{\mathrm{H}} H X$ is Hermitian whenever $H$ is Hermitian. -/
theorem momentMap_isHerm {m r : ℕ} {E : Type*} [Semiring E] [StarRing E]
    {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) (X : Matrix (Fin m) (Fin r) E) :
    (momentMap H X).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [momentMap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]
end MomentAlgebra

/-! ### 2. Sesquilinear Positivity, Rank Bounds, and the Hermitian Positive Cone -/

section PositiveCone

/-- Exact sesquilinear identity $w^* (X^{\mathrm{H}} H X) w = (X w)^* H (X w)$ over any
commutative star ring. -/
theorem quad_momentMap {m r : ℕ} {E : Type*} [CommSemiring E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) (w : Fin r → E) :
    star w ⬝ᵥ (momentMap H X).mulVec w = star (X.mulVec w) ⬝ᵥ H.mulVec (X.mulVec w) := by
  rw [momentMap, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

/-- For positive-semidefinite $H$, every $w \in \mathbb{C}^r$ satisfies
$0 \le \mathrm{re}(w^* (X^{\mathrm{H}} H X) w)$. -/
theorem momentMap_re_nonneg {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    (X : Matrix (Fin m) (Fin r) ℂ) (w : Fin r → ℂ) :
    0 ≤ (star w ⬝ᵥ (momentMap H X).mulVec w).re := by
  rw [quad_momentMap]
  exact hH.re_dotProduct_nonneg (X.mulVec w)

/-- Positive-semidefiniteness of $H$ implies positive-semidefiniteness of $X^{\mathrm{H}} H X$. -/
theorem momentMap_posSemidef {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    (X : Matrix (Fin m) (Fin r) ℂ) : (momentMap H X).PosSemidef :=
  hH.conjTranspose_mul_mul_same X

/-- Positive-definiteness of $H$ is preserved by $X^{\mathrm{H}} H X$ whenever $X$ acts injectively
on $\mathbb{C}^r$. -/
theorem momentMap_posDef {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    {X : Matrix (Fin m) (Fin r) ℂ} (hX : Function.Injective X.mulVec) : (momentMap H X).PosDef :=
  hH.conjTranspose_mul_mul_same hX

/-- Strict positivity $0 < \mathrm{re}(w^* (X^{\mathrm{H}} H X) w)$ for nonzero $w \in \mathbb{C}^r$
when $H$ is positive-definite and $X$ has injective column action. -/
theorem momentMap_re_pos {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    {X : Matrix (Fin m) (Fin r) ℂ} (hX : Function.Injective X.mulVec)
    {w : Fin r → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (momentMap H X).mulVec w).re :=
  (momentMap_posDef hH hX).re_dotProduct_pos hw
/-- For positive-definite $H$, the moment map vanishes at $X$ if and only if $X = 0$. -/
theorem momentMap_eq_zero_iff {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    (X : Matrix (Fin m) (Fin r) ℂ) : momentMap H X = 0 ↔ X = 0 := by
  constructor
  · intro hM
    by_contra hX
    have hex : ∃ i j, X i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hX (Matrix.ext hall)
    rcases hex with ⟨i, j, hij⟩
    let ej : Fin r → ℂ := Pi.single j 1
    have hej : X.mulVec ej ≠ 0 := by
      intro hzero
      have hval : X.mulVec ej i = 0 := congr_fun hzero i
      simp only [ej, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hval
      exact hij hval
    have hpos := hH.re_dotProduct_pos hej
    rw [← quad_momentMap H X ej, hM] at hpos
    simp at hpos
  · rintro rfl
    exact momentMap_zero_right H

/-- Universal matrix rank bound $\mathrm{rank}(X^{\mathrm{H}} H X) \le \min(m, r)$. -/
theorem rank_momentMap_le_min {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    [StrongRankCondition E] (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) :
    (momentMap H X).rank ≤ min m r := by
  rw [momentMap]
  refine le_trans (Matrix.rank_mul_le (Xᴴ * H) X) (min_le_min ?_ (Matrix.rank_le_width X))
  exact le_trans (Matrix.rank_mul_le_left Xᴴ H) (Matrix.rank_le_width Xᴴ)

private lemma ker_momentMap_eq {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    (X : Matrix (Fin m) (Fin r) ℂ) :
    LinearMap.ker (momentMap H X).mulVecLin = LinearMap.ker X.mulVecLin := by
  ext w
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hw
    by_contra hXw
    have hpos := hH.re_dotProduct_pos hXw
    rw [← quad_momentMap H X w, hw] at hpos
    simp at hpos
  · intro hw
    rw [momentMap, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]

/-- When $H$ is positive-definite, $\mathrm{rank}(X^{\mathrm{H}} H X) = \mathrm{rank}(X)$. -/
theorem rank_momentMap_eq {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    (X : Matrix (Fin m) (Fin r) ℂ) : (momentMap H X).rank = X.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (momentMap H X).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [ker_momentMap_eq hH X] at h1
  change Module.finrank ℂ (LinearMap.range (momentMap H X).mulVecLin) =
    Module.finrank ℂ (LinearMap.range X.mulVecLin)
  omega

/-- The Howe--Rallis rank-bounded Hermitian positive cone in $M_{r \times r}(\mathbb{C})$ attached
to Hermitian space dimension $m$: positive-semidefinite matrices of rank at most $\min(m, r)$. -/
def IsHermCone (m : ℕ) {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  T.PosSemidef ∧ T.rank ≤ min m r

/-- Membership of $T \in M_{r \times r}(\mathbb{C})$ in the moment-map image of $H$. -/
def IsMomentImage {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (T : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∃ X : Matrix (Fin m) (Fin r) ℂ, momentMap H X = T

/-- For positive-semidefinite $H$, every moment-map value $M_H(X)$ lies in `IsHermCone m`. -/
theorem isHermCone_momentMap {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    (X : Matrix (Fin m) (Fin r) ℂ) : IsHermCone m (momentMap H X) :=
  ⟨momentMap_posSemidef hH X, rank_momentMap_le_min H X⟩

/-- Every matrix in the moment-map image of a positive-semidefinite $H$ belongs to
`IsHermCone m`. -/
theorem isHermCone_of_image {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : IsMomentImage H T) : IsHermCone m T := by
  rcases hT with ⟨X, rfl⟩
  exact isHermCone_momentMap hH X

private lemma rank_unit_pair {r : ℕ} (M u : Matrix (Fin r) (Fin r) ℂ) (hu : IsUnit u) :
    (M * u).rank = M.rank ∧ (u * M).rank = M.rank := by
  rcases hu with ⟨u₀, rfl⟩
  refine ⟨le_antisymm (Matrix.rank_mul_le_left M u₀.val) ?_,
    le_antisymm (Matrix.rank_mul_le_right u₀.val M) ?_⟩
  · calc
      M.rank = (M * u₀.val * u₀⁻¹.val).rank := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ ≤ (M * u₀.val).rank := Matrix.rank_mul_le_left (M * u₀.val) u₀⁻¹.val
  · calc
      M.rank = (u₀⁻¹.val * (u₀.val * M)).rank := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ ≤ (u₀.val * M).rank := Matrix.rank_mul_le_right u₀⁻¹.val (u₀.val * M)

/-- Conjugating $T$ by $a \in \mathrm{GL}_r(\mathbb{C})$ preserves matrix rank. -/
theorem rank_conj_mul_unit {r : ℕ} {a : Matrix (Fin r) (Fin r) ℂ} (ha : IsUnit a.det)
    (T : Matrix (Fin r) (Fin r) ℂ) : (aᴴ * T * a).rank = T.rank := by
  have hua : IsUnit a := (Matrix.isUnit_iff_isUnit_det a).mpr ha
  have huh : IsUnit aᴴ := (Matrix.isUnit_conjTranspose a).mpr hua
  rw [(rank_unit_pair (aᴴ * T) a hua).1, (rank_unit_pair T aᴴ huh).2]

/-- Siegel Levi congruence $T \mapsto a^{\mathrm{H}} T a$ for $\det(a) \ne 0$ preserves
`IsHermCone m`. -/
theorem isHermCone_levi_conj {m r : ℕ} {a : Matrix (Fin r) (Fin r) ℂ} (ha : IsUnit a.det)
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : IsHermCone m T) : IsHermCone m (aᴴ * T * a) := by
  refine ⟨hT.1.conjTranspose_mul_mul_same a, ?_⟩
  rw [rank_conj_mul_unit ha T]
  exact hT.2

end PositiveCone

/-! ### 3. Siegel Parabolic Subgroup of `U(r, r)` and Unipotent Characters -/

section SiegelParabolic

/-- Canonical $2r \times 2r$ Hermitian split signature-$(r, r)$ form
$\Omega_r = \begin{pmatrix} 0 & i I_r \\ -i I_r & 0 \end{pmatrix}$ defining $\mathrm{U}(r, r)$. -/
noncomputable def splitForm (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  Matrix.fromBlocks 0 (Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ))
    (-Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) 0

/-- Upper-triangular Siegel unipotent block matrix $n(B) = \begin{pmatrix} I_r & B \\ 0 & I_r
\end{pmatrix}$. -/
def siegelUnip {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := Matrix.fromBlocks 1 B 0 1

/-- Block-diagonal Siegel Levi matrix $m(a) = \begin{pmatrix} a & 0 \\ 0 & (a^{-1})^{\mathrm{H}}
\end{pmatrix}$ for $a \in \mathrm{GL}_r(\mathbb{C})$. -/
def siegelLevi {r : ℕ} (a : (Matrix (Fin r) (Fin r) ℂ)ˣ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ

/-- The split form $\Omega_r$ is Hermitian. -/
theorem splitForm_isHerm (r : ℕ) : (splitForm r).IsHermitian := by
  rw [Matrix.IsHermitian, splitForm, Matrix.fromBlocks_conjTranspose]
  simp

@[scoped simp]
theorem siegelUnip_zero (r : ℕ) : siegelUnip (0 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  simp [siegelUnip, Matrix.fromBlocks_one]
/-- Additive homomorphism law $n(B_1 + B_2) = n(B_1) n(B_2)$ on the Siegel unipotent radical. -/
theorem siegelUnip_add {r : ℕ} (B₁ B₂ : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnip (B₁ + B₂) = siegelUnip B₁ * siegelUnip B₂ := by
  simp [siegelUnip, Matrix.fromBlocks_multiply, add_comm]

/-- A Siegel unipotent block matrix $n(B)$ preserves $\Omega_r$ if and only if $B^{\mathrm{H}}
= B$. -/
theorem siegelUnip_unitary_iff {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    (siegelUnip B)ᴴ * splitForm r * siegelUnip B = splitForm r ↔ B.IsHermitian := by
  rw [siegelUnip, splitForm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add,
    Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.fromBlocks_inj, true_and]
  constructor
  · intro h
    have hsub : Complex.I • (Bᴴ - B) = 0 := by
      rw [smul_sub]
      calc
        Complex.I • Bᴴ - Complex.I • B = -Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) * B +
            Bᴴ * (Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) := by
          simp [sub_eq_add_neg, add_comm]
        _ = 0 := h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left Complex.I_ne_zero)
  · intro hB
    rw [hB.eq]
    simp

@[scoped simp]
theorem siegelLevi_one (r : ℕ) : siegelLevi (1 : (Matrix (Fin r) (Fin r) ℂ)ˣ) = 1 := by
  simp [siegelLevi, Matrix.fromBlocks_one]
/-- Multiplicative homomorphism law $m(a b) = m(a) m(b)$ on the Siegel Levi factor. -/
theorem siegelLevi_mul {r : ℕ} (a b : (Matrix (Fin r) (Fin r) ℂ)ˣ) :
    siegelLevi (a * b) = siegelLevi a * siegelLevi b := by
  rw [siegelLevi, siegelLevi, siegelLevi, Matrix.fromBlocks_multiply]
  have hinv : ((a * b)⁻¹.val)ᴴ = (a⁻¹.val)ᴴ * (b⁻¹.val)ᴴ := by
    rw [mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]
  simp only [Units.val_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hinv]
/-- Every Siegel Levi element $m(a)$ preserves the split Hermitian form $\Omega_r$. -/
theorem siegelLevi_unitary {r : ℕ} (a : (Matrix (Fin r) (Fin r) ℂ)ˣ) :
    (siegelLevi a)ᴴ * splitForm r * siegelLevi a = splitForm r := by
  rw [siegelLevi, splitForm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  have h1 : a.valᴴ * (a⁻¹.val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  have h2 : a⁻¹.val * a.val = 1 := Units.inv_mul a
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    smul_zero, h1, h2]

/-- Conjugating $n(B)$ by the Siegel Levi element $m(a)$ sends $B \mapsto a B a^{\mathrm{H}}$. -/
theorem siegelLevi_conj_unip {r : ℕ} (a : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (B : Matrix (Fin r) (Fin r) ℂ) :
    siegelLevi a * siegelUnip B * siegelLevi a⁻¹ = siegelUnip (a.val * B * a.valᴴ) := by
  rw [siegelLevi, siegelUnip, siegelLevi, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1 : a.val * a⁻¹.val = 1 := Units.mul_inv a
  have h2 : (a⁻¹.val)ᴴ * a.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  simp only [inv_inv, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    h1, h2, siegelUnip]

private lemma conj_trace_herm_mul {r : ℕ} {T B : Matrix (Fin r) (Fin r) ℂ}
    (hT : T.IsHermitian) (hB : B.IsHermitian) : star ((T * B).trace) = (T * B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq, hT.eq, Matrix.trace_mul_comm]

/-- The trace $\mathrm{tr}(T B)$ of a product of two complex Hermitian matrices has zero imaginary
part. -/
theorem im_trace_herm_mul {r : ℕ} {T B : Matrix (Fin r) (Fin r) ℂ}
    (hT : T.IsHermitian) (hB : B.IsHermitian) : ((T * B).trace).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_trace_herm_mul hT hB)

/-- Unitary additive character $\psi_T(B) = \exp(2 \pi i \, \mathrm{tr}(T B))$ on
$M_{r \times r}(\mathbb{C})$. -/
noncomputable def traceChar {r : ℕ} (T B : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (T * B).trace)

@[scoped simp]
theorem traceChar_zero_right {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    traceChar T (0 : Matrix (Fin r) (Fin r) ℂ) = 1 := by simp [traceChar]
/-- Additivity of $\psi_T(B)$ in the unipotent translation variable $B$. -/
theorem traceChar_add_right {r : ℕ} (T B₁ B₂ : Matrix (Fin r) (Fin r) ℂ) :
    traceChar T (B₁ + B₂) = traceChar T B₁ * traceChar T B₂ := by
  rw [traceChar, traceChar, traceChar, Matrix.mul_add, Matrix.trace_add, mul_add, Complex.exp_add]
/-- Complex conjugation $\overline{\psi_T(B)} = \psi_T(-B)$ for Hermitian matrices $T, B$. -/
theorem star_traceChar_herm {r : ℕ} {T B : Matrix (Fin r) (Fin r) ℂ}
    (hT : T.IsHermitian) (hB : B.IsHermitian) : star (traceChar T B) = traceChar T (-B) := by
  have htr : (starRingEnd ℂ) ((T * B).trace) = (T * B).trace := conj_trace_herm_mul hT hB
  change (starRingEnd ℂ) (Complex.exp (2 * ↑Real.pi * Complex.I * (T * B).trace)) =
    Complex.exp (2 * ↑Real.pi * Complex.I * (T * (-B)).trace)
  rw [← Complex.exp_conj]
  congr 1
  calc
    (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * (T * B).trace)
        = 2 * ↑Real.pi * (-Complex.I) * (starRingEnd ℂ) ((T * B).trace) := by
          simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    _ = 2 * ↑Real.pi * Complex.I * (T * (-B)).trace := by
        rw [htr, Matrix.mul_neg, Matrix.trace_neg]
        ring

/-- Unitarity $|\psi_T(B)| = 1$ for Hermitian matrices $T, B$. -/
theorem norm_traceChar_herm {r : ℕ} {T B : Matrix (Fin r) (Fin r) ℂ}
    (hT : T.IsHermitian) (hB : B.IsHermitian) : ‖traceChar T B‖ = 1 := by
  have him : ((T * B).trace).im = 0 := im_trace_herm_mul hT hB
  have hre : (T * B).trace = (((T * B).trace).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [traceChar, hre]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((T * B).trace).re : ℂ) =
      ((2 * Real.pi * ((T * B).trace).re : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((T * B).trace).re)

/-- Adjoint duality $\psi_T(a B a^{\mathrm{H}}) = \psi_{a^{\mathrm{H}} T a}(B)$ under Siegel Levi
conjugation. -/
theorem traceChar_levi_adj {r : ℕ} (T B a : Matrix (Fin r) (Fin r) ℂ) :
    traceChar T (a * B * aᴴ) = traceChar (aᴴ * T * a) B := by
  simp only [traceChar]
  congr 2
  calc
    (T * (a * B * aᴴ)).trace = ((T * (a * B)) * aᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (aᴴ * (T * (a * B))).trace := Matrix.trace_mul_comm (T * (a * B)) aᴴ
    _ = ((aᴴ * T * a) * B).trace := by simp only [Matrix.mul_assoc]

end SiegelParabolic

/-! ### 4. Oscillator Unipotent, Siegel Levi, and Isometry Group Actions -/

section OscillatorAction

/-- Schrödinger--Weil Siegel unipotent operator
$(\omega(n(B))\Phi)(X) = \psi_{M_H(X)}(B) \, \Phi(X)$. -/
noncomputable def weilUnip {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin r) (Fin r) ℂ) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ)
    (X : Matrix (Fin m) (Fin r) ℂ) : ℂ := traceChar (momentMap H X) B * Φ X

/-- Normalized Schrödinger--Weil Siegel Levi operator
$(\omega(m(a))\Phi)(X) = |\det(a)|^m \, \Phi(X a)$ for $a \in \mathrm{GL}_r(\mathbb{C})$. -/
noncomputable def weilLevi {m r : ℕ} (a : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) (X : Matrix (Fin m) (Fin r) ℂ) : ℂ :=
  (‖a.val.det‖ ^ m : ℝ) • Φ (X * a.val)

/-- Geometric dual-pair action $(\omega(g)\Phi)(X) = \Phi(\rho(g)^{-1} X)$ of a group $G$ acting on
$\mathbb{C}^m$ via $\rho : G \to \mathrm{GL}_m(\mathbb{C})$. -/
def weilIsom {m r : ℕ} (G : Type*) [Group G] (ρ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ) (g : G)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) (X : Matrix (Fin m) (Fin r) ℂ) : ℂ :=
  Φ ((ρ g⁻¹).val * X)

/-- Predicate stating that $\rho : G \to \mathrm{GL}_m(\mathbb{C})$ acts by $H$-isometries. -/
def IsFormIsometry {m : ℕ} (G : Type*) [Group G] (H : Matrix (Fin m) (Fin m) ℂ)
    (ρ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ) : Prop :=
  ∀ g : G, (ρ g).valᴴ * H * (ρ g).val = H

@[scoped simp]
theorem weilUnip_zero {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    weilUnip H 0 Φ = Φ := funext fun X ↦ by simp [weilUnip]
/-- Group action law $\omega(n(B_1 + B_2)) = \omega(n(B_1)) \circ \omega(n(B_2))$ for `weilUnip`. -/
theorem weilUnip_add {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Matrix (Fin r) (Fin r) ℂ)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    weilUnip H (B₁ + B₂) Φ = weilUnip H B₁ (weilUnip H B₂ Φ) :=
  funext fun X ↦ by simp only [weilUnip, traceChar_add_right, mul_assoc]
@[scoped simp]
theorem weilLevi_one {m r : ℕ} (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    weilLevi (1 : (Matrix (Fin r) (Fin r) ℂ)ˣ) Φ = Φ := funext fun X ↦ by simp [weilLevi]

/-- Right-translation group law $\omega(m(a b)) = \omega(m(a)) \circ \omega(m(b))$ for
`weilLevi`. -/
theorem weilLevi_mul {m r : ℕ} (a b : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) : weilLevi (a * b) Φ = weilLevi a (weilLevi b Φ) := by
  ext X
  simp only [weilLevi, Units.val_mul, Matrix.det_mul, norm_mul, mul_pow, Matrix.mul_assoc,
    Complex.real_smul]
  push_cast
  ring

/-- Exact Siegel parabolic semidirect intertwining relation
$\omega(m(a)) (\omega(n(B))\Phi) = \omega(n(a B a^{\mathrm{H}})) (\omega(m(a))\Phi)$. -/
theorem weilLevi_comm_unip {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (a : (Matrix (Fin r) (Fin r) ℂ)ˣ) (B : Matrix (Fin r) (Fin r) ℂ)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    weilLevi a (weilUnip H B Φ) = weilUnip H (a.val * B * a.valᴴ) (weilLevi a Φ) := by
  ext X
  simp only [weilLevi, weilUnip, momentMap_mul_right, ← traceChar_levi_adj, Complex.real_smul]
  ring

@[scoped simp]
theorem weilIsom_one {m r : ℕ} (G : Type*) [Group G] (ρ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) : weilIsom G ρ 1 Φ = Φ := funext fun X ↦ by simp [weilIsom]

/-- Left group action law $\omega(g_1 g_2) = \omega(g_1) \circ \omega(g_2)$ for `weilIsom`. -/
theorem weilIsom_mul {m r : ℕ} (G : Type*) [Group G] (ρ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (g₁ g₂ : G) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    weilIsom G ρ (g₁ * g₂) Φ = weilIsom G ρ g₁ (weilIsom G ρ g₂ Φ) := by
  ext X
  have hinv : (ρ (g₁ * g₂)⁻¹).val = (ρ g₂⁻¹).val * (ρ g₁⁻¹).val := by
    rw [mul_inv_rev, map_mul, Units.val_mul]
  simp only [weilIsom, hinv, Matrix.mul_assoc]

/-- Dual-pair commutativity: every $H$-isometry group action commutes with `weilUnip`. -/
theorem weilIsom_comm_unip {m r : ℕ} {G : Type*} [Group G]
    {H : Matrix (Fin m) (Fin m) ℂ} {ρ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ}
    (hρ : IsFormIsometry G H ρ) (g : G) (B : Matrix (Fin r) (Fin r) ℂ)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    weilIsom G ρ g (weilUnip H B Φ) = weilUnip H B (weilIsom G ρ g Φ) :=
  funext fun X ↦ by simp only [weilIsom, weilUnip, momentMap_isometry (hρ g⁻¹) X]

/-- Dual-pair commutativity: every linear action on $V$ commutes with `weilLevi`. -/
theorem weilIsom_comm_levi {m r : ℕ} (G : Type*) [Group G] (ρ : G →* (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (g : G) (a : (Matrix (Fin r) (Fin r) ℂ)ˣ) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    weilIsom G ρ g (weilLevi a Φ) = weilLevi a (weilIsom G ρ g Φ) :=
  funext fun X ↦ by simp only [weilIsom, weilLevi, Matrix.mul_assoc]

end OscillatorAction

/-! ### 5. Compact Unipotent Character Orthogonality and Fourier Support -/

section FourierSupport

private lemma addChar_pair_eq_one_iff {Q : Type*} [AddCommGroup Q] (ψ₁ ψ₂ : AddChar Q ℂ) :
    (∀ b : Q, ψ₁ b * ψ₂ (-b) = 1) ↔ ψ₁ = ψ₂ := by
  constructor
  · intro h
    ext b
    have hmul : (ψ₁ b * ψ₂ (-b)) * ψ₂ b = 1 * ψ₂ b := congrArg (· * ψ₂ b) (h b)
    rw [mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
      mul_one, one_mul] at hmul
    exact hmul
  · rintro rfl b
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma integral_sum_finset {α Q : Type*} [MeasurableSpace Q]
    (μ : MeasureTheory.Measure Q) (s : Finset α) (g : α → Q → ℂ)
    (hg : ∀ x ∈ s, MeasureTheory.Integrable (g x) μ) :
    MeasureTheory.Integrable (fun b : Q ↦ ∑ x ∈ s, g x b) μ ∧
      (∫ b : Q, (∑ x ∈ s, g x b) ∂μ) = ∑ x ∈ s, ∫ b : Q, g x b ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hga : MeasureTheory.Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
    rcases ih (fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)) with ⟨hint_t, hsum_t⟩
    have hfun : (fun b : Q ↦ ∑ x ∈ insert a t, g x b) = fun b : Q ↦ g a b + ∑ x ∈ t, g x b :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    refine ⟨hga.add hint_t, ?_⟩
    rw [MeasureTheory.integral_add hga hint_t, hsum_t]

/-- Character orthogonality on a compact abelian unipotent quotient $(Q, \mu)$ equipped with its
normalized Haar probability measure. -/
theorem haar_char_orthog {Q : Type*} [AddCommGroup Q] [MeasurableSpace Q] [MeasurableAdd Q]
    (μ : MeasureTheory.Measure Q) [μ.IsAddRightInvariant] [MeasureTheory.IsProbabilityMeasure μ]
    (ψ₁ ψ₂ : AddChar Q ℂ) [Decidable (ψ₁ = ψ₂)] :
    (∫ b : Q, ψ₁ b * ψ₂ (-b) ∂μ) = if ψ₁ = ψ₂ then 1 else 0 := by
  split_ifs with hEq
  · subst hEq
    have hone : ∀ b : Q, ψ₁ b * ψ₁ (-b) = 1 := (addChar_pair_eq_one_iff ψ₁ ψ₁).mpr rfl
    simp [hone]
  · have hex : ∃ b₀ : Q, ψ₁ b₀ * ψ₂ (-b₀) ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hEq ((addChar_pair_eq_one_iff ψ₁ ψ₂).mp hall)
    rcases hex with ⟨b₀, hb₀⟩
    let f : Q → ℂ := fun b ↦ ψ₁ b * ψ₂ (-b)
    have hmul_f : ∀ b : Q, f (b + b₀) = f b * f b₀ := fun b ↦ by
      simp only [f, neg_add, AddChar.map_add_eq_mul]
      ring
    have htrans : (∫ b : Q, f b ∂μ) = (∫ b : Q, f b ∂μ) * f b₀ := by
      calc
        ∫ b : Q, f b ∂μ = ∫ b : Q, f (b + b₀) ∂μ :=
          (MeasureTheory.integral_add_right_eq_self f b₀).symm
        _ = ∫ b : Q, f b * f b₀ ∂μ := by simp only [hmul_f]
        _ = (∫ b : Q, f b ∂μ) * f b₀ := MeasureTheory.integral_mul_const (f b₀) f
    have hdiff : (∫ b : Q, f b ∂μ) * (1 - f b₀) = 0 := by linear_combination htrans
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (Ne.symm hb₀))

/-- Archimedean interval character orthogonality $\int_0^1 e^{2 \pi i k t} \, dt = \delta_{k, 0}$
for integer frequencies $k \in \mathbb{Z}$. -/
theorem torus_exp_orthog (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑t)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · let c : ℂ := 2 * ↑Real.pi * Complex.I * ↑k
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    change (∫ t in (0 : ℝ)..1, Complex.exp (c * ↑t)) = 0
    rw [integral_exp_mul_complex hc]
    have hc1 : c * ↑(1 : ℝ) = ↑k * (2 * ↑Real.pi * Complex.I) := by
      dsimp only [c]
      push_cast
      ring
    rw [hc1, Complex.exp_int_mul_two_pi_mul_I k]
    simp

/-- Global/lattice theta series evaluated on Siegel unipotent translations $n(B)$ over a finite
configuration slice $S \subset M_{m \times r}(\mathbb{C})$. -/
noncomputable def thetaSeries {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ)
    (B : Matrix (Fin r) (Fin r) ℂ) : ℂ := ∑ X ∈ S, weilUnip H B Φ X

/-- Normalized Haar Siegel unipotent integral $\int_{[N_r]} \theta_\Phi(n(b)) \psi_T(-b)\, d\mu(b)$
over a compact abelian quotient $(Q, \mu)$. -/
noncomputable def haarThetaInt {m r : ℕ} {Q : Type*} [AddCommGroup Q] [MeasurableSpace Q]
    (μ : MeasureTheory.Measure Q) (χ : Matrix (Fin r) (Fin r) ℂ → AddChar Q ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Matrix (Fin m) (Fin r) ℂ))
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) (T : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∫ b : Q, (∑ X ∈ S, χ (momentMap H X) b * Φ X) * χ T (-b) ∂μ

/-- Orbital fiber Fourier coefficient $\theta_{\Phi, T} = \sum_{X \in S, \, M_H(X) = T} \Phi(X)$. -/
noncomputable def thetaCoeff {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ)
    (T : Matrix (Fin r) (Fin r) ℂ) : ℂ := ∑ X ∈ S with momentMap H X = T, Φ X

/-- Character orthogonality on a compact abelian unipotent quotient $(Q, \mu)$ identifies the Haar
Siegel Fourier integral `haarThetaInt` with the exact moment-fiber sum `thetaCoeff`. -/
theorem haarThetaInt_eq_coeff {m r : ℕ} {Q : Type*} [AddCommGroup Q] [MeasurableSpace Q]
    [MeasurableAdd Q] (μ : MeasureTheory.Measure Q) [μ.IsAddRightInvariant]
    [MeasureTheory.IsProbabilityMeasure μ]
    {χ : Matrix (Fin r) (Fin r) ℂ → AddChar Q ℂ} (hχ : Function.Injective χ)
    (H : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Matrix (Fin m) (Fin r) ℂ))
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hint : ∀ X ∈ S, MeasureTheory.Integrable (fun b : Q ↦ χ (momentMap H X) b * χ T (-b)) μ) :
    haarThetaInt μ χ H S Φ T = thetaCoeff H S Φ T := by
  classical
  unfold haarThetaInt thetaCoeff
  have hfun : (fun b : Q ↦ (∑ X ∈ S, χ (momentMap H X) b * Φ X) * χ T (-b)) =
      fun b : Q ↦ ∑ X ∈ S, Φ X * (χ (momentMap H X) b * χ T (-b)) := funext fun b ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ ↦ by ring
  have hsum := (integral_sum_finset μ S
    (fun X b ↦ Φ X * (χ (momentMap H X) b * χ T (-b)))
    (fun X hX ↦ (hint X hX).const_mul (Φ X))).2
  rw [hfun, hsum]
  have hterm : ∀ X ∈ S,
      (∫ b : Q, Φ X * (χ (momentMap H X) b * χ T (-b)) ∂μ) =
        if momentMap H X = T then Φ X else 0 := fun X _ ↦ by
    rw [MeasureTheory.integral_const_mul, haar_char_orthog μ (χ (momentMap H X)) (χ T)]
    by_cases hM : momentMap H X = T
    · simp [hM]
    · have hne : χ (momentMap H X) ≠ χ T := fun hc ↦ hM (hχ hc)
      simp [hM, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Exact Siegel Fourier expansion $\theta_\Phi(n(B)) = \sum_{T \in M_H(S)} \theta_{\Phi, T} \,
\psi_T(B)$. -/
theorem thetaSeries_fourier_sum {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ)
    (B : Matrix (Fin r) (Fin r) ℂ) :
    thetaSeries H S Φ B = ∑ T ∈ S.image (momentMap H), thetaCoeff H S Φ T * traceChar T B := by
  unfold thetaSeries thetaCoeff weilUnip
  rw [← Finset.sum_fiberwise_of_maps_to (fun X hX ↦ Finset.mem_image_of_mem (momentMap H) hX)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun X hX ↦ by rw [(Finset.mem_filter.mp hX).2, mul_comm]

/-- If $T$ does not lie in the moment-map image of $H$, then $\theta_{\Phi, T} = 0$ identically. -/
theorem coeff_zero_of_not_image {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : ¬ IsMomentImage H T)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    thetaCoeff H S Φ T = 0 :=
  Finset.sum_eq_zero fun X hX ↦ False.elim (hT ⟨X, (Finset.mem_filter.mp hX).2⟩)

/-- **Howe--Rallis Positive-Cone Vanishing Theorem**: for positive-semidefinite (in particular,
positive-definite) $H$, the Siegel Fourier coefficient $\theta_{\Phi, T}$ vanishes identically
whenever $T \notin \mathrm{IsHermCone}(m)$. -/
theorem coeff_zero_outside_cone {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : ¬ IsHermCone m T)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) :
    thetaCoeff H S Φ T = 0 :=
  coeff_zero_of_not_image (fun himg ↦ hT (isHermCone_of_image hH himg)) S Φ

/-- Compact-quotient Haar integral form of Howe--Rallis vanishing: the Siegel unipotent integral
$\int_{[N_r]} \theta_\Phi(n(b)) \psi_T(-b)\, d\mu(b)$ vanishes identically outside
`IsHermCone m`. -/
theorem haarInt_zero_outside_cone {m r : ℕ} {Q : Type*} [AddCommGroup Q] [MeasurableSpace Q]
    [MeasurableAdd Q] (μ : MeasureTheory.Measure Q) [μ.IsAddRightInvariant]
    [MeasureTheory.IsProbabilityMeasure μ]
    {χ : Matrix (Fin r) (Fin r) ℂ → AddChar Q ℂ} (hχ : Function.Injective χ)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : ¬ IsHermCone m T)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ)
    (hint : ∀ X ∈ S, MeasureTheory.Integrable (fun b : Q ↦ χ (momentMap H X) b * χ T (-b)) μ) :
    haarThetaInt μ χ H S Φ T = 0 := by
  rw [haarThetaInt_eq_coeff μ hχ H S Φ T hint]
  exact coeff_zero_outside_cone hH hT S Φ

/-- Contrapositive support theorem (Howe, Rallis, Li): every nonvanishing Siegel Fourier mode $T$
of a positive-semidefinite Hermitian theta series is Hermitian ($T^{\mathrm{H}} = T$),
positive-semidefinite ($\forall w, 0 \le \mathrm{re}(w^* T w)$), and satisfies
$\mathrm{rank}(T) \le \min(m, r)$. -/
theorem howe_rallis_cone_support {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    {S : Finset (Matrix (Fin m) (Fin r) ℂ)} {Φ : Matrix (Fin m) (Fin r) ℂ → ℂ}
    {T : Matrix (Fin r) (Fin r) ℂ} (hnonzero : thetaCoeff H S Φ T ≠ 0) :
    T.IsHermitian ∧ (∀ w : Fin r → ℂ, 0 ≤ (star w ⬝ᵥ T.mulVec w).re) ∧ T.rank ≤ min m r := by
  have hcone : IsHermCone m T := by
    by_contra hnot
    exact hnonzero (coeff_zero_outside_cone hH hnot S Φ)
  exact ⟨hcone.1.isHermitian, hcone.1.re_dotProduct_nonneg, hcone.2⟩

/-- Invariance of $\theta_{\Phi, T}$ under an $H$-isometry $u$ preserving $S$. -/
theorem coeff_isometry_inv {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    {u : (Matrix (Fin m) (Fin m) ℂ)ˣ} (hu : u.valᴴ * H * u.val = H)
    {S : Finset (Matrix (Fin m) (Fin r) ℂ)}
    (hS : ∀ X : Matrix (Fin m) (Fin r) ℂ, u.val * X ∈ S ↔ X ∈ S)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) (T : Matrix (Fin r) (Fin r) ℂ) :
    thetaCoeff H S (fun X ↦ Φ (u.val * X)) T = thetaCoeff H S Φ T := by
  unfold thetaCoeff
  let e : Matrix (Fin m) (Fin r) ℂ ≃ Matrix (Fin m) (Fin r) ℂ :=
    { toFun := fun X ↦ u.val * X
      invFun := fun Y ↦ u⁻¹.val * Y
      left_inv := fun X ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      right_inv := fun Y ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] }
  refine Finset.sum_equiv e (fun X ↦ ?_) (fun _ _ ↦ rfl)
  simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, hS X, momentMap_isometry hu X]

/-- Siegel Levi covariance of $\theta_{\Phi, T}$ under $T \mapsto a^{\mathrm{H}} T a$ for
$a \in \mathrm{GL}_r(\mathbb{C})$. -/
theorem coeff_weilLevi_eq {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (a : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Φ : Matrix (Fin m) (Fin r) ℂ → ℂ) (T : Matrix (Fin r) (Fin r) ℂ) :
    thetaCoeff H (S.image fun X ↦ X * a.val) (weilLevi a⁻¹ Φ) (a.valᴴ * T * a.val) =
      (‖a⁻¹.val.det‖ ^ m : ℝ) • thetaCoeff H S Φ T := by
  classical
  unfold thetaCoeff
  have hinj : Function.Injective (fun X : Matrix (Fin m) (Fin r) ℂ ↦ X * a.val) := by
    intro X₁ X₂ hEq
    dsimp only at hEq
    calc
      X₁ = X₁ * a.val * a⁻¹.val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = X₂ * a.val * a⁻¹.val := by rw [hEq]
      _ = X₂ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hcong : ∀ M : Matrix (Fin r) (Fin r) ℂ, a.valᴴ * M * a.val = a.valᴴ * T * a.val ↔ M = T :=
    fun M ↦ ⟨fun hEq ↦ by
      calc
        M = (a⁻¹.val)ᴴ * (a.valᴴ * M * a.val) * a⁻¹.val := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Units.mul_inv,
            Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv,
            Matrix.mul_one]
        _ = (a⁻¹.val)ᴴ * (a.valᴴ * T * a.val) * a⁻¹.val := by rw [hEq]
        _ = T := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Units.mul_inv,
            Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv,
            Matrix.mul_one], fun h ↦ h ▸ rfl⟩
  have hfilter :
      ({Y ∈ S.image (fun X ↦ X * a.val) | momentMap H Y = a.valᴴ * T * a.val}) =
        ({X ∈ S | momentMap H X = T}).image (fun X ↦ X * a.val) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨X, hX, hXY⟩, hMY⟩ ↦
      ⟨X, ⟨hX, (hcong _).mp (by rw [← momentMap_mul_right, hXY, hMY])⟩, hXY⟩,
      fun ⟨X, ⟨hX, hMX⟩, hXY⟩ ↦ ⟨⟨X, hX, hXY⟩, by rw [← hXY, momentMap_mul_right, hMX]⟩⟩
  rw [hfilter, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.smul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  simp only [weilLevi, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

end FourierSupport

/-! ### 6. Archimedean Gaussian Positivity and Diagonal Rank-`k` Modes -/

section ArchimedeanGaussian

/-- Canonical archimedean Gaussian $\Phi_H(X) = \exp(-\pi \, \mathrm{re}(\mathrm{tr}(X^{\mathrm{H}}
H X)))$ on $M_{m \times r}(\mathbb{C})$. -/
noncomputable def archGaussian {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin r) ℂ) : ℝ := Real.exp (-Real.pi * ((momentMap H X).trace).re)

@[scoped simp]
theorem archGaussian_zero {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    archGaussian H (0 : Matrix (Fin m) (Fin r) ℂ) = 1 := by simp [archGaussian]
/-- Strict positivity $\Phi_H(X) > 0$ for all $X \in M_{m \times r}(\mathbb{C})$. -/
theorem archGaussian_pos {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin r) ℂ) : 0 < archGaussian H X :=
  Real.exp_pos (-Real.pi * ((momentMap H X).trace).re)
/-- Strict decay $\Phi_H(X) < 1$ at every nonzero $X \ne 0$ when $H$ is positive-definite. -/
theorem archGaussian_lt_one {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    {X : Matrix (Fin m) (Fin r) ℂ} (hX : X ≠ 0) : archGaussian H X < 1 := by
  refine Real.exp_lt_one_iff.mpr ?_
  have hex : ∃ i j, X i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX (Matrix.ext hall)
  rcases hex with ⟨i₀, j₀, hij₀⟩
  have hdiag : ∀ j : Fin r,
      momentMap H X j j = star (fun i ↦ X i j) ⬝ᵥ H.mulVec (fun i ↦ X i j) := fun j ↦ by
    let ej : Fin r → ℂ := Pi.single j 1
    have h1 : star ej ⬝ᵥ (momentMap H X).mulVec ej = momentMap H X j j := by
      simp [ej, Matrix.mulVec_single]
    have h2 : X.mulVec ej = fun i ↦ X i j := funext fun i ↦ by simp [ej, Matrix.mulVec_single]
    rw [← h1, quad_momentMap, h2]
  have htr_re : ((momentMap H X).trace).re =
      ∑ j : Fin r, (star (fun i ↦ X i j) ⬝ᵥ H.mulVec (fun i ↦ X i j)).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag, hdiag j]
  have hpos_tr : 0 < ((momentMap H X).trace).re := by
    rw [htr_re]
    exact Finset.sum_pos'
      (fun j _ ↦ hH.posSemidef.re_dotProduct_nonneg (fun i ↦ X i j))
      ⟨j₀, Finset.mem_univ j₀, hH.re_dotProduct_pos (fun hc ↦ hij₀ (congr_fun hc i₀))⟩
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hpos_tr

/-- Invariance of $\Phi_H$ under $H$-isometries $X \mapsto u X$. -/
theorem archGaussian_isometry {m r : ℕ} {H u : Matrix (Fin m) (Fin m) ℂ}
    (hu : uᴴ * H * u = H) (X : Matrix (Fin m) (Fin r) ℂ) :
    archGaussian H (u * X) = archGaussian H X := by
  simp only [archGaussian, momentMap_isometry hu X]

/-- For positive-definite $H$ and any slice $S \ni 0$, the constant-term ($T = 0$) Siegel Fourier
coefficient of $\Phi_H$ equals $1$. -/
theorem gauss_coeff_zero_eq_one {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    {S : Finset (Matrix (Fin m) (Fin r) ℂ)} (h0 : (0 : Matrix (Fin m) (Fin r) ℂ) ∈ S) :
    thetaCoeff H S (fun X ↦ (archGaussian H X : ℂ)) 0 = 1 := by
  classical
  unfold thetaCoeff
  have hfilter : ({X ∈ S | momentMap H X = 0}) = {0} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_singleton, momentMap_eq_zero_iff hH X]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ h0, h⟩⟩
  rw [hfilter]
  simp

/-- Truncated coordinate frame $E_{m, r, k} \in M_{m \times r}(\mathbb{C})$ placing $1$ on the
first $k$ diagonal entries. -/
def rankFrame (m r k : ℕ) : Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < k then 1 else 0

/-- Diagonal $r \times r$ matrix retaining the first $k$ diagonal weights of $d : \mathrm{Fin}\, m
\to \mathbb{C}$. -/
def diagMode (m r k : ℕ) (d : Fin m → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal fun j ↦ if h : j.val < k ∧ j.val < m then d ⟨j.val, h.2⟩ else 0

/-- Evaluating the moment map of $\mathrm{diag}(d)$ at `rankFrame m r k` for $k \le \min(m, r)$
produces the diagonal rank-$k$ mode `diagMode m r k d`. -/
theorem momentMap_rankFrame {m r k : ℕ} (hk : k ≤ min m r) (d : Fin m → ℂ) :
    momentMap (Matrix.diagonal d) (rankFrame m r k) = diagMode m r k d := by
  have hkm : k ≤ m := le_trans hk (Nat.min_le_left m r)
  ext j₁ j₂
  simp only [momentMap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    rankFrame, diagMode, Matrix.of_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    by_cases hlt : j₁.val < k
    · have hjm : j₁.val < m := lt_of_lt_of_le hlt hkm
      let i₀ : Fin m := ⟨j₁.val, hjm⟩
      simp only [hlt, hjm, and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp [i₀, hlt]
        · exact fun _ _ hx ↦ by simp [hx]
        · exact fun hi ↦ False.elim (hi (Finset.mem_univ i₀))
      · exact fun b _ hb ↦ by
          have hbj : b.val ≠ j₁.val := fun heq ↦ hb (Fin.ext heq)
          simp [hbj]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i₀))
    · simp only [hlt, false_and, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbj : b.val = j₁.val
      · simp [hbj, hlt]
      · simp [hbj]
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb2 : b.val = j₂.val
    · refine mul_eq_zero_of_left ?_ _
      have hjv : j₂.val ≠ j₁.val := fun heq ↦ hj (Fin.ext heq.symm)
      have hb1 : b.val ≠ j₁.val := fun h1 ↦ hjv (hb2.symm.trans h1)
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxb : x = b
      · subst hxb
        simp [hb1]
      · simp [hxb]
    · refine mul_eq_zero_of_right _ ?_
      simp [hb2]

/-- When all $d_i \ne 0$ and $k \le \min(m, r)$, `diagMode m r k d` has exact matrix rank $k$. -/
theorem rank_diagMode_eq {m r k : ℕ} (hk : k ≤ min m r) {d : Fin m → ℂ}
    (hd : ∀ i : Fin m, d i ≠ 0) : (diagMode m r k d).rank = k := by
  classical
  have hkm : k ≤ m := le_trans hk (Nat.min_le_left m r)
  have hkr : k ≤ r := le_trans hk (Nat.min_le_right m r)
  unfold diagMode
  rw [Matrix.rank_diagonal]
  let e : { j : Fin r // (if h : j.val < k ∧ j.val < m then d ⟨j.val, h.2⟩ else 0) ≠ 0 } ≃
      Fin k :=
    { toFun := fun x ↦ ⟨x.1.val, by
        by_contra hnk
        exact x.2 (by simp [hnk])⟩
      invFun := fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hkr⟩, by
        have him : i.val < m := lt_of_lt_of_le i.isLt hkm
        simp [i.isLt, him, hd ⟨i.val, him⟩]⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  simpa using Fintype.card_congr e

/-- Every positive diagonal mode `diagMode m r k` with $k \le \min(m, r)$ belongs to
`IsHermCone m`. -/
theorem isHermCone_diagMode {m r k : ℕ} (hk : k ≤ min m r) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 < w i) : IsHermCone m (diagMode m r k fun i ↦ (w i : ℂ)) := by
  have hpos : (Matrix.diagonal fun i : Fin m ↦ (w i : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Complex.zero_lt_real.mpr (hw i)
  rw [← momentMap_rankFrame hk (fun i ↦ (w i : ℂ))]
  exact isHermCone_momentMap hpos.posSemidef (rankFrame m r k)

/-- Cone membership and strict positivity of the Gaussian Siegel Fourier coefficient at every
diagonal rank-$k$ mode ($k \le \min(m, r)$) when `rankFrame m r k ∈ S` and $H = \mathrm{diag}(w)$
is positive. -/
theorem gauss_coeff_diagMode_pos {m r k : ℕ} (hk : k ≤ min m r) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 < w i) {S : Finset (Matrix (Fin m) (Fin r) ℂ)}
    (hmem : rankFrame m r k ∈ S) :
    IsHermCone m (diagMode m r k fun i ↦ (w i : ℂ)) ∧
      0 < (thetaCoeff (Matrix.diagonal fun i ↦ (w i : ℂ)) S
        (fun X ↦ (archGaussian (Matrix.diagonal fun i ↦ (w i : ℂ)) X : ℂ))
        (diagMode m r k fun i ↦ (w i : ℂ))).re := by
  classical
  refine ⟨isHermCone_diagMode hk hw, ?_⟩
  unfold thetaCoeff
  rw [Complex.re_sum]
  refine Finset.sum_pos (fun X _ ↦ ?_) ⟨rankFrame m r k,
    Finset.mem_filter.mpr ⟨hmem, momentMap_rankFrame hk (fun i ↦ (w i : ℂ))⟩⟩
  simp only [Complex.ofReal_re]
  exact archGaussian_pos (Matrix.diagonal fun i ↦ (w i : ℂ)) X

end ArchimedeanGaussian

/-! ### 7. Dual-Pair Structures, Packets, and Ground Realizations -/

section GroundRealizations

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Concrete Hermitian dual-pair configuration bundling Hermitian space dimension `dimV`, Siegel
genus `genus`, ambient Gram matrix `gram`, and a reference configuration `frame`. -/
structure HermitianPair where
  /-- Complex dimension $m$ of the Hermitian space $(V, h)$. -/
  dimV : ℕ
  /-- Siegel genus $r$ of the split unitary group $\mathrm{U}(r, r)$. -/
  genus : ℕ
  /-- Ambient $m \times m$ complex Gram matrix. -/
  gram : Matrix (Fin dimV) (Fin dimV) ℂ
  /-- Reference $m \times r$ configuration matrix. -/
  frame : Matrix (Fin dimV) (Fin genus) ℂ

/-- Admissibility predicate for a positive-definite `HermitianPair` ($m, r \ge 2$). -/
def IsDefinitePair (P : HermitianPair) : Prop :=
  2 ≤ P.dimV ∧ 2 ≤ P.genus ∧ P.gram.PosDef ∧ P.frame ≠ 0

/-- Concrete Siegel theta packet bundling a `HermitianPair`, a finite configuration slice, and a
complex oscillator test function. -/
structure SiegelPacket where
  /-- Underlying Hermitian dual-pair configuration. -/
  pair : HermitianPair
  /-- Finite rational/lattice configuration slice in $M_{m \times r}(\mathbb{C})$. -/
  slice : Finset (Matrix (Fin pair.dimV) (Fin pair.genus) ℂ)
  /-- Complex oscillator test vector on $M_{m \times r}(\mathbb{C})$. -/
  schwartz : Matrix (Fin pair.dimV) (Fin pair.genus) ℂ → ℂ

/-- Admissibility predicate for a Siegel theta packet whose slice contains `pair.frame` with
nonvanishing test-vector weight. -/
def IsAdmissiblePacket (K : SiegelPacket) : Prop :=
  IsDefinitePair K.pair ∧ K.pair.frame ∈ K.slice ∧ K.schwartz K.pair.frame ≠ 0

/-- Siegel Fourier coefficient attached to a `SiegelPacket` at spectral index $T$. -/
noncomputable def packetCoeff (K : SiegelPacket)
    (T : Matrix (Fin K.pair.genus) (Fin K.pair.genus) ℂ) : ℂ :=
  thetaCoeff K.pair.gram K.slice K.schwartz T

/-- Every admissible `SiegelPacket` has identically vanishing Fourier coefficients outside
`IsHermCone K.pair.dimV`. -/
theorem packetCoeff_zero_outside {K : SiegelPacket} (hK : IsAdmissiblePacket K)
    {T : Matrix (Fin K.pair.genus) (Fin K.pair.genus) ℂ}
    (hT : ¬ IsHermCone K.pair.dimV T) : packetCoeff K T = 0 :=
  coeff_zero_outside_cone hK.1.2.2.1.posSemidef hT K.slice K.schwartz

/-- Anisotropic positive-definite $2 \times 2$ diagonal Gram matrix $\mathrm{diag}(2, 5)$. -/
def gram2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 5]

/-- Full-row-rank $2 \times 3$ complex configuration matrix with imaginary off-diagonal entry. -/
def frame23 : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 1 then Complex.I else 0
    else if j = 1 then 2 else if j = 2 then 3 else 0

/-- Ground producer 1 for `HermitianPair` at $(m, r) = (2, 3)$ with anisotropic Gram `gram2`. -/
def anisoPair23 : HermitianPair where
  dimV := 2
  genus := 3
  gram := gram2
  frame := frame23

/-- Off-diagonal positive-definite $3 \times 3$ complex Hermitian Gram matrix
$\begin{pmatrix} 1 & i & 0 \\ -i & 5 & 2 \\ 0 & 2 & 10 \end{pmatrix}$. -/
def gram3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 1 then Complex.I else 0
    else if i = 1 then if j = 0 then -Complex.I else if j = 1 then 5 else 2
    else if j = 0 then 0 else if j = 1 then 2 else 10

private def chol3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 1 then Complex.I else 0
    else if i = 1 then if j = 1 then 2 else if j = 2 then 1 else 0
    else if j = 2 then 3 else 0

private noncomputable def chol3Inv : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 1 then -(Complex.I / 2) else Complex.I / 6
    else if i = 1 then if j = 1 then (2 : ℂ)⁻¹ else if j = 2 then -((6 : ℂ)⁻¹) else 0
    else if j = 2 then (3 : ℂ)⁻¹ else 0

/-- Full-row-rank $3 \times 4$ complex configuration matrix. -/
def frame34 : Matrix (Fin 3) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 2 then 2 else 0
    else if i = 1 then if j = 1 then 1 else if j = 3 then -Complex.I else 0
    else if j = 2 then 1 else if j = 3 then 2 else 0

/-- Ground producer 2 for `HermitianPair` at $(m, r) = (3, 4)$ with off-diagonal `gram3`. -/
def hermPair34 : HermitianPair where
  dimV := 3
  genus := 4
  gram := gram3
  frame := frame34

/-- Ground producer 1 for `SiegelPacket` at $(m, r) = (2, 3)$ weighted by `archGaussian gram2`. -/
noncomputable def gaussPacket23 : SiegelPacket :=
  { pair := anisoPair23
    slice := (Finset.cons 0 {frame23} (fun h ↦ by
      simpa [frame23] using congr_fun (congr_fun (Finset.mem_singleton.mp h) 0) 0) :
      Finset (Matrix (Fin 2) (Fin 3) ℂ))
    schwartz := fun X ↦ (archGaussian gram2 X : ℂ) }

/-- Ground producer 2 for `SiegelPacket` at $(m, r) = (3, 4)$ weighted by `archGaussian gram3`. -/
noncomputable def gaussPacket34 : SiegelPacket :=
  { pair := hermPair34
    slice := (Finset.cons 0 {frame34} (fun h ↦ by
      simpa [frame34] using congr_fun (congr_fun (Finset.mem_singleton.mp h) 0) 0) :
      Finset (Matrix (Fin 3) (Fin 4) ℂ))
    schwartz := fun X ↦ (archGaussian gram3 X : ℂ) }

/-- Order-$2$ diagonal reflection homomorphism $\mathbb{Z}^\times \to \mathrm{GL}_2(\mathbb{C})$
preserving `gram2`. -/
def signFlipHom2 : ℤˣ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  toFun u :=
    { val := Matrix.diagonal ![1, (u.val : ℂ)]
      inv := Matrix.diagonal ![1, (u⁻¹.val : ℂ)]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        exact mat2_ext (by simp) (by simp) (by simp) (by simp [← Int.cast_mul])
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        exact mat2_ext (by simp) (by simp) (by simp) (by simp [← Int.cast_mul]) }
  map_one' := by
    exact Units.ext (mat2_ext (by simp) (by simp) (by simp) (by simp))
  map_mul' x y := by
    apply Units.ext
    change Matrix.diagonal ![1, (↑(x * y).val : ℂ)] =
      Matrix.diagonal ![1, (x.val : ℂ)] * Matrix.diagonal ![1, (y.val : ℂ)]
    rw [Matrix.diagonal_mul_diagonal]
    exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- Positive-definiteness of `gram2 = diag(2, 5)`. -/
theorem gram2_posDef : gram2.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · exact Complex.lt_def.mpr ⟨by norm_num, by norm_num⟩
  · exact Complex.lt_def.mpr ⟨by norm_num, by norm_num⟩

private lemma fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma gram3_eq_chol3 : gram3 = chol3ᴴ * chol3 := by
  refine Matrix.ext (fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_))
  · norm_num [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [gram3, chol3, Matrix.mul_apply]
  · norm_num [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three, Complex.I_mul_I, map_ofNat]
  · norm_num [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
  · norm_num [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [gram3, chol3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]

private lemma chol3_mul_inv : chol3 * chol3Inv = 1 := by
  refine Matrix.ext (fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_))
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [chol3, chol3Inv, Matrix.mul_apply, Fin.sum_univ_three]

/-- Positive-definiteness of the off-diagonal $3 \times 3$ Hermitian Gram matrix `gram3`. -/
theorem gram3_posDef : gram3.PosDef := by
  have hfac : gram3 = chol3ᴴ * 1 * chol3 := by rw [Matrix.mul_one, gram3_eq_chol3]
  rw [hfac]
  refine Matrix.PosDef.one.conjTranspose_mul_mul_same fun v w hvw ↦ ?_
  have hinj : ∀ u : Fin 3 → ℂ, chol3.mulVec u = 0 → u = 0 := fun u hu ↦ by
    have h2 : chol3.mulVec u 2 = 0 := congr_fun hu 2
    have h1 : chol3.mulVec u 1 = 0 := congr_fun hu 1
    have h0 : chol3.mulVec u 0 = 0 := congr_fun hu 0
    simp only [chol3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    have hu1 : u 1 = 0 := by linear_combination (h1 - h2) / 2
    have hu0 : u 0 = 0 := by linear_combination h0 - Complex.I * hu1
    ext k
    fin_cases k
    · exact hu0
    · exact hu1
    · exact h2
  exact sub_eq_zero.mp (hinj (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self]))

/-- Verification of nonzero imaginary and real off-diagonal entries of `gram3`. -/
theorem gram3_offDiag_ne_zero : gram3 0 1 = Complex.I ∧ gram3 1 2 = 2 := by simp [gram3]

/-- `anisoPair23` satisfies `IsDefinitePair`. -/
theorem isDefinitePair_aniso23 : IsDefinitePair anisoPair23 := by
  refine ⟨by decide, by decide, gram2_posDef, fun hzero ↦ ?_⟩
  dsimp only [anisoPair23] at hzero
  have h00 : frame23 0 0 = 0 := congr_fun (congr_fun hzero 0) 0
  simp [frame23] at h00

/-- `hermPair34` satisfies `IsDefinitePair`. -/
theorem isDefinitePair_herm34 : IsDefinitePair hermPair34 := by
  refine ⟨by decide, by decide, gram3_posDef, fun hzero ↦ ?_⟩
  dsimp only [hermPair34] at hzero
  have h00 : frame34 0 0 = 0 := congr_fun (congr_fun hzero 0) 0
  simp [frame34] at h00

/-- Pairwise distinctness of the space dimensions and Siegel genera of `anisoPair23` and
`hermPair34`. -/
theorem pair_dims_distinct :
    anisoPair23.dimV ≠ hermPair34.dimV ∧ anisoPair23.genus ≠ hermPair34.genus := by decide
/-- Ground verification of `IsHermCone` on `anisoPair23`. -/
theorem isHermCone_aniso23 : IsHermCone anisoPair23.dimV (momentMap gram2 frame23) :=
  isHermCone_momentMap gram2_posDef.posSemidef frame23
/-- Ground verification of `IsMomentImage` on `gram2` and `frame23`. -/
theorem isMomentImage_aniso23 : IsMomentImage gram2 (momentMap gram2 frame23) := ⟨frame23, rfl⟩
/-- Ground verification of `IsFormIsometry` for `signFlipHom2` on `gram2`. -/
theorem isFormIsometry_sign2 : IsFormIsometry ℤˣ gram2 signFlipHom2 := by
  intro g
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · exact mat2_ext (by simp [signFlipHom2, gram2]) (by simp [signFlipHom2, gram2])
      (by simp [signFlipHom2, gram2]) (by simp [signFlipHom2, gram2])

/-- `gaussPacket23` satisfies `IsAdmissiblePacket`. -/
theorem isAdmissible_gauss23 : IsAdmissiblePacket gaussPacket23 := by
  refine ⟨isDefinitePair_aniso23, ?_, ?_⟩
  · dsimp only [gaussPacket23, anisoPair23]
    exact Finset.mem_cons_of_mem (Finset.mem_singleton_self frame23)
  · simp only [gaussPacket23, anisoPair23]
    exact Complex.ofReal_ne_zero.mpr (archGaussian_pos gram2 frame23).ne'
/-- `gaussPacket34` satisfies `IsAdmissiblePacket`. -/
theorem isAdmissible_gauss34 : IsAdmissiblePacket gaussPacket34 := by
  refine ⟨isDefinitePair_herm34, ?_, ?_⟩
  · dsimp only [gaussPacket34, hermPair34]
    exact Finset.mem_cons_of_mem (Finset.mem_singleton_self frame34)
  · simp only [gaussPacket34, hermPair34]
    exact Complex.ofReal_ne_zero.mpr (archGaussian_pos gram3 frame34).ne'
/-- Constant-term Fourier coefficient evaluation `packetCoeff gaussPacket23 0 = 1`. -/
theorem gauss23_coeff_zero : packetCoeff gaussPacket23 0 = 1 := by
  refine gauss_coeff_zero_eq_one gram2_posDef ?_
  dsimp only [gaussPacket23]
  exact Finset.mem_cons_self _ _
/-- Constant-term Fourier coefficient evaluation `packetCoeff gaussPacket34 0 = 1`. -/
theorem gauss34_coeff_zero : packetCoeff gaussPacket34 0 = 1 := by
  refine gauss_coeff_zero_eq_one gram3_posDef ?_
  dsimp only [gaussPacket34]
  exact Finset.mem_cons_self _ _

/-- Strict positivity of `packetCoeff gaussPacket23` at `momentMap gram2 frame23`. -/
theorem gauss23_frame_pos : 0 < (packetCoeff gaussPacket23 (momentMap gram2 frame23)).re := by
  classical
  unfold packetCoeff gaussPacket23 thetaCoeff
  dsimp only [anisoPair23]
  rw [Complex.re_sum]
  refine Finset.sum_pos (fun X _ ↦ ?_) ⟨frame23, by simp⟩
  simp only [Complex.ofReal_re]
  exact archGaussian_pos gram2 X

/-- Strict positivity of `packetCoeff gaussPacket34` at `momentMap gram3 frame34`. -/
theorem gauss34_frame_pos : 0 < (packetCoeff gaussPacket34 (momentMap gram3 frame34)).re := by
  classical
  unfold packetCoeff gaussPacket34 thetaCoeff
  dsimp only [hermPair34]
  rw [Complex.re_sum]
  refine Finset.sum_pos (fun X _ ↦ ?_) ⟨frame34, by simp⟩
  simp only [Complex.ofReal_re]
  exact archGaussian_pos gram3 X

end GroundRealizations

/-! ### 8. Sharpness Counterexamples for Positivity, Rank, Hermiticity, and Ambient Signature -/

section SharpnessCounterexamples

/-- Indefinite signature-$(1, 1)$ Hermitian $2 \times 2$ diagonal matrix $\mathrm{diag}(1, -1)$. -/
def indefDiag2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- `indefDiag2` is Hermitian and has full matrix rank $2$. -/
theorem indefDiag2_isHerm_rank : indefDiag2.IsHermitian ∧ indefDiag2.rank = 2 := by
  classical
  refine ⟨mat2_ext (by simp [indefDiag2]) (by simp [indefDiag2])
    (by simp [indefDiag2]) (by simp [indefDiag2]), ?_⟩
  rw [indefDiag2, Matrix.rank_diagonal]
  let e : { i : Fin 2 // (![1, -1] : Fin 2 → ℂ) i ≠ 0 } ≃ Fin 2 :=
    { toFun := fun x ↦ x.1
      invFun := fun i ↦ ⟨i, by
        fin_cases i
        · norm_num
        · norm_num⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr e

/-- Sharpness (a): `indefDiag2` is not positive-semidefinite because $e_1^* \, \mathrm{diag}(1, -1)
\, e_1 = -1 < 0$. -/
theorem not_posSemidef_indef2 : ¬ indefDiag2.PosSemidef := by
  intro hpsd
  have hre := hpsd.re_dotProduct_nonneg (![0, 1] : Fin 2 → ℂ)
  norm_num [indefDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hre

/-- Sharpness (a): `indefDiag2` never belongs to `IsHermCone m` for any space dimension $m$. -/
theorem not_cone_indef2_all (m : ℕ) : ¬ IsHermCone m indefDiag2 :=
  fun h ↦ not_posSemidef_indef2 h.1

/-- Sharpness (a): for every positive-semidefinite $H \in M_{m \times m}(\mathbb{C})$ of any rank
$m$, `indefDiag2` lies outside `IsMomentImage H` and forces $\theta_{\Phi, \mathrm{diag}(1,-1)}
= 0$. -/
theorem coeff_indef2_eq_zero {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef)
    (S : Finset (Matrix (Fin m) (Fin 2) ℂ)) (Φ : Matrix (Fin m) (Fin 2) ℂ → ℂ) :
    ¬ IsMomentImage H indefDiag2 ∧ thetaCoeff H S Φ indefDiag2 = 0 :=
  ⟨fun himg ↦ not_cone_indef2_all m (isHermCone_of_image hH himg),
    coeff_zero_outside_cone hH (not_cone_indef2_all m) S Φ⟩

/-- Sharpness (b): the rank-$3$ positive-definite matrix $I_3$ does not lie in `IsHermCone 2`. -/
theorem not_cone_id3_dim2 : ¬ IsHermCone 2 (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  intro h
  have hrk := h.2
  rw [Matrix.rank_one, Fintype.card_fin] at hrk
  omega

/-- Sharpness (b): no $2 \times 2$ matrix $H$ can realize $I_3$ as a moment-map output
$X^{\mathrm{H}} H X$, forcing $\theta_{\Phi, I_3} = 0$ identically. -/
theorem coeff_id3_dim2_zero (H : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Matrix (Fin 2) (Fin 3) ℂ)) (Φ : Matrix (Fin 2) (Fin 3) ℂ → ℂ) :
    ¬ IsMomentImage H (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      thetaCoeff H S Φ (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
  have hnot : ¬ IsMomentImage H (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rintro ⟨X, hX⟩
    have hle := rank_momentMap_le_min H X
    rw [hX, Matrix.rank_one, Fintype.card_fin] at hle
    omega
  exact ⟨hnot, coeff_zero_of_not_image hnot S Φ⟩

/-- Rank-barrier vanishing `packetCoeff gaussPacket23 1 = 0` at $T = I_3$ ($3 > \min(2, 3)$). -/
theorem gauss23_coeff_id3 : packetCoeff gaussPacket23 1 = 0 :=
  packetCoeff_zero_outside isAdmissible_gauss23 not_cone_id3_dim2

/-- Rank-barrier vanishing `packetCoeff gaussPacket34 1 = 0` at $T = I_4$ ($4 > \min(3, 4)$). -/
theorem gauss34_coeff_id4 : packetCoeff gaussPacket34 1 = 0 := by
  refine packetCoeff_zero_outside isAdmissible_gauss34 fun h ↦ ?_
  have hrk : (1 : Matrix (Fin 4) (Fin 4) ℂ).rank ≤ min 3 4 := h.2
  rw [Matrix.rank_one, Fintype.card_fin] at hrk
  omega

/-- Sharpness (b) converse: at $m = 3, r = 3$, $I_3$ belongs to `IsHermCone 3`. -/
theorem isCone_id3_dim3 : IsHermCone 3 (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨Matrix.PosDef.one.posSemidef, ?_⟩
  rw [Matrix.rank_one, Fintype.card_fin]
  omega

/-- Sharpness (b) converse: the off-diagonal $3 \times 3$ positive-definite Gram matrix `gram3`
attains $T = I_3$ in its moment-map image at $X = \mathrm{chol3}^{-1}$. -/
theorem isImage_gram3_id3 : IsMomentImage gram3 (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨chol3Inv, ?_⟩
  rw [momentMap, gram3_eq_chol3]
  calc
    chol3Invᴴ * (chol3ᴴ * chol3) * chol3Inv
        = (chol3 * chol3Inv)ᴴ * (chol3 * chol3Inv) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [chol3_mul_inv, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Sharpness (c): when the ambient Gram matrix $H = \mathrm{diag}(1, -1)$ has indefinite
signature $(1, 1)$, its moment map hits indefinite matrices outside `PosSemidef`. -/
theorem indef_gram_hits_indef :
    IsMomentImage indefDiag2 indefDiag2 ∧
      ¬ (momentMap indefDiag2 (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  refine ⟨⟨1, momentMap_one_right indefDiag2⟩, ?_⟩
  rw [momentMap_one_right]
  exact not_posSemidef_indef2

/-- Indefinite $3 \times 3$ Hermitian Gram matrix $\mathrm{diag}(1, -1, -2)$ of signature
$(1, 2)$. -/
def indefGram12 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, -2]

/-- $3 \times 2$ embedding onto the two negative-definite eigendirections of `indefGram12`. -/
def negEmbed32 : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 2 ∧ j = 1 then 1 else 0

/-- Sharpness (c): an indefinite ambient Hermitian matrix can realize a strictly negative-definite
$2 \times 2$ matrix in its moment-map image. -/
theorem indef12_hits_negDef : (-momentMap indefGram12 negEmbed32).PosDef := by
  have hEq : -momentMap indefGram12 negEmbed32 = Matrix.diagonal ![1, 2] := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · norm_num [momentMap, indefGram12, negEmbed32, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [momentMap, indefGram12, negEmbed32, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [momentMap, indefGram12, negEmbed32, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [momentMap, indefGram12, negEmbed32, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hEq]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · exact Complex.lt_def.mpr ⟨by norm_num, by norm_num⟩
  · exact Complex.lt_def.mpr ⟨by norm_num, by norm_num⟩

/-- Non-Hermitian upper-triangular $2 \times 2$ matrix $\begin{pmatrix} 2 & 1 \\ 0 & 3
\end{pmatrix}$. -/
def upperPos2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then if j = 0 then 2 else 1 else if j = 0 then 0 else 3

/-- Sharpness (d): `upperPos2` has nonnegative real quadratic form on all of $\mathbb{C}^2$ yet
fails to be Hermitian. -/
theorem upperPos2_re_pos_not_herm :
    (∀ w : Fin 2 → ℂ, 0 ≤ (star w ⬝ᵥ upperPos2.mulVec w).re) ∧ ¬ upperPos2.IsHermitian := by
  refine ⟨?_, ?_⟩
  · intro w
    have hw0 : upperPos2.mulVec w 0 = 2 * w 0 + w 1 := by
      simp [upperPos2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw1 : upperPos2.mulVec w 1 = 3 * w 1 := by
      simp [upperPos2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hval : (star w ⬝ᵥ upperPos2.mulVec w).re =
        ((w 0).re + (w 1).re / 2) ^ 2 + ((w 0).im + (w 1).im / 2) ^ 2 +
          ((w 0).re ^ 2 + (w 0).im ^ 2) +
          (11 : ℝ) / 4 * ((w 1).re ^ 2 + (w 1).im ^ 2) := by
      rw [dotProduct, Fin.sum_univ_two, hw0, hw1]
      simp only [Pi.star_apply, RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hval]
    positivity
  · intro hherm
    have h10 : upperPos2ᴴ 1 0 = upperPos2 1 0 := congr_fun (congr_fun hherm.eq 1) 0
    simp [upperPos2] at h10

/-- Sharpness (d): `upperPos2` never lies in the moment-map image of any Hermitian matrix $H$, and
forces $\theta_{\Phi, \mathrm{upperPos2}} = 0$. -/
theorem not_image_upperPos2 {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    (S : Finset (Matrix (Fin m) (Fin 2) ℂ)) (Φ : Matrix (Fin m) (Fin 2) ℂ → ℂ) :
    ¬ IsMomentImage H upperPos2 ∧ thetaCoeff H S Φ upperPos2 = 0 := by
  have hnot : ¬ IsMomentImage H upperPos2 := fun ⟨X, hX⟩ ↦
    upperPos2_re_pos_not_herm.2 (hX ▸ momentMap_isHerm hH X)
  exact ⟨hnot, coeff_zero_of_not_image hnot S Φ⟩

end SharpnessCounterexamples

end RepresentationTheory.RealReductive.ConeFourierSupport
