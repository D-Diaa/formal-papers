module

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Analysis.Matrix.SpectralSet
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Henrici's Departure from Normality, Block Reductions, and Lee's Hermitian–Skew Identities

This module develops the non-squared Henrici departure from normality $\Delta_{\mathrm{F}}(A) =
\sqrt{\Delta_{\mathrm{F}}^2(A)}$ (P. Henrici, *Numer. Math.* 4 (1962), 24–40), additive block
upper-triangular and invariant-subspace departure identities and coupling bounds (combining with
`Matrix.l2_opNorm_le_frobeniusNorm` from `PaperLib.Analysis.Matrix.OrthogonalProcrustes`), and
S. L. Lee's Hermitian and skew-Hermitian departure identities and practical upper bounds (S. L. Lee,
*SIAM J. Matrix Anal. Appl.* 16 (1995), 462–468):
$$
  \Delta_{\mathrm{F}}^2(A)
  = 2\Bigl(\|H(A)\|_{\mathrm{F}}^2 - \sum_{r} (\mathrm{Re}\,\lambda_r)^2\Bigr)
  = 2\Bigl(\|S(A)\|_{\mathrm{F}}^2 - \sum_{r} (\mathrm{Im}\,\lambda_r)^2\Bigr),
$$
where $A = H(A) + i S(A)$ is the Cartesian decomposition into Hermitian matrices $H(A)$ and
$S(A)$. All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.normalityDeparture`: Henrici's departure from normality $\Delta_{\mathrm{F}}(A) =
  \sqrt{\Delta_{\mathrm{F}}^2(A)}$, with `Matrix.normalityDeparture_def`,
  `Matrix.normalityDeparture_nonneg`, `Matrix.sq_normalityDeparture`,
  `Matrix.normalityDeparture_zero`, `Matrix.normalityDeparture_eq_zero_iff_isStarNormal`,
  `Matrix.normalityDeparture_conj_unitary`, and `Matrix.normalityDeparture_reindex`.
- `Matrix.normalityDepartureSq_fromBlocks_zero₂₁`: additive decomposition
  $\Delta_{\mathrm{F}}^2\!\begin{pmatrix} A_{11} & A_{12} \\ 0 & A_{22} \end{pmatrix} =
  \Delta_{\mathrm{F}}^2(A_{11}) + \|A_{12}\|_{\mathrm{F}}^2 + \Delta_{\mathrm{F}}^2(A_{22})$.
- `Matrix.conjTranspose_fromCols_mul_fromCols_eq_one_iff`,
  `Matrix.fromCols_mul_conjTranspose_eq_one_iff`,
  `Matrix.conjTranspose_mul_eq_zero_of_mul_eq_mul`,
  `Matrix.conjTranspose_fromCols_mul_mul_fromCols_of_mul_eq_mul`,
  `Matrix.frobenius_norm_sq_conjTranspose_mul_mul_eq_normalityDepartureSq_sub`,
  `Matrix.normalityDepartureSq_le_of_mul_eq_mul`,
  `Matrix.norm_conjTranspose_mul_mul_le_sqrt_normalityDepartureSq_sub`, and
  `Matrix.l2_opNorm_conjTranspose_mul_mul_le_sqrt_normalityDepartureSq_sub`: invariant-subspace
  orthonormal extension identities and off-diagonal coupling bounds in both Frobenius and
  $\ell_2$-operator norms.
- `Matrix.trace_sq_eq_sum_roots_charpoly_sq`,
  `Matrix.two_mul_frobenius_norm_sq_hermitianPart`,
  `Matrix.two_mul_frobenius_norm_sq_skewHermitianPart`,
  `Matrix.normalityDepartureSq_eq_two_mul_hermitianPart`,
  `Matrix.normalityDepartureSq_eq_two_mul_skewHermitianPart`,
  `Matrix.normalityDepartureSq_le_two_mul_hermitianPart`,
  `Matrix.normalityDepartureSq_le_two_mul_skewHermitianPart`,
  `Matrix.normalityDeparture_le_sqrt_two_mul_hermitianPart`, and
  `Matrix.normalityDeparture_le_sqrt_two_mul_skewHermitianPart`: S. L. Lee's Hermitian and
  skew-Hermitian departure identities and practical upper bounds.
- `Matrix.normalityDepartureSq_eq_two_mul_hermitianPart_single_zero_one_fin_two`,
  `Matrix.normalityDepartureSq_eq_two_mul_skewHermitianPart_single_zero_one_fin_two`, and
  `Matrix.exists_strict_lee_hermitianPart_bound_fin_two`: sharpness and strict-inequality
  witnesses on `Fin 2`.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix.Norms.Frobenius

namespace Matrix

/-! ### Henrici's Departure from Normality -/

section NormalityDeparture

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Henrici's departure from normality $\Delta_{\mathrm{F}}(A) =
\sqrt{\Delta_{\mathrm{F}}^2(A)}$ of a complex square matrix $A$. -/
def normalityDeparture (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt A.normalityDepartureSq

/-- Definitional expansion of `Matrix.normalityDeparture`. -/
lemma normalityDeparture_def (A : Matrix n n ℂ) :
    A.normalityDeparture = Real.sqrt A.normalityDepartureSq := by rfl

/-- Henrici's departure from normality is always nonnegative. -/
@[simp]
theorem normalityDeparture_nonneg (A : Matrix n n ℂ) : 0 ≤ A.normalityDeparture :=
  Real.sqrt_nonneg _

/-- Squaring `Matrix.normalityDeparture` recovers `Matrix.normalityDepartureSq`. -/
@[simp]
theorem sq_normalityDeparture (A : Matrix n n ℂ) :
    A.normalityDeparture ^ 2 = A.normalityDepartureSq :=
  Real.sq_sqrt (normalityDepartureSq_nonneg A)

/-- The zero matrix has departure from normality `0`. -/
@[simp]
theorem normalityDeparture_zero : (0 : Matrix n n ℂ).normalityDeparture = 0 := by
  rw [normalityDeparture_def, normalityDepartureSq_zero, Real.sqrt_zero]

/-- Henrici's departure from normality vanishes if and only if `A` is normal (`IsStarNormal`). -/
@[simp]
theorem normalityDeparture_eq_zero_iff_isStarNormal (A : Matrix n n ℂ) :
    A.normalityDeparture = 0 ↔ IsStarNormal A := by
  rw [normalityDeparture_def, Real.sqrt_eq_zero (normalityDepartureSq_nonneg A),
    normalityDepartureSq_eq_zero_iff_isStarNormal]

/-- Henrici's departure from normality is invariant under unitary conjugation. -/
theorem normalityDeparture_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    (star U * A * U).normalityDeparture = A.normalityDeparture := by
  rw [normalityDeparture_def, normalityDeparture_def, normalityDepartureSq_conj_unitary hU]

/-- Reindexing rows and columns along an equivalence preserves `Matrix.normalityDeparture`. -/
theorem normalityDeparture_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n ℂ) :
    (reindex e e A).normalityDeparture = A.normalityDeparture := by
  rw [normalityDeparture_def, normalityDeparture_def, normalityDepartureSq_reindex e A]

end NormalityDeparture

/-! ### Block Upper-Triangular and Invariant-Subspace Departure Identities -/

section BlockAndInvariantSubspace

/-- **Block upper-triangular departure identity**: for any block upper-triangular matrix
$\begin{pmatrix} A_{11} & A_{12} \\ 0 & A_{22} \end{pmatrix}$ over $\mathbb{C}$,
$\Delta_{\mathrm{F}}^2(A) = \Delta_{\mathrm{F}}^2(A_{11}) + \|A_{12}\|_{\mathrm{F}}^2 +
\Delta_{\mathrm{F}}^2(A_{22})$. -/
theorem normalityDepartureSq_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A₁₁ : Matrix m m ℂ) (A₁₂ : Matrix m n ℂ) (A₂₂ : Matrix n n ℂ) :
    (fromBlocks A₁₁ A₁₂ 0 A₂₂).normalityDepartureSq =
      A₁₁.normalityDepartureSq + ‖A₁₂‖ ^ 2 + A₂₂.normalityDepartureSq := by
  rw [normalityDepartureSq_eq_frobenius_norm_sq_sub,
    normalityDepartureSq_eq_frobenius_norm_sq_sub,
    normalityDepartureSq_eq_frobenius_norm_sq_sub]
  have hfrob :
      ‖fromBlocks A₁₁ A₁₂ (0 : Matrix n m ℂ) A₂₂‖ ^ 2 = ‖A₁₁‖ ^ 2 + ‖A₁₂‖ ^ 2 + ‖A₂₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq,
      frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Fintype.sum_sum_type]
    have hzero : (0 : Matrix n m ℂ) = Matrix.of (fun _ _ ↦ 0) := rfl
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, hzero, of_apply, map_zero, Finset.sum_const_zero, zero_add,
      Finset.sum_add_distrib]
  have hroots :
      ((fromBlocks A₁₁ A₁₂ (0 : Matrix n m ℂ) A₂₂).charpoly.roots.map
        (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      (A₁₁.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum +
        (A₂₂.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
    rw [charpoly_fromBlocks_zero₂₁,
      Polynomial.roots_mul
        (mul_ne_zero (charpoly_monic A₁₁).ne_zero (charpoly_monic A₂₂).ne_zero),
      Multiset.map_add, Multiset.sum_add]
  rw [hfrob, hroots]
  ring

/-- Column-orthonormality of `[Q  W]` is equivalent to `Qᴴ * Q = 1`, `Wᴴ * W = 1`, and
`Qᴴ * W = 0`. -/
theorem conjTranspose_fromCols_mul_fromCols_eq_one_iff {ι r s : Type*} [Fintype ι]
    [DecidableEq r] [DecidableEq s]
    (Q : Matrix ι r ℂ) (W : Matrix ι s ℂ) :
    (fromCols Q W)ᴴ * fromCols Q W = 1 ↔ Qᴴ * Q = 1 ∧ Wᴴ * W = 1 ∧ Qᴴ * W = 0 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj]
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h4, h2⟩, fun ⟨h1, h4, h2⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩
  calc
    Wᴴ * Q = (Qᴴ * W)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    _ = 0 := by rw [h2, conjTranspose_zero]

/-- Completeness `[Q  W] * [Q  W]ᴴ = 1` is equivalent to `Q * Qᴴ + W * Wᴴ = 1`. -/
theorem fromCols_mul_conjTranspose_eq_one_iff {ι r s : Type*} [DecidableEq ι]
    [Fintype r] [Fintype s] (Q : Matrix ι r ℂ) (W : Matrix ι s ℂ) :
    fromCols Q W * (fromCols Q W)ᴴ = 1 ↔ Q * Qᴴ + W * Wᴴ = 1 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

/-- If `Qᴴ * W = 0` and `B * Q = Q * H`, then `Wᴴ * B * Q = 0`. -/
theorem conjTranspose_mul_eq_zero_of_mul_eq_mul {ι r s : Type*} [Fintype ι] [Fintype r]
    {Q : Matrix ι r ℂ} {W : Matrix ι s ℂ} {B : Matrix ι ι ℂ} {H : Matrix r r ℂ}
    (hQW : Qᴴ * W = 0) (hBQ : B * Q = Q * H) :
    Wᴴ * B * Q = 0 := by
  have hWQ : Wᴴ * Q = 0 := by
    calc
      Wᴴ * Q = (Qᴴ * W)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = 0 := by rw [hQW, conjTranspose_zero]
  calc
    Wᴴ * B * Q = Wᴴ * (B * Q) := Matrix.mul_assoc _ _ _
    _ = Wᴴ * (Q * H) := by rw [hBQ]
    _ = (Wᴴ * Q) * H := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [hWQ, Matrix.zero_mul]

/-- When `Q` spans a `B`-invariant subspace (`B * Q = Q * H`) with `Qᴴ * Q = 1` and `Qᴴ * W = 0`,
conjugating `B` by `[Q  W]` produces the block upper-triangular matrix
$\begin{pmatrix} H & Q^{\mathrm{H}} B W \\ 0 & W^{\mathrm{H}} B W \end{pmatrix}$. -/
theorem conjTranspose_fromCols_mul_mul_fromCols_of_mul_eq_mul {ι r s : Type*} [Fintype ι]
    [Fintype r] [DecidableEq r]
    {Q : Matrix ι r ℂ} {W : Matrix ι s ℂ} {B : Matrix ι ι ℂ} {H : Matrix r r ℂ}
    (hQQ : Qᴴ * Q = 1) (hQW : Qᴴ * W = 0) (hBQ : B * Q = Q * H) :
    (fromCols Q W)ᴴ * B * fromCols Q W =
      fromBlocks H (Qᴴ * B * W) 0 (Wᴴ * B * W) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_assoc, mul_fromCols,
    fromRows_mul_fromCols]
  congr 1
  · calc
      Qᴴ * (B * Q) = Qᴴ * (Q * H) := by rw [hBQ]
      _ = (Qᴴ * Q) * H := (Matrix.mul_assoc _ _ _).symm
      _ = H := by rw [hQQ, Matrix.one_mul]
  · exact (Matrix.mul_assoc _ _ _).symm
  · rw [← Matrix.mul_assoc, conjTranspose_mul_eq_zero_of_mul_eq_mul hQW hBQ]
  · exact (Matrix.mul_assoc _ _ _).symm

/-- **Invariant-subspace departure identity**: if `[Q  W]` is unitary (`[Q  W]ᴴ * [Q  W] = 1` and
`[Q  W] * [Q  W]ᴴ = 1`) and `B * Q = Q * H`, then the squared Frobenius norm of the coupling
block `Qᴴ * B * W` equals $\Delta_{\mathrm{F}}^2(B) - \Delta_{\mathrm{F}}^2(H) -
\Delta_{\mathrm{F}}^2(W^{\mathrm{H}} B W)$. -/
theorem frobenius_norm_sq_conjTranspose_mul_mul_eq_normalityDepartureSq_sub {ι r s : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {B : Matrix ι ι ℂ} {Q : Matrix ι r ℂ} {W : Matrix ι s ℂ} {H : Matrix r r ℂ}
    (hleft : (fromCols Q W)ᴴ * fromCols Q W = 1)
    (hright : fromCols Q W * (fromCols Q W)ᴴ = 1)
    (hBQ : B * Q = Q * H) :
    ‖Qᴴ * B * W‖ ^ 2 =
      B.normalityDepartureSq - H.normalityDepartureSq - (Wᴴ * B * W).normalityDepartureSq := by
  obtain ⟨hQQ, _, hQW⟩ := (conjTranspose_fromCols_mul_fromCols_eq_one_iff Q W).mp hleft
  have hcard : Fintype.card (r ⊕ s) = Fintype.card ι := by
    have htr : ((fromCols Q W)ᴴ * fromCols Q W).trace = (fromCols Q W * (fromCols Q W)ᴴ).trace :=
      trace_mul_comm _ _
    rw [hleft, hright, trace_one, trace_one] at htr
    exact Nat.cast_injective htr
  let e : r ⊕ s ≃ ι := Fintype.equivOfCardEq hcard
  let U : Matrix (r ⊕ s) (r ⊕ s) ℂ := (fromCols Q W).submatrix e id
  have hU : U ∈ unitaryGroup (r ⊕ s) ℂ := by
    rw [mem_unitaryGroup_iff']
    change ((fromCols Q W).submatrix e id)ᴴ * (fromCols Q W).submatrix e id = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hleft, submatrix_id_id]
  have hconj_eq : star U * reindex e.symm e.symm B * U = (fromCols Q W)ᴴ * B * fromCols Q W := by
    change ((fromCols Q W).submatrix e id)ᴴ * B.submatrix e e * (fromCols Q W).submatrix e id = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  have htotal :
      B.normalityDepartureSq =
        H.normalityDepartureSq + ‖Qᴴ * B * W‖ ^ 2 + (Wᴴ * B * W).normalityDepartureSq := by
    calc
      B.normalityDepartureSq = (reindex e.symm e.symm B).normalityDepartureSq :=
        (normalityDepartureSq_reindex e.symm B).symm
      _ = (star U * reindex e.symm e.symm B * U).normalityDepartureSq :=
        (normalityDepartureSq_conj_unitary hU _).symm
      _ = ((fromCols Q W)ᴴ * B * fromCols Q W).normalityDepartureSq := by rw [hconj_eq]
      _ = (fromBlocks H (Qᴴ * B * W) 0 (Wᴴ * B * W)).normalityDepartureSq := by
        rw [conjTranspose_fromCols_mul_mul_fromCols_of_mul_eq_mul hQQ hQW hBQ]
      _ = H.normalityDepartureSq + ‖Qᴴ * B * W‖ ^ 2 + (Wᴴ * B * W).normalityDepartureSq :=
        normalityDepartureSq_fromBlocks_zero₂₁ H (Qᴴ * B * W) (Wᴴ * B * W)
  linarith

/-- The squared departure from normality of an invariant-subspace restriction `H`
(`B * Q = Q * H`) never exceeds that of `B`. -/
theorem normalityDepartureSq_le_of_mul_eq_mul {ι r s : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {B : Matrix ι ι ℂ} {Q : Matrix ι r ℂ} {W : Matrix ι s ℂ} {H : Matrix r r ℂ}
    (hleft : (fromCols Q W)ᴴ * fromCols Q W = 1)
    (hright : fromCols Q W * (fromCols Q W)ᴴ = 1)
    (hBQ : B * Q = Q * H) :
    H.normalityDepartureSq ≤ B.normalityDepartureSq := by
  have hid :=
    frobenius_norm_sq_conjTranspose_mul_mul_eq_normalityDepartureSq_sub hleft hright hBQ
  have h1 : 0 ≤ ‖Qᴴ * B * W‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Wᴴ * B * W).normalityDepartureSq := normalityDepartureSq_nonneg _
  linarith

/-- The Frobenius norm of the invariant-subspace coupling block `Qᴴ * B * W` is bounded by
$\sqrt{\Delta_{\mathrm{F}}^2(B) - \Delta_{\mathrm{F}}^2(H)}$. -/
theorem norm_conjTranspose_mul_mul_le_sqrt_normalityDepartureSq_sub {ι r s : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {B : Matrix ι ι ℂ} {Q : Matrix ι r ℂ} {W : Matrix ι s ℂ} {H : Matrix r r ℂ}
    (hleft : (fromCols Q W)ᴴ * fromCols Q W = 1)
    (hright : fromCols Q W * (fromCols Q W)ᴴ = 1)
    (hBQ : B * Q = Q * H) :
    ‖Qᴴ * B * W‖ ≤ Real.sqrt (B.normalityDepartureSq - H.normalityDepartureSq) := by
  have hid :=
    frobenius_norm_sq_conjTranspose_mul_mul_eq_normalityDepartureSq_sub hleft hright hBQ
  have h2 : 0 ≤ (Wᴴ * B * W).normalityDepartureSq := normalityDepartureSq_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- The spectral ($\ell_2$-operator) norm of the invariant-subspace coupling block `Qᴴ * B * W`
is bounded by $\sqrt{\Delta_{\mathrm{F}}^2(B) - \Delta_{\mathrm{F}}^2(H)}$. -/
theorem l2_opNorm_conjTranspose_mul_mul_le_sqrt_normalityDepartureSq_sub {ι r s : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {B : Matrix ι ι ℂ} {Q : Matrix ι r ℂ} {W : Matrix ι s ℂ} {H : Matrix r r ℂ}
    (hleft : (fromCols Q W)ᴴ * fromCols Q W = 1)
    (hright : fromCols Q W * (fromCols Q W)ᴴ = 1)
    (hBQ : B * Q = Q * H) :
    @Norm.norm (Matrix r s ℂ) instL2OpNormedAddCommGroup.toNorm (Qᴴ * B * W) ≤
      Real.sqrt (B.normalityDepartureSq - H.normalityDepartureSq) :=
  (l2_opNorm_le_frobeniusNorm (Qᴴ * B * W)).trans
    (norm_conjTranspose_mul_mul_le_sqrt_normalityDepartureSq_sub hleft hright hBQ)

end BlockAndInvariantSubspace

/-! ### S. L. Lee's Hermitian and Skew-Hermitian Departure Identities -/

section LeeIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every complex square matrix `A`, the trace of `A ^ 2` equals the sum of the squares of
the characteristic roots of `A` counted with algebraic multiplicity. -/
theorem trace_sq_eq_sum_roots_charpoly_sq (A : Matrix n n ℂ) :
    (A ^ 2).trace = (A.charpoly.roots.map (fun z : ℂ ↦ z ^ 2)).sum := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e A
  have htr : (A ^ 2).trace = (A' ^ 2).trace := by
    have hpow : reindex e e (A ^ 2) = A' ^ 2 := map_pow (reindexRingEquiv ℂ e) A 2
    rw [← hpow]
    simp only [trace, diag_apply, reindex_apply, submatrix_apply]
    exact (e.symm.sum_comp (fun i ↦ (A ^ 2) i i)).symm
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  rw [htr, trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT 2,
    ← charpoly_reindex e A,
    roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT, Multiset.map_map]
  rfl

private lemma two_mul_norm_sq_half_add_star (a b : ℂ) :
    2 * ‖(1 / 2 : ℂ) * (a + star b)‖ ^ 2 =
      (Complex.normSq a + Complex.normSq b) / 2 + (a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, map_mul]
  have hhalf : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
  rw [hhalf]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma two_mul_norm_sq_neg_I_half_sub_star (a b : ℂ) :
    2 * ‖(-Complex.I / 2 : ℂ) * (a - star b)‖ ^ 2 =
      (Complex.normSq a + Complex.normSq b) / 2 - (a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, map_mul]
  have hhalf : Complex.normSq (-Complex.I / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
  rw [hhalf]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma sum_sum_normSq_symm (A : Matrix n n ℂ) :
    (∑ i : n, ∑ j : n, (Complex.normSq (A i j) + Complex.normSq (A j i)) / 2) = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  simp_rw [add_div, Finset.sum_add_distrib]
  have hswap :
      (∑ i : n, ∑ j : n, Complex.normSq (A j i) / 2) =
        ∑ i : n, ∑ j : n, Complex.normSq (A i j) / 2 := Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_sum_mul_re_eq_trace_sq_re (A : Matrix n n ℂ) :
    (∑ i : n, ∑ j : n, (A i j * A j i).re) = ((A ^ 2).trace).re := by
  have htr : (A ^ 2).trace = ∑ i : n, ∑ j : n, A i j * A j i := by
    simp_rw [sq, trace, diag_apply, Matrix.mul_apply]
  rw [htr, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Complex.re_sum _ _).symm

/-- **Cartesian Frobenius norm identity for the Hermitian part**:
$2 \|H(A)\|_{\mathrm{F}}^2 = \|A\|_{\mathrm{F}}^2 + \mathrm{Re}\,\mathrm{tr}(A^2)$. -/
theorem two_mul_frobenius_norm_sq_hermitianPart (A : Matrix n n ℂ) :
    2 * ‖A.hermitianPart‖ ^ 2 = ‖A‖ ^ 2 + ((A ^ 2).trace).re := by
  rw [frobenius_norm_sq_eq_sum_normSq, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Complex.normSq_eq_norm_sq, hermitianPart_apply,
    two_mul_norm_sq_half_add_star, Finset.sum_add_distrib]
  rw [sum_sum_normSq_symm, sum_sum_mul_re_eq_trace_sq_re]

/-- **Cartesian Frobenius norm identity for the skew-Hermitian factor**:
$2 \|S(A)\|_{\mathrm{F}}^2 = \|A\|_{\mathrm{F}}^2 - \mathrm{Re}\,\mathrm{tr}(A^2)$. -/
theorem two_mul_frobenius_norm_sq_skewHermitianPart (A : Matrix n n ℂ) :
    2 * ‖A.skewHermitianPart‖ ^ 2 = ‖A‖ ^ 2 - ((A ^ 2).trace).re := by
  rw [frobenius_norm_sq_eq_sum_normSq, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Complex.normSq_eq_norm_sq, skewHermitianPart_apply,
    two_mul_norm_sq_neg_I_half_sub_star, Finset.sum_sub_distrib]
  rw [sum_sum_normSq_symm, sum_sum_mul_re_eq_trace_sq_re]

/-- **S. L. Lee's Hermitian departure identity**: for every complex square matrix $A$,
$\Delta_{\mathrm{F}}^2(A) = 2\bigl(\|H(A)\|_{\mathrm{F}}^2 -
\sum_{\lambda \in \mathrm{roots}(\chi_A)} (\mathrm{Re}\,\lambda)^2\bigr)$. -/
theorem normalityDepartureSq_eq_two_mul_hermitianPart (A : Matrix n n ℂ) :
    A.normalityDepartureSq =
      2 * (‖A.hermitianPart‖ ^ 2 - (A.charpoly.roots.map (fun z : ℂ ↦ z.re ^ 2)).sum) := by
  have htr : ((A ^ 2).trace).re = (A.charpoly.roots.map (fun z : ℂ ↦ (z ^ 2).re)).sum := by
    rw [trace_sq_eq_sum_roots_charpoly_sq]
    exact (AddMonoidHom.map_multiset_sum Complex.reAddGroupHom _).trans
      (by rw [Multiset.map_map]; rfl)
  have hcomb :
      (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum +
        (A.charpoly.roots.map (fun z : ℂ ↦ (z ^ 2).re)).sum =
      2 * (A.charpoly.roots.map (fun z : ℂ ↦ z.re ^ 2)).sum := by
    rw [← Multiset.sum_map_add, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.mul_re]
    ring
  have h2 := two_mul_frobenius_norm_sq_hermitianPart A
  rw [normalityDepartureSq_eq_frobenius_norm_sq_sub]
  linarith

/-- **S. L. Lee's skew-Hermitian departure identity**: for every complex square matrix $A$,
$\Delta_{\mathrm{F}}^2(A) = 2\bigl(\|S(A)\|_{\mathrm{F}}^2 -
\sum_{\lambda \in \mathrm{roots}(\chi_A)} (\mathrm{Im}\,\lambda)^2\bigr)$. -/
theorem normalityDepartureSq_eq_two_mul_skewHermitianPart (A : Matrix n n ℂ) :
    A.normalityDepartureSq =
      2 * (‖A.skewHermitianPart‖ ^ 2 - (A.charpoly.roots.map (fun z : ℂ ↦ z.im ^ 2)).sum) := by
  have htr : ((A ^ 2).trace).re = (A.charpoly.roots.map (fun z : ℂ ↦ (z ^ 2).re)).sum := by
    rw [trace_sq_eq_sum_roots_charpoly_sq]
    exact (AddMonoidHom.map_multiset_sum Complex.reAddGroupHom _).trans
      (by rw [Multiset.map_map]; rfl)
  have hcomb :
      (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum -
        (A.charpoly.roots.map (fun z : ℂ ↦ (z ^ 2).re)).sum =
      2 * (A.charpoly.roots.map (fun z : ℂ ↦ z.im ^ 2)).sum := by
    rw [← Multiset.sum_map_sub, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.mul_re]
    ring
  have h2 := two_mul_frobenius_norm_sq_skewHermitianPart A
  rw [normalityDepartureSq_eq_frobenius_norm_sq_sub]
  linarith

/-- **S. L. Lee's Hermitian upper bound (squared form)**:
$\Delta_{\mathrm{F}}^2(A) \le 2 \|H(A)\|_{\mathrm{F}}^2$. -/
theorem normalityDepartureSq_le_two_mul_hermitianPart (A : Matrix n n ℂ) :
    A.normalityDepartureSq ≤ 2 * ‖A.hermitianPart‖ ^ 2 := by
  rw [normalityDepartureSq_eq_two_mul_hermitianPart]
  have hnonneg : 0 ≤ (A.charpoly.roots.map (fun z : ℂ ↦ z.re ^ 2)).sum :=
    Multiset.sum_nonneg fun _ h ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp h
      exact sq_nonneg _
  linarith

/-- **S. L. Lee's skew-Hermitian upper bound (squared form)**:
$\Delta_{\mathrm{F}}^2(A) \le 2 \|S(A)\|_{\mathrm{F}}^2$. -/
theorem normalityDepartureSq_le_two_mul_skewHermitianPart (A : Matrix n n ℂ) :
    A.normalityDepartureSq ≤ 2 * ‖A.skewHermitianPart‖ ^ 2 := by
  rw [normalityDepartureSq_eq_two_mul_skewHermitianPart]
  have hnonneg : 0 ≤ (A.charpoly.roots.map (fun z : ℂ ↦ z.im ^ 2)).sum :=
    Multiset.sum_nonneg fun _ h ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp h
      exact sq_nonneg _
  linarith

/-- **S. L. Lee's practical Hermitian departure bound**:
$\Delta_{\mathrm{F}}(A) \le \sqrt{2}\, \|H(A)\|_{\mathrm{F}}$. -/
theorem normalityDeparture_le_sqrt_two_mul_hermitianPart (A : Matrix n n ℂ) :
    A.normalityDeparture ≤ Real.sqrt 2 * ‖A.hermitianPart‖ := by
  rw [normalityDeparture_def]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact normalityDepartureSq_le_two_mul_hermitianPart A

/-- **S. L. Lee's practical skew-Hermitian departure bound**:
$\Delta_{\mathrm{F}}(A) \le \sqrt{2}\, \|S(A)\|_{\mathrm{F}}$. -/
theorem normalityDeparture_le_sqrt_two_mul_skewHermitianPart (A : Matrix n n ℂ) :
    A.normalityDeparture ≤ Real.sqrt 2 * ‖A.skewHermitianPart‖ := by
  rw [normalityDeparture_def]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact normalityDepartureSq_le_two_mul_skewHermitianPart A

end LeeIdentities

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- **Sharpness of S. L. Lee's Hermitian bound**: the $2 \times 2$ nilpotent Jordan block
$J = E_{0, 1}$ attains equality $\Delta_{\mathrm{F}}^2(J) = 2 \|H(J)\|_{\mathrm{F}}^2 = 1$. -/
theorem normalityDepartureSq_eq_two_mul_hermitianPart_single_zero_one_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    J.normalityDepartureSq = 2 * ‖J.hermitianPart‖ ^ 2 ∧ 2 * ‖J.hermitianPart‖ ^ 2 = 1 := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hnorm : 2 * ‖J.hermitianPart‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, hermitianPart_apply, J, single_apply, Complex.normSq_apply]
    norm_num
  exact ⟨normalityDepartureSq_single_zero_one_fin_two.trans hnorm.symm, hnorm⟩

/-- **Sharpness of S. L. Lee's skew-Hermitian bound**: the $2 \times 2$ nilpotent Jordan block
$J = E_{0, 1}$ attains equality $\Delta_{\mathrm{F}}^2(J) = 2 \|S(J)\|_{\mathrm{F}}^2 = 1$. -/
theorem normalityDepartureSq_eq_two_mul_skewHermitianPart_single_zero_one_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    J.normalityDepartureSq = 2 * ‖J.skewHermitianPart‖ ^ 2 ∧
      2 * ‖J.skewHermitianPart‖ ^ 2 = 1 := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hnorm : 2 * ‖J.skewHermitianPart‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, skewHermitianPart_apply, J, single_apply, Complex.normSq_apply]
    norm_num
  exact ⟨normalityDepartureSq_single_zero_one_fin_two.trans hnorm.symm, hnorm⟩

/-- **Strict-inequality witness for S. L. Lee's bounds**: on `Fin 2`, there exists a non-normal
upper-triangular matrix `A` with nonzero real and imaginary eigenvalue parts such that
$\Delta_{\mathrm{F}}^2(A) < 2 \|H(A)\|_{\mathrm{F}}^2$ and
$\Delta_{\mathrm{F}}^2(A) < 2 \|S(A)\|_{\mathrm{F}}^2$ are both strict while Lee's exact
subtraction identities hold with equality. -/
theorem exists_strict_lee_hermitianPart_bound_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      ¬IsStarNormal A ∧
      A.normalityDepartureSq = 1 ∧
      A.normalityDepartureSq < 2 * ‖A.hermitianPart‖ ^ 2 ∧
      A.normalityDepartureSq < 2 * ‖A.skewHermitianPart‖ ^ 2 ∧
      A.normalityDepartureSq =
        2 * (‖A.hermitianPart‖ ^ 2 - (A.charpoly.roots.map (fun z : ℂ ↦ z.re ^ 2)).sum) ∧
      A.normalityDepartureSq =
        2 * (‖A.skewHermitianPart‖ ^ 2 - (A.charpoly.roots.map (fun z : ℂ ↦ z.im ^ 2)).sum) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.single 0 0 (1 + Complex.I) + Matrix.single 0 1 1
  have htri : A.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hchar : A.charpoly = (X - C (1 + Complex.I)) * (X - C 0) := by
    rw [charpoly_of_isUpperTriangular A htri, Fin.prod_univ_two]
    simp [A]
  have hroots : A.charpoly.roots = {1 + Complex.I, 0} := by
    rw [hchar, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hdep : A.normalityDepartureSq = 1 := by
    rw [normalityDepartureSq_def, hroots]
    simp only [Fin.sum_univ_two, A, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    norm_num
  have hnot_norm : ¬IsStarNormal A := fun hn ↦ by
    have h0 := (normalityDepartureSq_eq_zero_iff_isStarNormal A).mpr hn
    linarith
  have hherm : 2 * ‖A.hermitianPart‖ ^ 2 = 3 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, hermitianPart_apply, A, Complex.normSq_apply]
    norm_num
  have hskew : 2 * ‖A.skewHermitianPart‖ ^ 2 = 3 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, skewHermitianPart_apply, A, Complex.normSq_apply]
    norm_num
  exact ⟨A, hnot_norm, hdep, by linarith, by linarith,
    normalityDepartureSq_eq_two_mul_hermitianPart A,
    normalityDepartureSq_eq_two_mul_skewHermitianPart A⟩

end Witnesses

end Matrix
