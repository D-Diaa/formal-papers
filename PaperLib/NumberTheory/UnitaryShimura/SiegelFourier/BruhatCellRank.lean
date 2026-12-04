module

public import PaperLib.NumberTheory.UnitaryShimura.SiegelFourier.TubeDomainParabolic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Parabolic Bruhat Cells, Block Rank Invariants, and Cusp Stabilizers

Complete maximal-parabolic Bruhat theory for the unitary symplectic group $\mathrm{U}(n, n)$
relative to the Siegel maximal parabolic subgroup $P_n$:

1. Standard coordinate rank-$r$ projectors `rankProjector n r` ($E_{n, r}$) and `complProjector n r`
   ($F_{n, r} = I_n - E_{n, r}$), and partial symplectic Weyl representatives `bruhatWeyl n r`
   ($w_r \in \mathrm{U}(n, n)$) with $\det(w_r) = 1$, $w_0 = I_{2n}$, and $w_n = J_n$.
2. The lower-left block rank invariant `bruhatCellRank` ($\mathrm{rank}(C_g)$), its invariance
   under left and right multiplication by elements of $P_n$, exact evaluation
   $\mathrm{rk}_B(w_r) = r$ for $r \le n$, and the **exhaustive parabolic Bruhat decomposition**
   $\mathrm{U}(n, n) = \bigsqcup_{r = 0}^n P_n w_r P_n$
   (`inBruhatDoubleCoset_iff_bruhatCellRank_eq`).
3. Explicit closed-cell ($r = 0$) and open-cell ($r = n$, $\det C_g \ne 0$) factorizations,
   including the unique Shimura--Gindikin--Karpelevich decomposition
   $g = n(A C^{-1}) m(-(C^{-1})^*) J_n n(C^{-1} D)$.
4. Exact characterization of the unipotent cusp stabilizer $w_r n(X) w_r^* \in P_n \iff
   E_{n, r} X E_{n, r} = 0$, unimodularity ($\det = 1$) of its induced Levi block
   $I_n + F_{n, r} X E_{n, r}$, triviality at $r = n$, and sharpness counterexamples.

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HermitianSiegelFourier.rankProjector`
- `UnitaryShimura.HermitianSiegelFourier.complProjector`
- `UnitaryShimura.HermitianSiegelFourier.bruhatWeyl`
- `UnitaryShimura.HermitianSiegelFourier.bruhatCellRank`
- `UnitaryShimura.HermitianSiegelFourier.InBruhatDoubleCoset`
- `UnitaryShimura.HermitianSiegelFourier.bruhatCellRank_parabolic_mul_parabolic`
- `UnitaryShimura.HermitianSiegelFourier.inBruhatDoubleCoset_bruhatCellRank`
- `UnitaryShimura.HermitianSiegelFourier.inBruhatDoubleCoset_iff_bruhatCellRank_eq`
- `UnitaryShimura.HermitianSiegelFourier.openBruhatCell_factorization`
- `UnitaryShimura.HermitianSiegelFourier.openBruhatCell_unique_parameters`
- `UnitaryShimura.HermitianSiegelFourier.IsCuspStabilizerShift`
- `UnitaryShimura.HermitianSiegelFourier.isSiegelParabolic_bruhatWeyl_conj_unipotent_iff`
- `UnitaryShimura.HermitianSiegelFourier.det_upperLeftBlock_bruhatWeyl_conj_unipotent`
- `UnitaryShimura.HermitianSiegelFourier.bruhatWeyl_conj_rankProjector_not_parabolic`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Section 18.6-18.8 (`\label{sec:hsf-bruhat-cell-rank}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 4.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HermitianSiegelFourier

open Complex Matrix
open scoped ComplexOrder

/-! ### 1. Coordinate Projectors and Partial Symplectic Weyl Elements -/

/-- Diagonal projector `E_{n, r}` onto the first `min(r, n)` coordinates of `ℂ^n`. -/
def rankProjector (n r : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => if (i : ℕ) < r then 1 else 0)

theorem rankProjector_def (n r : ℕ) :
    rankProjector n r = Matrix.diagonal (fun i : Fin n => if (i : ℕ) < r then 1 else 0) :=
  rfl

/-- Complementary diagonal projector `F_{n, r} = I_n - E_{n, r}`. -/
def complProjector (n r : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - rankProjector n r

theorem complProjector_def (n r : ℕ) :
    complProjector n r = 1 - rankProjector n r :=
  rfl

@[scoped simp]
theorem rankProjector_zero (n : ℕ) : rankProjector n 0 = 0 := by
  ext i j
  simp [rankProjector, Matrix.diagonal_apply]

@[scoped simp]
theorem rankProjector_full (n : ℕ) : rankProjector n n = 1 := by
  ext i j
  simp [rankProjector, Matrix.diagonal_apply, Matrix.one_apply]

@[scoped simp]
theorem complProjector_zero (n : ℕ) : complProjector n 0 = 1 := by
  simp [complProjector]

@[scoped simp]
theorem complProjector_full (n : ℕ) : complProjector n n = 0 := by
  simp [complProjector]

@[scoped simp]
theorem rankProjector_add_complProjector (n r : ℕ) :
    rankProjector n r + complProjector n r = 1 := by
  simp [complProjector]

@[scoped simp]
theorem complProjector_add_rankProjector (n r : ℕ) :
    complProjector n r + rankProjector n r = 1 := by
  simp [complProjector]

/-- `E_{n, r}` is Hermitian (`E_{n, r}ᴴ = E_{n, r}`). -/
theorem isHermitian_rankProjector (n r : ℕ) :
    (rankProjector n r).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hr : (i : ℕ) < r
    · simp [rankProjector, hr]
    · simp [rankProjector, hr]
  · simp [rankProjector, hij, Ne.symm hij]

@[scoped simp]
theorem rankProjector_conjTranspose (n r : ℕ) :
    (rankProjector n r)ᴴ = rankProjector n r :=
  (isHermitian_rankProjector n r).eq

/-- `F_{n, r}` is Hermitian (`F_{n, r}ᴴ = F_{n, r}`). -/
theorem isHermitian_complProjector (n r : ℕ) :
    (complProjector n r).IsHermitian :=
  Matrix.isHermitian_one.sub (isHermitian_rankProjector n r)

@[scoped simp]
theorem complProjector_conjTranspose (n r : ℕ) :
    (complProjector n r)ᴴ = complProjector n r :=
  (isHermitian_complProjector n r).eq

/-- `E_{n, r}` is idempotent (`E_{n, r} * E_{n, r} = E_{n, r}`). -/
@[scoped simp]
theorem rankProjector_mul_self (n r : ℕ) :
    rankProjector n r * rankProjector n r = rankProjector n r := by
  simp only [rankProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hr : (i : ℕ) < r
  · simp [hr]
  · simp [hr]

/-- Orthogonality `E_{n, r} * F_{n, r} = 0`. -/
@[scoped simp]
theorem rankProjector_mul_complProjector (n r : ℕ) :
    rankProjector n r * complProjector n r = 0 := by
  rw [complProjector, Matrix.mul_sub, mul_one, rankProjector_mul_self, sub_self]

/-- Orthogonality `F_{n, r} * E_{n, r} = 0`. -/
@[scoped simp]
theorem complProjector_mul_rankProjector (n r : ℕ) :
    complProjector n r * rankProjector n r = 0 := by
  rw [complProjector, Matrix.sub_mul, one_mul, rankProjector_mul_self, sub_self]

/-- `F_{n, r}` is idempotent (`F_{n, r} * F_{n, r} = F_{n, r}`). -/
@[scoped simp]
theorem complProjector_mul_self (n r : ℕ) :
    complProjector n r * complProjector n r = complProjector n r := by
  rw [complProjector, Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one,
    rankProjector_mul_self, sub_self, sub_zero]

/-- Partial symplectic Weyl representative `w_r = [[F_{n, r}, E_{n, r}], [-E_{n, r}, F_{n, r}]]`. -/
def bruhatWeyl (n r : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (complProjector n r) (rankProjector n r)
    (-rankProjector n r) (complProjector n r)

theorem bruhatWeyl_def (n r : ℕ) :
    bruhatWeyl n r = Matrix.fromBlocks (complProjector n r) (rankProjector n r)
      (-rankProjector n r) (complProjector n r) :=
  rfl

/-- At rank `0`, `w_0 = I_{2n}`. -/
@[scoped simp]
theorem bruhatWeyl_zero (n : ℕ) :
    bruhatWeyl n 0 = 1 := by
  simp [bruhatWeyl_def, Matrix.fromBlocks_one]

/-- At full rank `n`, `w_n = J_n`. -/
@[scoped simp]
theorem bruhatWeyl_full (n : ℕ) :
    bruhatWeyl n n = hermitianSymplecticJ n := by
  simp [bruhatWeyl_def, hermitianSymplecticJ_def]

@[scoped simp]
theorem lowerLeftBlock_bruhatWeyl (n r : ℕ) :
    lowerLeftBlock (bruhatWeyl n r) = -rankProjector n r :=
  rfl

/-- Conjugate transpose of `w_r` has negated off-diagonal `E_{n, r}` blocks. -/
theorem bruhatWeyl_conjTranspose (n r : ℕ) :
    (bruhatWeyl n r)ᴴ = Matrix.fromBlocks (complProjector n r) (-rankProjector n r)
      (rankProjector n r) (complProjector n r) := by
  simp [bruhatWeyl_def, Matrix.fromBlocks_conjTranspose]

/-- Every partial Weyl element `w_r` is unitary (`w_rᴴ * w_r = 1`). -/
@[scoped simp]
theorem bruhatWeyl_conjTranspose_mul_self (n r : ℕ) :
    (bruhatWeyl n r)ᴴ * bruhatWeyl n r = 1 := by
  rw [bruhatWeyl_conjTranspose, bruhatWeyl_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  simp

/-- Dual unitary identity `w_r * w_rᴴ = 1`. -/
@[scoped simp]
theorem bruhatWeyl_mul_conjTranspose_self (n r : ℕ) :
    bruhatWeyl n r * (bruhatWeyl n r)ᴴ = 1 :=
  mul_eq_one_comm.mp (bruhatWeyl_conjTranspose_mul_self n r)

/-- Every partial Weyl element `w_r` belongs to `U(n, n)`. -/
theorem isUnitarySymplectic_bruhatWeyl (n r : ℕ) :
    IsUnitarySymplectic n (bruhatWeyl n r) := by
  rw [bruhatWeyl_def, isUnitarySymplectic_fromBlocks_iff]
  simp

/-- Steinberg triangular factorization proves `det(w_r) = 1` for all `n, r`. -/
@[scoped simp]
theorem det_bruhatWeyl (n r : ℕ) :
    (bruhatWeyl n r).det = 1 := by
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (rankProjector n r) 0 1
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 0 (-rankProjector n r) 1
  have hfact : U * L * U = bruhatWeyl n r := by
    simp only [U, L, bruhatWeyl_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj,
      mul_one, one_mul, mul_zero, add_zero, zero_add]
    refine ⟨?_, ?_, trivial, ?_⟩
    · rw [mul_neg, rankProjector_mul_self, complProjector]
      abel
    · rw [mul_neg, rankProjector_mul_self, ← sub_eq_add_neg, ← complProjector_def,
        complProjector_mul_rankProjector, zero_add]
    · calc
        -rankProjector n r * rankProjector n r + 1
            = -(rankProjector n r * rankProjector n r) + 1 := by noncomm_ring
        _ = complProjector n r := by
          rw [rankProjector_mul_self, complProjector]
          abel
  have hU : U.det = 1 := by simp [U]
  have hL : L.det = 1 := by simp [L]
  rw [← hfact, Matrix.det_mul, Matrix.det_mul, hU, hL]
  ring

/-! ### 2. Parabolic Block-Rank Invariant and Exhaustive Bruhat Decomposition -/

/-- Lower-left block rank `rk_B(g) = rank(C_g)` on `M_{2n}(ℂ)`. -/
def bruhatCellRank {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : ℕ :=
  (lowerLeftBlock g).rank

theorem bruhatCellRank_def {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    bruhatCellRank g = (lowerLeftBlock g).rank :=
  rfl

/-- Membership in the parabolic Bruhat double coset `P_n w_r P_n`. -/
def InBruhatDoubleCoset (n r : ℕ)
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  ∃ p₁ p₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
    IsSiegelParabolic n p₁ ∧ IsSiegelParabolic n p₂ ∧ g = p₁ * bruhatWeyl n r * p₂

theorem inBruhatDoubleCoset_iff (n r : ℕ)
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    InBruhatDoubleCoset n r g ↔
      ∃ p₁ p₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
        IsSiegelParabolic n p₁ ∧ IsSiegelParabolic n p₂ ∧ g = p₁ * bruhatWeyl n r * p₂ :=
  Iff.rfl

@[scoped simp]
theorem bruhatCellRank_one (n : ℕ) :
    bruhatCellRank (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 0 := by
  simp [bruhatCellRank]

@[scoped simp]
theorem bruhatCellRank_hermitianSymplecticJ (n : ℕ) :
    bruhatCellRank (hermitianSymplecticJ n) = n := by
  rw [bruhatCellRank, lowerLeftBlock_hermitianSymplecticJ]
  have hunit : IsUnit (-1 : Matrix (Fin n) (Fin n) ℂ) :=
    ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
  rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]

/-- Every Weyl representative `w_r` belongs to its own double coset `P_n w_r P_n`. -/
theorem inBruhatDoubleCoset_bruhatWeyl (n r : ℕ) :
    InBruhatDoubleCoset n r (bruhatWeyl n r) :=
  ⟨1, 1, isSiegelParabolic_one n, isSiegelParabolic_one n, by simp⟩

/-- Identity matrix belongs to the rank-`0` Bruhat cell (second producer). -/
theorem inBruhatDoubleCoset_one_zero (n : ℕ) :
    InBruhatDoubleCoset n 0 (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
  simpa using inBruhatDoubleCoset_bruhatWeyl n 0

/-- Symplectic form `J_n` belongs to the rank-`n` open Bruhat cell (third producer). -/
theorem inBruhatDoubleCoset_symplecticJ_full (n : ℕ) :
    InBruhatDoubleCoset n n (hermitianSymplecticJ n) := by
  simpa using inBruhatDoubleCoset_bruhatWeyl n n

/-- Explicit lower-left block formula `C_{p₁ g p₂} = D_{p₁} C_g A_{p₂}` for `p₁, p₂ ∈ P_n`. -/
theorem lowerLeftBlock_parabolic_mul_parabolic {n : ℕ}
    {p₁ p₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hp₁ : IsSiegelParabolic n p₁) (hp₂ : IsSiegelParabolic n p₂)
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    lowerLeftBlock (p₁ * g * p₂) =
      lowerRightBlock p₁ * lowerLeftBlock g * upperLeftBlock p₂ := by
  conv_lhs =>
    rw [← fromBlocks_blocks p₁, ← fromBlocks_blocks g, ← fromBlocks_blocks p₂,
      hp₁.2, hp₂.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Left and right multiplication by elements of `P_n` preserve `InBruhatDoubleCoset`. -/
theorem InBruhatDoubleCoset.parabolic_mul_parabolic {n r : ℕ}
    {p₁ p₂ g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hp₁ : IsSiegelParabolic n p₁) (hp₂ : IsSiegelParabolic n p₂)
    (hg : InBruhatDoubleCoset n r g) :
    InBruhatDoubleCoset n r (p₁ * g * p₂) := by
  rcases hg with ⟨q₁, q₂, hq₁, hq₂, rfl⟩
  refine ⟨p₁ * q₁, q₂ * p₂, hp₁.mul hq₁, hq₂.mul hp₂, ?_⟩
  simp only [Matrix.mul_assoc]

/-- `bruhatCellRank` is invariant under left and right multiplication by `P_n`. -/
theorem bruhatCellRank_parabolic_mul_parabolic {n : ℕ}
    {p₁ p₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hp₁ : IsSiegelParabolic n p₁) (hp₂ : IsSiegelParabolic n p₂)
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    bruhatCellRank (p₁ * g * p₂) = bruhatCellRank g := by
  rcases exists_levi_mul_unipotent_of_isSiegelParabolic hp₁ with ⟨A₁, X₁, _, hp₁_eq⟩
  rcases exists_levi_mul_unipotent_of_isSiegelParabolic hp₂ with ⟨A₂, X₂, _, hp₂_eq⟩
  have hD₁ : lowerRightBlock p₁ = (((A₁⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
    rw [hp₁_eq, siegelLevi_def, siegelUnipotent_def, Matrix.fromBlocks_multiply]
    simp
  have hA₂ : upperLeftBlock p₂ = (A₂ : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hp₂_eq, siegelLevi_def, siegelUnipotent_def, Matrix.fromBlocks_multiply]
    simp
  have hD₁_unit : IsUnit (lowerRightBlock p₁).det := by
    rw [hD₁, Matrix.det_conjTranspose]
    have hu : IsUnit ((A₁⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := (A₁⁻¹).isUnit
    exact isUnit_star.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hA₂_unit : IsUnit (upperLeftBlock p₂).det := by
    rw [hA₂]
    exact (Matrix.isUnit_iff_isUnit_det _).mp A₂.isUnit
  rw [bruhatCellRank, lowerLeftBlock_parabolic_mul_parabolic hp₁ hp₂ g,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hA₂_unit,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD₁_unit]
  rfl

/-- For every `r ≤ n`, the partial Weyl element `w_r` has lower-left block rank `r`. -/
theorem bruhatCellRank_bruhatWeyl {n r : ℕ} (hr : r ≤ n) :
    bruhatCellRank (bruhatWeyl n r) = r := by
  classical
  rw [bruhatCellRank, lowerLeftBlock_bruhatWeyl]
  have hdiag : (-rankProjector n r) =
      Matrix.diagonal (fun i : Fin n => if (i : ℕ) < r then (-1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : (i : ℕ) < r
      · simp [rankProjector, hi]
      · simp [rankProjector, hi]
    · simp [rankProjector, hij]
  rw [hdiag, Matrix.rank_diagonal]
  have heq : Fintype.card {i : Fin n // (if (i : ℕ) < r then (-1 : ℂ) else 0) ≠ 0} =
      Fintype.card (Fin r) := by
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => ⟨i.val, by
          by_contra hge
          simp [hge] at hi⟩
        invFun := fun j => ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩, by
          simp [j.isLt]⟩
        left_inv := fun ⟨i, _⟩ => by
          ext
          rfl
        right_inv := fun j => by
          ext
          rfl }
  rw [heq, Fintype.card_fin]

/-- Every matrix in `P_n w_r P_n` with `r ≤ n` has lower-left block rank `r`. -/
theorem bruhatCellRank_eq_of_inBruhatDoubleCoset {n r : ℕ} (hr : r ≤ n)
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : InBruhatDoubleCoset n r g) :
    bruhatCellRank g = r := by
  rcases hg with ⟨p₁, p₂, hp₁, hp₂, rfl⟩
  rw [bruhatCellRank_parabolic_mul_parabolic hp₁ hp₂, bruhatCellRank_bruhatWeyl hr]

/-- Pairwise disjointness of the parabolic Bruhat cells `P_n w_{r₁} P_n` and `P_n w_{r₂} P_n`. -/
theorem disjoint_inBruhatDoubleCoset {n r₁ r₂ : ℕ} (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    (hne : r₁ ≠ r₂) {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hg₁ : InBruhatDoubleCoset n r₁ g) (hg₂ : InBruhatDoubleCoset n r₂ g) : False :=
  hne ((bruhatCellRank_eq_of_inBruhatDoubleCoset hr₁ hg₁).symm.trans
    (bruhatCellRank_eq_of_inBruhatDoubleCoset hr₂ hg₂))

/-- Permutation matrix in `GL (Fin n) ℂ` attached to an index equivalence `τ : Fin n ≃ Fin n`. -/
private def permGL {n : ℕ} (τ : Fin n ≃ Fin n) : GL (Fin n) ℂ where
  val := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix τ id
  inv := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix τ.symm id
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (τ i)]
    · simp [Matrix.one_apply]
    · intro k hk
      have hne : τ i ≠ k := hk.symm
      simp [Matrix.one_apply, hne]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (τ.symm i)]
    · simp [Matrix.one_apply]
    · intro k hk
      have hne : τ.symm i ≠ k := hk.symm
      simp [Matrix.one_apply, hne]

private lemma permGL_conj_eq_submatrix {n : ℕ} (τ : Fin n ≃ Fin n)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (permGL τ : Matrix (Fin n) (Fin n) ℂ) * B * (permGL τ.symm : Matrix (Fin n) (Fin n) ℂ) =
      B.submatrix τ τ := by
  ext i j
  simp only [permGL, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Fintype.sum_eq_single (τ j)]
  · simp only [Equiv.symm_apply_apply, ite_true, mul_one]
    rw [Fintype.sum_eq_single (τ i)]
    · simp
    · intro k hk
      have hne : τ i ≠ k := hk.symm
      simp [hne]
  · intro k hk
    have hne : τ.symm k ≠ j := fun h => hk (by
      rw [← h]
      simp)
    simp [hne]

/-- Rank normal form reducing any `M ∈ M_n(ℂ)` to `-rankProjector n M.rank` via `GL_n(ℂ)`. -/
private lemma exists_gl_mul_eq_neg_rankProjector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ V U : GL (Fin n) ℂ,
      (V : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ) =
        -rankProjector n M.rank := by
  obtain ⟨V₀, U₀, e, hV₀, hU₀, hEq⟩ := Matrix.exists_rank_normal_form M
  obtain ⟨uV₀, rfl⟩ := hV₀
  obtain ⟨uU₀, rfl⟩ := hU₀
  have hr : M.rank ≤ n := Matrix.rank_le_width M
  let e₀ : Fin M.rank ⊕ Fin (Fintype.card (Fin n) - M.rank) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl (Fin M.rank))
      (finCongr (by rw [Fintype.card_fin]))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr)))
  let τ : Fin n ≃ Fin n := e₀.symm.trans e.symm
  let P_L : GL (Fin n) ℂ := permGL τ
  let P_R : GL (Fin n) ℂ := permGL τ.symm
  let negOne : GL (Fin n) ℂ := ⟨-1, -1, by simp, by simp⟩
  refine ⟨negOne * P_L * uV₀, uU₀ * P_R, ?_⟩
  have hsub : (P_L : Matrix (Fin n) (Fin n) ℂ) *
      ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) ℂ) 0 0 0).submatrix e e) *
      (P_R : Matrix (Fin n) (Fin n) ℂ) = rankProjector n M.rank := by
    rw [permGL_conj_eq_submatrix]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
    have hτi : e (τ i) = e₀.symm i := by simp [τ]
    have hτj : e (τ j) = e₀.symm j := by simp [τ]
    rw [hτi, hτj]
    by_cases hi : (i : ℕ) < M.rank
    · have hei : e₀.symm i = Sum.inl ⟨i.val, hi⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e₀, finSumFinEquiv_apply_left]
      rw [hei]
      by_cases hj : (j : ℕ) < M.rank
      · have hej : e₀.symm j = Sum.inl ⟨j.val, hj⟩ := by
          rw [Equiv.symm_apply_eq]
          ext
          simp [e₀, finSumFinEquiv_apply_left]
        rw [hej, Matrix.fromBlocks_apply₁₁]
        simp [rankProjector, Matrix.diagonal_apply, Matrix.one_apply, hi, Fin.ext_iff]
      · have hj_lt : j.val - M.rank < Fintype.card (Fin n) - M.rank := by
          rw [Fintype.card_fin]
          omega
        have hej : e₀.symm j = Sum.inr ⟨j.val - M.rank, hj_lt⟩ := by
          rw [Equiv.symm_apply_eq]
          ext
          simp [e₀, finSumFinEquiv_apply_right]
          omega
        rw [hej, Matrix.fromBlocks_apply₁₂]
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [rankProjector, hne]
    · have hi_lt : i.val - M.rank < Fintype.card (Fin n) - M.rank := by
        rw [Fintype.card_fin]
        omega
      have hei : e₀.symm i = Sum.inr ⟨i.val - M.rank, hi_lt⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e₀, finSumFinEquiv_apply_right]
        omega
      rw [hei]
      by_cases hj : (j : ℕ) < M.rank
      · have hej : e₀.symm j = Sum.inl ⟨j.val, hj⟩ := by
          rw [Equiv.symm_apply_eq]
          ext
          simp [e₀, finSumFinEquiv_apply_left]
        rw [hej, Matrix.fromBlocks_apply₂₁]
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [rankProjector, hne]
      · have hj_lt : j.val - M.rank < Fintype.card (Fin n) - M.rank := by
          rw [Fintype.card_fin]
          omega
        have hej : e₀.symm j = Sum.inr ⟨j.val - M.rank, hj_lt⟩ := by
          rw [Equiv.symm_apply_eq]
          ext
          simp [e₀, finSumFinEquiv_apply_right]
          omega
        rw [hej, Matrix.fromBlocks_apply₂₂]
        by_cases hij : i = j
        · subst hij
          simp [rankProjector, hi]
        · simp [rankProjector, hij]
  calc
    ((negOne * P_L * uV₀ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * M *
        ((uU₀ * P_R : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        = -((P_L : Matrix (Fin n) (Fin n) ℂ) *
            ((uV₀ : Matrix (Fin n) (Fin n) ℂ) * M * (uU₀ : Matrix (Fin n) (Fin n) ℂ)) *
            (P_R : Matrix (Fin n) (Fin n) ℂ)) := by
          simp only [Units.val_mul, negOne]
          noncomm_ring
    _ = -rankProjector n M.rank := by rw [hEq, hsub]

/-- Conjugate-transpose lift of a `GL_n(ℂ)` unit to `GL_n(ℂ)`. -/
private def conjTransposeGL {n : ℕ} (V : GL (Fin n) ℂ) : GL (Fin n) ℂ where
  val := (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
  inv := ((V⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ
  val_inv := by
    rw [← Matrix.conjTranspose_mul, V.inv_mul, Matrix.conjTranspose_one]
  inv_val := by
    rw [← Matrix.conjTranspose_mul, V.mul_inv, Matrix.conjTranspose_one]

/-- **Exhaustive Parabolic Bruhat Theorem**: Every `g ∈ U(n, n)` belongs to the double coset
`P_n w_{rk_B(g)} P_n`. -/
theorem inBruhatDoubleCoset_bruhatCellRank {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    InBruhatDoubleCoset n (bruhatCellRank g) g := by
  set r := bruhatCellRank g
  obtain ⟨V, U, hVU⟩ := exists_gl_mul_eq_neg_rankProjector (lowerLeftBlock g)
  let pL₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := siegelLevi n (conjTransposeGL V)⁻¹
  let pR₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := siegelLevi n U
  have hpL₁ : IsSiegelParabolic n pL₁ := isSiegelParabolic_siegelLevi _
  have hpR₁ : IsSiegelParabolic n pR₁ := isSiegelParabolic_siegelLevi _
  set g₁ := pL₁ * g * pR₁
  have hg₁ : IsUnitarySymplectic n g₁ := (hpL₁.1.mul hg).mul hpR₁.1
  have hCg₁ : lowerLeftBlock g₁ = -rankProjector n r := by
    rw [lowerLeftBlock_parabolic_mul_parabolic hpL₁ hpR₁ g]
    have hD : lowerRightBlock pL₁ = (V : Matrix (Fin n) (Fin n) ℂ) := by
      simp [pL₁, siegelLevi_def, conjTransposeGL]
    have hA : upperLeftBlock pR₁ = (U : Matrix (Fin n) (Fin n) ℂ) := rfl
    rw [hD, hA]
    exact hVU
  set A₁ := upperLeftBlock g₁
  have hg₁_blk : IsUnitarySymplectic n
      (Matrix.fromBlocks A₁ (upperRightBlock g₁) (-rankProjector n r) (lowerRightBlock g₁)) := by
    have hb := fromBlocks_blocks g₁
    rw [hCg₁] at hb
    exact hb.symm ▸ hg₁
  rcases (isUnitarySymplectic_fromBlocks_iff _ _ _ _).mp hg₁_blk with ⟨hAC₁, _, _⟩
  have hEA₁ : A₁ᴴ * rankProjector n r = rankProjector n r * A₁ := by
    simp only [Matrix.conjTranspose_neg, rankProjector_conjTranspose, mul_neg, neg_mul,
      neg_inj] at hAC₁
    exact hAC₁
  let X_L : Matrix (Fin n) (Fin n) ℂ := rankProjector n r * A₁
  have hXL_herm : X_L.IsHermitian := by
    change (rankProjector n r * A₁)ᴴ = rankProjector n r * A₁
    rw [Matrix.conjTranspose_mul, rankProjector_conjTranspose, hEA₁]
  have hXL_proj : X_L * rankProjector n r = X_L := by
    have hF : X_L * complProjector n r = 0 := by
      calc
        X_L * complProjector n r = (A₁ᴴ * rankProjector n r) * complProjector n r := by
          rw [hEA₁]
        _ = A₁ᴴ * (rankProjector n r * complProjector n r) := by rw [Matrix.mul_assoc]
        _ = 0 := by simp
    calc
      X_L * rankProjector n r = X_L * (rankProjector n r + complProjector n r) -
          X_L * complProjector n r := by noncomm_ring
      _ = X_L := by rw [rankProjector_add_complProjector, mul_one, hF, sub_zero]
  set g₂ := siegelUnipotent n X_L * g₁
  have hg₂ : IsUnitarySymplectic n g₂ :=
    ((isUnitarySymplectic_siegelUnipotent_iff X_L).mpr hXL_herm).mul hg₁
  have hCg₂ : lowerLeftBlock g₂ = -rankProjector n r := by
    change lowerLeftBlock (siegelUnipotent n X_L * g₁) = -rankProjector n r
    conv_lhs => rw [← fromBlocks_blocks g₁]
    simp [siegelUnipotent_def, Matrix.fromBlocks_multiply, hCg₁]
  have hAg₂ : upperLeftBlock g₂ = complProjector n r * A₁ := by
    have hsub : A₁ - X_L * rankProjector n r = complProjector n r * A₁ := by
      rw [hXL_proj, complProjector, Matrix.sub_mul, one_mul]
    change upperLeftBlock (siegelUnipotent n X_L * g₁) = complProjector n r * A₁
    conv_lhs => rw [← fromBlocks_blocks g₁]
    simp only [siegelUnipotent_def, Matrix.fromBlocks_multiply, upperLeftBlock_fromBlocks,
      one_mul, hCg₁, mul_neg]
    simpa [sub_eq_add_neg] using hsub
  set p₃ := (bruhatWeyl n r)ᴴ * g₂
  have hp₃_unit : IsUnitarySymplectic n p₃ :=
    (isUnitarySymplectic_conjTranspose (isUnitarySymplectic_bruhatWeyl n r)).mul hg₂
  have hp₃_C : lowerLeftBlock p₃ = 0 := by
    change lowerLeftBlock ((bruhatWeyl n r)ᴴ * g₂) = 0
    conv_lhs => rw [← fromBlocks_blocks g₂]
    rw [bruhatWeyl_conjTranspose, Matrix.fromBlocks_multiply, lowerLeftBlock_fromBlocks,
      hAg₂, hCg₂]
    calc
      rankProjector n r * (complProjector n r * A₁) +
          complProjector n r * -rankProjector n r
          = (rankProjector n r * complProjector n r) * A₁ -
              complProjector n r * rankProjector n r := by noncomm_ring
      _ = 0 := by simp
  have hp₃ : IsSiegelParabolic n p₃ := ⟨hp₃_unit, hp₃_C⟩
  have hg₂_eq : g₂ = bruhatWeyl n r * p₃ := by
    simp only [p₃, ← Matrix.mul_assoc, bruhatWeyl_mul_conjTranspose_self, one_mul]
  let pL_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    siegelLevi n (conjTransposeGL V) * siegelUnipotent n (-X_L)
  let pR_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    p₃ * siegelLevi n U⁻¹
  have hpL_inv : IsSiegelParabolic n pL_inv :=
    (isSiegelParabolic_siegelLevi _).mul
      (isSiegelParabolic_siegelUnipotent hXL_herm.neg)
  have hpR_inv : IsSiegelParabolic n pR_inv :=
    hp₃.mul (isSiegelParabolic_siegelLevi _)
  refine ⟨pL_inv, pR_inv, hpL_inv, hpR_inv, ?_⟩
  have hl1 : siegelLevi n (conjTransposeGL V) * pL₁ = 1 := by
    rw [← siegelLevi_mul, mul_inv_cancel, siegelLevi_one]
  have hr1 : pR₁ * siegelLevi n U⁻¹ = 1 := by
    rw [← siegelLevi_mul, mul_inv_cancel, siegelLevi_one]
  have hu1 : siegelUnipotent n (-X_L) * siegelUnipotent n X_L = 1 := by
    rw [siegelUnipotent_mul, neg_add_cancel, siegelUnipotent_zero]
  calc
    g = 1 * g * 1 := by simp
    _ = (siegelLevi n (conjTransposeGL V) * pL₁) * g * (pR₁ * siegelLevi n U⁻¹) := by
          rw [hl1, hr1]
    _ = siegelLevi n (conjTransposeGL V) * (1 * g₁) * siegelLevi n U⁻¹ := by
          simp only [g₁, Matrix.mul_assoc, one_mul]
    _ = siegelLevi n (conjTransposeGL V) *
          (siegelUnipotent n (-X_L) * g₂) * siegelLevi n U⁻¹ := by
          rw [← hu1]
          simp only [g₂, Matrix.mul_assoc]
    _ = pL_inv * bruhatWeyl n r * pR_inv := by
          rw [hg₂_eq]
          simp only [pL_inv, pR_inv, Matrix.mul_assoc]

/-- Complete characterization: for `g ∈ U(n, n)` and `r ≤ n`, `g ∈ P_n w_r P_n ↔ rk_B(g) = r`. -/
theorem inBruhatDoubleCoset_iff_bruhatCellRank_eq {n r : ℕ} (hr : r ≤ n)
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    InBruhatDoubleCoset n r g ↔ bruhatCellRank g = r :=
  ⟨bruhatCellRank_eq_of_inBruhatDoubleCoset hr,
    fun h => h ▸ inBruhatDoubleCoset_bruhatCellRank hg⟩

/-! ### 3. Closed Cell (`r = 0`) and Open Big Bruhat Cell (`r = n`) -/

/-- Closed Bruhat cell characterization: for `g ∈ U(n, n)`, `g ∈ P_n w_0 P_n ↔ g ∈ P_n`. -/
theorem inBruhatDoubleCoset_zero_iff {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    InBruhatDoubleCoset n 0 g ↔ IsSiegelParabolic n g := by
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, rfl⟩
    rw [bruhatWeyl_zero, mul_one]
    exact hp₁.mul hp₂
  · intro hp
    exact ⟨g, 1, hp, isSiegelParabolic_one n, by simp⟩

/-- For `g = [[A, B], [C, D]] ∈ U(n, n)` with `C` invertible, `A C⁻¹` is Hermitian. -/
theorem isHermitian_upperLeft_mul_inv_lowerLeft {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n (Matrix.fromBlocks A B C D)) (hC : IsUnit C) :
    (A * C⁻¹).IsHermitian := by
  rcases (isUnitarySymplectic_fromBlocks_iff A B C D).mp hg with ⟨hAC, _, _⟩
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hCdet
  have hCct : (C⁻¹)ᴴ * Cᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hCCinv, Matrix.conjTranspose_one]
  change (A * C⁻¹)ᴴ = A * C⁻¹
  calc
    (A * C⁻¹)ᴴ = (C⁻¹)ᴴ * Aᴴ * (C * C⁻¹) := by
      rw [Matrix.conjTranspose_mul, hCCinv, mul_one]
    _ = ((C⁻¹)ᴴ * Cᴴ) * A * C⁻¹ := by
      calc
        (C⁻¹)ᴴ * Aᴴ * (C * C⁻¹) = (C⁻¹)ᴴ * (Aᴴ * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (C⁻¹)ᴴ * (Cᴴ * A) * C⁻¹ := by rw [hAC]
        _ = ((C⁻¹)ᴴ * Cᴴ) * A * C⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * C⁻¹ := by rw [hCct, one_mul]

/-- For `g = [[A, B], [C, D]] ∈ U(n, n)` with `C` invertible, `C⁻¹ D` is Hermitian. -/
theorem isHermitian_inv_lowerLeft_mul_lowerRight {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n (Matrix.fromBlocks A B C D)) (hC : IsUnit C) :
    (C⁻¹ * D).IsHermitian := by
  rcases hg.dual_block_relations with ⟨_, hCD, _⟩
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCdet
  have hCct : Cᴴ * (C⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hCinvC, Matrix.conjTranspose_one]
  change (C⁻¹ * D)ᴴ = C⁻¹ * D
  calc
    (C⁻¹ * D)ᴴ = (C⁻¹ * C) * (Dᴴ * (C⁻¹)ᴴ) := by
      rw [hCinvC, one_mul, Matrix.conjTranspose_mul]
    _ = C⁻¹ * (D * Cᴴ) * (C⁻¹)ᴴ := by
      calc
        (C⁻¹ * C) * (Dᴴ * (C⁻¹)ᴴ) = C⁻¹ * (C * Dᴴ) * (C⁻¹)ᴴ := by
          simp only [Matrix.mul_assoc]
        _ = C⁻¹ * (D * Cᴴ) * (C⁻¹)ᴴ := by rw [hCD]
    _ = C⁻¹ * D * (Cᴴ * (C⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = C⁻¹ * D := by rw [hCct, mul_one]

/-- Explicit Shimura--Gindikin--Karpelevich open Bruhat factorization on `det C ≠ 0`. -/
theorem openBruhatCell_factorization {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n (Matrix.fromBlocks A B C D)) (hC : IsUnit C) :
    ∃ L : GL (Fin n) ℂ,
      (L : Matrix (Fin n) (Fin n) ℂ) = -(C⁻¹)ᴴ ∧
      Matrix.fromBlocks A B C D =
        siegelUnipotent n (A * C⁻¹) * siegelLevi n L *
          bruhatWeyl n n * siegelUnipotent n (C⁻¹ * D) := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCdet
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hCdet
  have hl1 : (-(C⁻¹)ᴴ) * (-Cᴴ) = 1 := by
    rw [neg_mul_neg, ← Matrix.conjTranspose_mul, hCCinv, Matrix.conjTranspose_one]
  have hr1 : (-Cᴴ) * (-(C⁻¹)ᴴ) = 1 := by
    rw [neg_mul_neg, ← Matrix.conjTranspose_mul, hCinvC, Matrix.conjTranspose_one]
  let L : GL (Fin n) ℂ := ⟨-(C⁻¹)ᴴ, -Cᴴ, hl1, hr1⟩
  have hLinv_ct : (((L⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ = -C := by
    change (-Cᴴ)ᴴ = -C
    simp
  rcases (isUnitarySymplectic_fromBlocks_iff A B C D).mp hg with ⟨hAC, _, hAD⟩
  have hACinv : (C⁻¹)ᴴ * Aᴴ = A * C⁻¹ := by
    rw [← Matrix.conjTranspose_mul]
    exact (isHermitian_upperLeft_mul_inv_lowerLeft hg hC).eq
  have hB : A * C⁻¹ * D - (C⁻¹)ᴴ = B := by
    have hmul := congrArg (fun M => (C⁻¹)ᴴ * M) hAD
    simp only [Matrix.mul_sub, mul_one] at hmul
    have h1 : (C⁻¹)ᴴ * (Aᴴ * D) = A * C⁻¹ * D := by
      rw [← Matrix.mul_assoc, hACinv]
    have h2 : (C⁻¹)ᴴ * (Cᴴ * B) = B := by
      have hct : (C⁻¹)ᴴ * Cᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hCCinv, Matrix.conjTranspose_one]
      rw [← Matrix.mul_assoc, hct, one_mul]
    rw [h1, h2] at hmul
    calc
      A * C⁻¹ * D - (C⁻¹)ᴴ = A * C⁻¹ * D - (A * C⁻¹ * D - B) := by rw [hmul]
      _ = B := by abel
  refine ⟨L, rfl, ?_⟩
  rw [bruhatWeyl_full, hermitianSymplecticJ_def, siegelUnipotent_def, siegelLevi_def,
    siegelUnipotent_def, hLinv_ct]
  simp only [L, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    calc
      A * C⁻¹ * -C * -1 = A * (C⁻¹ * C) := by noncomm_ring
      _ = A := by rw [hCinvC, mul_one]
  · symm
    calc
      (A * C⁻¹ * -C * -1) * (C⁻¹ * D) + -(C⁻¹)ᴴ
          = A * (C⁻¹ * C) * (C⁻¹ * D) - (C⁻¹)ᴴ := by noncomm_ring
      _ = A * C⁻¹ * D - (C⁻¹)ᴴ := by
            rw [hCinvC, mul_one, Matrix.mul_assoc]
      _ = B := hB
  · simp
  · symm
    calc
      (-C * -1) * (C⁻¹ * D) = (C * C⁻¹) * D := by noncomm_ring
      _ = D := by rw [hCCinv, one_mul]

/-- `g ∈ U(n, n)` belongs to the open Bruhat cell `P_n w_n P_n` iff `C_g` is invertible. -/
theorem inBruhatDoubleCoset_full_iff_isUnit_lowerLeft {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    InBruhatDoubleCoset n n g ↔ IsUnit (lowerLeftBlock g) := by
  constructor
  · intro hmem
    have hcard : (lowerLeftBlock g).rank = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact bruhatCellRank_eq_of_inBruhatDoubleCoset le_rfl hmem
    exact Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hcard)
  · intro hC
    have hblk := fromBlocks_blocks g
    have hg' : IsUnitarySymplectic n
        (Matrix.fromBlocks (upperLeftBlock g) (upperRightBlock g)
          (lowerLeftBlock g) (lowerRightBlock g)) := hblk.symm ▸ hg
    obtain ⟨L, _, hfac⟩ := openBruhatCell_factorization hg' hC
    have hX1 := isHermitian_upperLeft_mul_inv_lowerLeft hg' hC
    have hX2 := isHermitian_inv_lowerLeft_mul_lowerRight hg' hC
    rw [← hblk, hfac]
    exact ⟨siegelUnipotent n (upperLeftBlock g * (lowerLeftBlock g)⁻¹) * siegelLevi n L,
      siegelUnipotent n ((lowerLeftBlock g)⁻¹ * lowerRightBlock g),
      (isSiegelParabolic_siegelUnipotent hX1).mul (isSiegelParabolic_siegelLevi L),
      isSiegelParabolic_siegelUnipotent hX2, rfl⟩

/-- Uniqueness of `(X, L, Y)` in the open Bruhat parameterization `n(X) m(L) w_n n(Y)`. -/
theorem openBruhatCell_unique_parameters {n : ℕ}
    {X₁ X₂ Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ} {L₁ L₂ : GL (Fin n) ℂ}
    (h : siegelUnipotent n X₁ * siegelLevi n L₁ * bruhatWeyl n n * siegelUnipotent n Y₁ =
      siegelUnipotent n X₂ * siegelLevi n L₂ * bruhatWeyl n n * siegelUnipotent n Y₂) :
    X₁ = X₂ ∧ L₁ = L₂ ∧ Y₁ = Y₂ := by
  rw [bruhatWeyl_full, hermitianSymplecticJ_def, siegelUnipotent_def, siegelLevi_def,
    siegelUnipotent_def, siegelUnipotent_def, siegelLevi_def, siegelUnipotent_def] at h
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
  rcases h with ⟨hA, _, hC, hD⟩
  simp only [mul_zero, zero_add, add_zero, mul_one, one_mul, mul_neg] at hA hC hD
  have hC_eq : (((L₁⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ =
      (((L₂⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ := neg_inj.mp hC
  have hLinv_val : ((L₁⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ((L₂⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    have hc := congrArg Matrix.conjTranspose hC_eq
    simpa using hc
  have hL : L₁ = L₂ := inv_inj.mp (Units.ext hLinv_val)
  subst hL
  set M := (((L₁⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ
  have hM_right : M * (L₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    simp only [M, ← Matrix.conjTranspose_mul, L₁.mul_inv, Matrix.conjTranspose_one]
  have hM_left : (L₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * M = 1 := by
    simp only [M, ← Matrix.conjTranspose_mul, L₁.inv_mul, Matrix.conjTranspose_one]
  have hX : X₁ = X₂ := by
    have hm := congrArg (fun T => -T * (L₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ) hA
    simpa [Matrix.mul_assoc, hM_right] using hm
  have hY : Y₁ = Y₂ := by
    have hm := congrArg (fun T => (L₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (-T)) hD
    simpa [← Matrix.mul_assoc, hM_left] using hm
  exact ⟨hX, rfl, hY⟩

/-! ### 4. Unipotent Cusp Stabilizers of `w_r` and Unimodular Levi Determinants -/

/-- Hermitian unipotent shift stabilizing the rank-`r` cusp: `Xᴴ = X` and
`E_{n, r} X E_{n, r} = 0`. -/
def IsCuspStabilizerShift (n r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.IsHermitian ∧ rankProjector n r * X * rankProjector n r = 0

theorem isCuspStabilizerShift_iff (n r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    IsCuspStabilizerShift n r X ↔
      X.IsHermitian ∧ rankProjector n r * X * rankProjector n r = 0 :=
  Iff.rfl

/-- Zero matrix belongs to `IsCuspStabilizerShift n r` for all `n, r`. -/
theorem isCuspStabilizerShift_zero (n r : ℕ) :
    IsCuspStabilizerShift n r 0 :=
  ⟨Matrix.isHermitian_zero, by simp⟩

/-- Complementary projector `F_{n, r}` belongs to `IsCuspStabilizerShift n r`
(second producer). -/
theorem isCuspStabilizerShift_complProjector (n r : ℕ) :
    IsCuspStabilizerShift n r (complProjector n r) := by
  refine ⟨isHermitian_complProjector n r, ?_⟩
  rw [rankProjector_mul_complProjector, zero_mul]

/-- At rank `0`, every Hermitian matrix belongs to `IsCuspStabilizerShift n 0` (third producer). -/
theorem isCuspStabilizerShift_at_zero_rank {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : IsCuspStabilizerShift n 0 X :=
  ⟨hX, by simp⟩

/-- Lower-left block of `w_r n(X) w_rᴴ` equals `-E_{n, r} X E_{n, r}`. -/
theorem lowerLeftBlock_bruhatWeyl_conj_unipotent (n r : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    lowerLeftBlock (bruhatWeyl n r * siegelUnipotent n X * (bruhatWeyl n r)ᴴ) =
      -(rankProjector n r * X * rankProjector n r) := by
  rw [bruhatWeyl_conjTranspose, bruhatWeyl_def, siegelUnipotent_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, lowerLeftBlock_fromBlocks]
  calc
    (-rankProjector n r * 1 + complProjector n r * 0) * complProjector n r +
        (-rankProjector n r * X + complProjector n r * 1) * rankProjector n r
        = -(rankProjector n r * complProjector n r) -
            rankProjector n r * X * rankProjector n r +
            complProjector n r * rankProjector n r := by noncomm_ring
    _ = -(rankProjector n r * X * rankProjector n r) := by simp

/-- For Hermitian `X`, `w_r n(X) w_rᴴ ∈ P_n` iff `X` is a cusp stabilizer shift. -/
theorem isSiegelParabolic_bruhatWeyl_conj_unipotent_iff {n r : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    IsSiegelParabolic n (bruhatWeyl n r * siegelUnipotent n X * (bruhatWeyl n r)ᴴ) ↔
      IsCuspStabilizerShift n r X := by
  have hu : IsUnitarySymplectic n
      (bruhatWeyl n r * siegelUnipotent n X * (bruhatWeyl n r)ᴴ) :=
    ((isUnitarySymplectic_bruhatWeyl n r).mul
      ((isUnitarySymplectic_siegelUnipotent_iff X).mpr hX)).mul
      (isUnitarySymplectic_conjTranspose (isUnitarySymplectic_bruhatWeyl n r))
  rw [isSiegelParabolic_iff, isCuspStabilizerShift_iff, lowerLeftBlock_bruhatWeyl_conj_unipotent]
  simp [hu, hX]

/-- Upper-left Levi block of `w_r n(X) w_rᴴ` equals `I_n + F_{n, r} X E_{n, r}`. -/
theorem upperLeftBlock_bruhatWeyl_conj_unipotent (n r : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    upperLeftBlock (bruhatWeyl n r * siegelUnipotent n X * (bruhatWeyl n r)ᴴ) =
      1 + complProjector n r * X * rankProjector n r := by
  rw [bruhatWeyl_conjTranspose, bruhatWeyl_def, siegelUnipotent_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, upperLeftBlock_fromBlocks]
  calc
    (complProjector n r * 1 + rankProjector n r * 0) * complProjector n r +
        (complProjector n r * X + rankProjector n r * 1) * rankProjector n r
        = complProjector n r * complProjector n r +
            rankProjector n r * rankProjector n r +
            complProjector n r * X * rankProjector n r := by noncomm_ring
    _ = (complProjector n r + rankProjector n r) +
          complProjector n r * X * rankProjector n r := by
          rw [complProjector_mul_self, rankProjector_mul_self]
    _ = 1 + complProjector n r * X * rankProjector n r := by
          rw [complProjector_add_rankProjector]

/-- The induced Levi block `I_n + F_{n, r} X E_{n, r}` is lower-triangular unipotent (`det = 1`). -/
theorem det_upperLeftBlock_bruhatWeyl_conj_unipotent (n r : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (upperLeftBlock (bruhatWeyl n r * siegelUnipotent n X * (bruhatWeyl n r)ᴴ)).det = 1 := by
  rw [upperLeftBlock_bruhatWeyl_conj_unipotent]
  set M := (1 : Matrix (Fin n) (Fin n) ℂ) + complProjector n r * X * rankProjector n r
  have hlow : M.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    simp only [M, Matrix.add_apply, Matrix.one_apply, hne, ite_false, zero_add,
      complProjector, rankProjector, Matrix.sub_mul, one_mul, Matrix.sub_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hj : (j : ℕ) < r
    · have hi : (i : ℕ) < r := lt_trans hij hj
      simp [hi, hj]
    · simp [hj]
  have hdiag : ∀ i : Fin n, M i i = 1 := by
    intro i
    simp only [M, Matrix.add_apply, Matrix.one_apply, ite_true,
      complProjector, rankProjector, Matrix.sub_mul, one_mul, Matrix.sub_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : (i : ℕ) < r
    · simp [hi]
    · simp [hi]
  rw [Matrix.det_of_isLowerTriangular M hlow]
  simp [hdiag]

/-- On the open Bruhat cell `r = n`, the unipotent cusp stabilizer is trivial (`X = 0`). -/
@[scoped simp]
theorem isCuspStabilizerShift_full_iff_eq_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    IsCuspStabilizerShift n n X ↔ X = 0 := by
  constructor
  · rintro ⟨_, h0⟩
    simpa using h0
  · rintro rfl
    exact isCuspStabilizerShift_zero n n

/-- **Sharpness counterexample**: For `1 ≤ r ≤ n`, `n(E_{n, r}) ∈ P_n`, yet `w_r n(E_{n, r}) w_rᴴ`
does not lie in `P_n` because its lower-left block `-E_{n, r}` is nonzero at `(0, 0)`. -/
theorem bruhatWeyl_conj_rankProjector_not_parabolic {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    IsSiegelParabolic n (siegelUnipotent n (rankProjector n r)) ∧
      ¬ IsSiegelParabolic n
          (bruhatWeyl n r * siegelUnipotent n (rankProjector n r) * (bruhatWeyl n r)ᴴ) := by
  refine ⟨isSiegelParabolic_siegelUnipotent (isHermitian_rankProjector n r), ?_⟩
  rw [isSiegelParabolic_bruhatWeyl_conj_unipotent_iff (isHermitian_rankProjector n r)]
  rintro ⟨_, h0⟩
  rw [rankProjector_mul_self, rankProjector_mul_self] at h0
  have hn0 : 0 < n := lt_of_lt_of_le hr1 hrn
  let i0 : Fin n := ⟨0, hn0⟩
  have hval := congrFun (congrFun h0 i0) i0
  have hr0 : (i0 : ℕ) < r := hr1
  simp [rankProjector, hr0] at hval

end UnitaryShimura.HermitianSiegelFourier
