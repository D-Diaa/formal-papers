module

public import PaperLib.Optimization.Conic.StandardQuadratic.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Quantile

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Probability.Cdf.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Robust Standard Quadratic Optimization and Spectral-Shift PSD Thresholds

Deterministic StQP reformulations under Frobenius-ball and entrywise symmetric-box matrix
uncertainty, together with exact smallest-eigenvalue and Gaussian-quantile positive-semidefiniteness
thresholds:

1. **Frobenius-ball uncertainty (`PaperLib.Matrix.frobeniusBall`)**: symmetric Frobenius norm ball
   `{U | U.IsHermitian ∧ ‖U‖ ≤ ρ}`, Cauchy–Schwarz quadratic bound
   `PaperLib.Matrix.dotProduct_mulVec_le_frobenius_mul_dotProduct_self`, rank-one Frobenius norm
   `PaperLib.Matrix.frobenius_norm_vecMulVec_self`, exact worst-case attainment
   `PaperLib.Matrix.exists_mem_frobeniusBall_dotProduct_mulVec_eq`, pointwise worst-case identity
   `PaperLib.Matrix.sSup_frobeniusBall_quadForm`, deterministic robust StQP equivalence
   `PaperLib.Optimization.stqpVal_frobenius_robust_eq`, and the diagonal non-membership obstruction
   `PaperLib.Matrix.smul_one_notMem_frobeniusBall` for `1 < Fintype.card ι` and `0 < ρ`.
2. **Entrywise symmetric-box uncertainty (`PaperLib.Matrix.symmBox`)**: symmetric matrix interval
   `{M | M.IsHermitian ∧ ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j}`, worst-case supremum formulas
   `PaperLib.Matrix.sSup_symmBox_quadForm` and `PaperLib.Matrix.sSup_symmBox_add_quadForm`, and
   deterministic robust StQP reductions `PaperLib.Optimization.stqpVal_symmBox_robust_eq` and
   `PaperLib.Optimization.stqpVal_symmBox_add_robust_eq`.
3. **Spectral shift and Gaussian-quantile PSD criteria**:
   `PaperLib.Matrix.IsHermitian.posSemidef_add_smul_one_iff` characterizing `(Q + c • 1).PosSemidef`
   via `0 ≤ λ_min(Q) + c`, and
   `PaperLib.Matrix.IsHermitian.posSemidef_add_smul_quantile_gaussianReal_iff` characterizing
   `(Q + (s * (gaussianReal 0 1).quantile α) • 1).PosSemidef` via
   `cdf (gaussianReal 0 1) (|λ_min(Q)| / s) ≤ α`.
4. **Private `Fin 2` non-vacuity and sharpness witnesses**: concrete analysis on the indefinite
   matrix `Matrix.diagonal ![(-1 : ℝ), 2]` verifying threshold sharpness for spectral shifts,
   Gaussian quantiles, Frobenius-ball non-membership and robust StQP evaluation, and symmetric-box
   robust StQP evaluation.

## Main definitions

- `PaperLib.Matrix.frobeniusBall`: symmetric Frobenius-ball matrix uncertainty set.
- `PaperLib.Matrix.symmBox`: entrywise symmetric matrix box uncertainty set.

## Main results

- `PaperLib.Matrix.frobeniusBall_def`, `PaperLib.Matrix.mem_frobeniusBall_iff`,
  `PaperLib.Matrix.frobeniusBall_eq_empty_of_neg`, `PaperLib.Matrix.zero_mem_frobeniusBall`,
  `PaperLib.Matrix.dotProduct_mulVec_le_frobenius_mul_dotProduct_self`,
  `PaperLib.Matrix.frobenius_norm_vecMulVec_self`,
  `PaperLib.Matrix.exists_mem_frobeniusBall_dotProduct_mulVec_eq`,
  `PaperLib.Matrix.sSup_frobeniusBall_quadForm`, `PaperLib.Matrix.smul_one_notMem_frobeniusBall`,
  `PaperLib.Optimization.stqpVal_frobenius_robust_eq`.
- `PaperLib.Matrix.symmBox_def`, `PaperLib.Matrix.mem_symmBox_iff`,
  `PaperLib.Matrix.sSup_symmBox_quadForm`, `PaperLib.Matrix.sSup_symmBox_add_quadForm`,
  `PaperLib.Optimization.stqpVal_symmBox_robust_eq`,
  `PaperLib.Optimization.stqpVal_symmBox_add_robust_eq`.
- `PaperLib.Matrix.IsHermitian.posSemidef_add_smul_one_iff`,
  `PaperLib.Matrix.IsHermitian.posSemidef_add_smul_quantile_gaussianReal_iff`.

## References

- I. M. Bomze, *On Standard Quadratic Optimization Problems*, J. Global Optim. 13 (1998), 369–387,
  `doi:10.1023/a:1008369322970`.
- I. M. Bomze and E. de Klerk, *Solving Standard Quadratic Optimization Problems via Linear,
  Semidefinite and Copositive Programming*, J. Global Optim. 24 (2002), 163–185,
  `doi:10.1023/a:1020209017701`.
- D. Goldfarb and G. Iyengar, *Robust Portfolio Selection Problems*, Math. Oper. Res. 28 (2003),
  1–38, `doi:10.1287/moor.28.1.1.14260`.
- A. Ben-Tal, L. El Ghaoui, and A. Nemirovski, *Robust Optimization*, Princeton University Press,
  2009, `doi:10.1515/9781400831050`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open ProbabilityTheory MeasureTheory
open scoped InnerProductSpace Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Frobenius-ball matrix uncertainty set and robust counterpart -/

section FrobeniusBall

open scoped Matrix.Norms.Frobenius

/-- Symmetric Frobenius-ball matrix uncertainty set `{U : Matrix ι ι ℝ | U.IsHermitian ∧ ‖U‖ ≤ ρ}`
of radius `ρ` with respect to the Frobenius norm `Matrix.Norms.Frobenius`. -/
@[expose] def frobeniusBall (ι : Type*) [Fintype ι] (ρ : ℝ) : Set (Matrix ι ι ℝ) :=
  {U | U.IsHermitian ∧ ‖U‖ ≤ ρ}

/-- Definitional unfolding of `PaperLib.Matrix.frobeniusBall`. -/
theorem frobeniusBall_def (ι : Type*) [Fintype ι] (ρ : ℝ) :
    frobeniusBall ι ρ = {U | U.IsHermitian ∧ ‖U‖ ≤ ρ} :=
  rfl

/-- Membership characterization for `PaperLib.Matrix.frobeniusBall`. -/
@[simp, grind =]
theorem mem_frobeniusBall_iff {ι : Type*} [Fintype ι] {ρ : ℝ} {U : Matrix ι ι ℝ} :
    U ∈ frobeniusBall ι ρ ↔ U.IsHermitian ∧ ‖U‖ ≤ ρ :=
  Iff.rfl

/-- For negative radius `ρ < 0`, `PaperLib.Matrix.frobeniusBall ι ρ` is empty. -/
theorem frobeniusBall_eq_empty_of_neg {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : ρ < 0) :
    frobeniusBall ι ρ = ∅ := by
  ext U
  simp only [mem_frobeniusBall_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  linarith [norm_nonneg U]

/-- For nonnegative radius `0 ≤ ρ`, the zero matrix belongs to
`PaperLib.Matrix.frobeniusBall ι ρ`. -/
theorem zero_mem_frobeniusBall {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Matrix ι ι ℝ) ∈ frobeniusBall ι ρ :=
  ⟨isHermitian_zero, by simpa using hρ⟩

/-- Rank-one Frobenius norm identity `‖Matrix.vecMulVec x x‖ = x ⬝ᵥ x`. -/
theorem frobenius_norm_vecMulVec_self {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖Matrix.vecMulVec x x‖ = x ⬝ᵥ x := by
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hsq : ‖Matrix.vecMulVec x x‖ ^ 2 = (x ⬝ᵥ x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.vecMulVec_apply, dotProduct, sq]
    calc
      ∑ i : ι, ∑ j : ι, x i * x j * (x i * x j)
          = ∑ i : ι, ∑ j : ι, (x i * x i) * (x j * x j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : ι, x i * x i) * (∑ j : ι, x j * x j) := (Finset.sum_mul_sum _ _ _ _).symm
  exact (pow_left_inj₀ (norm_nonneg _) hxx_nonneg two_ne_zero).mp hsq

/-- Cauchy–Schwarz Frobenius upper bound: `x ⬝ᵥ (U *ᵥ x) ≤ ‖U‖ * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_frobenius_mul_dotProduct_self {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (U *ᵥ x) ≤ ‖U‖ * (x ⬝ᵥ x) := by
  have hinner : x ⬝ᵥ (U *ᵥ x) = ⟪Matrix.vecMulVec x x, U⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner, ← frobenius_norm_vecMulVec_self x, mul_comm ‖U‖]
  exact real_inner_le_norm (Matrix.vecMulVec x x) U

/-- **Exact Frobenius-ball worst-case attainment**: for `x ≠ 0` and `0 ≤ ρ`, the rank-one matrix
`U_x := (ρ / (x ⬝ᵥ x)) • Matrix.vecMulVec x x` lies in `frobeniusBall ι ρ` and satisfies
`x ⬝ᵥ (U_x *ᵥ x) = ρ * (x ⬝ᵥ x)`. -/
theorem exists_mem_frobeniusBall_dotProduct_mulVec_eq {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ U ∈ frobeniusBall ι ρ, x ⬝ᵥ (U *ᵥ x) = ρ * (x ⬝ᵥ x) := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hsum := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    simpa only [dotProduct] using hsum
  set U : Matrix ι ι ℝ := (ρ / (x ⬝ᵥ x)) • Matrix.vecMulVec x x
  have hU_herm : U.IsHermitian := by
    have hvec_herm : (Matrix.vecMulVec x x).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_trivial]
    exact hvec_herm.smul (IsSelfAdjoint.all (ρ / (x ⬝ᵥ x)))
  have hU_norm : ‖U‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hxx_pos.le),
      frobenius_norm_vecMulVec_self x, div_mul_cancel₀ ρ hxx_pos.ne']
  refine ⟨U, ⟨hU_herm, hU_norm⟩, ?_⟩
  simp only [U, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.vecMulVec_mulVec,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [← mul_assoc, div_mul_cancel₀ ρ hxx_pos.ne']

/-- **Pointwise Frobenius-ball robustification**: for `x ≠ 0` and `0 ≤ ρ`,
`sSup ((fun U ↦ x ⬝ᵥ ((Q + U) *ᵥ x)) '' frobeniusBall ι ρ) = x ⬝ᵥ ((Q + ρ • 1) *ᵥ x)`. -/
theorem sSup_frobeniusBall_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {x : ι → ℝ} (hx : x ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun U ↦ x ⬝ᵥ ((Q + U) *ᵥ x)) '' frobeniusBall ι ρ) = x ⬝ᵥ ((Q + ρ • 1) *ᵥ x) := by
  obtain ⟨U₀, hU₀_mem, hU₀_eq⟩ := exists_mem_frobeniusBall_dotProduct_mulVec_eq hx hρ
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hrhs_eq : x ⬝ᵥ ((Q + ρ • (1 : Matrix ι ι ℝ)) *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) + ρ * (x ⬝ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hgreatest : IsGreatest ((fun U ↦ x ⬝ᵥ ((Q + U) *ᵥ x)) '' frobeniusBall ι ρ)
      (x ⬝ᵥ ((Q + ρ • (1 : Matrix ι ι ℝ)) *ᵥ x)) := by
    refine ⟨⟨U₀, hU₀_mem, ?_⟩, ?_⟩
    · dsimp only
      rw [Matrix.add_mulVec, dotProduct_add, hU₀_eq, hrhs_eq]
    · rintro _ ⟨U, hU, rfl⟩
      dsimp only
      rw [Matrix.add_mulVec, dotProduct_add, hrhs_eq]
      exact add_le_add le_rfl
        ((dotProduct_mulVec_le_frobenius_mul_dotProduct_self U x).trans
          (mul_le_mul_of_nonneg_right hU.2 hxx_nonneg))
  exact hgreatest.csSup_eq

/-- For `1 < Fintype.card ι` and `0 < ρ`, the worst-case equivalent diagonal shift `ρ • 1` does
not belong to `PaperLib.Matrix.frobeniusBall ι ρ` because
`‖ρ • 1‖_F = ρ * √(Fintype.card ι) > ρ`. -/
theorem smul_one_notMem_frobeniusBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • (1 : Matrix ι ι ℝ) ∉ frobeniusBall ι ρ := by
  intro hmem
  have hle : ‖ρ • (1 : Matrix ι ι ℝ)‖ ≤ ρ := (mem_frobeniusBall_iff.mp hmem).2
  have hsq_one : ‖(1 : Matrix ι ι ℝ)‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.one_apply]
    simp
  have hsq_le : ‖ρ • (1 : Matrix ι ι ℝ)‖ ^ 2 ≤ ρ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow, hsq_one] at hsq_le
  have hcard' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
  nlinarith [sq_pos_of_pos hρ]

end FrobeniusBall

/-! ### Entrywise symmetric box uncertainty set and robust counterpart -/

section SymmBox

/-- Entrywise symmetric box uncertainty set
`{M : Matrix ι ι ℝ | M.IsHermitian ∧ ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j}`. -/
@[expose] def symmBox (ι : Type*) (L U : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {M | M.IsHermitian ∧ ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j}

/-- Definitional unfolding of `PaperLib.Matrix.symmBox`. -/
theorem symmBox_def (ι : Type*) (L U : Matrix ι ι ℝ) :
    symmBox ι L U = {M | M.IsHermitian ∧ ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j} :=
  rfl

/-- Membership characterization for `PaperLib.Matrix.symmBox`. -/
@[grind =]
theorem mem_symmBox_iff {ι : Type*} {L U M : Matrix ι ι ℝ} :
    M ∈ symmBox ι L U ↔ M.IsHermitian ∧ ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j :=
  Iff.rfl

/-- **Pointwise symmetric-box supremum**: when `U.IsHermitian`, `∀ i j, L i j ≤ U i j`, and
`∀ i, 0 ≤ x i`, the supremum of `x ⬝ᵥ (M *ᵥ x)` over `M ∈ symmBox ι L U` equals
`x ⬝ᵥ (U *ᵥ x)`. -/
theorem sSup_symmBox_quadForm {ι : Type*} [Fintype ι] {L U : Matrix ι ι ℝ}
    (hU : U.IsHermitian) (hLU : ∀ i j, L i j ≤ U i j) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sSup ((fun M ↦ x ⬝ᵥ (M *ᵥ x)) '' symmBox ι L U) = x ⬝ᵥ (U *ᵥ x) := by
  have hU_mem : U ∈ symmBox ι L U := ⟨hU, fun i j ↦ ⟨hLU i j, le_rfl⟩⟩
  have hgreatest : IsGreatest ((fun M ↦ x ⬝ᵥ (M *ᵥ x)) '' symmBox ι L U) (x ⬝ᵥ (U *ᵥ x)) := by
    refine ⟨⟨U, hU_mem, rfl⟩, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hcoeff : 0 ≤ x i * x j := mul_nonneg (hx i) (hx j)
    calc
      x i * (M i j * x j) = (x i * x j) * M i j := by ring
      _ ≤ (x i * x j) * U i j := mul_le_mul_of_nonneg_left ((hM.2 i j).2) hcoeff
      _ = x i * (U i j * x j) := by ring
  exact hgreatest.csSup_eq

/-- **Pointwise additive symmetric-box supremum**: when `U.IsHermitian`, `∀ i j, L i j ≤ U i j`,
and `∀ i, 0 ≤ x i`, the supremum of `x ⬝ᵥ ((Q + M) *ᵥ x)` over `M ∈ symmBox ι L U` equals
`x ⬝ᵥ ((Q + U) *ᵥ x)`. -/
theorem sSup_symmBox_add_quadForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) {L U : Matrix ι ι ℝ}
    (hU : U.IsHermitian) (hLU : ∀ i j, L i j ≤ U i j) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sSup ((fun M ↦ x ⬝ᵥ ((Q + M) *ᵥ x)) '' symmBox ι L U) = x ⬝ᵥ ((Q + U) *ᵥ x) := by
  have hU_mem : U ∈ symmBox ι L U := ⟨hU, fun i j ↦ ⟨hLU i j, le_rfl⟩⟩
  have hgreatest : IsGreatest ((fun M ↦ x ⬝ᵥ ((Q + M) *ᵥ x)) '' symmBox ι L U)
      (x ⬝ᵥ ((Q + U) *ᵥ x)) := by
    refine ⟨⟨U, hU_mem, rfl⟩, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    dsimp only
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
    refine add_le_add le_rfl ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hcoeff : 0 ≤ x i * x j := mul_nonneg (hx i) (hx j)
    calc
      x i * (M i j * x j) = (x i * x j) * M i j := by ring
      _ ≤ (x i * x j) * U i j := mul_le_mul_of_nonneg_left ((hM.2 i j).2) hcoeff
      _ = x i * (U i j * x j) := by ring
  exact hgreatest.csSup_eq

end SymmBox

end PaperLib.Matrix

namespace PaperLib.Optimization

/-- **Frobenius-ball robust StQP equivalence**: for a finite index type `ι` and `0 ≤ ρ`,
`sInf ((fun x ↦ sSup ((fun U ↦ x ⬝ᵥ ((Q + U) *ᵥ x)) '' PaperLib.Matrix.frobeniusBall ι ρ)) ''
  piStdSimplex ι) = stqpVal (Q + ρ • 1)`. -/
theorem stqpVal_frobenius_robust_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sInf ((fun x ↦ sSup ((fun U ↦ x ⬝ᵥ ((Q + U) *ᵥ x)) '' PaperLib.Matrix.frobeniusBall ι ρ)) ''
        piStdSimplex ι) =
      stqpVal (Q + ρ • 1) := by
  have himg : (fun x ↦ sSup ((fun U ↦ x ⬝ᵥ ((Q + U) *ᵥ x)) '' PaperLib.Matrix.frobeniusBall ι ρ)) ''
        piStdSimplex ι =
      (fun x : ι → ℝ ↦ x ⬝ᵥ ((Q + ρ • (1 : Matrix ι ι ℝ)) *ᵥ x)) '' piStdSimplex ι :=
    Set.image_congr fun x hx ↦
      PaperLib.Matrix.sSup_frobeniusBall_quadForm Q (ne_zero_of_mem_piStdSimplex hx) hρ
  rw [himg, stqpVal_def]

/-- **Symmetric-box robust StQP equivalence**: for a finite index type `ι`, symmetric upper bound
`U.IsHermitian`, and `∀ i j, L i j ≤ U i j`,
`sInf ((fun x ↦ sSup ((fun M ↦ x ⬝ᵥ (M *ᵥ x)) '' PaperLib.Matrix.symmBox ι L U)) '' piStdSimplex ι)
  = stqpVal U`. -/
theorem stqpVal_symmBox_robust_eq {ι : Type*} [Fintype ι] {L U : Matrix ι ι ℝ}
    (hU : U.IsHermitian) (hLU : ∀ i j, L i j ≤ U i j) :
    sInf ((fun x ↦ sSup ((fun M ↦ x ⬝ᵥ (M *ᵥ x)) '' PaperLib.Matrix.symmBox ι L U)) ''
        piStdSimplex ι) =
      stqpVal U := by
  have himg : (fun x ↦ sSup ((fun M ↦ x ⬝ᵥ (M *ᵥ x)) '' PaperLib.Matrix.symmBox ι L U)) ''
        piStdSimplex ι =
      (fun x : ι → ℝ ↦ x ⬝ᵥ (U *ᵥ x)) '' piStdSimplex ι :=
    Set.image_congr fun x hx ↦
      PaperLib.Matrix.sSup_symmBox_quadForm hU hLU (mem_piStdSimplex_iff.mp hx).nonneg
  rw [himg, stqpVal_def]

/-- **Additive symmetric-box robust StQP equivalence**: for a finite index type `ι`, nominal matrix
`Q`, symmetric upper perturbation `U.IsHermitian`, and `∀ i j, L i j ≤ U i j`,
`sInf ((fun x ↦ sSup ((fun M ↦ x ⬝ᵥ ((Q + M) *ᵥ x)) '' PaperLib.Matrix.symmBox ι L U)) ''
  piStdSimplex ι) = stqpVal (Q + U)`. -/
theorem stqpVal_symmBox_add_robust_eq {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    {L U : Matrix ι ι ℝ} (hU : U.IsHermitian) (hLU : ∀ i j, L i j ≤ U i j) :
    sInf ((fun x ↦ sSup ((fun M ↦ x ⬝ᵥ ((Q + M) *ᵥ x)) '' PaperLib.Matrix.symmBox ι L U)) ''
        piStdSimplex ι) =
      stqpVal (Q + U) := by
  have himg : (fun x ↦ sSup ((fun M ↦ x ⬝ᵥ ((Q + M) *ᵥ x)) '' PaperLib.Matrix.symmBox ι L U)) ''
        piStdSimplex ι =
      (fun x : ι → ℝ ↦ x ⬝ᵥ ((Q + U) *ᵥ x)) '' piStdSimplex ι :=
    Set.image_congr fun x hx ↦
      PaperLib.Matrix.sSup_symmBox_add_quadForm Q hU hLU (mem_piStdSimplex_iff.mp hx).nonneg
  rw [himg, stqpVal_def]

end PaperLib.Optimization

/-! ### Spectral shift PSD threshold and Gaussian-quantile criterion -/

namespace PaperLib.Matrix

open _root_.Matrix

section SpectralShift

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, Q.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin, toLpLin_apply,
    dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_sq_eq_dotProduct_self {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [dotProduct, sq]

/-- **Spectral shift PSD criterion**: for a real symmetric (`IsHermitian`) matrix `Q` on a nonempty
finite index type `ι` and a scalar `c : ℝ`, `Q + c • 1` is positive semidefinite if and only if
`0 ≤ λ_min(Q) + c`. -/
theorem IsHermitian.posSemidef_add_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (c : ℝ) :
    (Q + c • (1 : Matrix ι ι ℝ)).PosSemidef ↔
      0 ≤ hQ.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ + c := by
  set idx : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  constructor
  · intro hQc
    have hT := isSymmetric_toEuclideanLin_iff.mpr hQ
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set u : EuclideanSpace ℝ ι := b idx
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      rw [← norm_sq_eq_dotProduct_self u, hu_norm, one_pow]
    have hQu : Q.toEuclideanLin u = hQ.eigenvalues₀ idx • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    have hquad : u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) = hQ.eigenvalues₀ idx := by
      rw [← inner_toEuclideanLin_eq_dotProduct_mulVec Q u, hQu, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hnonneg : 0 ≤ u.ofLp ⬝ᵥ ((Q + c • (1 : Matrix ι ι ℝ)) *ᵥ u.ofLp) := by
      simpa only [star_trivial] using hQc.dotProduct_mulVec_nonneg u.ofLp
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hquad, hu_dot, mul_one] at hnonneg
    exact hnonneg
  · intro hc
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQ.add (isHermitian_one.smul (IsSelfAdjoint.all c)), fun x ↦ ?_⟩
    simp only [star_trivial]
    set u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hray := hQ.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin u
    rw [inner_toEuclideanLin_eq_dotProduct_mulVec Q u, norm_sq_eq_dotProduct_self u] at hray
    have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
      simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    nlinarith

/-- **Gaussian-quantile spectral-shift PSD criterion**: for a real symmetric matrix `Q` on a
nonempty finite index type `ι` with `λ_min(Q) < 0`, positive scale `0 < s`, and interior
confidence level `α ∈ Set.Ioo 0 1`, `Q + (s * (gaussianReal 0 1).quantile α) • 1` is positive
semidefinite if and only if `cdf (gaussianReal 0 1) (|λ_min(Q)| / s) ≤ α`. -/
theorem IsHermitian.posSemidef_add_smul_quantile_gaussianReal_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) {s : ℝ} (hs : 0 < s)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : hQ.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0) :
    (Q + (s * (ProbabilityTheory.gaussianReal 0 1).quantile α) •
        (1 : Matrix ι ι ℝ)).PosSemidef ↔
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (|hQ.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| / s) ≤ α := by
  set lamMin := hQ.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [IsHermitian.posSemidef_add_smul_one_iff hQ]
  have hΦ : ProbabilityTheory.IsCdf (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) :=
    ProbabilityTheory.isCdf_cdf (ProbabilityTheory.gaussianReal 0 1)
  have hnull : NullSingletonClass (ProbabilityTheory.gaussianReal (0 : ℝ) 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hΦ_cont : Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hΦ_strict : StrictMono (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hlin : (0 ≤ lamMin + s * (ProbabilityTheory.gaussianReal 0 1).quantile α) ↔
      |lamMin| / s ≤ (ProbabilityTheory.gaussianReal 0 1).quantile α := by
    rw [abs_of_neg hmin, div_le_iff₀' hs]
    constructor <;> intro h <;> linarith
  rw [hlin, ← ProbabilityTheory.genInvCdf_cdf,
    ← ProbabilityTheory.upperInvCdf_eq_genInvCdf_of_strictMono hΦ hΦ_cont hΦ_strict hα.1 hα.2,
    hΦ.le_upperInvCdf_iff hΦ_cont hα.1 hα.2]

end SpectralShift

/-! ### `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

private lemma eigenvalues₀_diagonal_fin_two_indefinite :
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 2]
    let hQ₀ : Q₀.IsHermitian := Matrix.isHermitian_diagonal _
    hQ₀.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 ∧
      hQ₀.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -1 := by
  dsimp only
  set Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 2]
  set hQ₀ : Q₀.IsHermitian := Matrix.isHermitian_diagonal _
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hQe₀ : Q₀.toEuclideanLin e₀ = (-1 : ℝ) • e₀ := by
    ext j
    fin_cases j <;> simp [Q₀, e₀, toEuclideanLin, toLpLin_apply]
  have hQe₁ : Q₀.toEuclideanLin e₁ = (2 : ℝ) • e₁ := by
    ext j
    fin_cases j <;> simp [Q₀, e₁, toEuclideanLin, toLpLin_apply]
  have hmax_le : hQ₀.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 :=
    Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ by fin_cases i <;> norm_num
  have hle_max : 2 ≤ hQ₀.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hup := hQ₀.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₁
    rw [hQe₁, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm] at hup
    linarith
  have hle_min : (-1 : ℝ) ≤ hQ₀.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Matrix.le_eigenvalues₀_last_diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmin_le : hQ₀.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ -1 := by
    have hlo := hQ₀.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₀
    rw [hQe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm] at hlo
    linarith
  exact ⟨le_antisymm hmax_le hle_max, le_antisymm hmin_le hle_min⟩

/-- **Indefinite `Fin 2` robustness and spectral-threshold witnesses** for
`Q₀ = Matrix.diagonal ![(-1 : ℝ), 2]`:
1. `Q₀` is symmetric with `λ_max(Q₀) = 2`, `λ_min(Q₀) = -1`, and neither `Q₀` nor `-Q₀` is PSD.
2. Spectral-shift sharpness: `(Q₀ + (1 : ℝ) • 1).PosSemidef` holds while
   `¬ (Q₀ + (1 / 2 : ℝ) • 1).PosSemidef`.
3. Gaussian-quantile sharpness at `s = 1`: for `α₀ = cdf (gaussianReal 0 1) 1 ∈ (0, 1)`,
   `(Q₀ + (1 * (gaussianReal 0 1).quantile α₀) • 1).PosSemidef` holds, whereas at `α₁ = 1 / 2`,
   `¬ (Q₀ + (1 * (gaussianReal 0 1).quantile (1 / 2)) • 1).PosSemidef`.
4. Frobenius non-membership and robust StQP evaluation:
   `(1 : ℝ) • 1 ∉ frobeniusBall (Fin 2) 1` and the Frobenius-ball robust StQP value equals `0`.
5. Symmetric-box robust StQP evaluation with `L₀ = Matrix.diagonal ![(-2 : ℝ), 1]` and `U₀ = Q₀`
   equals `-1`. -/
private theorem fin_two_indefinite_diag_robust_and_spectral_witness :
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 2]
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-2 : ℝ), 1]
    let α₀ : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    ∃ hQ₀ : Q₀.IsHermitian,
      hQ₀.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 ∧
      hQ₀.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -1 ∧
      ¬ Q₀.PosSemidef ∧
      ¬ (-Q₀).PosSemidef ∧
      (Q₀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      ¬ (Q₀ + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      α₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Q₀ + (1 * (ProbabilityTheory.gaussianReal 0 1).quantile α₀) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      ¬ (Q₀ + (1 * (ProbabilityTheory.gaussianReal 0 1).quantile (1 / 2)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ frobeniusBall (Fin 2) 1 ∧
      sInf ((fun x ↦ sSup ((fun U ↦ x ⬝ᵥ ((Q₀ + U) *ᵥ x)) '' frobeniusBall (Fin 2) 1)) ''
        PaperLib.Optimization.piStdSimplex (Fin 2)) = 0 ∧
      sInf ((fun x ↦ sSup ((fun M ↦ x ⬝ᵥ (M *ᵥ x)) '' symmBox (Fin 2) L₀ Q₀)) ''
        PaperLib.Optimization.piStdSimplex (Fin 2)) = -1 := by
  dsimp only
  set Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 2]
  set L₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-2 : ℝ), 1]
  set α₀ : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
  set hQ₀ : Q₀.IsHermitian := Matrix.isHermitian_diagonal _
  obtain ⟨hmax, hmin⟩ := eigenvalues₀_diagonal_fin_two_indefinite
  have hnot_psd : ¬ Q₀.PosSemidef := fun h ↦ by
    have h0 := h.dotProduct_mulVec_nonneg ![1, 0]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q₀,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  have hnot_neg_psd : ¬ (-Q₀).PosSemidef := fun h ↦ by
    have h1 := h.dotProduct_mulVec_nonneg ![0, 1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_two, Q₀,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    norm_num at h1
  have hshift1 : (Q₀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [IsHermitian.posSemidef_add_smul_one_iff hQ₀, hmin]
    norm_num
  have hshift_half : ¬ (Q₀ + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [IsHermitian.posSemidef_add_smul_one_iff hQ₀, hmin]
    norm_num
  have hα₀_mem : α₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 1,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1⟩
  have hmin_neg : hQ₀.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
    rw [hmin]
    norm_num
  have hq_pos : (Q₀ + (1 * (ProbabilityTheory.gaussianReal 0 1).quantile α₀) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [IsHermitian.posSemidef_add_smul_quantile_gaussianReal_iff hQ₀ zero_lt_one hα₀_mem hmin_neg,
      hmin]
    norm_num [α₀]
  have hq_half : ¬ (Q₀ + (1 * (ProbabilityTheory.gaussianReal 0 1).quantile (1 / 2)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [IsHermitian.posSemidef_add_smul_quantile_gaussianReal_iff hQ₀ zero_lt_one
      (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) hmin_neg, hmin]
    norm_num
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one
  have hnot_frob : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ frobeniusBall (Fin 2) 1 :=
    smul_one_notMem_frobeniusBall (ι := Fin 2) (by decide) zero_lt_one
  have hfrob_val :
      sInf ((fun x ↦ sSup ((fun U ↦ x ⬝ᵥ ((Q₀ + U) *ᵥ x)) '' frobeniusBall (Fin 2) 1)) ''
          PaperLib.Optimization.piStdSimplex (Fin 2)) = 0 := by
    rw [PaperLib.Optimization.stqpVal_frobenius_robust_eq Q₀ zero_le_one]
    refine le_antisymm ?_ ?_
    · have hle :=
        PaperLib.Optimization.stqpVal_le_diag (Q₀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
      simpa [Q₀] using hle
    · rw [PaperLib.Optimization.le_stqpVal_iff]
      intro x _
      simpa only [star_trivial] using hshift1.dotProduct_mulVec_nonneg x
  have hbox_val :
      sInf ((fun x ↦ sSup ((fun M ↦ x ⬝ᵥ (M *ᵥ x)) '' symmBox (Fin 2) L₀ Q₀)) ''
          PaperLib.Optimization.piStdSimplex (Fin 2)) = -1 := by
    have hLU : ∀ i j : Fin 2, L₀ i j ≤ Q₀ i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [L₀, Q₀]
    rw [PaperLib.Optimization.stqpVal_symmBox_robust_eq hQ₀ hLU]
    refine le_antisymm ?_ ?_
    · have hle := PaperLib.Optimization.stqpVal_le_diag Q₀ 0
      simpa [Q₀] using hle
    · rw [PaperLib.Optimization.le_stqpVal_iff]
      intro x hx
      have hx' := PaperLib.Optimization.mem_piStdSimplex_iff.mp hx
      have hquad : x ⬝ᵥ (Q₀ *ᵥ x) = -(x 0 ^ 2) + 2 * x 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q₀,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hx0_le : x 0 ≤ 1 := hx'.le_one 0
      have hx0_sq : x 0 ^ 2 ≤ 1 := by nlinarith [hx'.nonneg 0]
      nlinarith [sq_nonneg (x 1)]
  exact ⟨hQ₀, hmax, hmin, hnot_psd, hnot_neg_psd, hshift1, hshift_half, hα₀_mem, hq_pos, hq_half,
    hnot_frob, hfrob_val, hbox_val⟩

end Witnesses

end PaperLib.Matrix
