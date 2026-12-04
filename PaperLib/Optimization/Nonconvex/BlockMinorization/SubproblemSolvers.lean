module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Optimization.Nonconvex.BlockMinorization.Surrogates
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Constrained BMM Frobenius-Ball Subproblem Solvers: Water-Filling and Projected Majorization

Reusable closed-form and spectral Frobenius-ball subproblem solvers for cyclic block
minorization-maximization (BMM).

## Main definitions

- `PaperLib.Optimization.frobBallQuadObj`: quadratic objective
  `Re tr(Wᴴ R W) - 2 Re tr(Wᴴ Q)`.
- `PaperLib.Optimization.waterfillParam`, `PaperLib.Optimization.frobBallQuadWaterfill`:
  unconditional spectral pseudoinverse water-filling multiplier and minimizer.
- `PaperLib.Optimization.frobBallMajorizedQuad`, `PaperLib.Optimization.frobBallMajorizedDual`,
  `PaperLib.Optimization.frobBallProj`: Loewner-majorized surrogate, dual multiplier, and
  Frobenius-ball projection.

## Main results

- `PaperLib.Optimization.isMinOn_frobBallQuadObj_of_kkt`,
  `PaperLib.Optimization.isMinOn_frobBallQuadObj_iff_kkt`,
  `PaperLib.Optimization.exists_kkt_frobBallQuadObj`: KKT optimality characterization and
  existence for `R.PosSemidef` and `0 < P`.
- `PaperLib.Optimization.exists_waterfill_param`, `PaperLib.Optimization.frobBallQuadWaterfill_mem`,
  `PaperLib.Optimization.isMinOn_frobBallQuadWaterfill`,
  `PaperLib.Optimization.eq_frobBallQuadWaterfill_of_isMinOn`,
  `PaperLib.Optimization.waterfillParam_eq_zero_of_le`,
  `PaperLib.Optimization.waterfillParam_pos_of_gt`: water-filling feasibility, optimality,
  `R.PosDef` uniqueness, and inactive/active regime split.
- `PaperLib.Optimization.frobBallMajorizedQuad_self`,
  `PaperLib.Optimization.frobBallMajorizedQuad_ge`, `PaperLib.Optimization.frobBallProj_mem`,
  `PaperLib.Optimization.isMinOn_frobBallProj`,
  `PaperLib.Optimization.isMinOn_frobBallMajorizedQuad`: Loewner majorization and projected
  optimality.

## References

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- G. Scutari, D. P. Palomar, and S. Barbarossa, *Asynchronous Iterative Water-Filling for Gaussian
  Frequency-Selective Interference Channels*, IEEE Transactions on Information Theory (2008),
  DOI `10.1109/tit.2008.924723`.
- M. Razaviyayn, M. Hong, and Z.-Q. Luo, *A Unified Convergence Analysis of Block Successive
  Minimization Methods for Nonsmooth Optimization*, SIAM Journal on Optimization **23** (2013),
  no. 2, 1126–1153, DOI `10.1137/120891009`.
-/

public section
noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace PaperLib.Optimization

private lemma re_coe_mul_ss (r : ℝ) (z : ℂ) : RCLike.re (Complex.ofReal r * z) = r * RCLike.re z :=
  Complex.re_ofReal_mul r z

private lemma star_self_eq_normSq_ss (z : ℂ) : star z * z = Complex.ofReal (‖z‖ ^ 2) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

private lemma re_star_self_eq_normSq_ss (z : ℂ) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
  rw [star_self_eq_normSq_ss, RCLike.re_to_complex, Complex.ofReal_re]

private lemma conjTranspose_ofReal_smul_ss {m n : Type*} (t : ℝ) (V : Matrix m n ℂ) :
    ((t : ℂ) • V)ᴴ = (t : ℂ) • Vᴴ := by
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]

private lemma posDef_det_isUnit_ss {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr hA.det_pos.ne'

private lemma re_trace_mul_nonneg_ss {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re ((A * B).trace) := by
  classical
  set S : Matrix n n ℂ := CFC.sqrt A
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSBS : (S * B * S).PosSemidef := by simpa only [hS.eq] using hB.mul_mul_conjTranspose_same S
  rw [show (A * B).trace = (S * B * S).trace by
    rw [← hsq, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B)], Matrix.trace]
  simp only [Matrix.diag_apply, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hSBS.diag_nonneg).1

private lemma re_trace_quad_nonneg_ss {m n : Type*} [Fintype m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (V : Matrix m n ℂ) :
    0 ≤ RCLike.re ((Vᴴ * R * V).trace) := by
  classical
  simpa using re_trace_mul_nonneg_ss PosSemidef.one (hR.conjTranspose_mul_mul_same V)

private lemma re_trace_conjTranspose_mul_self_nonneg_ss {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ RCLike.re ((Aᴴ * A).trace) := by
  classical
  simpa using re_trace_mul_nonneg_ss PosSemidef.one (posSemidef_conjTranspose_mul_self A)

private lemma re_trace_conjTranspose_mul_self_eq_zero_iff_ss {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : RCLike.re ((Aᴴ * A).trace) = 0 ↔ A = 0 := by
  have htr : RCLike.re ((Aᴴ * A).trace) = ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ re_star_self_eq_normSq_ss _
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _), sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h j i, fun h j i ↦ by simp [h]⟩

private lemma re_trace_conjTranspose_mul_comm_ss {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : RCLike.re ((Aᴴ * B).trace) = RCLike.re ((Bᴴ * A).trace) := by
  have hstar : star ((Aᴴ * B).trace) = (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simpa [Complex.star_def] using congrArg Complex.re hstar

private lemma re_trace_conjTranspose_mul_hermitian_comm_ss {m n : Type*} [Fintype m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.IsHermitian) (A B : Matrix m n ℂ) :
    RCLike.re ((Aᴴ * R * B).trace) = RCLike.re ((Bᴴ * R * A).trace) := by
  have hstar : star ((Aᴴ * R * B).trace) = (Bᴴ * R * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  simpa [Complex.star_def] using congrArg Complex.re hstar

/-! ### 1. Frobenius-ball quadratic minimization, unconditional PSD water-filling & projection -/

section FrobBallQuad

/-- Quadratic matrix objective `Re tr(Wᴴ R W) - 2 Re tr(Wᴴ Q)` minimized over the Frobenius ball
`{W | Re tr(Wᴴ W) ≤ P}`. -/
@[expose] def frobBallQuadObj {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m m ℂ) (Q W : Matrix m n ℂ) : ℝ :=
  RCLike.re ((Wᴴ * R * W).trace) - 2 * RCLike.re ((Wᴴ * Q).trace)

/-- Defining equation for `PaperLib.Optimization.frobBallQuadObj`. -/
theorem frobBallQuadObj_def {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) :
    frobBallQuadObj R Q =
      fun W ↦ RCLike.re ((Wᴴ * R * W).trace) - 2 * RCLike.re ((Wᴴ * Q).trace) := rfl

/-- Evaluation equation for `PaperLib.Optimization.frobBallQuadObj`. -/
@[grind =]
theorem frobBallQuadObj_apply {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m m ℂ) (Q W : Matrix m n ℂ) :
    frobBallQuadObj R Q W =
      RCLike.re ((Wᴴ * R * W).trace) - 2 * RCLike.re ((Wᴴ * Q).trace) := rfl

private lemma frobBallQuadObj_add_eq {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m m ℂ) (hR : R.IsHermitian) (Q W₀ Δ : Matrix m n ℂ) :
    frobBallQuadObj R Q (W₀ + Δ) = frobBallQuadObj R Q W₀ +
      RCLike.re ((Δᴴ * R * Δ).trace) + 2 * RCLike.re ((Δᴴ * (R * W₀ - Q)).trace) := by
  simp only [frobBallQuadObj_apply, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, map_add]
  rw [re_trace_conjTranspose_mul_hermitian_comm_ss hR W₀ Δ]
  simp only [Matrix.mul_sub, Matrix.trace_sub, map_sub, Matrix.mul_assoc]; ring

private lemma re_trace_add_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (W₀ V : Matrix m n ℂ) (t : ℝ) :
    RCLike.re (((W₀ + (t : ℂ) • V)ᴴ * (W₀ + (t : ℂ) • V)).trace) =
      RCLike.re ((W₀ᴴ * W₀).trace) + 2 * t * RCLike.re ((W₀ᴴ * V).trace) +
        t ^ 2 * RCLike.re ((Vᴴ * V).trace) := by
  rw [Matrix.conjTranspose_add, conjTranspose_ofReal_smul_ss]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, map_add, re_coe_mul_ss]
  rw [re_trace_conjTranspose_mul_comm_ss V W₀]; ring

private lemma frobBallQuadObj_kkt_gap_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.IsHermitian) (Q W W₀ : Matrix m n ℂ) (γ P : ℝ)
    (hstat : (R + (γ : ℂ) • 1) * W₀ = Q)
    (hcomp : γ * (RCLike.re ((W₀ᴴ * W₀).trace) - P) = 0) :
    frobBallQuadObj R Q W - frobBallQuadObj R Q W₀ =
      RCLike.re (((W - W₀)ᴴ * (R + (γ : ℂ) • 1) * (W - W₀)).trace) +
        γ * (P - RCLike.re ((Wᴴ * W).trace)) := by
  set Δ : Matrix m n ℂ := W - W₀
  have hW_eq : W = W₀ + Δ := by simp [Δ]
  have hgrad : R * W₀ - Q = -(γ : ℂ) • W₀ := by
    rw [← show R * W₀ + (γ : ℂ) • W₀ = Q by
      simpa [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] using hstat]; simp [neg_smul]
  have hnorm_id : RCLike.re ((Wᴴ * W).trace) = RCLike.re ((W₀ᴴ * W₀).trace) +
      2 * RCLike.re ((Δᴴ * W₀).trace) + RCLike.re ((Δᴴ * Δ).trace) := by
    have h1 := re_trace_add_conjTranspose_self W₀ Δ 1
    simp only [Complex.ofReal_one, one_smul, mul_one, one_mul, one_pow, ← hW_eq] at h1
    rw [h1, re_trace_conjTranspose_mul_comm_ss W₀ Δ]
  have hlin : 2 * RCLike.re ((Δᴴ * (R * W₀ - Q)).trace) = γ * (RCLike.re ((Δᴴ * Δ).trace) +
      (RCLike.re ((W₀ᴴ * W₀).trace) - RCLike.re ((Wᴴ * W).trace))) := by
    rw [hgrad, neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
      smul_eq_mul, map_neg, re_coe_mul_ss, hnorm_id]; ring
  have hΔR : RCLike.re ((Δᴴ * (R + (γ : ℂ) • 1) * Δ).trace) =
      RCLike.re ((Δᴴ * R * Δ).trace) + γ * RCLike.re ((Δᴴ * Δ).trace) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, map_add, re_coe_mul_ss]
  conv_lhs => rw [hW_eq, frobBallQuadObj_add_eq R hR Q W₀ Δ, hlin]
  rw [hΔR]
  have hcomp' : γ * RCLike.re ((W₀ᴴ * W₀).trace) = γ * P := by linarith
  linarith

private lemma isMinOn_frobBallQuadObj_of_kkt_aux {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (W₀ : Matrix m n ℂ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hstat : (R + (γ : ℂ) • 1) * W₀ = Q)
    (hcomp : γ * (RCLike.re ((W₀ᴴ * W₀).trace) - P) = 0) :
    IsMinOn (frobBallQuadObj R Q) {W | RCLike.re ((Wᴴ * W).trace) ≤ P} W₀ := by
  classical
  intro W hW
  have hgap := frobBallQuadObj_kkt_gap_eq hR.isHermitian Q W W₀ γ P hstat hcomp
  have hRγ : (R + (γ : ℂ) • 1).PosSemidef :=
    hR.add (PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hγ))
  have hquad := re_trace_quad_nonneg_ss hRγ (W - W₀)
  have hslack : 0 ≤ γ * (P - RCLike.re ((Wᴴ * W).trace)) := mul_nonneg hγ (sub_nonneg.mpr hW)
  change frobBallQuadObj R Q W₀ ≤ frobBallQuadObj R Q W
  linarith

/-- **KKT sufficiency for Frobenius-ball quadratic minimization.** If `R` is positive semidefinite
and `W₀` satisfies primal feasibility `Re tr(W₀ᴴ W₀) ≤ P`, stationarity `(R + γ I) W₀ = Q`, and
complementary slackness `γ (Re tr(W₀ᴴ W₀) - P) = 0` for some `γ ≥ 0`, then `W₀` minimizes
`frobBallQuadObj R Q` over `{W | Re tr(Wᴴ W) ≤ P}`. -/
theorem isMinOn_frobBallQuadObj_of_kkt {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (W₀ : Matrix m n ℂ)
    (hW₀ : RCLike.re ((W₀ᴴ * W₀).trace) ≤ P)
    {γ : ℝ} (hγ : 0 ≤ γ) (hstat : (R + (γ : ℂ) • 1) * W₀ = Q)
    (hcomp : γ * (RCLike.re ((W₀ᴴ * W₀).trace) - P) = 0) :
    RCLike.re ((W₀ᴴ * W₀).trace) ≤ P ∧
      IsMinOn (frobBallQuadObj R Q) {W | RCLike.re ((Wᴴ * W).trace) ≤ P} W₀ :=
  ⟨hW₀, isMinOn_frobBallQuadObj_of_kkt_aux hR Q W₀ hγ hstat hcomp⟩

/-- **KKT necessary and sufficient optimality conditions for Frobenius-ball quadratic
minimization.** For positive-semidefinite `R : Matrix m m ℂ` and strict radius bound `0 < P`
(Slater's condition), `W₀` is a global minimizer of `frobBallQuadObj R Q` in
`{W | Re tr(Wᴴ W) ≤ P}` if and only if `W₀` satisfies primal feasibility, `(R + γ I) W₀ = Q`,
and `γ (Re tr(W₀ᴴ W₀) - P) = 0` for some `γ ≥ 0`. -/
theorem isMinOn_frobBallQuadObj_iff_kkt {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P)
    (W₀ : Matrix m n ℂ) :
    (RCLike.re ((W₀ᴴ * W₀).trace) ≤ P ∧
      IsMinOn (frobBallQuadObj R Q) {W | RCLike.re ((Wᴴ * W).trace) ≤ P} W₀) ↔
      RCLike.re ((W₀ᴴ * W₀).trace) ≤ P ∧
        ∃ γ : ℝ, 0 ≤ γ ∧ (R + (γ : ℂ) • 1) * W₀ = Q ∧
          γ * (RCLike.re ((W₀ᴴ * W₀).trace) - P) = 0 := by
  classical
  refine ⟨fun ⟨hW₀, hmin⟩ ↦ ⟨hW₀, ?_⟩, fun ⟨hW₀, γ, hγ, hstat, hcomp⟩ ↦
    isMinOn_frobBallQuadObj_of_kkt hR Q W₀ hW₀ hγ hstat hcomp⟩
  have hstep : ∀ V : Matrix m n ℂ, ∀ t : ℝ, 0 < t →
      RCLike.re (((W₀ + (t : ℂ) • V)ᴴ * (W₀ + (t : ℂ) • V)).trace) ≤ P →
      0 ≤ t * RCLike.re ((Vᴴ * R * V).trace) + 2 * RCLike.re ((Vᴴ * (R * W₀ - Q)).trace) := by
    intro V t ht hball
    have hobj := hmin hball
    change frobBallQuadObj R Q W₀ ≤ frobBallQuadObj R Q (W₀ + (t : ℂ) • V) at hobj
    rw [frobBallQuadObj_add_eq R hR.isHermitian Q W₀ ((t : ℂ) • V),
      show ((t : ℂ) • V)ᴴ * R * ((t : ℂ) • V) = Complex.ofReal (t ^ 2) • (Vᴴ * R * V) by
        rw [conjTranspose_ofReal_smul_ss, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, ← Complex.ofReal_mul, sq],
      show ((t : ℂ) • V)ᴴ * (R * W₀ - Q) = (t : ℂ) • (Vᴴ * (R * W₀ - Q)) by
        rw [conjTranspose_ofReal_smul_ss, Matrix.smul_mul],
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      re_coe_mul_ss, re_coe_mul_ss] at hobj
    exact nonneg_of_mul_nonneg_right (by linarith) ht
  rcases hW₀.lt_or_eq with hlt | heq
  · refine ⟨0, le_rfl, ?_, by ring⟩
    simp only [Complex.ofReal_zero, zero_smul, add_zero]
    set Z : Matrix m n ℂ := R * W₀ - Q
    by_contra hne
    have hZpos : 0 < RCLike.re ((Zᴴ * Z).trace) :=
      (re_trace_conjTranspose_mul_self_nonneg_ss Z).lt_of_ne'
        (mt (re_trace_conjTranspose_mul_self_eq_zero_iff_ss Z).mp (sub_ne_zero.mpr hne))
    have hZRZ := re_trace_quad_nonneg_ss hR Z
    set δ : ℝ := P - RCLike.re ((W₀ᴴ * W₀).trace)
    have hδ : 0 < δ := sub_pos.mpr hlt
    set t : ℝ := min (δ / (2 * |RCLike.re ((W₀ᴴ * Z).trace)| + RCLike.re ((Zᴴ * Z).trace) + 1))
      (min 1 (RCLike.re ((Zᴴ * Z).trace) / (RCLike.re ((Zᴴ * R * Z).trace) + 1)))
    have ht_pos : 0 < t := by positivity
    have ht_le1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_ball : RCLike.re (((W₀ + (t : ℂ) • (-Z))ᴴ * (W₀ + (t : ℂ) • (-Z))).trace) ≤ P := by
      rw [re_trace_add_conjTranspose_self]
      simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.trace_neg, map_neg]
      have ht_d : t * (2 * |RCLike.re ((W₀ᴴ * Z).trace)| + RCLike.re ((Zᴴ * Z).trace) + 1) ≤ δ :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
          (div_mul_cancel₀ _ (by positivity)).le
      have hsq_le : t ^ 2 ≤ t := by nlinarith
      have h2_le : -RCLike.re ((W₀ᴴ * Z).trace) ≤ |RCLike.re ((W₀ᴴ * Z).trace)| := neg_le_abs _
      nlinarith
    have hs1 := hstep (-Z) t ht_pos ht_ball
    rw [show ((-Z)ᴴ * R * (-Z)).trace = (Zᴴ * R * Z).trace by simp,
      show ((-Z)ᴴ * (R * W₀ - Q)).trace = -(Zᴴ * Z).trace by
        change ((-Z)ᴴ * Z).trace = -(Zᴴ * Z).trace; simp, map_neg] at hs1
    have ht_obj : t * (RCLike.re ((Zᴴ * R * Z).trace) + 1) ≤ RCLike.re ((Zᴴ * Z).trace) :=
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans (div_mul_cancel₀ _ (by positivity)).le
    linarith
  · have hcone : ∀ V : Matrix m n ℂ, RCLike.re ((W₀ᴴ * V).trace) < 0 →
        0 ≤ RCLike.re ((Vᴴ * (R * W₀ - Q)).trace) := by
      intro V hWV
      have hVV : 0 < RCLike.re ((Vᴴ * V).trace) :=
        (re_trace_conjTranspose_mul_self_nonneg_ss V).lt_of_ne' fun h0 ↦ by
          rw [(re_trace_conjTranspose_mul_self_eq_zero_iff_ss V).mp h0] at hWV; simp at hWV
      have hVRV := re_trace_quad_nonneg_ss hR V
      by_contra hneg; rw [not_le] at hneg
      set t : ℝ := min (-RCLike.re ((W₀ᴴ * V).trace) / RCLike.re ((Vᴴ * V).trace))
        (-RCLike.re ((Vᴴ * (R * W₀ - Q)).trace) / (RCLike.re ((Vᴴ * R * V).trace) + 1))
      have ht_pos : 0 < t :=
        lt_min (div_pos (neg_pos.mpr hWV) hVV) (div_pos (neg_pos.mpr hneg) (by linarith))
      have ht_ball : RCLike.re (((W₀ + (t : ℂ) • V)ᴴ * (W₀ + (t : ℂ) • V)).trace) ≤ P := by
        rw [re_trace_add_conjTranspose_self, heq]
        have ht1 : t * RCLike.re ((Vᴴ * V).trace) ≤ -RCLike.re ((W₀ᴴ * V).trace) :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hVV.le).trans
            (div_mul_cancel₀ _ hVV.ne').le
        nlinarith
      have hs1 := hstep V t ht_pos ht_ball
      have ht2 :
          t * (RCLike.re ((Vᴴ * R * V).trace) + 1) ≤ -RCLike.re ((Vᴴ * (R * W₀ - Q)).trace) :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
          (div_mul_cancel₀ _ (by positivity)).le
      linarith
    set γ : ℝ := -RCLike.re ((W₀ᴴ * (R * W₀ - Q)).trace) / P
    have hγ_nonneg : 0 ≤ γ := by
      have h1 := hcone (-W₀)
        (by rw [Matrix.mul_neg, Matrix.trace_neg, map_neg, heq]; exact neg_neg_of_pos hP)
      simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, map_neg,
        Left.nonneg_neg_iff] at h1
      exact div_nonneg (neg_nonneg.mpr h1) (le_of_lt hP)
    refine ⟨γ, hγ_nonneg, ?_, by rw [heq, sub_self, mul_zero]⟩
    set Z : Matrix m n ℂ := (R + (γ : ℂ) • 1) * W₀ - Q
    have hZ_eq : Z = (R * W₀ - Q) + (γ : ℂ) • W₀ := by
      simp only [Z, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]; abel
    have hWZ : RCLike.re ((W₀ᴴ * Z).trace) = 0 := by
      rw [hZ_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, map_add, re_coe_mul_ss, heq]; simp only [γ, div_mul_cancel₀ _ hP.ne']; ring
    have hZZ : RCLike.re ((Zᴴ * Z).trace) = 0 := by
      refine le_antisymm ?_ (re_trace_conjTranspose_mul_self_nonneg_ss Z)
      by_contra hpos; rw [not_le] at hpos
      set ε : ℝ := RCLike.re ((Zᴴ * Z).trace) / (2 * (γ * P + 1))
      have hε : 0 < ε := by positivity
      have hV := hcone (-Z - (ε : ℂ) • W₀) (by
        rw [show W₀ᴴ * (-Z - (ε : ℂ) • W₀) = -(W₀ᴴ * Z) - (ε : ℂ) • (W₀ᴴ * W₀) by
          simp [Matrix.mul_sub, Matrix.mul_smul], Matrix.trace_sub, Matrix.trace_neg,
          Matrix.trace_smul, smul_eq_mul, map_sub, map_neg, re_coe_mul_ss, hWZ, heq]
        linarith [mul_pos hε hP])
      have hZR : R * W₀ - Q = Z - (γ : ℂ) • W₀ := by rw [hZ_eq, add_sub_cancel_right]
      have hZ_grad : RCLike.re ((Zᴴ * (R * W₀ - Q)).trace) = RCLike.re ((Zᴴ * Z).trace) := by
        rw [hZR, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
          map_sub, re_coe_mul_ss, re_trace_conjTranspose_mul_comm_ss Z W₀, hWZ, mul_zero, sub_zero]
      have hW_grad : RCLike.re ((W₀ᴴ * (R * W₀ - Q)).trace) = -γ * P := by
        rw [hZR, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, map_sub, re_coe_mul_ss, hWZ, heq]; ring
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, conjTranspose_ofReal_smul_ss,
        Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_neg,
        Matrix.trace_smul, smul_eq_mul, map_sub, map_neg, re_coe_mul_ss, hZ_grad, hW_grad] at hV
      have h1 : ε * (γ * P + 1) = RCLike.re ((Zᴴ * Z).trace) / 2 := by simp only [ε]; field_simp
      nlinarith
    rw [sub_eq_zero.mp ((re_trace_conjTranspose_mul_self_eq_zero_iff_ss Z).mp hZZ)]

private def waterfillModeEnergy {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.IsHermitian) (Q : Matrix m n ℂ) (i : m) : ℝ :=
  ∑ j : n, ‖((hR.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2

private def waterfillSecular {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.IsHermitian) (Q : Matrix m n ℂ) (γ : ℝ) : ℝ :=
  ∑ i : m, waterfillModeEnergy hR Q i / (hR.eigenvalues i + γ) ^ 2

private lemma waterfillModeEnergy_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.IsHermitian) (Q : Matrix m n ℂ) (i : m) :
    0 ≤ waterfillModeEnergy hR Q i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma waterfillSecular_eq_inv_normSq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ)
    {γ : ℝ} (hpos : ∀ i, 0 < hR.isHermitian.eigenvalues i + γ) :
    RCLike.re (((R + (γ : ℂ) • 1)⁻¹ * Q)ᴴ * ((R + (γ : ℂ) • 1)⁻¹ * Q)).trace =
      waterfillSecular hR.isHermitian Q γ := by
  let U : Matrix m m ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let lam : m → ℝ := hR.isHermitian.eigenvalues
  have hU_left : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hU_right : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  let D : Matrix m m ℂ := Matrix.diagonal fun i ↦ Complex.ofReal (lam i + γ)
  let Dinv : Matrix m m ℂ := Matrix.diagonal fun i ↦ Complex.ofReal (lam i + γ)⁻¹
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos i).ne', Complex.ofReal_one]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hinv : (R + (γ : ℂ) • 1)⁻¹ = U * Dinv * Uᴴ := by
    have hR_add : R + (γ : ℂ) • 1 = U * D * Uᴴ := by
      have hspec := hR.isHermitian.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply] at hspec
      change R = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hspec
      rw [show D = Matrix.diagonal (RCLike.ofReal ∘ lam) + (γ : ℂ) • 1 by
          ext i j; by_cases hij : i = j <;> simp [D, hij],
        Matrix.mul_add, Matrix.add_mul, ← hspec]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_right]
    rw [hR_add]; refine Matrix.inv_eq_right_inv ?_
    calc (U * D * Uᴴ) * (U * Dinv * Uᴴ) = U * (D * (Uᴴ * U) * Dinv) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_left, Matrix.mul_one, hDDinv, Matrix.mul_one, hU_right]
  have hDinvH : Dinvᴴ = Dinv := by ext i j; by_cases hij : i = j <;> simp [Dinv, hij, Ne.symm]
  rw [show (((R + (γ : ℂ) • 1)⁻¹ * Q)ᴴ * ((R + (γ : ℂ) • 1)⁻¹ * Q)).trace =
      ((Dinv * Dinv) * ((Uᴴ * Q) * (Uᴴ * Q)ᴴ)).trace by
    rw [hinv, show (U * Dinv * Uᴴ * Q)ᴴ = Qᴴ * U * Dinv * Uᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinvH,
        Matrix.mul_assoc]]
    calc ((Qᴴ * U * Dinv * Uᴴ) * (U * Dinv * Uᴴ * Q)).trace =
          ((Qᴴ * U * Dinv) * (Uᴴ * U) * Dinv * Uᴴ * Q).trace := by simp only [Matrix.mul_assoc]
      _ = ((Qᴴ * U) * (Dinv * Dinv * (Uᴴ * Q))).trace := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((Dinv * Dinv * (Uᴴ * Q)) * (Qᴴ * U)).trace := Matrix.trace_mul_comm _ _
      _ = ((Dinv * Dinv) * ((Uᴴ * Q) * (Uᴴ * Q)ᴴ)).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc],
    show Dinv * Dinv = Matrix.diagonal fun i ↦ Complex.ofReal ((lam i + γ)⁻¹ ^ 2) by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; rw [← Complex.ofReal_mul, sq]
      · simp only [Matrix.diagonal_apply_ne _ hij], Matrix.trace]
  simp only [Matrix.diag_apply]; simp_rw [Matrix.diagonal_mul, map_sum, re_coe_mul_ss]
  change _ = ∑ i : m, (∑ j : n, ‖(Uᴴ * Q) i j‖ ^ 2) / (lam i + γ) ^ 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul, inv_pow]; congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; exact re_star_self_eq_normSq_ss _

private lemma posDef_add_smul_of_pos {m : Type*} [DecidableEq m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    (R + (γ : ℂ) • (1 : Matrix m m ℂ)).PosDef := by
  have h1 : ((γ : ℂ) • (1 : Matrix m m ℂ)).PosDef :=
    (Matrix.PosDef.one (R := ℂ) (n := m)).smul (RCLike.pos_iff.mpr ⟨hγ, by simp⟩)
  rw [add_comm]
  exact h1.add_posSemidef hR

private lemma continuousOn_sum_real {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (T : Set X) (hf : ∀ a ∈ s, ContinuousOn (f a) T) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_waterfillSecular_Ioi {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) :
    ContinuousOn (waterfillSecular hR.isHermitian Q) (Set.Ioi 0) :=
  continuousOn_sum_real Finset.univ _ _ fun i _ ↦
    ContinuousOn.div continuousOn_const ((continuous_const.add continuous_id).pow 2).continuousOn
      fun _ hγ ↦ pow_ne_zero 2 (add_pos_of_nonneg_of_pos (hR.eigenvalues_nonneg i) hγ).ne'

private lemma continuousOn_waterfillSecular_Ici {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ)
    (hker : ∀ i, hR.isHermitian.eigenvalues i = 0 → waterfillModeEnergy hR.isHermitian Q i = 0) :
    ContinuousOn (waterfillSecular hR.isHermitian Q) (Set.Ici 0) :=
  continuousOn_sum_real Finset.univ _ _ fun i _ ↦
    (hR.eigenvalues_nonneg i).eq_or_lt.elim
      (fun hi0 ↦ by simp [hker i hi0.symm, continuousOn_const])
      (fun hipos ↦ ContinuousOn.div continuousOn_const
        ((continuous_const.add continuous_id).pow 2).continuousOn
        fun _ hγ ↦ pow_ne_zero 2 (add_pos_of_pos_of_nonneg hipos hγ).ne')

private lemma antitoneOn_waterfillSecular_Ioi {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) :
    AntitoneOn (waterfillSecular hR.isHermitian Q) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ _ hle
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < hR.isHermitian.eigenvalues i + γ₁ :=
    add_pos_of_nonneg_of_pos (hR.eigenvalues_nonneg i) hγ₁
  exact div_le_div_of_nonneg_left (waterfillModeEnergy_nonneg hR.isHermitian Q i)
    (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le (by linarith) 2)

private lemma strictAntiOn_waterfillSecular_of_exists_pos {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ)
    (hne : ∃ i₀ : m, 0 < waterfillModeEnergy hR.isHermitian Q i₀) :
    StrictAntiOn (waterfillSecular hR.isHermitian Q) (Set.Ioi 0) := by
  obtain ⟨i₀, hi₀⟩ := hne
  intro γ₁ hγ₁ γ₂ _ hlt
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hpos := add_pos_of_nonneg_of_pos (hR.eigenvalues_nonneg i) hγ₁
    exact div_le_div_of_nonneg_left (waterfillModeEnergy_nonneg hR.isHermitian Q i)
      (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le (by linarith) 2)
  · have hpos := add_pos_of_nonneg_of_pos (hR.eigenvalues_nonneg i₀) hγ₁
    exact div_lt_div_of_pos_left hi₀ (sq_pos_of_pos hpos)
      (pow_lt_pow_left₀ (by linarith) hpos.le (by norm_num))

private lemma exists_waterfill_param_psd {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P)
    (hfail : (∃ i : m, hR.isHermitian.eigenvalues i = 0 ∧
        0 < waterfillModeEnergy hR.isHermitian Q i) ∨
      P < waterfillSecular hR.isHermitian Q 0) :
    ∃! γ : ℝ, 0 < γ ∧ waterfillSecular hR.isHermitian Q γ = P := by
  classical
  have hlam : ∀ i, 0 ≤ hR.isHermitian.eigenvalues i := hR.eigenvalues_nonneg
  have hnz_mode : ∃ i₀ : m, 0 < waterfillModeEnergy hR.isHermitian Q i₀ := by
    rcases hfail with ⟨i₀, _, hi₀⟩ | h0_gt
    · exact ⟨i₀, hi₀⟩
    · by_contra! hall
      have h0 : waterfillSecular hR.isHermitian Q 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hi0 := le_antisymm (hall i) (waterfillModeEnergy_nonneg hR.isHermitian Q i)
        simp [hi0]
      linarith
  set S : ℝ := ∑ i : m, waterfillModeEnergy hR.isHermitian Q i
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ waterfillModeEnergy_nonneg hR.isHermitian Q i
  set γ_hi : ℝ := Real.sqrt (S / P) + 1
  have hγ_hi : 0 < γ_hi := by positivity
  have hS_lt : S / P < γ_hi ^ 2 := by
    have hsq : Real.sqrt (S / P) ^ 2 = S / P := Real.sq_sqrt (div_nonneg hS_nonneg hP.le)
    have hr : 0 ≤ Real.sqrt (S / P) := Real.sqrt_nonneg _
    nlinarith
  have hhi_lt : waterfillSecular hR.isHermitian Q γ_hi < P := by
    have hle : waterfillSecular hR.isHermitian Q γ_hi ≤ S / γ_hi ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦
        div_le_div_of_nonneg_left (waterfillModeEnergy_nonneg hR.isHermitian Q i)
          (sq_pos_of_pos hγ_hi) (pow_le_pow_left₀ hγ_hi.le (by linarith [hlam i]) 2)
    refine hle.trans_lt ((div_lt_iff₀ (sq_pos_of_pos hγ_hi)).mpr ?_)
    have h1 := (div_lt_iff₀ hP).mp hS_lt; linarith
  have hex : ∃ γ : ℝ, 0 < γ ∧ waterfillSecular hR.isHermitian Q γ = P := by
    by_cases hker_fail :
        ∃ i : m, hR.isHermitian.eigenvalues i = 0 ∧ 0 < waterfillModeEnergy hR.isHermitian Q i
    · obtain ⟨i₀, hi₀0, hi₀_pos⟩ := hker_fail
      set c : ℝ := waterfillModeEnergy hR.isHermitian Q i₀
      set γ_lo : ℝ := min γ_hi (Real.sqrt (c / (2 * P)))
      have hγ_lo_pos : 0 < γ_lo := lt_min hγ_hi (Real.sqrt_pos.mpr (by positivity))
      have hterm_ge : c / γ_lo ^ 2 ≤ waterfillSecular hR.isHermitian Q γ_lo := by
        have hsing := Finset.single_le_sum (f := fun i : m ↦
            waterfillModeEnergy hR.isHermitian Q i / (hR.isHermitian.eigenvalues i + γ_lo) ^ 2)
          (fun i _ ↦ div_nonneg (waterfillModeEnergy_nonneg hR.isHermitian Q i) (sq_nonneg _))
          (Finset.mem_univ i₀)
        change c / γ_lo ^ 2 ≤ ∑ i : m,
          waterfillModeEnergy hR.isHermitian Q i / (hR.isHermitian.eigenvalues i + γ_lo) ^ 2
        simpa only [c, hi₀0, zero_add] using hsing
      have hsq_le : γ_lo ^ 2 ≤ c / (2 * P) :=
        (pow_le_pow_left₀ hγ_lo_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
      have hlo_gt : P < waterfillSecular hR.isHermitian Q γ_lo := by
        have hgt : 2 * P ≤ c / γ_lo ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hγ_lo_pos)]
          have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 2 * P)
          have hc2 : 2 * P * (c / (2 * P)) = c := by field_simp [hP.ne']
          linarith
        linarith
      obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' (min_le_left _ _)
        ((continuousOn_waterfillSecular_Ioi hR Q).mono fun x hx ↦ hγ_lo_pos.trans_le hx.1)
        ⟨hhi_lt.le, hlo_gt.le⟩
      exact ⟨γ, hγ_lo_pos.trans_le hγ_mem.1, hγ_eq⟩
    · have hker : ∀ i, hR.isHermitian.eigenvalues i = 0 →
          waterfillModeEnergy hR.isHermitian Q i = 0 := fun i hi0 ↦ by
        by_contra hne
        exact hker_fail ⟨i, hi0, (waterfillModeEnergy_nonneg hR.isHermitian Q i).lt_of_ne' hne⟩
      have h0_gt : P < waterfillSecular hR.isHermitian Q 0 := hfail.resolve_left hker_fail
      obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' hγ_hi.le
        ((continuousOn_waterfillSecular_Ici hR Q hker).mono fun x hx ↦ hx.1) ⟨hhi_lt.le, h0_gt.le⟩
      exact ⟨γ, hγ_mem.1.lt_of_ne' fun h ↦ by subst h; linarith, hγ_eq⟩
  obtain ⟨γ, hγ_pos, hγ_eq⟩ := hex
  refine ⟨γ, ⟨hγ_pos, hγ_eq⟩, fun γ' ⟨hγ'_pos, hγ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy γ' γ with hlt | rfl | hgt
  · exact absurd (hγ'_eq.trans hγ_eq.symm)
      (ne_of_gt (strictAntiOn_waterfillSecular_of_exists_pos hR Q hnz_mode hγ'_pos hγ_pos hlt))
  · rfl
  · exact absurd (hγ'_eq.trans hγ_eq.symm)
      (ne_of_lt (strictAntiOn_waterfillSecular_of_exists_pos hR Q hnz_mode hγ_pos hγ'_pos hgt))

private noncomputable def psdPinverseSol {m n : Type*} [Fintype m] [DecidableEq m]
    (R : Matrix m m ℂ) (hR : R.PosSemidef) (Q : Matrix m n ℂ) : Matrix m n ℂ :=
  let U : Matrix m m ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let Dpinv : Matrix m m ℂ :=
    Matrix.diagonal fun i ↦
      if hR.isHermitian.eigenvalues i = 0 then 0
      else Complex.ofReal (hR.isHermitian.eigenvalues i)⁻¹
  U * Dpinv * Uᴴ * Q

private lemma psdPinverseSol_kkt {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ)
    (hker : ∀ i, hR.isHermitian.eigenvalues i = 0 → waterfillModeEnergy hR.isHermitian Q i = 0) :
    R * psdPinverseSol R hR Q = Q ∧
      RCLike.re (((psdPinverseSol R hR Q)ᴴ * psdPinverseSol R hR Q).trace) =
        waterfillSecular hR.isHermitian Q 0 := by
  let U : Matrix m m ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let lam : m → ℝ := hR.isHermitian.eigenvalues
  let Dpinv : Matrix m m ℂ :=
    Matrix.diagonal fun i ↦ if lam i = 0 then 0 else Complex.ofReal (lam i)⁻¹
  have hU_left : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hU_right : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hDpinvH : Dpinvᴴ = Dpinv := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Dpinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp only [Dpinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij), star_zero]
  have hspec := hR.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec
  change R = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hspec
  have hDDpinv : Matrix.diagonal (RCLike.ofReal ∘ lam) * Dpinv * (Uᴴ * Q) = Uᴴ * Q := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_mul, Function.comp_apply]
    by_cases hi0 : lam i = 0
    · have hi0' : waterfillModeEnergy hR.isHermitian Q i = 0 := hker i hi0
      rw [waterfillModeEnergy, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi0'
      have hq0 : (Uᴴ * Q) i j = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hi0' j (Finset.mem_univ j)))
      simp [hi0, hq0]
    · simp only [hi0, ite_false]
      rw [show (RCLike.ofReal (lam i) : ℂ) * Complex.ofReal (lam i)⁻¹ = 1 by
        change Complex.ofReal (lam i) * Complex.ofReal (lam i)⁻¹ = 1
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hi0, Complex.ofReal_one], one_mul]
  have hstat : R * psdPinverseSol R hR Q = Q := by
    calc R * psdPinverseSol R hR Q
        = (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ) * (U * Dpinv * Uᴴ * Q) := by
            rw [← hspec]; rfl
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ lam) * (Uᴴ * U) * Dpinv * (Uᴴ * Q)) := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ lam) * Dpinv * (Uᴴ * Q)) := by
            rw [hU_left, Matrix.mul_one]
      _ = U * (Uᴴ * Q) := by rw [hDDpinv]
      _ = (U * Uᴴ) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = Q := by rw [hU_right, Matrix.one_mul]
  have hnorm : RCLike.re (((psdPinverseSol R hR Q)ᴴ * psdPinverseSol R hR Q).trace) =
      waterfillSecular hR.isHermitian Q 0 := by
    have htr : ((psdPinverseSol R hR Q)ᴴ * psdPinverseSol R hR Q).trace =
        ((Dpinv * Dpinv) * ((Uᴴ * Q) * (Uᴴ * Q)ᴴ)).trace := by
      have hWH : (psdPinverseSol R hR Q)ᴴ = Qᴴ * U * Dpinv * Uᴴ := by
        change (U * Dpinv * Uᴴ * Q)ᴴ = _
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDpinvH,
          Matrix.mul_assoc]
      calc ((psdPinverseSol R hR Q)ᴴ * psdPinverseSol R hR Q).trace
          = ((Qᴴ * U * Dpinv * Uᴴ) * (U * Dpinv * Uᴴ * Q)).trace := by rw [hWH]; rfl
        _ = ((Qᴴ * U * Dpinv) * (Uᴴ * U) * Dpinv * Uᴴ * Q).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Qᴴ * U) * (Dpinv * Dpinv * (Uᴴ * Q))).trace := by
            rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((Dpinv * Dpinv * (Uᴴ * Q)) * (Qᴴ * U)).trace := Matrix.trace_mul_comm _ _
        _ = ((Dpinv * Dpinv) * ((Uᴴ * Q) * (Uᴴ * Q)ᴴ)).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
    have hD2 : Dpinv * Dpinv = Matrix.diagonal fun i ↦
        Complex.ofReal (if lam i = 0 then 0 else (lam i)⁻¹ ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs
        · simp
        · rw [← Complex.ofReal_mul, sq]
      · simp only [Matrix.diagonal_apply_ne _ hij]
    rw [htr, hD2, Matrix.trace]; simp only [Matrix.diag_apply]
    simp_rw [Matrix.diagonal_mul, map_sum, re_coe_mul_ss]
    change _ = ∑ i : m, waterfillModeEnergy hR.isHermitian Q i / (lam i + 0) ^ 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : lam i = 0
    · simp only [hi0, ite_true, zero_mul]
      rw [hker i hi0, zero_div]
    · simp only [hi0, ite_false, add_zero, div_eq_inv_mul, inv_pow]
      congr 1
      simp only [waterfillModeEnergy, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; exact re_star_self_eq_normSq_ss _
  exact ⟨hstat, hnorm⟩

/-- **Existence of the water-filling Lagrange multiplier.** For positive-definite `R`, any `Q`, and
`0 < P`, there exists `γ ≥ 0` such that `W(γ) = (R + γ I)⁻¹ Q` is feasible and satisfies
complementary slackness `γ (Re tr(W(γ)ᴴ W(γ)) - P) = 0`. -/
theorem exists_waterfill_param {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosDef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P) :
    ∃ γ : ℝ, 0 ≤ γ ∧
      RCLike.re (((R + (γ : ℂ) • 1)⁻¹ * Q)ᴴ * ((R + (γ : ℂ) • 1)⁻¹ * Q)).trace ≤ P ∧
      γ * (RCLike.re (((R + (γ : ℂ) • 1)⁻¹ * Q)ᴴ *
        ((R + (γ : ℂ) • 1)⁻¹ * Q)).trace - P) = 0 := by
  by_cases h0 : waterfillSecular hR.isHermitian Q 0 ≤ P
  · refine ⟨0, le_rfl, ?_, by ring⟩
    rwa [waterfillSecular_eq_inv_normSq hR.posSemidef Q fun i ↦
      add_pos_of_pos_of_nonneg (hR.eigenvalues_pos i) le_rfl]
  · rw [not_le] at h0
    obtain ⟨γ, ⟨hγ_pos, hγ_eq⟩, _⟩ := exists_waterfill_param_psd hR.posSemidef Q hP (Or.inr h0)
    have hinv := waterfillSecular_eq_inv_normSq hR.posSemidef Q fun i ↦
      add_pos_of_pos_of_nonneg (hR.eigenvalues_pos i) hγ_pos.le
    exact ⟨γ, hγ_pos.le, by rw [hinv, hγ_eq], by rw [hinv, hγ_eq]; ring⟩

/-- Spectral water-filling dual parameter `γ ≥ 0` for minimizing `frobBallQuadObj R Q` over the
Frobenius ball of squared radius `P`. Defined for arbitrary `R`, returning `0` in the inactive
pseudoinverse regime (when `ker R ⊆ ker Qᴴ` and `‖R⁺ Q‖_F² ≤ P`) and the unique positive root
`γ > 0` of `∑_i ‖(Uᴴ Q)_i‖² / (λ_i + γ)² = P` otherwise. -/
@[expose] def waterfillParam {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (P : ℝ) : ℝ :=
  if hR : R.IsHermitian then
    if (∀ i : m, hR.eigenvalues i = 0 →
          ∑ j : n, ‖((hR.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2 = 0) ∧
        ∑ i : m,
          (∑ j : n, ‖((hR.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) /
            (hR.eigenvalues i + 0) ^ 2 ≤ P then 0
    else sInf {γ : ℝ | 0 < γ ∧
      ∑ i : m,
        (∑ j : n, ‖((hR.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) /
          (hR.eigenvalues i + γ) ^ 2 = P}
  else 0

/-- Defining equation for `PaperLib.Optimization.waterfillParam`. -/
theorem waterfillParam_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (P : ℝ) :
    waterfillParam R Q P =
      if hR : R.IsHermitian then
        if (∀ i : m, hR.eigenvalues i = 0 →
              ∑ j : n, ‖((hR.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2 = 0) ∧
            ∑ i : m,
              (∑ j : n, ‖((hR.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) /
                (hR.eigenvalues i + 0) ^ 2 ≤ P then 0
        else sInf {γ : ℝ | 0 < γ ∧
          ∑ i : m,
            (∑ j : n, ‖((hR.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) /
              (hR.eigenvalues i + γ) ^ 2 = P}
      else 0 := rfl

/-- Closed-form unconditional spectral water-filling minimizer for `frobBallQuadObj R Q` over
`{W | Re tr(Wᴴ W) ≤ P}`: equals the spectral pseudoinverse `U D⁺ Uᴴ Q` when `γ = 0`
(`ker R ⊆ ker Qᴴ` and `‖R⁺ Q‖_F² ≤ P`) and `(R + γ I)⁻¹ Q` when `γ > 0` (including singular
`R ⪰ 0` whenever `ker R ⊈ ker Qᴴ`). -/
@[expose] def frobBallQuadWaterfill {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (P : ℝ) : Matrix m n ℂ :=
  if hR : R.IsHermitian then
    let γ := waterfillParam R Q P
    let U : Matrix m m ℂ := (hR.eigenvectorUnitary : Matrix m m ℂ)
    let Dpinv : Matrix m m ℂ := Matrix.diagonal fun i ↦
      if hR.eigenvalues i + γ = 0 then 0
      else Complex.ofReal (hR.eigenvalues i + γ)⁻¹
    U * Dpinv * Uᴴ * Q
  else 0

/-- Defining equation for `PaperLib.Optimization.frobBallQuadWaterfill`. -/
theorem frobBallQuadWaterfill_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (P : ℝ) :
    frobBallQuadWaterfill R Q P =
      if hR : R.IsHermitian then
        let γ := waterfillParam R Q P
        let U : Matrix m m ℂ := (hR.eigenvectorUnitary : Matrix m m ℂ)
        let Dpinv : Matrix m m ℂ := Matrix.diagonal fun i ↦
          if hR.eigenvalues i + γ = 0 then 0
          else Complex.ofReal (hR.eigenvalues i + γ)⁻¹
        U * Dpinv * Uᴴ * Q
      else 0 := rfl

private lemma waterfillParam_kkt_psd {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P) :
    0 ≤ waterfillParam R Q P ∧
      RCLike.re (((frobBallQuadWaterfill R Q P)ᴴ * frobBallQuadWaterfill R Q P).trace) ≤ P ∧
      (R + (waterfillParam R Q P : ℂ) • 1) * frobBallQuadWaterfill R Q P = Q ∧
      waterfillParam R Q P *
        (RCLike.re (((frobBallQuadWaterfill R Q P)ᴴ * frobBallQuadWaterfill R Q P).trace) - P) =
        0 := by
  by_cases hcase :
      (∀ i : m, hR.isHermitian.eigenvalues i = 0 →
        waterfillModeEnergy hR.isHermitian Q i = 0) ∧
      waterfillSecular hR.isHermitian Q 0 ≤ P
  · have hparam : waterfillParam R Q P = 0 := by
      simp only [waterfillParam, hR.isHermitian, ↓reduceDIte]
      split_ifs with h
      · rfl
      · exact False.elim <| h ⟨hcase.1, by simpa only [waterfillSecular, waterfillModeEnergy,
          add_zero] using hcase.2⟩
    have hwf : frobBallQuadWaterfill R Q P = psdPinverseSol R hR Q := by
      simp only [frobBallQuadWaterfill, hR.isHermitian, ↓reduceDIte, hparam, psdPinverseSol,
        add_zero]
    obtain ⟨hstat, hnorm⟩ := psdPinverseSol_kkt hR Q hcase.1
    rw [hparam, hwf, hnorm]
    exact ⟨le_rfl, hcase.2, by simpa using hstat, by ring⟩
  · have hfail :
        (∃ i : m, hR.isHermitian.eigenvalues i = 0 ∧
          0 < waterfillModeEnergy hR.isHermitian Q i) ∨
        P < waterfillSecular hR.isHermitian Q 0 := by
      by_cases hker : ∀ i : m, hR.isHermitian.eigenvalues i = 0 →
          waterfillModeEnergy hR.isHermitian Q i = 0
      · exact Or.inr (lt_of_not_ge fun hle ↦ hcase ⟨hker, hle⟩)
      · push Not at hker
        obtain ⟨i, hi0, hne⟩ := hker
        exact Or.inl ⟨i, hi0, (waterfillModeEnergy_nonneg hR.isHermitian Q i).lt_of_ne' hne⟩
    obtain ⟨γ, hγ_spec, hγ_uniq⟩ := exists_waterfill_param_psd hR Q hP hfail
    have hset : {γ' : ℝ | 0 < γ' ∧ waterfillSecular hR.isHermitian Q γ' = P} = {γ} := by
      ext γ'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ hγ_uniq γ' h, fun h ↦ h ▸ hγ_spec⟩
    have hparam : waterfillParam R Q P = γ := by
      simp only [waterfillParam, hR.isHermitian, ↓reduceDIte]
      change (if (∀ i : m, hR.isHermitian.eigenvalues i = 0 →
            waterfillModeEnergy hR.isHermitian Q i = 0) ∧
          waterfillSecular hR.isHermitian Q 0 ≤ P then 0 else _) = γ
      simp only [hcase, ↓reduceIte]
      change sInf {γ' : ℝ | 0 < γ' ∧ waterfillSecular hR.isHermitian Q γ' = P} = γ
      rw [hset, csInf_singleton]
    have hpos_i : ∀ i : m, 0 < hR.isHermitian.eigenvalues i + γ := fun i ↦
      add_pos_of_nonneg_of_pos (hR.eigenvalues_nonneg i) hγ_spec.1
    have hRγ : (R + (γ : ℂ) • (1 : Matrix m m ℂ)).PosDef :=
      posDef_add_smul_of_pos hR hγ_spec.1
    have hwf_eq : frobBallQuadWaterfill R Q P = (R + (γ : ℂ) • 1)⁻¹ * Q := by
      simp only [frobBallQuadWaterfill, hR.isHermitian, ↓reduceDIte, hparam]
      let U : Matrix m m ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
      let lam : m → ℝ := hR.isHermitian.eigenvalues
      let D : Matrix m m ℂ := Matrix.diagonal fun i ↦ Complex.ofReal (lam i + γ)
      let Dpinv : Matrix m m ℂ := Matrix.diagonal fun i ↦
        if lam i + γ = 0 then 0 else Complex.ofReal (lam i + γ)⁻¹
      have hU_left : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2
      have hU_right : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hR.isHermitian.eigenvectorUnitary.2
      have hDDpinv : D * Dpinv = 1 := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [ite_eq_right (fun h0 ↦ False.elim ((hpos_i i).ne' h0)), ← Complex.ofReal_mul,
            mul_inv_cancel₀ (hpos_i i).ne', Complex.ofReal_one]
        · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      have hR_add : R + (γ : ℂ) • 1 = U * D * Uᴴ := by
        have hspec := hR.isHermitian.spectral_theorem
        simp only [Unitary.conjStarAlgAut_apply] at hspec
        change R = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hspec
        rw [show D = Matrix.diagonal (RCLike.ofReal ∘ lam) + (γ : ℂ) • 1 by
            ext i j; by_cases hij : i = j <;> simp [D, hij],
          Matrix.mul_add, Matrix.add_mul, ← hspec]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_right]
      have hinv : (R + (γ : ℂ) • 1)⁻¹ = U * Dpinv * Uᴴ := by
        rw [hR_add]; refine Matrix.inv_eq_right_inv ?_
        calc (U * D * Uᴴ) * (U * Dpinv * Uᴴ)
            = U * (D * (Uᴴ * U) * Dpinv) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (D * Dpinv) * Uᴴ := by rw [hU_left, Matrix.mul_one]
          _ = U * Uᴴ := by rw [hDDpinv, Matrix.mul_one]
          _ = 1 := hU_right
      rw [hinv]
    have hinv_norm := waterfillSecular_eq_inv_normSq hR Q hpos_i
    rw [hparam, hwf_eq, hinv_norm, hγ_spec.2]
    refine ⟨hγ_spec.1.le, le_rfl, ?_, by ring⟩
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (posDef_det_isUnit_ss hRγ)]

/-- **Existence of primal-dual KKT pair for Frobenius-ball quadratic minimization.**
For any positive-semidefinite `R : Matrix m m ℂ`, `Q : Matrix m n ℂ`, and `P > 0`, there exists
`(W₀, γ)` satisfying primal feasibility, `(R + γ I) W₀ = Q`, `0 ≤ γ`, and complementary
slackness. -/
theorem exists_kkt_frobBallQuadObj {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P) :
    ∃ (W₀ : Matrix m n ℂ) (γ : ℝ),
      RCLike.re ((W₀ᴴ * W₀).trace) ≤ P ∧ 0 ≤ γ ∧
        (R + (γ : ℂ) • 1) * W₀ = Q ∧
        γ * (RCLike.re ((W₀ᴴ * W₀).trace) - P) = 0 :=
  let ⟨hγ, hmem, hstat, hcomp⟩ := waterfillParam_kkt_psd hR Q hP
  ⟨frobBallQuadWaterfill R Q P, waterfillParam R Q P, hmem, hγ, hstat, hcomp⟩

/-- `frobBallQuadWaterfill R Q P` lies in the Frobenius ball `{W | Re tr(Wᴴ W) ≤ P}`
for every positive-semidefinite `R` and `0 < P`. -/
theorem frobBallQuadWaterfill_mem {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P) :
    RCLike.re (((frobBallQuadWaterfill R Q P)ᴴ * frobBallQuadWaterfill R Q P).trace) ≤ P :=
  (waterfillParam_kkt_psd hR Q hP).2.1

/-- `frobBallQuadWaterfill R Q P` globally minimizes `frobBallQuadObj R Q` over the Frobenius ball
`{W | Re tr(Wᴴ W) ≤ P}` for every positive-semidefinite `R` and `0 < P`. -/
theorem isMinOn_frobBallQuadWaterfill {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P) :
    IsMinOn (frobBallQuadObj R Q) {W | RCLike.re ((Wᴴ * W).trace) ≤ P}
      (frobBallQuadWaterfill R Q P) :=
  let ⟨hγ, hmem, hstat, hcomp⟩ := waterfillParam_kkt_psd hR Q hP
  (isMinOn_frobBallQuadObj_of_kkt hR Q (frobBallQuadWaterfill R Q P) hmem hγ hstat hcomp).2

/-- **Uniqueness of the global minimizer when `R` is positive definite:** every global minimizer of
`frobBallQuadObj R Q` over `{W | Re tr(Wᴴ W) ≤ P}` equals `frobBallQuadWaterfill R Q P`. -/
theorem eq_frobBallQuadWaterfill_of_isMinOn {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosDef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P)
    {W : Matrix m n ℂ} (hW_mem : RCLike.re ((Wᴴ * W).trace) ≤ P)
    (hW_min : IsMinOn (frobBallQuadObj R Q) {V | RCLike.re ((Vᴴ * V).trace) ≤ P} W) :
    W = frobBallQuadWaterfill R Q P := by
  classical
  obtain ⟨hγ, hmem, hstat, hcomp⟩ := waterfillParam_kkt_psd hR.posSemidef Q hP
  set W₀ := frobBallQuadWaterfill R Q P
  have hW₀_min := (isMinOn_frobBallQuadObj_of_kkt hR.posSemidef Q W₀ hmem hγ hstat hcomp).2
  have hle₁ : frobBallQuadObj R Q W₀ ≤ frobBallQuadObj R Q W := hW₀_min hW_mem
  have hle₂ : frobBallQuadObj R Q W ≤ frobBallQuadObj R Q W₀ := hW_min hmem
  have hgap := frobBallQuadObj_kkt_gap_eq hR.isHermitian Q W W₀ (waterfillParam R Q P) P hstat hcomp
  have hRγ : (R + (waterfillParam R Q P : ℂ) • (1 : Matrix m m ℂ)).PosDef :=
    hR.add_posSemidef (PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hγ))
  have hslack_nonneg : 0 ≤ waterfillParam R Q P * (P - RCLike.re ((Wᴴ * W).trace)) :=
    mul_nonneg hγ (sub_nonneg.mpr hW_mem)
  have hquad0 : RCLike.re (((W - W₀)ᴴ * (R + (waterfillParam R Q P : ℂ) • 1) *
      (W - W₀)).trace) = 0 :=
    le_antisymm (by linarith) (re_trace_quad_nonneg_ss hRγ.posSemidef (W - W₀))
  let Δ := W - W₀
  have heig : RCLike.re ((Δᴴ * (R + (waterfillParam R Q P : ℂ) • 1) * Δ).trace) =
      ∑ j : n, RCLike.re (star (fun i ↦ Δ i j) ⬝ᵥ
        ((R + (waterfillParam R Q P : ℂ) • 1) *ᵥ (fun i ↦ Δ i j))) := by
    suffices h : (Δᴴ * (R + (waterfillParam R Q P : ℂ) • 1) * Δ).trace =
        ∑ j : n, star (fun i ↦ Δ i j) ⬝ᵥ
          ((R + (waterfillParam R Q P : ℂ) • 1) *ᵥ (fun i ↦ Δ i j)) by
      simpa only [RCLike.re_to_complex, Complex.re_sum] using congrArg Complex.re h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum0' : ∀ j ∈ Finset.univ, RCLike.re (star (fun i ↦ Δ i j) ⬝ᵥ
      ((R + (waterfillParam R Q P : ℂ) • 1) *ᵥ (fun i ↦ Δ i j))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      (RCLike.nonneg_iff.mp (hRγ.posSemidef.dotProduct_mulVec_nonneg _)).1).mp (heig ▸ hquad0)
  have hΔ : Δ = 0 := by
    ext i j
    let Δj : m → ℂ := fun k ↦ Δ k j
    have hj : star Δj ⬝ᵥ ((R + (waterfillParam R Q P : ℂ) • 1) *ᵥ Δj) = 0 :=
      Complex.ext (hsum0' j (Finset.mem_univ j))
        (RCLike.nonneg_iff.mp (hRγ.posSemidef.dotProduct_mulVec_nonneg Δj)).2
    have hΔj : Δj = 0 := by
      by_contra hne
      have hpos := hRγ.dotProduct_mulVec_pos hne
      rw [hj] at hpos
      exact lt_irrefl 0 hpos
    exact congrFun hΔj i
  exact sub_eq_zero.mp hΔ

/-- Inactive regime `(a)` for `waterfillParam`: when `R` is positive semidefinite,
`ker R ⊆ ker Qᴴ`, and `‖R⁺ Q‖_F² ≤ P`, the dual multiplier vanishes (`waterfillParam R Q P = 0`).
-/
theorem waterfillParam_eq_zero_of_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) (P : ℝ)
    (hker : ∀ i : m, hR.isHermitian.eigenvalues i = 0 →
      ∑ j : n, ‖((hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2 = 0)
    (hle : ∑ i : m,
      (∑ j : n, ‖((hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) /
        (hR.isHermitian.eigenvalues i + 0) ^ 2 ≤ P) :
    waterfillParam R Q P = 0 := by
  simp only [waterfillParam, hR.isHermitian, ↓reduceDIte]
  split_ifs with h
  · rfl
  · exact absurd ⟨hker, hle⟩ h

/-- Active regime `(b)` for `waterfillParam`: when `R` is positive semidefinite and either some
zero-eigenvalue mode of `Q` is nonzero (`ker R ⊈ ker Qᴴ`) or `‖R⁺ Q‖_F² > P`, the dual multiplier
is strictly positive and solves `waterfillSecular = P`. -/
theorem waterfillParam_pos_of_gt {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (Q : Matrix m n ℂ) {P : ℝ} (hP : 0 < P)
    (hfail : (∃ i : m, hR.isHermitian.eigenvalues i = 0 ∧
        0 < ∑ j : n, ‖((hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) ∨
      P < ∑ i : m,
        (∑ j : n, ‖((hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) /
          (hR.isHermitian.eigenvalues i + 0) ^ 2) :
    0 < waterfillParam R Q P ∧
      ∑ i : m,
        (∑ j : n, ‖((hR.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Q) i j‖ ^ 2) /
          (hR.isHermitian.eigenvalues i + waterfillParam R Q P) ^ 2 = P := by
  have hncase : ¬ ((∀ i : m, hR.isHermitian.eigenvalues i = 0 →
      waterfillModeEnergy hR.isHermitian Q i = 0) ∧
      waterfillSecular hR.isHermitian Q 0 ≤ P) := fun ⟨hker, hle⟩ ↦
    hfail.elim (fun ⟨i, hi0, hpos⟩ ↦ hpos.ne' (hker i hi0)) (fun hgt ↦ (not_lt_of_ge hle) hgt)
  obtain ⟨γ, hγ_spec, hγ_uniq⟩ := exists_waterfill_param_psd hR Q hP hfail
  have hset : {γ' : ℝ | 0 < γ' ∧ waterfillSecular hR.isHermitian Q γ' = P} = {γ} := by
    ext γ'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ hγ_uniq γ' h, fun h ↦ h ▸ hγ_spec⟩
  have hparam : waterfillParam R Q P = γ := by
    simp only [waterfillParam, hR.isHermitian, ↓reduceDIte]
    change (if (∀ i : m, hR.isHermitian.eigenvalues i = 0 →
          waterfillModeEnergy hR.isHermitian Q i = 0) ∧
        waterfillSecular hR.isHermitian Q 0 ≤ P then 0 else _) = γ
    simp only [hncase, ↓reduceIte]
    change sInf {γ' : ℝ | 0 < γ' ∧ waterfillSecular hR.isHermitian Q γ' = P} = γ
    rw [hset, csInf_singleton]
  rw [hparam]; exact hγ_spec

/-- **Majorized quadratic surrogate** for Frobenius-ball minimization with arbitrary Hermitian `R`
bounded above by `L • 1` (`L > 0`):
`q̂(X; X₀) = L ‖X‖_F² - 2 Re tr(Cᴴ X) + Re tr(X₀ᴴ (L I - R) X₀)`, where `C = Q + (L I - R) X₀`. -/
@[expose] def frobBallMajorizedQuad {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (L : ℝ) (X₀ X : Matrix m n ℂ) : ℝ :=
  let C : Matrix m n ℂ := Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀
  L * RCLike.re ((Xᴴ * X).trace) - 2 * RCLike.re ((Cᴴ * X).trace) +
    RCLike.re ((X₀ᴴ * ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀).trace)

/-- Defining equation for `PaperLib.Optimization.frobBallMajorizedQuad`. -/
theorem frobBallMajorizedQuad_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (L : ℝ) (X₀ X : Matrix m n ℂ) :
    frobBallMajorizedQuad R Q L X₀ X =
      L * RCLike.re ((Xᴴ * X).trace) -
        2 * RCLike.re (((Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀)ᴴ * X).trace) +
        RCLike.re ((X₀ᴴ * ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀).trace) := rfl

private lemma re_trace_conjTranspose_mul_herm_ss {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (X Y : Matrix m n ℂ) :
    RCLike.re ((Yᴴ * (Aᴴ * X)).trace) = RCLike.re ((Xᴴ * A * Y).trace) := by
  have hstar : star ((Yᴴ * (Aᴴ * X)).trace) = (Xᴴ * A * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simpa [Complex.star_def] using congrArg Complex.re hstar

/-- Equality holds in `PaperLib.Optimization.frobBallMajorizedQuad` at `X = X₀`. -/
theorem frobBallMajorizedQuad_self {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (L : ℝ) (X₀ : Matrix m n ℂ) :
    frobBallMajorizedQuad R Q L X₀ X₀ = frobBallQuadObj R Q X₀ := by
  rw [frobBallMajorizedQuad_def, frobBallQuadObj_apply]
  have h1 : RCLike.re (((Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀)ᴴ * X₀).trace) =
      RCLike.re ((X₀ᴴ * Q).trace) +
        RCLike.re ((X₀ᴴ * ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀).trace) := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, map_add,
      re_trace_conjTranspose_mul_comm_ss Q X₀, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      re_trace_conjTranspose_mul_herm_ss]
  have h2 : RCLike.re ((X₀ᴴ * ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀).trace) =
      L * RCLike.re ((X₀ᴴ * X₀).trace) - RCLike.re ((X₀ᴴ * R * X₀).trace) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, map_sub, re_coe_mul_ss]
  rw [h1, h2]; ring

/-- **Majorization property:** whenever `R` is Hermitian and `(L • 1 - R).PosSemidef`,
`frobBallQuadObj R Q X ≤ frobBallMajorizedQuad R Q L X₀ X` for every `X`. -/
theorem frobBallMajorizedQuad_ge {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m m ℂ} (hR : R.IsHermitian) (Q : Matrix m n ℂ) {L : ℝ}
    (hLR : ((L : ℂ) • (1 : Matrix m m ℂ) - R).PosSemidef) (X₀ X : Matrix m n ℂ) :
    frobBallQuadObj R Q X ≤ frobBallMajorizedQuad R Q L X₀ X := by
  have hL_herm : ((L : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_ofReal_smul_ss, Matrix.conjTranspose_one]
  have hmaj := re_trace_conjTranspose_mul_le_majorizer hR hL_herm hLR X X₀
  rw [frobBallQuadObj_apply, frobBallMajorizedQuad_def]
  have hM : RCLike.re ((Xᴴ * ((L : ℂ) • (1 : Matrix m m ℂ)) * X).trace) =
      L * RCLike.re ((Xᴴ * X).trace) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      re_coe_mul_ss]
  have hlin : RCLike.re (((Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀)ᴴ * X).trace) =
      RCLike.re ((Xᴴ * Q).trace) -
        RCLike.re ((Xᴴ * (R - (L : ℂ) • (1 : Matrix m m ℂ)) * X₀).trace) := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, map_add,
      re_trace_conjTranspose_mul_comm_ss Q X, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      re_trace_conjTranspose_mul_herm_ss,
      show (L : ℂ) • (1 : Matrix m m ℂ) - R = -(R - (L : ℂ) • (1 : Matrix m m ℂ)) by abel,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, map_neg, ← sub_eq_add_neg]
  rw [hM] at hmaj; rw [hlin]; linarith

/-- Optimal KKT dual multiplier `μ* = max 0 (‖Q + (L I - R) X₀‖_F / √P - L)` for the majorized
Frobenius-ball projection subproblem. -/
@[expose] def frobBallMajorizedDual {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (L P : ℝ) (X₀ : Matrix m n ℂ) : ℝ :=
  let C : Matrix m n ℂ := Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀
  max 0 (Real.sqrt (RCLike.re ((Cᴴ * C).trace)) / Real.sqrt P - L)

/-- Defining equation for `PaperLib.Optimization.frobBallMajorizedDual`. -/
theorem frobBallMajorizedDual_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) (L P : ℝ) (X₀ : Matrix m n ℂ) :
    frobBallMajorizedDual R Q L P X₀ =
      max 0 (Real.sqrt (RCLike.re (((Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀)ᴴ *
        (Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀)).trace)) / Real.sqrt P - L) := rfl

/-- Euclidean projection of a matrix `W` onto the Frobenius ball `{X | Re tr(Xᴴ X) ≤ P}`. -/
@[expose] def frobBallProj {m n : Type*} [Fintype m] [Fintype n]
    (P : ℝ) (W : Matrix m n ℂ) : Matrix m n ℂ :=
  let nW2 : ℝ := RCLike.re ((Wᴴ * W).trace)
  if nW2 ≤ P then W
  else if 0 < nW2 ∧ 0 < P then (Real.sqrt (P / nW2) : ℂ) • W else 0

/-- Defining equation for `PaperLib.Optimization.frobBallProj`. -/
theorem frobBallProj_def {m n : Type*} [Fintype m] [Fintype n] (P : ℝ) (W : Matrix m n ℂ) :
    frobBallProj P W =
      let nW2 : ℝ := RCLike.re ((Wᴴ * W).trace)
      if nW2 ≤ P then W
      else if 0 < nW2 ∧ 0 < P then (Real.sqrt (P / nW2) : ℂ) • W else 0 := rfl

private lemma re_trace_smul_conjTranspose_self_ss {m n : Type*} [Fintype m] [Fintype n]
    (α : ℝ) (W : Matrix m n ℂ) :
    RCLike.re ((((α : ℂ) • W)ᴴ * ((α : ℂ) • W)).trace) = α ^ 2 * RCLike.re ((Wᴴ * W).trace) := by
  rw [conjTranspose_ofReal_smul_ss, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, re_coe_mul_ss, re_coe_mul_ss]
  ring

/-- `frobBallProj P W` lies in `{X | Re tr(Xᴴ X) ≤ P}` whenever `0 ≤ P`. -/
theorem frobBallProj_mem {m n : Type*} [Fintype m] [Fintype n]
    {P : ℝ} (hP : 0 ≤ P) (W : Matrix m n ℂ) :
    RCLike.re (((frobBallProj P W)ᴴ * frobBallProj P W).trace) ≤ P := by
  rw [frobBallProj_def]; dsimp only
  split_ifs with hle hpos
  · exact hle
  · rw [re_trace_smul_conjTranspose_self_ss, Real.sq_sqrt (div_nonneg hP hpos.1.le),
      div_mul_cancel₀ _ hpos.1.ne']
  · simp [hP]

/-- `frobBallProj P W` minimizes the squared Frobenius distance `Re tr((X - W)ᴴ (X - W))` over
`{X | Re tr(Xᴴ X) ≤ P}` whenever `0 ≤ P`. -/
theorem isMinOn_frobBallProj {m n : Type*} [Fintype m] [Fintype n]
    {P : ℝ} (hP : 0 ≤ P) (W : Matrix m n ℂ) :
    IsMinOn (fun X ↦ RCLike.re (((X - W)ᴴ * (X - W)).trace))
      {X | RCLike.re ((Xᴴ * X).trace) ≤ P} (frobBallProj P W) := by
  classical
  have hid : ∀ X : Matrix m n ℂ,
      RCLike.re (((X - W)ᴴ * (X - W)).trace) =
        RCLike.re ((Xᴴ * X).trace) - 2 * RCLike.re ((Xᴴ * W).trace) +
          RCLike.re ((Wᴴ * W).trace) := fun X ↦ by
    have h1 := re_trace_add_conjTranspose_self X (-W) 1
    simp only [Complex.ofReal_one, one_smul, Matrix.conjTranspose_neg, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.trace_neg, map_neg, one_pow, mul_one, ← sub_eq_add_neg] at h1
    rw [h1]; ring
  set R1 : Matrix m m ℂ := 1
  have hR1 : R1.PosSemidef := Matrix.PosSemidef.one
  intro X hX
  change RCLike.re (((frobBallProj P W - W)ᴴ * (frobBallProj P W - W)).trace) ≤
    RCLike.re (((X - W)ᴴ * (X - W)).trace)
  rw [frobBallProj_def]; dsimp only
  split_ifs with hle hpos
  · rw [sub_self, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, map_zero]
    exact re_trace_conjTranspose_mul_self_nonneg_ss (X - W)
  · set α : ℝ := Real.sqrt (P / RCLike.re ((Wᴴ * W).trace))
    have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hpos.2 hpos.1)
    set γ : ℝ := α⁻¹ - 1
    have hγ : 0 ≤ γ := by
      have hα1 : α ≤ 1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ (not_le.mp hle).le hpos.1.le)
      linarith [(one_le_inv₀ hα).mpr hα1]
    have hstat : (R1 + (γ : ℂ) • 1) * ((α : ℂ) • W) = W := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add,
        show α + γ * α = 1 by dsimp [γ]; field_simp [hα.ne']; ring,
        Complex.ofReal_one, one_smul]
    have hnorm : RCLike.re ((((α : ℂ) • W)ᴴ * ((α : ℂ) • W)).trace) = P := by
      rw [re_trace_smul_conjTranspose_self_ss, Real.sq_sqrt (div_nonneg hP hpos.1.le),
        div_mul_cancel₀ _ hpos.1.ne']
    have hq := (isMinOn_frobBallQuadObj_of_kkt hR1 W ((α : ℂ) • W) hnorm.le hγ hstat
      (by rw [hnorm, sub_self, mul_zero])).2 hX
    rw [hid ((α : ℂ) • W), hid X]
    change frobBallQuadObj R1 W ((α : ℂ) • W) ≤ frobBallQuadObj R1 W X at hq
    simp only [frobBallQuadObj_apply, R1, Matrix.mul_one] at hq
    linarith
  · have hP0 : P = 0 := hP.eq_or_lt.elim Eq.symm fun hgt ↦ False.elim <|
      hpos ⟨(re_trace_conjTranspose_mul_self_nonneg_ss W).lt_of_ne'
        fun h0 ↦ hle (h0.symm ▸ hP), hgt⟩
    have hX0 : X = 0 := (re_trace_conjTranspose_mul_self_eq_zero_iff_ss X).mp
      (le_antisymm (hP0 ▸ hX) (re_trace_conjTranspose_mul_self_nonneg_ss X))
    rw [hX0]

/-- **Majorized Frobenius-ball optimality (`Part (3)`):** with `L > 0`, `C = Q + (L I - R) X₀`, and
`X_proj = frobBallProj P (L⁻¹ • C)`, `X_proj` globally minimizes `frobBallMajorizedQuad R Q L X₀`
over `{X | Re tr(Xᴴ X) ≤ P}`, with exact KKT stationarity `(L I + μ* I) X_proj = C` and
complementary slackness for `μ* = frobBallMajorizedDual R Q L P X₀`. -/
theorem isMinOn_frobBallMajorizedQuad {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m m ℂ) (Q : Matrix m n ℂ) {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (X₀ : Matrix m n ℂ) :
    let C : Matrix m n ℂ := Q + ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀;
    let Xp : Matrix m n ℂ := frobBallProj P ((L⁻¹ : ℂ) • C);
    let μ : ℝ := frobBallMajorizedDual R Q L P X₀;
    RCLike.re ((Xpᴴ * Xp).trace) ≤ P ∧
      0 ≤ μ ∧
      ((L + μ : ℝ) : ℂ) • Xp = C ∧
      μ * (RCLike.re ((Xpᴴ * Xp).trace) - P) = 0 ∧
      IsMinOn (frobBallMajorizedQuad R Q L X₀) {X | RCLike.re ((Xᴴ * X).trace) ≤ P} Xp := by
  intro C Xp μ
  set W : Matrix m n ℂ := (L⁻¹ : ℝ) • C
  have hW_eq : ((L⁻¹ : ℂ) • C) = W := by rw [← Complex.ofReal_inv]; rfl
  have hXp_mem : RCLike.re ((Xpᴴ * Xp).trace) ≤ P := frobBallProj_mem hP.le ((L⁻¹ : ℂ) • C)
  have hμ_nonneg : 0 ≤ μ := le_max_left _ _
  have hW_norm : RCLike.re ((Wᴴ * W).trace) = L⁻¹ ^ 2 * RCLike.re ((Cᴴ * C).trace) :=
    re_trace_smul_conjTranspose_self_ss L⁻¹ C
  have hsqrtC : Real.sqrt (RCLike.re ((Wᴴ * W).trace)) =
      Real.sqrt (RCLike.re ((Cᴴ * C).trace)) / L := by
    rw [hW_norm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hL.le), inv_mul_eq_div]
  have hsqrt_le_iff : RCLike.re ((Wᴴ * W).trace) ≤ P ↔
      Real.sqrt (RCLike.re ((Cᴴ * C).trace)) / Real.sqrt P - L ≤ 0 := by
    have h1 : RCLike.re ((Wᴴ * W).trace) ≤ P ↔
        Real.sqrt (RCLike.re ((Wᴴ * W).trace)) ≤ Real.sqrt P := by
      refine ⟨Real.sqrt_le_sqrt, fun h ↦ ?_⟩
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (re_trace_conjTranspose_mul_self_nonneg_ss W), Real.sq_sqrt hP.le] at this
    rw [h1, hsqrtC, div_le_iff₀ hL, sub_nonpos, div_le_iff₀ (Real.sqrt_pos.mpr hP),
      mul_comm (Real.sqrt P) L]
  have hstat_comp : ((L + μ : ℝ) : ℂ) • Xp = C ∧ μ * (RCLike.re ((Xpᴴ * Xp).trace) - P) = 0 := by
    by_cases hle : RCLike.re ((Wᴴ * W).trace) ≤ P
    · have hμ0 : μ = 0 := max_eq_left (hsqrt_le_iff.mp hle)
      have hXpW : Xp = W := by
        change frobBallProj P ((L⁻¹ : ℂ) • C) = W; rw [hW_eq, frobBallProj_def]
        exact ite_eq_left hle
      rw [hμ0, hXpW, add_zero, zero_mul]
      change Complex.ofReal L • (Complex.ofReal L⁻¹ • C) = C ∧ (0 : ℝ) = 0
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne', Complex.ofReal_one, one_smul]
      exact ⟨rfl, rfl⟩
    · have hWpos : 0 < RCLike.re ((Wᴴ * W).trace) :=
        (re_trace_conjTranspose_mul_self_nonneg_ss W).lt_of_ne' fun h0 ↦ hle (by linarith)
      have hC_ne : 0 < Real.sqrt (RCLike.re ((Cᴴ * C).trace)) := by
        rw [hW_norm] at hWpos
        have hC2 : 0 < RCLike.re ((Cᴴ * C).trace) := by
          by_contra hc; have h0 := le_antisymm (le_of_not_gt hc)
            (re_trace_conjTranspose_mul_self_nonneg_ss C)
          rw [h0, mul_zero] at hWpos; exact lt_irrefl 0 hWpos
        exact Real.sqrt_pos.mpr hC2
      have hgt : 0 < Real.sqrt (RCLike.re ((Cᴴ * C).trace)) / Real.sqrt P - L := by
        by_contra hle0; exact hle (hsqrt_le_iff.mpr (le_of_not_gt hle0))
      have hμeq : μ = Real.sqrt (RCLike.re ((Cᴴ * C).trace)) / Real.sqrt P - L :=
        max_eq_right hgt.le
      have hXpW : Xp = (Real.sqrt (P / RCLike.re ((Wᴴ * W).trace)) : ℂ) • W := by
        change frobBallProj P ((L⁻¹ : ℂ) • C) = _; rw [hW_eq, frobBallProj_def]
        dsimp only; simp only [hle, ↓reduceIte, hWpos, hP, and_self]
      have hXp_norm : RCLike.re ((Xpᴴ * Xp).trace) = P := by
        rw [hXpW, re_trace_smul_conjTranspose_self_ss,
          Real.sq_sqrt (div_nonneg hP.le hWpos.le), div_mul_cancel₀ _ hWpos.ne']
      have hscale : (L + μ) * Real.sqrt (P / RCLike.re ((Wᴴ * W).trace)) * L⁻¹ = 1 := by
        have hs1 : L + μ = Real.sqrt (RCLike.re ((Cᴴ * C).trace)) / Real.sqrt P := by
          linarith [hμeq]
        rw [hs1, Real.sqrt_div hP.le, hsqrtC]
        field_simp [hL.ne', hC_ne.ne', (Real.sqrt_pos.mpr hP).ne']
      refine ⟨?_, by rw [hXp_norm, sub_self, mul_zero]⟩
      rw [hXpW]
      change Complex.ofReal (L + μ) •
        (Complex.ofReal (Real.sqrt (P / RCLike.re ((Wᴴ * W).trace))) •
          (Complex.ofReal L⁻¹ • C)) = C
      rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hscale,
        Complex.ofReal_one, one_smul]
  have hmin_proj := isMinOn_frobBallProj hP.le W
  refine ⟨hXp_mem, hμ_nonneg, hstat_comp.1, hstat_comp.2, fun X hX ↦ ?_⟩
  have hdist : ∀ Y : Matrix m n ℂ,
      frobBallMajorizedQuad R Q L X₀ Y =
        L * RCLike.re (((Y - W)ᴴ * (Y - W)).trace) - L * RCLike.re ((Wᴴ * W).trace) +
          RCLike.re ((X₀ᴴ * ((L : ℂ) • (1 : Matrix m m ℂ) - R) * X₀).trace) := fun Y ↦ by
    rw [frobBallMajorizedQuad_def]
    have hexp : RCLike.re (((Y - W)ᴴ * (Y - W)).trace) = RCLike.re ((Yᴴ * Y).trace) -
        2 * RCLike.re ((Wᴴ * Y).trace) + RCLike.re ((Wᴴ * W).trace) := by
      have h1 := re_trace_add_conjTranspose_self Y (-W) 1
      simp only [Complex.ofReal_one, one_smul, Matrix.conjTranspose_neg, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.trace_neg, map_neg, one_pow, mul_one, ← sub_eq_add_neg] at h1
      rw [h1, re_trace_conjTranspose_mul_comm_ss Y W]; ring
    have hWY : L * RCLike.re ((Wᴴ * Y).trace) = RCLike.re ((Cᴴ * Y).trace) := by
      have hW_conj : Wᴴ = (Complex.ofReal L⁻¹) • Cᴴ := conjTranspose_ofReal_smul_ss L⁻¹ C
      rw [hW_conj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, re_coe_mul_ss, ← mul_assoc,
        mul_inv_cancel₀ hL.ne', one_mul]
    rw [hexp]; linarith
  change frobBallMajorizedQuad R Q L X₀ Xp ≤ frobBallMajorizedQuad R Q L X₀ X
  rw [hdist Xp, hdist X]
  have hminX := hmin_proj hX
  dsimp only [Xp] at *; rw [hW_eq] at *
  linarith [mul_le_mul_of_nonneg_left hminX hL.le]

end FrobBallQuad

/-! ### 2. Concrete witnesses -/

section Witnesses

private lemma complex_matrix21_eq_ss {A B : Matrix (Fin 2) (Fin 1) ℂ}
    (h0 : A 0 0 = B 0 0) (h1 : A 1 0 = B 1 0) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma fin2_normSq_trace (W : Matrix (Fin 2) (Fin 1) ℂ) :
    RCLike.re ((Wᴴ * W).trace) = ‖W 0 0‖ ^ 2 + ‖W 1 0‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simpa only [map_add] using congrArg₂ (· + ·) (re_star_self_eq_normSq_ss (W 0 0))
    (re_star_self_eq_normSq_ss (W 1 0))

private lemma frobBallQuadWaterfill_e1_zero (Rs : Matrix (Fin 2) (Fin 2) ℂ) (hRs : Rs.PosSemidef)
    (Qs : Matrix (Fin 2) (Fin 1) ℂ) (P : ℝ) (hp : waterfillParam Rs Qs P = 0)
    (hRs1 : Rs *ᵥ (![0, 1] : Fin 2 → ℂ) = 0) :
    frobBallQuadWaterfill Rs Qs P 1 0 = 0 := by
  set U : Matrix (Fin 2) (Fin 2) ℂ :=
    (hRs.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  set lam : Fin 2 → ℝ := hRs.isHermitian.eigenvalues
  have hU_left : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hRs.isHermitian.eigenvectorUnitary.2
  let e1 : Fin 2 → ℂ := ![0, 1]
  have hspec := hRs.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec
  change Rs = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hspec
  have hDe1 : Matrix.diagonal (RCLike.ofReal ∘ lam) *ᵥ (Uᴴ *ᵥ e1) = 0 := by
    calc Matrix.diagonal (RCLike.ofReal ∘ lam) *ᵥ (Uᴴ *ᵥ e1)
        = (Uᴴ * U) *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ lam) *ᵥ (Uᴴ *ᵥ e1)) := by
            rw [hU_left, Matrix.one_mulVec]
      _ = Uᴴ *ᵥ (U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ lam) *ᵥ (Uᴴ *ᵥ e1))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = Uᴴ *ᵥ (Rs *ᵥ e1) := by
            rw [hspec]; simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hRs1, mulVec_zero]
  let Dpinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i ↦ if lam i = 0 then 0 else Complex.ofReal (lam i)⁻¹
  have hW_def : frobBallQuadWaterfill Rs Qs P = U * Dpinv * Uᴴ * Qs := by
    simp only [frobBallQuadWaterfill, hRs.isHermitian, ↓reduceDIte, hp, add_zero]; rfl
  have he1_dot : (star e1) ᵥ* frobBallQuadWaterfill Rs Qs P = 0 := by
    rw [hW_def]
    have h1 : (star e1) ᵥ* (U * Dpinv) = 0 := by
      ext j
      rw [← vecMul_vecMul, show (star e1) ᵥ* U = star (Uᴴ *ᵥ e1) by
        rw [star_mulVec, conjTranspose_conjTranspose], vecMul_diagonal]
      have hDe1j := congrFun hDe1 j; rw [mulVec_diagonal] at hDe1j
      simp only [Pi.star_apply, Function.comp_apply, mul_ite, mul_zero] at hDe1j ⊢
      by_cases hlj : lam j = 0
      · simp [hlj]
      · simp [(mul_eq_zero.mp hDe1j).resolve_left (Complex.ofReal_ne_zero.mpr hlj), hlj]
    calc (star e1) ᵥ* (U * Dpinv * Uᴴ * Qs)
        = ((star e1) ᵥ* (U * Dpinv)) ᵥ* (Uᴴ * Qs) := by simp only [Matrix.mul_assoc, vecMul_vecMul]
      _ = 0 := by rw [h1, zero_vecMul]
  have hdot0 := congrFun he1_dot 0
  simp only [vecMul, dotProduct, Pi.star_apply, Fin.sum_univ_two, e1, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_zero, zero_mul, star_one, one_mul, zero_add, Pi.zero_apply] at hdot0
  exact hdot0

private lemma diag21_kkt_entries (a b c d : ℂ) (γ : ℝ) (W : Matrix (Fin 2) (Fin 1) ℂ)
    (hstat : (Matrix.diagonal ![a, b] + (γ : ℂ) • 1) * W = Matrix.of ![![c], ![d]]) :
    (a + γ) * W 0 0 = c ∧ (b + γ) * W 1 0 = d := by
  have h0 := congrFun (congrFun hstat 0) 0; have h1 := congrFun (congrFun hstat 1) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero, zero_ne_one, ite_false,
    mul_one, mul_zero, add_zero, Matrix.cons_val_fin_one] at h0 h1
  exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- **Concrete `2 × 1` water-filling witness** covering both positive-definite active/inactive
regimes and singular positive-semidefinite regimes on `R = diag(1, 0)`. -/
private theorem surrogates_waterfill_witness :
    Nontrivial (Fin 2) ∧
      let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 3]
      let Q : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![2], ![4]]
      let Rs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
      let Qs0 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
      let Qs1 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
      R.PosDef ∧ Rs.PosSemidef ∧
        waterfillParam R Q 2 = 1 ∧ frobBallQuadWaterfill R Q 2 = Matrix.of ![![1], ![1]] ∧
        frobBallQuadObj R Q (frobBallQuadWaterfill R Q 2) = -8 ∧
        waterfillParam R Q 10 = 0 ∧ frobBallQuadWaterfill R Q 10 = Matrix.of ![![2], ![4 / 3]] ∧
        frobBallQuadWaterfill Rs Qs0 2 = Matrix.of ![![1], ![0]] ∧ waterfillParam Rs Qs0 2 = 0 ∧
        frobBallQuadWaterfill Rs Qs1 1 = Matrix.of ![![0], ![1]] ∧
        waterfillParam Rs Qs1 1 = 1 := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 3]
  let Q : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![2], ![4]]
  let Rs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let Qs0 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let Qs1 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
  have hR : R.PosDef := Matrix.PosDef.diagonal fun i ↦ by rw [RCLike.pos_iff]; fin_cases i <;> simp
  have hRs : Rs.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; rw [RCLike.nonneg_iff]; fin_cases i <;> simp
  have hW1 : Matrix.of ![![(1 : ℂ)], ![(1 : ℂ)]] = frobBallQuadWaterfill R Q 2 :=
    eq_frobBallQuadWaterfill_of_isMinOn hR Q (by norm_num) (by rw [fin2_normSq_trace]; norm_num)
      (isMinOn_frobBallQuadObj_of_kkt hR.posSemidef Q _ (by rw [fin2_normSq_trace]; norm_num)
        (γ := 1) (by norm_num) (by apply complex_matrix21_eq_ss <;>
          simp [R, Q, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
          <;> norm_num) (by rw [fin2_normSq_trace]; norm_num)).2
  have hW2 : Matrix.of ![![(2 : ℂ)], ![(4 / 3 : ℂ)]] = frobBallQuadWaterfill R Q 10 :=
    eq_frobBallQuadWaterfill_of_isMinOn hR Q (by norm_num) (by rw [fin2_normSq_trace]; norm_num)
      (isMinOn_frobBallQuadObj_of_kkt hR.posSemidef Q _ (by rw [fin2_normSq_trace]; norm_num)
        (γ := 0) le_rfl (by apply complex_matrix21_eq_ss <;>
          simp [R, Q, Matrix.mul_apply, Matrix.diagonal_apply]; norm_num) (by ring)).2
  have hmat1 : (R + ((1 : ℝ) : ℂ) • 1)⁻¹ * Q = Matrix.of ![![1], ![1]] := by
    have hq1 : (R + ((1 : ℝ) : ℂ) • 1) * (Matrix.of ![![1], ![1]] : Matrix (Fin 2) (Fin 1) ℂ) =
        Q := by
      apply complex_matrix21_eq_ss <;>
        simp [R, Q, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
        <;> norm_num
    rw [← hq1, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _
        (posDef_det_isUnit_ss (posDef_add_smul_of_pos hR.posSemidef (by norm_num : (0 : ℝ) < 1))),
      Matrix.one_mul]
  have hmat0 : (R + ((0 : ℝ) : ℂ) • 1)⁻¹ * Q = Matrix.of ![![2], ![4 / 3]] := by
    have hq0 : (R + ((0 : ℝ) : ℂ) • 1) *
        (Matrix.of ![![2], ![4 / 3]] : Matrix (Fin 2) (Fin 1) ℂ) = Q := by
      apply complex_matrix21_eq_ss <;>
        simp [R, Q, Matrix.mul_apply, Matrix.diagonal_apply]; norm_num
    rw [← hq0, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (by simpa using posDef_det_isUnit_ss hR), Matrix.one_mul]
  have hinv0 := waterfillSecular_eq_inv_normSq hR.posSemidef Q fun i ↦
    add_pos_of_pos_of_nonneg (hR.eigenvalues_pos i) le_rfl
  have hparam1 : waterfillParam R Q 2 = 1 := by
    have hinv1 := waterfillSecular_eq_inv_normSq hR.posSemidef Q fun i ↦
      add_pos_of_pos_of_nonneg (hR.eigenvalues_pos i) (by norm_num : (0 : ℝ) ≤ 1)
    have hsec1 : waterfillSecular hR.isHermitian Q 1 = 2 := by
      rw [← hinv1, hmat1, fin2_normSq_trace]; norm_num
    have hlt2 : 2 < waterfillSecular hR.isHermitian Q 0 := by
      rw [← hinv0, hmat0, fin2_normSq_trace]; norm_num
    have h2 := waterfillParam_pos_of_gt hR.posSemidef Q (by norm_num : (0 : ℝ) < 2)
      (Or.inr (by simpa [waterfillSecular, waterfillModeEnergy] using hlt2))
    obtain ⟨_, _, hγ_uniq⟩ := exists_waterfill_param_psd hR.posSemidef Q (by norm_num)
      (Or.inr hlt2)
    exact (hγ_uniq _ ⟨h2.1, by simpa [waterfillSecular, waterfillModeEnergy] using h2.2⟩).trans
      (hγ_uniq 1 ⟨by norm_num, hsec1⟩).symm
  have hparam2 : waterfillParam R Q 10 = 0 := by
    have hle10 : waterfillSecular hR.isHermitian Q 0 ≤ 10 := by
      rw [← hinv0, hmat0, fin2_normSq_trace]; norm_num
    exact waterfillParam_eq_zero_of_le hR.posSemidef Q 10
      (fun i hi0 ↦ absurd hi0 (hR.eigenvalues_pos i).ne')
      (by simpa [waterfillSecular, waterfillModeEnergy] using hle10)
  have hobj1 : frobBallQuadObj R Q (Matrix.of ![![(1 : ℂ)], ![(1 : ℂ)]]) = -8 := by
    simp only [frobBallQuadObj_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [R, Q]
  have hQs0_kkt := waterfillParam_kkt_psd hRs Qs0 (by norm_num : (0 : ℝ) < 2)
  have hQs1_kkt := waterfillParam_kkt_psd hRs Qs1 (by norm_num : (0 : ℝ) < 1)
  have hQs0_param : waterfillParam Rs Qs0 2 = 0 := by
    by_contra hne
    have hγ_pos : 0 < waterfillParam Rs Qs0 2 := hQs0_kkt.1.lt_of_ne' hne
    have hnorm2 : RCLike.re (((frobBallQuadWaterfill Rs Qs0 2)ᴴ *
        frobBallQuadWaterfill Rs Qs0 2).trace) = 2 := by
      linarith [(mul_eq_zero.mp hQs0_kkt.2.2.2).resolve_left hγ_pos.ne']
    obtain ⟨h0, h1⟩ := diag21_kkt_entries 1 0 1 0 _ _ hQs0_kkt.2.2.1
    have hW10 : frobBallQuadWaterfill Rs Qs0 2 1 0 = 0 :=
      (mul_eq_zero.mp (by simpa using h1)).resolve_left (Complex.ofReal_ne_zero.mpr hγ_pos.ne')
    have hne1 : (1 + (waterfillParam Rs Qs0 2 : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]; linarith
    have hW00 : frobBallQuadWaterfill Rs Qs0 2 0 0 = 1 / (1 + waterfillParam Rs Qs0 2 : ℂ) :=
      eq_div_of_mul_eq hne1 (by linear_combination h0)
    rw [fin2_normSq_trace, hW10, norm_zero, zero_pow two_ne_zero, add_zero, hW00, norm_div,
      norm_one, show ‖(1 + waterfillParam Rs Qs0 2 : ℂ)‖ = 1 + waterfillParam Rs Qs0 2 by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)],
      div_pow, one_pow] at hnorm2
    have hdiv_le : 1 / (1 + waterfillParam Rs Qs0 2) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hQs0_W : frobBallQuadWaterfill Rs Qs0 2 = Matrix.of ![![1], ![0]] := by
    have hstat := hQs0_kkt.2.2.1; rw [hQs0_param] at hstat
    obtain ⟨h0, _⟩ := diag21_kkt_entries 1 0 1 0 0 _ hstat
    refine complex_matrix21_eq_ss (by simpa using h0)
      (frobBallQuadWaterfill_e1_zero Rs hRs Qs0 2 hQs0_param ?_)
    ext k; fin_cases k <;> simp [Rs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQs1_param : waterfillParam Rs Qs1 1 = 1 := by
    have hγ_pos : 0 < waterfillParam Rs Qs1 1 := hQs1_kkt.1.lt_of_ne' fun h0 ↦ by
      have hstat := hQs1_kkt.2.2.1; rw [h0] at hstat
      have ⟨_, h1⟩ := diag21_kkt_entries 1 0 0 1 0 _ hstat; simp at h1
    have hnorm1 : RCLike.re (((frobBallQuadWaterfill Rs Qs1 1)ᴴ *
        frobBallQuadWaterfill Rs Qs1 1).trace) = 1 := by
      linarith [(mul_eq_zero.mp hQs1_kkt.2.2.2).resolve_left hγ_pos.ne']
    obtain ⟨h0, h1⟩ := diag21_kkt_entries 1 0 0 1 _ _ hQs1_kkt.2.2.1
    have hne1 : (1 + (waterfillParam Rs Qs1 1 : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]; linarith
    have hW00 : frobBallQuadWaterfill Rs Qs1 1 0 0 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hne1
    have hW10 : frobBallQuadWaterfill Rs Qs1 1 1 0 = 1 / (waterfillParam Rs Qs1 1 : ℂ) :=
      eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hγ_pos.ne') (by linear_combination h1)
    rw [fin2_normSq_trace, hW00, norm_zero, zero_pow two_ne_zero, zero_add, hW10, norm_div,
      norm_one, Complex.norm_of_nonneg hγ_pos.le, div_pow, one_pow] at hnorm1
    have hsq : waterfillParam Rs Qs1 1 ^ 2 = 1 :=
      ((div_eq_one_iff_eq (pow_ne_zero 2 hγ_pos.ne')).mp hnorm1).symm
    nlinarith
  have hQs1_W : frobBallQuadWaterfill Rs Qs1 1 = Matrix.of ![![0], ![1]] := by
    have hstat := hQs1_kkt.2.2.1; rw [hQs1_param] at hstat
    obtain ⟨h0, h1⟩ := diag21_kkt_entries 1 0 0 1 1 _ hstat
    have h0' : (2 : ℂ) * frobBallQuadWaterfill Rs Qs1 1 0 0 = 0 := by convert h0 using 2; norm_num
    exact complex_matrix21_eq_ss ((mul_eq_zero.mp h0').resolve_left (by norm_num))
      (by simpa using h1)
  exact ⟨hR, hRs, hparam1, hW1.symm, hW1 ▸ hobj1, hparam2, hW2.symm, hQs0_W, hQs0_param,
    hQs1_W, hQs1_param⟩

/-- **Concrete `2 × 1` indefinite majorized projection witness (`Part (3)`).** -/
private theorem surrogates_majorizedProj_witness :
    Nontrivial (Fin 2) ∧
      let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, -1]
      let Q : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![2], ![4]]
      let X₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
      let L : ℝ := 3
      let P : ℝ := 2
      let C : Matrix (Fin 2) (Fin 1) ℂ := Q + ((L : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R) * X₀
      let Xp : Matrix (Fin 2) (Fin 1) ℂ := frobBallProj P ((L⁻¹ : ℂ) • C)
      R.IsHermitian ∧
        ((L : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R).PosSemidef ∧
        C = Matrix.of ![![3], ![8]] ∧
        frobBallMajorizedDual R Q L P X₀ = Real.sqrt 73 / Real.sqrt 2 - 3 ∧
        Xp = ((Real.sqrt (2 / 73) : ℝ) : ℂ) • Matrix.of ![![3], ![8]] ∧
        RCLike.re ((Xpᴴ * Xp).trace) = 2 ∧
        IsMinOn (frobBallMajorizedQuad R Q L X₀) {X | RCLike.re ((Xᴴ * X).trace) ≤ P} Xp := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, -1]
  let Q : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![2], ![4]]
  let X₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  have hR : R.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]
  have hLR : ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R).PosSemidef := by
    have heq : (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R = Matrix.diagonal ![1, 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R] <;> norm_num
    rw [heq, Matrix.posSemidef_diagonal_iff]; intro i; rw [RCLike.nonneg_iff]; fin_cases i <;> simp
  have hC : Q + ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R) * X₀ = Matrix.of ![![3], ![8]] := by
    apply complex_matrix21_eq_ss <;>
      simp [R, Q, X₀, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two]; norm_num
  have hC_norm : RCLike.re (((Matrix.of ![![(3 : ℂ)], ![8]])ᴴ *
      Matrix.of ![![(3 : ℂ)], ![8]]).trace) = 73 := by rw [fin2_normSq_trace]; norm_num
  have hdual : frobBallMajorizedDual R Q 3 2 X₀ = Real.sqrt 73 / Real.sqrt 2 - 3 := by
    rw [frobBallMajorizedDual_def]
    change max 0 (Real.sqrt (RCLike.re (((Q + ((3 : ℂ) • 1 - R) * X₀)ᴴ *
      (Q + ((3 : ℂ) • 1 - R) * X₀)).trace)) / Real.sqrt 2 - 3) = _
    rw [hC, hC_norm]
    have hgt : 3 ≤ Real.sqrt 73 / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (3 * Real.sqrt 2) ^ 2 ≤ Real.sqrt 73 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    exact max_eq_right (sub_nonneg.mpr hgt)
  set C := Q + (((3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R) * X₀
  have hC_inv : ((3 : ℝ) : ℂ)⁻¹ • C = Complex.ofReal (3 : ℝ)⁻¹ • Matrix.of ![![3], ![8]] := by
    rw [← Complex.ofReal_inv]
    change Complex.ofReal (3 : ℝ)⁻¹ • (Q + ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R) * X₀) =
      _
    rw [hC]
  have hW_norm : RCLike.re (((((3 : ℝ) : ℂ)⁻¹ • C)ᴴ * (((3 : ℝ) : ℂ)⁻¹ • C)).trace) =
      73 / 9 := by
    rw [hC_inv, re_trace_smul_conjTranspose_self_ss, hC_norm]; norm_num
  have hXp : frobBallProj 2 (((3 : ℝ) : ℂ)⁻¹ • C) =
      ((Real.sqrt (2 / 73) : ℝ) : ℂ) • Matrix.of ![![3], ![8]] := by
    rw [frobBallProj_def, hW_norm]; dsimp only
    have hnot : ¬ (73 / 9 : ℝ) ≤ 2 := by norm_num
    have hpos : (0 : ℝ) < 73 / 9 ∧ (0 : ℝ) < 2 := ⟨by norm_num, by norm_num⟩
    simp only [hnot, ↓reduceIte, hpos, and_self, hC_inv]
    change Complex.ofReal (Real.sqrt (2 / (73 / 9))) •
      (Complex.ofReal (3 : ℝ)⁻¹ • Matrix.of ![![3], ![8]]) = _
    rw [smul_smul, ← Complex.ofReal_mul]; congr 2
    rw [show (2 : ℝ) / (73 / 9) = 3 ^ 2 * (2 / 73) by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]; ring
  have hnorm_eq : RCLike.re (((frobBallProj 2 (((3 : ℝ) : ℂ)⁻¹ • C))ᴴ *
      frobBallProj 2 (((3 : ℝ) : ℂ)⁻¹ • C)).trace) = 2 := by
    rw [hXp, re_trace_smul_conjTranspose_self_ss, hC_norm, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hR, hLR, hC, hdual, hXp, hnorm_eq,
    (isMinOn_frobBallMajorizedQuad R Q (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
      X₀).2.2.2.2⟩

end Witnesses

end PaperLib.Optimization
