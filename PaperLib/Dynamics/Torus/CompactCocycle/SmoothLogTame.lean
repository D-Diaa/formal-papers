module

public import PaperLib.Dynamics.Torus.CompactCocycle.LieExponential
public import PaperLib.Dynamics.Hamiltonian.TameBounds
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Smooth `SU(2)` Logarithm and Tame Baker--Campbell--Hausdorff Estimates

Coordinate extraction on `su(2)`, the principal-branch power-series logarithm `su2Log` inverting
`su2Exp` on the neighborhood `su2BracketRadius t z < π / 3` (equivalently `su2DistOneSq g < 1`),
analyticity and quadratic vanishing of the three-factor BCH remainder `bchRemainderCoord`, and tame
`C^k` estimates for `bchRemainderCoord (X t) (Y t) (Z t)` via Landau--Kolmogorov interpolation.
-/

public section

namespace Dynamics

open scoped Matrix

/-! ### Section 1: `su(2)` Coordinate Extraction, Norm Equivalence, and Group Distance -/

section Coord

/-- Coordinate extraction `(Im (M 0 0), M 0 1)` on `2 × 2` complex matrices, inverting
`Dynamics.su2Bracket` on `su(2)`. -/
def su2Coord (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ × ℂ :=
  ((M 0 0).im, M 0 1)

/-- Definitional formula for `Dynamics.su2Coord`. -/
theorem su2Coord_def (M : Matrix (Fin 2) (Fin 2) ℂ) : su2Coord M = ((M 0 0).im, M 0 1) := (rfl)

@[simp, grind =] theorem su2Coord_fst (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (su2Coord M).1 = (M 0 0).im := (rfl)

@[simp, grind =] theorem su2Coord_snd (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (su2Coord M).2 = M 0 1 := (rfl)

@[simp, grind =] theorem su2Coord_zero : su2Coord 0 = 0 := by simp [su2Coord_def]

@[simp, grind =] theorem su2Coord_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coord (A + B) = su2Coord A + su2Coord B := by ext <;> simp [su2Coord_def]

@[simp, grind =] theorem su2Coord_neg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coord (-A) = -su2Coord A := by ext <;> simp [su2Coord_def]

@[simp, grind =] theorem su2Coord_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coord (A - B) = su2Coord A - su2Coord B := by ext <;> simp [su2Coord_def]

@[simp, grind =] theorem su2Coord_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coord (c • A) = c • su2Coord A := by ext <;> simp [su2Coord_def]

@[simp, grind =] theorem su2Coord_su2Bracket (t : ℝ) (z : ℂ) :
    su2Coord (su2Bracket t z) = (t, z) := by simp [su2Coord_def]

/-- Reconstruction of a traceless skew-adjoint `2 × 2` complex matrix from its `su2Coord`. -/
theorem su2Bracket_su2Coord {M : Matrix (Fin 2) (Fin 2) ℂ} (hH : Mᴴ = -M) (htr : M.trace = 0) :
    su2Bracket (su2Coord M).1 (su2Coord M).2 = M := by
  have h00 : starRingEnd ℂ (M 0 0) = -M 0 0 := by
    have h := congrFun (congrFun hH 0) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h
    exact h
  have h00re : (M 0 0).re = 0 := by
    have h := congrArg Complex.re h00
    simp only [Complex.conj_re, Complex.neg_re] at h
    linarith
  have h00eq : Complex.I * ((M 0 0).im : ℂ) = M 0 0 := by
    apply Complex.ext <;> simp [h00re]
  have h10 : -(starRingEnd ℂ (M 0 1)) = M 1 0 := by
    have h := congrFun (congrFun hH 1) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h
    linear_combination -h
  have h11 : -M 0 0 = M 1 1 := by
    rw [Matrix.trace_fin_two] at htr
    linear_combination -htr
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Coord_def, h00eq, h10, h11]

/-- The product norm `‖(t, z)‖` on `ℝ × ℂ` is at most `su2BracketRadius t z`. -/
theorem norm_su2Coord_le_su2BracketRadius (t : ℝ) (z : ℂ) :
    ‖(t, z)‖ ≤ su2BracketRadius t z := by
  rw [Prod.norm_def, max_le_iff, su2BracketRadius_def]
  have ht : ‖t‖ ≤ Real.sqrt (t ^ 2 + Complex.normSq z) := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Complex.normSq_nonneg z))
  have hz : ‖z‖ ≤ Real.sqrt (t ^ 2 + Complex.normSq z) := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t))
  exact ⟨ht, hz⟩

/-- The Euclidean radius `su2BracketRadius t z` is at most `2 * ‖(t, z)‖`. -/
theorem su2BracketRadius_le_two_mul_norm (t : ℝ) (z : ℂ) :
    su2BracketRadius t z ≤ 2 * ‖(t, z)‖ := by
  rw [su2BracketRadius_def]
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  have ht : |t| ≤ ‖(t, z)‖ := by
    rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left _ _
  have hz : ‖z‖ ≤ ‖(t, z)‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have htsq : t ^ 2 ≤ ‖(t, z)‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hzsq : Complex.normSq z ≤ ‖(t, z)‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  nlinarith [norm_nonneg (t, z)]

/-- Algebraic squared chordal distance `2 - 2 Re (g 0 0)` from `g ∈ SU(2)` to `1`, equal to
`‖g - 1‖^2` in the `ℓ²` operator norm without requiring norm typeclasses in public signatures. -/
def su2DistOneSq (g : TauCeti.SU2) : ℝ :=
  2 - 2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re

/-- Definitional formula for `Dynamics.su2DistOneSq`. -/
theorem su2DistOneSq_def (g : TauCeti.SU2) :
    su2DistOneSq g = 2 - 2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := (rfl)

@[simp, grind =] theorem su2DistOneSq_one : su2DistOneSq 1 = 0 := by
  simp [su2DistOneSq_def]

private lemma su2_trace_eq_two_mul_re (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re : ℝ) : ℂ) := by
  have h := congrFun (congrFun (TauCeti.SU2.coe_add_star g) 0) 0
  simp only [Matrix.add_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def] at h
  rw [← h]; apply Complex.ext <;> simp; ring

private lemma su2_normSq_row_zero (g : TauCeti.SU2) :
    Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  have hu : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have h00 := congrArg Complex.re (congrFun (congrFun hu 0) 0)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.star_def, Complex.mul_conj, Complex.add_re,
    Complex.ofReal_re, Complex.one_re] at h00
  exact h00

/-- Chordal entrywise expression for `su2DistOneSq g`. -/
theorem su2DistOneSq_eq_chordSq (g : TauCeti.SU2) :
    su2DistOneSq g =
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ^ 2 := by
  have hrow := su2_normSq_row_zero g
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, su2DistOneSq_def]
  rw [Complex.normSq_apply, Complex.normSq_apply] at hrow
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith

/-- Nonnegativity of `su2DistOneSq g`. -/
theorem su2DistOneSq_nonneg (g : TauCeti.SU2) : 0 ≤ su2DistOneSq g := by
  rw [su2DistOneSq_eq_chordSq]; positivity

/-- Formula for `su2DistOneSq (su2Exp t z)` as `2 - 2 cos (su2BracketRadius t z)`. -/
theorem su2DistOneSq_su2Exp (t : ℝ) (z : ℂ) :
    su2DistOneSq (su2Exp t z) = 2 - 2 * Real.cos (su2BracketRadius t z) := by
  rw [su2DistOneSq_def, su2Exp_rodrigues]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    su2Bracket_apply_zero_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_mul,
    sub_self, add_zero]

/-- Chordal bound `su2DistOneSq (su2Exp t z) ≤ su2BracketRadius t z ^ 2`. -/
theorem su2DistOneSq_su2Exp_le (t : ℝ) (z : ℂ) :
    su2DistOneSq (su2Exp t z) ≤ su2BracketRadius t z ^ 2 := by
  rw [su2DistOneSq_su2Exp]
  set r := su2BracketRadius t z
  have hcos : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
    have h := Real.cos_two_mul' (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h
    linarith [Real.cos_sq_add_sin_sq (r / 2)]
  have hsq : Real.sin (r / 2) ^ 2 ≤ (r / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

section L2Helper
open scoped Matrix.Norms.L2Operator

private noncomputable def su2CoordCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := su2Coord
      map_add' := su2Coord_add
      map_smul' := fun c A ↦ by simp }

private lemma norm_su2Coord_le_l2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖su2Coord M‖ ≤ ‖M‖ := by
  rw [su2Coord_def, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨(Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm M 0 0),
    Matrix.norm_apply_le_l2_opNorm M 0 1⟩

private lemma norm_su2CoordCLM_le_one : ‖su2CoordCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦
    (norm_su2Coord_le_l2 M).trans (by rw [one_mul])

private noncomputable def su2BracketCLM : ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ su2Bracket p.1 p.2
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp [Complex.real_smul] }

private lemma norm_su2BracketCLM_le_two : ‖su2BracketCLM‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p ↦ by
    change ‖su2Bracket p.1 p.2‖ ≤ 2 * ‖p‖
    rw [norm_su2Bracket]
    exact su2BracketRadius_le_two_mul_norm p.1 p.2

private lemma l2_opNorm_sub_one_sq_eq_su2DistOneSq (g : TauCeti.SU2) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ^ 2 = su2DistOneSq g := by
  set M := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hu : Mᴴ * M = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have had : M + Mᴴ = ((2 * (M 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← su2_trace_eq_two_mul_re]
    simpa [M, Matrix.star_eq_conjTranspose] using TauCeti.SU2.coe_add_star g
  have hmul : (M - 1)ᴴ * (M - 1) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (su2DistOneSq g : ℂ)) := by
    calc (M - 1)ᴴ * (M - 1)
        = (Mᴴ - 1) * (M - 1) := by simp
      _ = Mᴴ * M + 1 - (M + Mᴴ) := by noncomm_ring
      _ = ((su2DistOneSq g : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [hu, had, su2DistOneSq_def]
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      _ = Matrix.diagonal (fun _ : Fin 2 ↦ (su2DistOneSq g : ℂ)) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : ‖M - 1‖ * ‖M - 1‖ = su2DistOneSq g := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul, Matrix.l2_opNorm_diagonal]
    simp [abs_of_nonneg (su2DistOneSq_nonneg g)]
  simpa [sq] using hsq

private lemma l2_opNorm_su2Exp_eq_one (t : ℝ) (z : ℂ) :
    ‖(su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  set M := (su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ)
  have hu : Mᴴ * M = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup (su2Exp t z).2)
  have hsq : ‖M‖ * ‖M‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hu, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]
    simp
  nlinarith [norm_nonneg M]

private lemma l2_opNorm_su2Exp_sub_one_le (t : ℝ) (z : ℂ) :
    ‖(su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ su2BracketRadius t z := by
  refine (sq_le_sq₀ (norm_nonneg _) (su2BracketRadius_nonneg t z)).mp ?_
  rw [l2_opNorm_sub_one_sq_eq_su2DistOneSq]
  exact su2DistOneSq_su2Exp_le t z

private lemma l2_opNorm_su2Exp_mul₃_sub_one_le (x y z : ℝ × ℂ) :
    ‖(su2Exp x.1 x.2 * su2Exp y.1 y.2 * su2Exp z.1 z.2 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      su2BracketRadius x.1 x.2 + su2BracketRadius y.1 y.2 + su2BracketRadius z.1 z.2 := by
  set A := (su2Exp x.1 x.2 : Matrix (Fin 2) (Fin 2) ℂ)
  set B := (su2Exp y.1 y.2 : Matrix (Fin 2) (Fin 2) ℂ)
  set C := (su2Exp z.1 z.2 : Matrix (Fin 2) (Fin 2) ℂ)
  have hid : A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) := by noncomm_ring
  rw [hid]
  have h1 : ‖(A - 1) * B * C‖ ≤ su2BracketRadius x.1 x.2 :=
    calc ‖(A - 1) * B * C‖
        ≤ ‖(A - 1) * B‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖A - 1‖ * ‖B‖) * ‖C‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ su2BracketRadius x.1 x.2 * 1 * 1 := by
          rw [l2_opNorm_su2Exp_eq_one, l2_opNorm_su2Exp_eq_one]
          gcongr; exact l2_opNorm_su2Exp_sub_one_le x.1 x.2
      _ = su2BracketRadius x.1 x.2 := by ring
  have h2 : ‖(B - 1) * C‖ ≤ su2BracketRadius y.1 y.2 :=
    calc ‖(B - 1) * C‖
        ≤ ‖B - 1‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ su2BracketRadius y.1 y.2 * 1 := by
          rw [l2_opNorm_su2Exp_eq_one]
          gcongr; exact l2_opNorm_su2Exp_sub_one_le y.1 y.2
      _ = su2BracketRadius y.1 y.2 := mul_one _
  exact (norm_add₃_le).trans (add_le_add (add_le_add h1 h2) (l2_opNorm_su2Exp_sub_one_le z.1 z.2))

end L2Helper
end Coord

/-! ### Section 2: Rodrigues Inverse and Principal-Branch `su(2)` Logarithm -/

section Logarithm

/-- Every `g : TauCeti.SU2` with `(trace g).re > -2` (away from `-1`) is `su2Exp t z` for some
`(t, z)` with `su2BracketRadius t z < π`. -/
theorem exists_su2Exp_eq_of_trace_gt (g : TauCeti.SU2)
    (hg : -2 < ((g : Matrix (Fin 2) (Fin 2) ℂ).trace).re) :
    ∃ t : ℝ, ∃ z : ℂ, su2BracketRadius t z < Real.pi ∧ su2Exp t z = g := by
  set M := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set c := (M 0 0).re
  have htr : M.trace = ((2 * c : ℝ) : ℂ) := su2_trace_eq_two_mul_re g
  have htr_re : M.trace.re = 2 * c := by rw [htr, Complex.ofReal_re]
  have hc_gt : -1 < c := by linarith
  have hrow : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := su2_normSq_row_zero g
  have hc_le : c ≤ 1 := by
    have hc2 : c ^ 2 ≤ 1 := by
      nlinarith [Complex.normSq_apply (M 0 0), Complex.normSq_nonneg (M 0 1)]
    nlinarith
  set S : Matrix (Fin 2) (Fin 2) ℂ := M - (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have had : M + Mᴴ = ((2 * c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← htr]
    simpa [M, Matrix.star_eq_conjTranspose] using TauCeti.SU2.coe_add_star g
  have hS_skew : Sᴴ = -S := by
    have hMc : Mᴴ = ((2 * c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M :=
      eq_sub_of_add_eq' had
    simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_one, hMc]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hS_tr : S.trace = 0 := by
    simp only [S, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat, htr]
    push_cast; ring
  have hS_eq := su2Bracket_su2Coord hS_skew hS_tr
  set p := su2Coord S
  set r₀ := su2BracketRadius p.1 p.2
  have hu : Mᴴ * M = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hM_eq : M = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Bracket p.1 p.2 := by
    rw [hS_eq]; simp [S]
  have hr₀_sq : c ^ 2 + r₀ ^ 2 = 1 := by
    have hMH : Mᴴ = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - su2Bracket p.1 p.2 := by
      rw [eq_sub_of_add_eq' had, hM_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have hid : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ,
        (x - y) * (x + y) = x * x + (x * y - y * x) - y ^ 2 := fun _ _ ↦ by
      rw [sq]; noncomm_ring
    have hprod : Mᴴ * M =
        ((c ^ 2 + r₀ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hMH, hM_eq, hid]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self, add_zero, smul_smul,
        su2Bracket_sq_eq_neg_radius_sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [r₀] <;> ring
    have h00 := congrArg Complex.re (congrFun (congrFun (hu.symm.trans hprod) 0) 0)
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.smul_apply, smul_eq_mul, mul_one,
      Complex.ofReal_re] at h00
    exact h00.symm
  by_cases hr₀ : r₀ = 0
  · obtain ⟨hp1, hp2⟩ := su2BracketRadius_eq_zero_iff.mp hr₀
    have hc1 : c = 1 := by nlinarith
    refine ⟨0, 0, by simp [Real.pi_pos], Subtype.ext ?_⟩
    change (su2Exp 0 0 : Matrix (Fin 2) (Fin 2) ℂ) = M
    rw [coe_su2Exp, su2Bracket_zero, NormedSpace.exp_zero, hM_eq, hp1, hp2, hc1]
    simp
  · have hr₀_pos : 0 < r₀ := lt_of_le_of_ne (su2BracketRadius_nonneg p.1 p.2) (Ne.symm hr₀)
    set r := Real.arccos c
    have hr_nn : 0 ≤ r := Real.arccos_nonneg c
    have hr_lt : r < Real.pi := Real.arccos_lt_pi.mpr hc_gt
    have hcos : Real.cos r = c := Real.cos_arccos hc_gt.le hc_le
    have hsin : Real.sin r = r₀ := by
      rw [Real.sin_arccos, show 1 - c ^ 2 = r₀ ^ 2 by linarith, Real.sqrt_sq hr₀_pos.le]
    have hr_pos : 0 < r := by
      refine Real.arccos_pos.mpr (lt_of_le_of_ne hc_le fun h1 ↦ hr₀ ?_)
      have : r₀ ^ 2 = 0 := by rw [h1] at hr₀_sq; linarith
      exact sq_eq_zero_iff.mp this
    have hrad : su2BracketRadius ((r / r₀) * p.1) (((r / r₀ : ℝ) : ℂ) * p.2) = r := by
      rw [su2BracketRadius_def, Complex.normSq_mul, Complex.normSq_ofReal]
      have hsum : ((r / r₀) * p.1) ^ 2 + (r / r₀) * (r / r₀) * Complex.normSq p.2 =
          (r / r₀) ^ 2 * r₀ ^ 2 := by
        rw [su2BracketRadius_sq]; ring
      rw [hsum, show (r / r₀) ^ 2 * r₀ ^ 2 = r ^ 2 by field_simp, Real.sqrt_sq hr_nn]
    have hsm : ((r₀ / r : ℝ) : ℂ) • ((r / r₀) • su2Bracket p.1 p.2) = su2Bracket p.1 p.2 := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, show (r₀ / r) * (r / r₀) = 1 by field_simp,
        Complex.ofReal_one, one_mul]
    refine ⟨(r / r₀) * p.1, ((r / r₀ : ℝ) : ℂ) * p.2, by rw [hrad]; exact hr_lt,
      Subtype.ext ?_⟩
    rw [su2Exp_rodrigues, hrad, hcos, Real.sinc_of_ne_zero hr_pos.ne', hsin, su2Bracket_smul,
      hsm, ← hM_eq]

/-- Every `g : TauCeti.SU2` with `su2DistOneSq g < 1` equals `su2Exp t z` with
`su2BracketRadius t z < π / 3`. -/
theorem exists_su2Exp_eq_of_su2DistOneSq_lt_one (g : TauCeti.SU2) (hg : su2DistOneSq g < 1) :
    ∃ t : ℝ, ∃ z : ℂ, su2BracketRadius t z < Real.pi / 3 ∧ su2Exp t z = g := by
  have hre : 1 / 2 < ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
    rw [su2DistOneSq_def] at hg; linarith
  have htr : -2 < ((g : Matrix (Fin 2) (Fin 2) ℂ).trace).re := by
    rw [su2_trace_eq_two_mul_re, Complex.ofReal_re]; linarith
  obtain ⟨t, z, hr, heq⟩ := exists_su2Exp_eq_of_trace_gt g htr
  refine ⟨t, z, ?_, heq⟩
  have hcos : Real.cos (su2BracketRadius t z) > Real.cos (Real.pi / 3) := by
    have hc := su2DistOneSq_su2Exp t z
    rw [heq] at hc
    rw [Real.cos_pi_div_three]; linarith
  by_contra hge
  push Not at hge
  have hanti := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hr.le hge
  linarith

/-- Principal-branch matrix logarithm series `∑' n, ((-1)^n / (n + 1)) • Δ ^ (n + 1)`. -/
noncomputable def su2LogSeries (Δ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • Δ ^ (n + 1)

/-- Definitional formula for `Dynamics.su2LogSeries`. -/
theorem su2LogSeries_def (Δ : Matrix (Fin 2) (Fin 2) ℂ) : su2LogSeries Δ =
    ∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • Δ ^ (n + 1) := (rfl)

@[simp, grind =] theorem su2LogSeries_zero : su2LogSeries 0 = 0 := by
  simp [su2LogSeries_def]

/-- Principal-branch logarithm `su2LogSeries (M - 1)` on `2 × 2` complex matrices near `1`. -/
noncomputable def su2Log (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2LogSeries (M - 1)

/-- Definitional formula for `Dynamics.su2Log`. -/
theorem su2Log_def (M : Matrix (Fin 2) (Fin 2) ℂ) : su2Log M = su2LogSeries (M - 1) := (rfl)

@[simp, grind =] theorem su2Log_one : su2Log 1 = 0 := by simp [su2Log_def]

/-- Lie-algebra coordinates `su2Coord (su2Log g)` of a matrix `g : TauCeti.SU2`. -/
noncomputable def su2LogCoord (g : TauCeti.SU2) : ℝ × ℂ :=
  su2Coord (su2Log (g : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional formula for `Dynamics.su2LogCoord`. -/
theorem su2LogCoord_def (g : TauCeti.SU2) :
    su2LogCoord g = su2Coord (su2Log (g : Matrix (Fin 2) (Fin 2) ℂ)) := (rfl)

@[simp, grind =] theorem su2LogCoord_one : su2LogCoord 1 = 0 := by simp [su2LogCoord_def]

/-- `su2Log` is a left inverse to `su2Exp` on the ball `su2BracketRadius t z < π / 3`. -/
theorem su2Log_su2Exp {t : ℝ} {z : ℂ} (hr : su2BracketRadius t z < Real.pi / 3) :
    su2Log (su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) = su2Bracket t z := by
  set r := su2BracketRadius t z
  by_cases hr0 : r = 0
  · obtain ⟨ht0, hz0⟩ := su2BracketRadius_eq_zero_iff.mp hr0
    subst ht0 hz0; simp
  · have hr_pos : 0 < r := lt_of_le_of_ne (su2BracketRadius_nonneg t z) (Ne.symm hr0)
    set u : Matrix (Fin 2) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • su2Bracket t z
    have hu_sq : u ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [sq, smul_mul_smul_comm, ← pow_two (su2Bracket t z), su2Bracket_sq_eq_neg_radius_sq,
        smul_smul]
      have hri : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * -((r ^ 2 : ℝ) : ℂ) = -1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          ← Complex.ofReal_one, ← Complex.ofReal_neg]
        congr 1; field_simp [hr_pos.ne']
      rw [hri, neg_one_smul]
    let φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
      (w.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (w.im : ℂ) • u
    have hφ_cont : Continuous φ :=
      ((Complex.continuous_ofReal.comp Complex.continuous_re).smul continuous_const).add
        ((Complex.continuous_ofReal.comp Complex.continuous_im).smul continuous_const)
    have hφ_one : φ 1 = 1 := by simp [φ]
    have hφ_add : ∀ w₁ w₂, φ (w₁ + w₂) = φ w₁ + φ w₂ := fun w₁ w₂ ↦ by
      simp only [φ, Complex.add_re, Complex.add_im, Complex.ofReal_add, add_smul]
      abel
    have hφ_mul : ∀ w₁ w₂, φ (w₁ * w₂) = φ w₁ * φ w₂ := fun w₁ w₂ ↦ by
      simp only [φ, Complex.mul_re, Complex.mul_im, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_mul]
      calc (((w₁.re : ℂ) * w₂.re - w₁.im * w₂.im) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
            ((w₁.re : ℂ) * w₂.im + w₁.im * w₂.re) • u
          = ((w₁.re : ℂ) * w₂.re) • 1 + ((w₁.re : ℂ) * w₂.im + w₁.im * w₂.re) • u +
              ((w₁.im : ℂ) * w₂.im) • u ^ 2 := by
              rw [hu_sq, smul_neg, sub_smul]; abel
        _ = ((w₁.re : ℂ) • 1 + (w₁.im : ℂ) • u) * ((w₂.re : ℂ) • 1 + (w₂.im : ℂ) • u) := by
              simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, ← sq, one_pow,
                add_smul]
              abel_nf
    have hφ_pow : ∀ w (k : ℕ), φ (w ^ k) = (φ w) ^ k := fun w k ↦ by
      induction k with
      | zero => simp [hφ_one]
      | succ k ih => rw [pow_succ, hφ_mul, ih, pow_succ]
    have hφ_real_smul : ∀ (c : ℝ) w, φ (c • w) = (c : ℂ) • φ w := fun c w ↦ by
      rw [Complex.real_smul, hφ_mul]
      have hc : φ (c : ℂ) = (c : ℂ) • 1 := by simp [φ]
      rw [hc, smul_mul_assoc, one_mul]
    have hφ_exp : φ (Complex.exp ((r : ℂ) * Complex.I)) =
        (su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hexp : Complex.exp ((r : ℂ) * Complex.I) = Real.cos r + Real.sin r * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hexp, su2Exp_rodrigues, Real.sinc_of_ne_zero hr_pos.ne']
      simp only [φ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, u, smul_smul]
      congr 2; push_cast; ring
    have hφ_arg : φ ((r : ℂ) * Complex.I) = su2Bracket t z := by
      simp only [φ, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, Complex.ofReal_zero, zero_smul, zero_add, Complex.mul_im,
        add_zero, u, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
    set ζ : ℂ := 1 - Complex.exp ((r : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ < 1 := by
      have hcos : 1 / 2 < Real.cos r := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hr
      have hsq : ‖ζ‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        dsimp only [ζ]
        rw [Complex.exp_mul_I]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.add_re,
          Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
          Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
          Complex.one_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_sub]
        have htrig := Real.cos_sq_add_sin_sq r
        nlinarith
      nlinarith [norm_nonneg ζ]
    have hlog : Complex.log (1 - ζ) = (r : ℂ) * Complex.I := by
      rw [show (1 - ζ : ℂ) = Complex.exp ((r : ℂ) * Complex.I) by simp [ζ]]
      exact Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])
    have hsum_c : HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ n / (n + 1 : ℝ)) • (-ζ) ^ (n + 1))
        ((r : ℂ) * Complex.I) := by
      have h := (Complex.hasSum_taylorSeries_neg_log' hζ_norm).neg
      rw [hlog, neg_neg] at h
      refine h.congr_fun fun n ↦ ?_
      rw [Complex.real_smul, neg_eq_neg_one_mul ζ, mul_pow]
      push_cast
      have hneg : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n = -1 := by
        rw [← pow_add, show (n + 1) + n = 2 * n + 1 by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, one_mul, pow_one]
      calc ((-1 : ℂ) ^ n / ((n : ℂ) + 1)) * ((-1 : ℂ) ^ (n + 1) * ζ ^ (n + 1))
          = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n) * (ζ ^ (n + 1) / ((n : ℂ) + 1)) := by ring
        _ = (-1) * (ζ ^ (n + 1) / ((n : ℂ) + 1)) := by rw [hneg]
        _ = -(ζ ^ (n + 1) / ((n : ℂ) + 1)) := by ring
    have hφ_sub : φ (-ζ) = (su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
      rw [show -ζ = Complex.exp ((r : ℂ) * Complex.I) - 1 by simp [ζ], sub_eq_add_neg, hφ_add,
        ← hφ_exp, show φ (-1) = -1 by
          have : (-1 : ℂ) = (-1 : ℝ) • (1 : ℂ) := by simp
          rw [this, hφ_real_smul, hφ_one]; simp, sub_eq_add_neg]
    let φAdd : ℂ →+ Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := φ, map_zero' := by simp [φ], map_add' := hφ_add }
    have hsum_m : HasSum
        (fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) •
          ((su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) - 1) ^ (n + 1))
        (su2Bracket t z) := by
      have hm := hsum_c.map φAdd hφ_cont
      rw [← hφ_arg]
      refine hm.congr_fun fun n ↦ ?_
      dsimp only [Function.comp_apply, φAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hφ_real_smul, hφ_pow, hφ_sub]
      congr 1; push_cast; rfl
    rw [su2Log_def, su2LogSeries_def]
    exact hsum_m.tsum_eq

/-- `su2LogCoord` is a left inverse to `su2Exp` on the ball `su2BracketRadius t z < π / 3`. -/
theorem su2LogCoord_su2Exp {t : ℝ} {z : ℂ} (hr : su2BracketRadius t z < Real.pi / 3) :
    su2LogCoord (su2Exp t z) = (t, z) := by
  rw [su2LogCoord_def, su2Log_su2Exp hr, su2Coord_su2Bracket]

/-- `su2Exp` is a left inverse to `su2LogCoord` on `{g : TauCeti.SU2 | su2DistOneSq g < 1}`. -/
theorem su2Exp_su2LogCoord {g : TauCeti.SU2} (hg : su2DistOneSq g < 1) :
    su2Exp (su2LogCoord g).1 (su2LogCoord g).2 = g := by
  obtain ⟨t, z, hr, rfl⟩ := exists_su2Exp_eq_of_su2DistOneSq_lt_one g hg
  rw [su2LogCoord_su2Exp hr]

end Logarithm

/-! ### Section 3: Three-Factor BCH Coordinate Map, Smoothness, and Quadratic Vanishing -/

section BCHCoord

/-- Matrix-valued exponential map `p ↦ (su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ)` on `ℝ × ℂ`. -/
noncomputable def su2ExpMat (p : ℝ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional formula for `Dynamics.su2ExpMat`. -/
theorem su2ExpMat_def (p : ℝ × ℂ) : su2ExpMat p = (su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ) :=
  (rfl)

@[simp, grind =] theorem su2ExpMat_zero : su2ExpMat 0 = 1 := by simp [su2ExpMat_def]

/-- Three-factor Baker--Campbell--Hausdorff coordinate map
`log(exp(x) exp(y) exp(z))` in `ℝ × ℂ` coordinates. -/
noncomputable def bchCoord (x y z : ℝ × ℂ) : ℝ × ℂ :=
  su2LogCoord (su2Exp x.1 x.2 * su2Exp y.1 y.2 * su2Exp z.1 z.2)

/-- Definitional formula for `Dynamics.bchCoord`. -/
theorem bchCoord_def (x y z : ℝ × ℂ) :
    bchCoord x y z = su2LogCoord (su2Exp x.1 x.2 * su2Exp y.1 y.2 * su2Exp z.1 z.2) := (rfl)

@[simp, grind =] theorem bchCoord_zero_zero_zero : bchCoord 0 0 0 = 0 := by simp [bchCoord_def]

/-- Evaluating `bchCoord x 0 0` recovers `x` when `su2BracketRadius x.1 x.2 < π / 3`. -/
theorem bchCoord_left_only {x : ℝ × ℂ} (hx : su2BracketRadius x.1 x.2 < Real.pi / 3) :
    bchCoord x 0 0 = x := by simp [bchCoord_def, su2LogCoord_su2Exp hx]

/-- Evaluating `bchCoord 0 y 0` recovers `y` when `su2BracketRadius y.1 y.2 < π / 3`. -/
theorem bchCoord_mid_only {y : ℝ × ℂ} (hy : su2BracketRadius y.1 y.2 < Real.pi / 3) :
    bchCoord 0 y 0 = y := by simp [bchCoord_def, su2LogCoord_su2Exp hy]

/-- Evaluating `bchCoord 0 0 z` recovers `z` when `su2BracketRadius z.1 z.2 < π / 3`. -/
theorem bchCoord_right_only {z : ℝ × ℂ} (hz : su2BracketRadius z.1 z.2 < Real.pi / 3) :
    bchCoord 0 0 z = z := by simp [bchCoord_def, su2LogCoord_su2Exp hz]

/-- Quadratic-and-higher remainder `bchCoord x y z - (x + y + z)` of the three-factor BCH map. -/
noncomputable def bchRemainderCoord (x y z : ℝ × ℂ) : ℝ × ℂ :=
  bchCoord x y z - (x + y + z)

/-- Definitional formula for `Dynamics.bchRemainderCoord`. -/
theorem bchRemainderCoord_def (x y z : ℝ × ℂ) :
    bchRemainderCoord x y z = bchCoord x y z - (x + y + z) := (rfl)

@[simp, grind =] theorem bchRemainderCoord_zero_zero_zero : bchRemainderCoord 0 0 0 = 0 := by
  simp [bchRemainderCoord_def]

/-- Vanishing of `bchRemainderCoord x 0 0` for `su2BracketRadius x.1 x.2 < π / 3`. -/
theorem bchRemainderCoord_left_only {x : ℝ × ℂ} (hx : su2BracketRadius x.1 x.2 < Real.pi / 3) :
    bchRemainderCoord x 0 0 = 0 := by simp [bchRemainderCoord_def, bchCoord_left_only hx]

/-- Vanishing of `bchRemainderCoord 0 y 0` for `su2BracketRadius y.1 y.2 < π / 3`. -/
theorem bchRemainderCoord_mid_only {y : ℝ × ℂ} (hy : su2BracketRadius y.1 y.2 < Real.pi / 3) :
    bchRemainderCoord 0 y 0 = 0 := by simp [bchRemainderCoord_def, bchCoord_mid_only hy]

/-- Vanishing of `bchRemainderCoord 0 0 z` for `su2BracketRadius z.1 z.2 < π / 3`. -/
theorem bchRemainderCoord_right_only {z : ℝ × ℂ} (hz : su2BracketRadius z.1 z.2 < Real.pi / 3) :
    bchRemainderCoord 0 0 z = 0 := by simp [bchRemainderCoord_def, bchCoord_right_only hz]

section SeriesExpansion

private noncomputable def su2LogTail (Δ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑' n : ℕ, ((-1 : ℂ) ^ (n + 1) / ((n + 2 : ℕ) : ℂ)) • Δ ^ n

private noncomputable def expTail (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑' n : ℕ, (((Nat.factorial (n + 2) : ℂ))⁻¹) • A ^ n

section Analyticity
open scoped Matrix.Norms.L2Operator

private lemma norm_pow_le_of_l2 (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  rcases n with _ | n
  · simp
  · exact norm_pow_le' A (Nat.succ_pos n)

private lemma exp_eq_one_add_add_mul_tail (A : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp A = 1 + A + A * (A * expTail A) := by
  have hs : Summable fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • A ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  have hexp : NormedSpace.exp A = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • A ^ n :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).tsum_eq.symm
  rw [hexp, ← hs.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one]
  congr 1
  have hs2 : Summable fun n : ℕ ↦ ((Nat.factorial (n + 2) : ℂ)⁻¹) • A ^ n := by
    refine Summable.of_norm_bounded_eventually (Real.summable_pow_div_factorial ‖A‖)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_pow_le_of_l2 A n) (by positivity)).trans ?_
    rw [← div_eq_inv_mul]
    have hfac : (Nat.factorial n : ℝ) ≤ Nat.factorial (n + 2) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
    gcongr
  have h1 := (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) A).map_tsum hs2
  have h2 := (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) A).summable hs2
  have h3 := (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) A).map_tsum h2
  simp only [ContinuousLinearMap.mul_apply'] at h1 h3
  change ∑' n : ℕ, ((Nat.factorial (n + 2) : ℂ)⁻¹) • A ^ (n + 2) =
    A * (A * ∑' n : ℕ, ((Nat.factorial (n + 2) : ℂ)⁻¹) • A ^ n)
  rw [h1, h3]
  refine tsum_congr fun n ↦ ?_
  simp only [mul_smul_comm]
  rw [Nat.add_comm n 2, pow_add, pow_two, mul_assoc]

private lemma summable_su2LogSeries {Δ : Matrix (Fin 2) (Fin 2) ℂ} (hΔ : ‖Δ‖ < 1) :
    Summable fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • Δ ^ (n + 1) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg Δ) hΔ).mul_left ‖Δ‖)
    fun n ↦ ?_
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
  have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * ‖Δ ^ (n + 1)‖
      ≤ 1 * ‖Δ‖ ^ (n + 1) :=
        mul_le_mul (inv_le_one_of_one_le₀ hden) (norm_pow_le' Δ (Nat.succ_pos n))
          (norm_nonneg _) zero_le_one
    _ = ‖Δ‖ * ‖Δ‖ ^ n := by rw [one_mul, pow_succ']

private lemma summable_su2LogTail {Δ : Matrix (Fin 2) (Fin 2) ℂ} (hΔ : ‖Δ‖ < 1) :
    Summable fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 1) / ((n + 2 : ℕ) : ℂ)) • Δ ^ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg Δ) hΔ) fun n ↦ ?_
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
  have hden : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
  calc ((n + 2 : ℕ) : ℝ)⁻¹ * ‖Δ ^ n‖
      ≤ 1 * ‖Δ‖ ^ n :=
        mul_le_mul (inv_le_one_of_one_le₀ hden) (norm_pow_le_of_l2 Δ n)
          (norm_nonneg _) zero_le_one
    _ = ‖Δ‖ ^ n := one_mul _

private lemma su2LogSeries_eq_add_mul_tail {Δ : Matrix (Fin 2) (Fin 2) ℂ} (hΔ : ‖Δ‖ < 1) :
    su2LogSeries Δ = Δ + Δ * (Δ * su2LogTail Δ) := by
  rw [su2LogSeries_def, (summable_su2LogSeries hΔ).tsum_eq_zero_add]
  simp only [pow_zero]
  congr 1
  · simp
  have hs := summable_su2LogTail hΔ
  have h1 := (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) Δ).map_tsum hs
  have h2 := (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) Δ).summable hs
  have h3 := (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) Δ).map_tsum h2
  simp only [ContinuousLinearMap.mul_apply'] at h1 h3
  change ∑' n : ℕ, ((-1 : ℂ) ^ (n + 1) / ((n + 1 + 1 : ℕ) : ℂ)) • Δ ^ (n + 1 + 1) =
    Δ * (Δ * su2LogTail Δ)
  rw [su2LogTail, h1, h3]
  refine tsum_congr fun n ↦ ?_
  simp only [mul_smul_comm]
  rw [show n + 1 + 1 = 2 + n by omega, pow_add Δ 2 n, pow_two, mul_assoc]

private lemma ball_one_subset_eball {r : ENNReal} (hr : 1 ≤ r) :
    Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 ⊆
      Metric.eball (0 : Matrix (Fin 2) (Fin 2) ℂ) r := by
  intro Δ hΔ
  rw [Metric.mem_ball, dist_zero_right] at hΔ
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact (ENNReal.ofReal_lt_one.2 hΔ).trans_le hr

private lemma analyticOnNhd_su2LogSeries :
    AnalyticOnNhd ℂ su2LogSeries (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (-1 : ℂ) ^ (n - 1) / (n : ℂ)
  let p := FormalMultilinearSeries.ofScalars (Matrix (Fin 2) (Fin 2) ℂ) c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have hr := FormalMultilinearSeries.inv_le_ofScalars_radius_of_tendsto
      (Matrix (Fin 2) (Fin 2) ℂ) c (r := 1) ?_
    · simpa using hr
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ)) Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
          have : (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) =ᶠ[Filter.atTop]
              fun n ↦ 1 + (n : ℝ)⁻¹ := by
            filter_upwards [Filter.eventually_ne_atTop 0] with n hn
            field_simp [Nat.cast_ne_zero.mpr hn]
          have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          exact Filter.Tendsto.congr' this.symm (by simpa using tendsto_const_nhds.add h0)
        simpa using h1.inv₀ one_ne_zero
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have h1 : ‖c n‖ = (n : ℝ)⁻¹ := by simp [c, hn0, norm_pow]
      have h2 : ‖c (n + 1)‖ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [show c (n + 1) = (-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ) by simp [c]]
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
      rw [Nat.succ_eq_add_one, h2, h1]
      push_cast; field_simp
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) :=
    FormalMultilinearSeries.analyticOnNhd.mono (ball_one_subset_eball hrad)
  refine han.congr Metric.isOpen_ball fun Δ hΔ ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hΔ
  change FormalMultilinearSeries.ofScalarsSum c Δ = su2LogSeries Δ
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  have hsum : HasSum (fun n : ℕ ↦ c n • Δ ^ n) (su2LogSeries Δ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, c, ite_true, zero_smul, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    exact (summable_su2LogSeries hΔ).hasSum
  exact hsum.tsum_eq

private lemma analyticOnNhd_su2LogTail :
    AnalyticOnNhd ℂ su2LogTail (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) := by
  let c : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) / ((n + 2 : ℕ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars (Matrix (Fin 2) (Fin 2) ℂ) c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have hr := FormalMultilinearSeries.inv_le_ofScalars_radius_of_tendsto
      (Matrix (Fin 2) (Fin 2) ℂ) c (r := 1) ?_
    · simpa using hr
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n + 3 : ℝ)) Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (n + 3 : ℝ) / (n + 2 : ℝ)) Filter.atTop (nhds 1) := by
          have : (fun n : ℕ ↦ (n + 3 : ℝ) / (n + 2 : ℝ)) =
              fun n : ℕ ↦ 1 + ((n + 2 : ℕ) : ℝ)⁻¹ := by
            ext n; push_cast; field_simp; ring
          rw [this]
          have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
              (Filter.tendsto_add_atTop_nat 2)
          simpa using tendsto_const_nhds.add h0
        simpa using h1.inv₀ one_ne_zero
      refine hlim.congr fun n ↦ ?_
      have h1 : ‖c n‖ = ((n + 2 : ℕ) : ℝ)⁻¹ := by
        dsimp only [c]
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
      have h2 : ‖c (n + 1)‖ = ((n + 3 : ℕ) : ℝ)⁻¹ := by
        dsimp only [c]
        rw [show n + 1 + 2 = n + 3 by omega, norm_div, norm_pow, norm_neg, norm_one, one_pow,
          Complex.norm_natCast, one_div]
      rw [Nat.succ_eq_add_one, h2, h1]
      push_cast; field_simp
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) :=
    FormalMultilinearSeries.analyticOnNhd.mono (ball_one_subset_eball hrad)
  refine han.congr Metric.isOpen_ball fun Δ _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum c Δ = su2LogTail Δ
  rw [FormalMultilinearSeries.ofScalars_sum_eq]; rfl

private lemma analyticOnNhd_expTail : AnalyticOnNhd ℂ expTail Set.univ := by
  let c : ℕ → ℂ := fun n ↦ ((Nat.factorial (n + 2) : ℂ))⁻¹
  let p := FormalMultilinearSeries.ofScalars (Matrix (Fin 2) (Fin 2) ℂ) c
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto (Matrix (Fin 2) (Fin 2) ℂ) c
      (Filter.Eventually.of_forall fun n ↦ by
        simp [c, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]) ?_
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        (Filter.tendsto_add_atTop_nat 3)
    refine hlim.congr fun n ↦ ?_
    simp only [c, Nat.succ_eq_add_one, norm_inv, Complex.norm_natCast]
    have hfac : (Nat.factorial (n + 1 + 2) : ℝ) = (n + 3 : ℝ) * (Nat.factorial (n + 2) : ℝ) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    push_cast
    field_simp
  have han : AnalyticOnNhd ℂ p.sum Set.univ := by
    simpa [hrad] using (FormalMultilinearSeries.analyticOnNhd (𝕜 := ℂ) (p := p))
  refine han.congr isOpen_univ fun A _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum c A = expTail A
  rw [FormalMultilinearSeries.ofScalars_sum_eq]; rfl

end Analyticity
end SeriesExpansion

/-- Smoothness (`C^∞`) of `bchCoord` on the open ball of radius `1 / 8` in `(ℝ × ℂ)³`. -/
theorem contDiffOn_bchCoord :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) ↦ bchCoord p.1 p.2.1 p.2.2)
      (Metric.ball 0 (1 / 8)) := by
  open scoped Matrix.Norms.L2Operator in
  let Δ : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦
    (su2Exp p.1.1 p.1.2 : Matrix (Fin 2) (Fin 2) ℂ) *
      (su2Exp p.2.1.1 p.2.1.2 : Matrix (Fin 2) (Fin 2) ℂ) *
      (su2Exp p.2.2.1 p.2.2.2 : Matrix (Fin 2) (Fin 2) ℂ) - 1
  have hΔ_sm : ContDiff ℝ (⊤ : ℕ∞) Δ :=
    (((contDiff_coe_su2Exp.comp contDiff_fst).mul
      (contDiff_coe_su2Exp.comp (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_coe_su2Exp.comp (contDiff_snd.comp contDiff_snd))).sub contDiff_const
  have hΔ_ball : ∀ p ∈ Metric.ball (0 : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ)) (1 / 8),
      Δ p ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    have h1 : ‖p.1‖ < 1 / 8 := (norm_fst_le p).trans_lt hp
    have h2 : ‖p.2.1‖ < 1 / 8 := (norm_fst_le p.2).trans_lt ((norm_snd_le p).trans_lt hp)
    have h3 : ‖p.2.2‖ < 1 / 8 := (norm_snd_le p.2).trans_lt ((norm_snd_le p).trans_lt hp)
    have hnorm : ‖Δ p‖ ≤
        su2BracketRadius p.1.1 p.1.2 + su2BracketRadius p.2.1.1 p.2.1.2 +
          su2BracketRadius p.2.2.1 p.2.2.2 := by
      simpa [Δ] using l2_opNorm_su2Exp_mul₃_sub_one_le p.1 p.2.1 p.2.2
    linarith [su2BracketRadius_le_two_mul_norm p.1.1 p.1.2,
      su2BracketRadius_le_two_mul_norm p.2.1.1 p.2.1.2,
      su2BracketRadius_le_two_mul_norm p.2.2.1 p.2.2.2]
  have hlog_sm : ContDiffOn ℝ (⊤ : ℕ∞) su2LogSeries
      (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) :=
    (analyticOnNhd_su2LogSeries.restrictScalars (𝕜 := ℝ)).contDiffOn
      Metric.isOpen_ball.uniqueDiffOn
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ su2CoordCLM (su2LogSeries (Δ p)))
      (Metric.ball (0 : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ)) (1 / 8)) :=
    su2CoordCLM.contDiff.comp_contDiffOn
      (hlog_sm.comp hΔ_sm.contDiffOn fun p hp ↦ hΔ_ball p hp)
  refine hcomp.congr fun p _ ↦ ?_
  simp [bchCoord_def, su2LogCoord_def, su2Log_def, su2CoordCLM, Δ]

/-- Smoothness (`C^∞`) of `bchRemainderCoord` on the open ball of radius `1 / 8` in `(ℝ × ℂ)³`. -/
theorem contDiffOn_bchRemainderCoord :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) ↦ bchRemainderCoord p.1 p.2.1 p.2.2)
      (Metric.ball 0 (1 / 8)) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) ↦ p.1 + p.2.1 + p.2.2) :=
    (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).add (contDiff_snd.comp contDiff_snd)
  exact contDiffOn_bchCoord.sub hlin.contDiffOn

section TameHelpers

private lemma tame_comp_norm_of_norm_zero_le_one
    {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {f : D → E} {U : Set E}
    (hU : IsOpen U) (hfg : Set.range f ⊆ U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hf : IsSmoothBounded f) (hf0 : cNorm 0 f ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {Cg : ℝ} (hCg : ∀ j ≤ n, ∀ x : D, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ Cg)
    (x : D) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ) * (3 : ℝ) ^ (n ^ 3) * Cg * derivSup n f := by
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0 (Nat.zero_le n) x)
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  set M := derivSup n f
  have hM0 : 0 ≤ M := derivSup_nonneg n f
  rcases hM0.eq_or_lt with hM_eq | hM_pos
  · have hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ (0 : ℝ) ^ j := by
      intro j hj1 hjn
      have hj0 : 0 ≤ derivSup j f := derivSup_nonneg j f
      have hj_ne : j ≠ 0 := Nat.ne_of_gt hj1
      have hlk := landau_kolmogorov_multistep hf.1 (fun k _ _ ↦ hf.2 k) (Nat.zero_le j) hjn
      dsimp only [M] at hM_eq
      simp only [Nat.sub_zero] at hlk
      rw [← hM_eq, zero_pow hj_ne, mul_zero] at hlk
      have hsup0 : derivSup j f = 0 :=
        le_antisymm (not_lt.mp fun h ↦ by have := pow_pos h n; linarith) hj0
      rw [zero_pow hj_ne]
      exact (norm_iteratedFDeriv_le_derivSup (hf.2 j) x).trans hsup0.le
    have hcomp := norm_iteratedFDeriv_comp_le' (t := U) hfg hU.uniqueDiffOn hg hf.1 (by simp) x
      (C := Cg) (D := 0)
      (fun j hj ↦ by rw [iteratedFDerivWithin_of_isOpen j hU (hfg ⟨x, rfl⟩)]; exact hCg j hj x) hD
    rw [zero_pow hn_ne, mul_zero] at hcomp
    exact hcomp.trans (by rw [← hM_eq, mul_zero])
  · set K : ℝ := (3 : ℝ) ^ (n ^ 2) * M ^ ((1 : ℝ) / (n : ℝ))
    have hK_pos : 0 < K := by positivity
    have hKn : K ^ n = (3 : ℝ) ^ (n ^ 3) * M := by
      rw [mul_pow, ← pow_mul, show n ^ 2 * n = n ^ 3 by ring,
        ← Real.rpow_natCast (M ^ ((1 : ℝ) / (n : ℝ))) n, ← Real.rpow_mul hM0,
        one_div_mul_cancel (Nat.cast_ne_zero.2 hn_ne), Real.rpow_one]
    have hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ K ^ j := by
      intro j hj1 hjn
      have hlk := landau_kolmogorov_multistep hf.1 (fun k _ _ ↦ hf.2 k) (Nat.zero_le j) hjn
      simp only [Nat.sub_zero] at hlk
      have h0_le : derivSup 0 f ≤ 1 := by simpa only [cNorm_zero_eq] using hf0
      have h0_pow : derivSup 0 f ^ (n - j) ≤ 1 := pow_le_one₀ (derivSup_nonneg 0 f) h0_le
      have h3_exp : j * (n - j) * n ≤ j * n ^ 2 * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left j ((Nat.sub_le n j).trans (by nlinarith)))
      have h3_pow : (3 : ℝ) ^ (j * (n - j) * n) ≤ (3 : ℝ) ^ (j * n ^ 2 * n) :=
        pow_le_pow_right₀ (by norm_num) h3_exp
      have hKjn : (K ^ j) ^ n = (3 : ℝ) ^ (j * n ^ 2 * n) * M ^ j := by
        rw [← pow_mul, mul_comm j n, pow_mul, hKn, mul_pow, ← pow_mul,
          show n ^ 3 * j = j * n ^ 2 * n by ring]
      have hpow_le : derivSup j f ^ n ≤ (K ^ j) ^ n := by
        calc derivSup j f ^ n
            ≤ (3 : ℝ) ^ (j * (n - j) * n) * derivSup 0 f ^ (n - j) * M ^ j := hlk
          _ ≤ (3 : ℝ) ^ (j * (n - j) * n) * 1 * M ^ j :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h0_pow (by positivity)) (by positivity)
          _ = (3 : ℝ) ^ (j * (n - j) * n) * M ^ j := by rw [mul_one]
          _ ≤ (3 : ℝ) ^ (j * n ^ 2 * n) * M ^ j :=
              mul_le_mul_of_nonneg_right h3_pow (by positivity)
          _ = (K ^ j) ^ n := hKjn.symm
      exact (norm_iteratedFDeriv_le_derivSup (hf.2 j) x).trans
        (le_of_pow_le_pow_left₀ hn_ne (pow_nonneg hK_pos.le j) hpow_le)
    have hcomp := norm_iteratedFDeriv_comp_le' (t := U) hfg hU.uniqueDiffOn hg hf.1 (by simp) x
      (C := Cg) (D := K)
      (fun j hj ↦ by rw [iteratedFDerivWithin_of_isOpen j hU (hfg ⟨x, rfl⟩)]; exact hCg j hj x) hD
    exact hcomp.trans_eq (by rw [hKn]; ring)

private lemma comp_compact_cNorm_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {U K : Set E} (hU : IsOpen U) (hK_sub : K ⊆ U) (hK : IsCompact K)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (k : ℕ) :
    ∃ C₀ > 0, ∃ C > 0, ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (f : D → E), IsSmoothBounded f → cNorm 0 f ≤ 1 → (∀ x, f x ∈ K) →
      IsSmoothBounded (g ∘ f) ∧ cNorm 0 (g ∘ f) ≤ C₀ ∧ cNorm k (g ∘ f) ≤ C * (1 + cNorm k f) := by
  have hbd_each : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ y ∈ K, ‖iteratedFDeriv ℝ j g y‖ ≤ Cj := by
    intro j
    have hcont : ContinuousOn (iteratedFDeriv ℝ j g) U :=
      (hg.continuousOn_iteratedFDerivWithin (m := j) (by simp) hU.uniqueDiffOn).congr
        fun y hy ↦ (iteratedFDerivWithin_of_isOpen j hU hy).symm
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hK_sub)
    exact ⟨max 0 C, le_max_left _ _, fun y hy ↦ (hC y hy).trans (le_max_right _ _)⟩
  choose Cj hCj0 hCj using hbd_each
  set C₀ : ℝ := max 1 (Cj 0)
  set Cg : ℝ := max 1 (∑ j ∈ Finset.range (k + 1), Cj j)
  set C : ℝ := ((k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) + 1) * Cg
  refine ⟨C₀, by positivity, C, by positivity, fun {D} _ _ f hf hf0 hfK ↦ ?_⟩
  have hrange : Set.range f ⊆ U := by rintro _ ⟨x, rfl⟩; exact hK_sub (hfK x)
  have hsb : IsSmoothBounded (g ∘ f) :=
    isSmoothBounded_comp_of_bounds hU hrange hg hf.1 (fun j _ ↦ hf.2 j)
      fun j ↦ ⟨Cj j, fun x ↦ hCj j (f x) (hfK x)⟩
  have hc0 : cNorm 0 (g ∘ f) ≤ C₀ := cNorm_zero_le fun x ↦ by
    have h0 := hCj 0 (f x) (hfK x)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (le_max_right _ _)
  have hCg_bd : ∀ j ≤ k, ∀ x : D, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ Cg := fun j hj x ↦
    (hCj j (f x) (hfK x)).trans <|
      (Finset.single_le_sum (fun i _ ↦ hCj0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans
        (le_max_right _ _)
  have hderiv : ∀ j ≤ k, derivSup j (g ∘ f) ≤
      (if j = 0 then Cg else 0) + (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) * Cg * derivSup j f := by
    intro j hj
    split_ifs with hj0
    · subst hj0
      refine (derivSup_le fun x ↦ ?_).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (derivSup_nonneg 0 f)))
      have h0 := hCg_bd 0 (Nat.zero_le k) x
      rw [norm_iteratedFDeriv_zero] at h0 ⊢; exact h0
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      rw [zero_add]
      refine derivSup_le fun x ↦ (tame_comp_norm_of_norm_zero_le_one hU hrange hg hf hf0 hj1
        (fun i hi y ↦ hCg_bd i (hi.trans hj) y) x).trans ?_
      have hfac : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
      have h3 : (3 : ℝ) ^ (j ^ 3) ≤ (3 : ℝ) ^ (k ^ 3) :=
        pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hj 3)
      have hCg_nn : 0 ≤ Cg := by positivity
      have hds_nn : 0 ≤ derivSup j f := derivSup_nonneg j f
      gcongr
  have hCg_nn : 0 ≤ Cg := by positivity
  have hsum : cNorm k (g ∘ f) ≤ C * (1 + cNorm k f) := by
    calc cNorm k (g ∘ f)
        = ∑ j ∈ Finset.range (k + 1), derivSup j (g ∘ f) := rfl
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            ((if j = 0 then Cg else 0) +
              (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) * Cg * derivSup j f) :=
          Finset.sum_le_sum fun j hj ↦ hderiv j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      _ = Cg + (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) * Cg * cNorm k f := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.2 (Nat.succ_pos k)) h,
            ← Finset.mul_sum]; rfl
      _ ≤ C * (1 + cNorm k f) := by
          have hpow : (0 : ℝ) ≤ (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) := by positivity
          have hCk : Cg ≤ C := le_mul_of_one_le_left hCg_nn (by linarith)
          have hCk2 : (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) * Cg ≤ C := by
            simp only [C]; linarith
          calc Cg + (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) * Cg * cNorm k f
              ≤ C * 1 + C * cNorm k f := by
                rw [mul_one]
                exact add_le_add hCk (mul_le_mul_of_nonneg_right hCk2 (cNorm_nonneg k f))
            _ = C * (1 + cNorm k f) := by ring
  exact ⟨hsb, hc0, hsum⟩

section MatrixTame
open scoped Matrix.Norms.L2Operator

private noncomputable def matMulCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := mul_add A
          map_smul' := fun c B ↦ by ext i j; simp [Complex.real_smul] }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Complex.real_smul] }
    1 fun A B ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using Matrix.l2_opNorm_mul A B

private def kMul (s : ℕ) : ℝ := ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (9 : ℝ) ^ (s ^ 2)

private lemma kMul_pos (s : ℕ) : 0 < kMul s := by unfold kMul; positivity

private lemma kMul_nonneg (s : ℕ) : 0 ≤ kMul s := (kMul_pos s).le

private lemma cNorm_matrix_mul_le {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (k : ℕ) {f g : D → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : IsSmoothBounded f) (hg : IsSmoothBounded g) :
    IsSmoothBounded (fun t ↦ f t * g t) ∧
    cNorm 0 (fun t ↦ f t * g t) ≤ cNorm 0 f * cNorm 0 g ∧
    cNorm k (fun t ↦ f t * g t) ≤ kMul k * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) := by
  have hsb : IsSmoothBounded (fun t ↦ f t * g t) := IsSmoothBounded.bilinear matMulCLM hf hg
  have hc0 : cNorm 0 (fun t ↦ f t * g t) ≤ cNorm 0 f * cNorm 0 g := cNorm_zero_le fun t ↦
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (norm_apply_le_cNorm_zero hf t)
      (norm_apply_le_cNorm_zero hg t) (norm_nonneg _) (cNorm_nonneg 0 f))
  have hnorm : ‖matMulCLM‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  have htame : cNorm k (fun t ↦ f t * g t) ≤
      kMul k * ‖matMulCLM‖ * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) :=
    (tame_bilinear_cNorm matMulCLM k hf hg).trans_eq (by rw [kMul])
  have hpos : 0 ≤ cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g :=
    add_nonneg (mul_nonneg (cNorm_nonneg 0 f) (cNorm_nonneg k g))
      (mul_nonneg (cNorm_nonneg k f) (cNorm_nonneg 0 g))
  refine ⟨hsb, hc0, htame.trans ?_⟩
  calc kMul k * ‖matMulCLM‖ * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g)
      ≤ kMul k * 1 * (cNorm 0 f * cNorm k g + cNorm k f * cNorm 0 g) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (kMul_nonneg k)) hpos
    _ = _ := by rw [mul_one]

private lemma cNorm_mul_tail_le {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (k : ℕ) {M₀ M : ℝ} (hM : 0 ≤ M)
    {A B : D → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSmoothBounded A) (hB : IsSmoothBounded B) (hA0 : cNorm 0 A ≤ 1)
    (hB0 : cNorm 0 B ≤ M₀) (hBk : cNorm k B ≤ M * (1 + cNorm k A)) :
    IsSmoothBounded (fun t ↦ A t * B t) ∧
    cNorm 0 (fun t ↦ A t * B t) ≤ M₀ * cNorm 0 A ∧
    cNorm k (fun t ↦ A t * B t) ≤ kMul k * (2 * M + M₀) * cNorm k A := by
  obtain ⟨hsb, hc0, hck⟩ := cNorm_matrix_mul_le k hA hB
  have hA0k : cNorm 0 A ≤ cNorm k A := cNorm_mono (Nat.zero_le k) A
  have hprod : cNorm 0 A * cNorm k B ≤ 2 * M * cNorm k A := by
    calc cNorm 0 A * cNorm k B
        ≤ cNorm 0 A * (M * (1 + cNorm k A)) := mul_le_mul_of_nonneg_left hBk (cNorm_nonneg 0 A)
      _ = M * (cNorm 0 A + cNorm 0 A * cNorm k A) := by ring
      _ ≤ M * (cNorm k A + 1 * cNorm k A) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hA0k (mul_le_mul_of_nonneg_right hA0 (cNorm_nonneg k A))) hM
      _ = 2 * M * cNorm k A := by ring
  have hprod2 : cNorm k A * cNorm 0 B ≤ M₀ * cNorm k A :=
    (mul_le_mul_of_nonneg_left hB0 (cNorm_nonneg k A)).trans_eq (mul_comm _ _)
  refine ⟨hsb, hc0.trans ((mul_le_mul_of_nonneg_left hB0 (cNorm_nonneg 0 A)).trans_eq
    (mul_comm _ _)), hck.trans ?_⟩
  calc kMul k * (cNorm 0 A * cNorm k B + cNorm k A * cNorm 0 B)
      ≤ kMul k * (2 * M * cNorm k A + M₀ * cNorm k A) :=
        mul_le_mul_of_nonneg_left (add_le_add hprod hprod2) (kMul_nonneg k)
    _ = kMul k * (2 * M + M₀) * cNorm k A := by ring

private lemma cNorm_mul_scale_le {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : ℕ) {N0 Ns a0 as b0 bs : ℝ} (hN0 : 0 ≤ N0) (hNs : 0 ≤ Ns)
    (ha0 : 0 ≤ a0) (has : 0 ≤ as)
    {F G : D → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : IsSmoothBounded F) (hG : IsSmoothBounded G)
    (hF0 : cNorm 0 F ≤ a0 * N0) (hFs : cNorm s F ≤ as * Ns)
    (hG0 : cNorm 0 G ≤ b0 * N0) (hGs : cNorm s G ≤ bs * Ns) :
    IsSmoothBounded (fun t ↦ F t * G t) ∧
    cNorm 0 (fun t ↦ F t * G t) ≤ (a0 * b0) * N0 ^ 2 ∧
    cNorm s (fun t ↦ F t * G t) ≤ kMul s * (a0 * bs + as * b0) * N0 * Ns := by
  obtain ⟨hsb, hc0, hcs⟩ := cNorm_matrix_mul_le s hF hG
  refine ⟨hsb, hc0.trans ((mul_le_mul hF0 hG0 (cNorm_nonneg 0 _)
    (mul_nonneg ha0 hN0)).trans_eq (by ring)), hcs.trans ?_⟩
  have h1 : cNorm 0 F * cNorm s G ≤ a0 * bs * N0 * Ns :=
    (mul_le_mul hF0 hGs (cNorm_nonneg s _) (mul_nonneg ha0 hN0)).trans_eq (by ring)
  have h2 : cNorm s F * cNorm 0 G ≤ as * b0 * N0 * Ns :=
    (mul_le_mul hFs hG0 (cNorm_nonneg 0 _) (mul_nonneg has hNs)).trans_eq (by ring)
  calc kMul s * (cNorm 0 F * cNorm s G + cNorm s F * cNorm 0 G)
      ≤ kMul s * (a0 * bs * N0 * Ns + as * b0 * N0 * Ns) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (kMul_nonneg s)
    _ = kMul s * (a0 * bs + as * b0) * N0 * Ns := by ring

private lemma cNorm_add_three_le {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℕ) {f₁ f₂ f₃ : D → E}
    (h₁ : IsSmoothBounded f₁) (h₂ : IsSmoothBounded f₂) (h₃ : IsSmoothBounded f₃) :
    IsSmoothBounded (f₁ + f₂ + f₃) ∧
    cNorm s (f₁ + f₂ + f₃) ≤ cNorm s f₁ + cNorm s f₂ + cNorm s f₃ :=
  ⟨(h₁.add h₂).add h₃,
    (cNorm_add_le s (h₁.add h₂) h₃).trans (add_le_add (cNorm_add_le s h₁ h₂) le_rfl)⟩

private noncomputable def matBr {D : Type*} (W : D → ℝ × ℂ) (t : D) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Bracket (W t).1 (W t).2

private noncomputable def matδ {D : Type*} (W : D → ℝ × ℂ) (t : D) : Matrix (Fin 2) (Fin 2) ℂ :=
  (su2Exp (W t).1 (W t).2 : Matrix (Fin 2) (Fin 2) ℂ) - 1

private noncomputable def matδ₂ {D : Type*} (W : D → ℝ × ℂ) (t : D) : Matrix (Fin 2) (Fin 2) ℂ :=
  matBr W t * (matBr W t * expTail (matBr W t))

private lemma matδ_eq {D : Type*} (W : D → ℝ × ℂ) :
    matδ W = matBr W + matδ₂ W := by
  funext t
  simp only [Pi.add_apply, matδ, matδ₂, matBr, coe_su2Exp]
  rw [exp_eq_one_add_add_mul_tail, add_assoc, add_comm 1 _, add_sub_cancel_right]

private lemma bch_factor_tame (s : ℕ) :
    ∃ K₂ > 0, ∃ Kd > 0, ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (W : D → ℝ × ℂ) {N0 Ns : ℝ}, 0 ≤ N0 → 0 ≤ Ns → N0 ≤ 1 →
      IsSmoothBounded W → cNorm 0 W ≤ 1 / 16 → cNorm 0 W ≤ N0 → cNorm s W ≤ Ns →
      IsSmoothBounded (matBr W) ∧ cNorm s (matBr W) ≤ 2 * cNorm s W ∧
      IsSmoothBounded (matδ₂ W) ∧ cNorm s (matδ₂ W) ≤ K₂ * N0 * Ns ∧
      IsSmoothBounded (matδ W) ∧ cNorm 0 (matδ W) ≤ 2 * cNorm 0 W ∧
      cNorm s (matδ W) ≤ Kd * cNorm s W := by
  have hexp_sm : ContDiffOn ℝ (⊤ : ℕ∞) expTail Set.univ :=
    (analyticOnNhd_expTail.restrictScalars (𝕜 := ℝ)).contDiffOn uniqueDiffOn_univ
  obtain ⟨E₀, hE₀, Es, hEs, hexp_bd⟩ := comp_compact_cNorm_bound isOpen_univ (Set.subset_univ _)
    (isCompact_closedBall (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 8)) hexp_sm s
  set Kt : ℝ := kMul s * (2 * Es + E₀)
  set K₂ : ℝ := kMul s * (4 * Kt + 4 * E₀)
  set Kd : ℝ := 2 + K₂
  have hKt_nn : 0 ≤ Kt := mul_nonneg (kMul_nonneg s) (by positivity)
  have hK₂_pos : 0 < K₂ := mul_pos (kMul_pos s) (by positivity)
  have hKd_pos : 0 < Kd := by linarith
  refine ⟨K₂, hK₂_pos, Kd, hKd_pos, fun {D} _ _ W {N0 Ns} hN0_nn hNs_nn hN0_one
      hW hW0 hWN0 hWNs ↦ ?_⟩
  have hAsb : IsSmoothBounded (matBr W) := hW.comp_clm_left su2BracketCLM
  have hA0w : cNorm 0 (matBr W) ≤ 2 * cNorm 0 W :=
    (cNorm_comp_clm_left_le 0 su2BracketCLM hW).trans
      (mul_le_mul_of_nonneg_right norm_su2BracketCLM_le_two (cNorm_nonneg 0 W))
  have hAsw : cNorm s (matBr W) ≤ 2 * cNorm s W :=
    (cNorm_comp_clm_left_le s su2BracketCLM hW).trans
      (mul_le_mul_of_nonneg_right norm_su2BracketCLM_le_two (cNorm_nonneg s W))
  have hA_one : cNorm 0 (matBr W) ≤ 1 := hA0w.trans (by linarith)
  have hA_K : ∀ t, matBr W t ∈ Metric.closedBall (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 8) :=
    fun t ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_apply_le_cNorm_zero hAsb t).trans (hA0w.trans (by linarith))
  obtain ⟨hET_sb, hET0, hETs⟩ := hexp_bd (matBr W) hAsb hA_one hA_K
  obtain ⟨hAT_sb, hAT0, hATs⟩ := cNorm_mul_tail_le s hEs.le hAsb hET_sb hA_one hET0 hETs
  have hA0 : cNorm 0 (matBr W) ≤ 2 * N0 := hA0w.trans (by linarith)
  have hAs : cNorm s (matBr W) ≤ 2 * Ns := hAsw.trans (by linarith)
  have hAT0N : cNorm 0 (fun t ↦ matBr W t * expTail (matBr W t)) ≤ (2 * E₀) * N0 :=
    hAT0.trans ((mul_le_mul_of_nonneg_left hA0 hE₀.le).trans_eq (by ring))
  have hATsN : cNorm s (fun t ↦ matBr W t * expTail (matBr W t)) ≤ (2 * Kt) * Ns :=
    hATs.trans ((mul_le_mul_of_nonneg_left hAs hKt_nn).trans_eq (by simp only [Kt]; ring))
  obtain ⟨hδ2_sb, _, hδ2s⟩ := cNorm_mul_scale_le s hN0_nn hNs_nn
    (a0 := 2) (as := 2) (b0 := 2 * E₀) (bs := 2 * Kt) (by norm_num) (by norm_num)
    hAsb hAT_sb hA0 hAs hAT0N hATsN
  have hδ2s' : cNorm s (matδ₂ W) ≤ K₂ * N0 * Ns := hδ2s.trans_eq (by simp only [K₂]; ring)
  have hδ2w : cNorm s (matδ₂ W) ≤ K₂ * cNorm s W := by
    have hAT0w : cNorm 0 (fun t ↦ matBr W t * expTail (matBr W t)) ≤ (2 * E₀) * cNorm 0 W :=
      hAT0.trans ((mul_le_mul_of_nonneg_left hA0w hE₀.le).trans_eq (by ring))
    have hATsw : cNorm s (fun t ↦ matBr W t * expTail (matBr W t)) ≤ (2 * Kt) * cNorm s W :=
      hATs.trans ((mul_le_mul_of_nonneg_left hAsw hKt_nn).trans_eq (by simp only [Kt]; ring))
    obtain ⟨_, _, hδ2w_s⟩ := cNorm_mul_scale_le s (cNorm_nonneg 0 W) (cNorm_nonneg s W)
      (a0 := 2) (as := 2) (b0 := 2 * E₀) (bs := 2 * Kt) (by norm_num) (by norm_num)
      hAsb hAT_sb hA0w hAsw hAT0w hATsw
    calc cNorm s (matδ₂ W) ≤ K₂ * cNorm 0 W * cNorm s W :=
          hδ2w_s.trans_eq (by simp only [K₂]; ring)
      _ ≤ K₂ * 1 * cNorm s W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hK₂_pos.le) (cNorm_nonneg s W)
      _ = K₂ * cNorm s W := by ring
  have hδ_sb : IsSmoothBounded (matδ W) := (matδ_eq W).symm ▸ hAsb.add hδ2_sb
  have hδ0 : cNorm 0 (matδ W) ≤ 2 * cNorm 0 W := cNorm_zero_le fun t ↦
    (l2_opNorm_su2Exp_sub_one_le _ _).trans <| (su2BracketRadius_le_two_mul_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_apply_le_cNorm_zero hW t) (by norm_num))
  have hδs : cNorm s (matδ W) ≤ Kd * cNorm s W := by
    rw [matδ_eq W]
    exact (cNorm_add_le s hAsb hδ2_sb).trans
      ((add_le_add hAsw hδ2w).trans_eq (by simp only [Kd]; ring))
  exact ⟨hAsb, hAsw, hδ2_sb, hδ2s', hδ_sb, hδ0, hδs⟩

private lemma bch_matrix_tame_core (s : ℕ) :
    ∃ C > 0, ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (X Y Z : D → ℝ × ℂ),
      IsSmoothBounded X → IsSmoothBounded Y → IsSmoothBounded Z →
      cNorm 0 X ≤ 1 / 16 → cNorm 0 Y ≤ 1 / 16 → cNorm 0 Z ≤ 1 / 16 →
      IsSmoothBounded (fun t ↦ bchRemainderCoord (X t) (Y t) (Z t)) ∧
      cNorm s (fun t ↦ bchRemainderCoord (X t) (Y t) (Z t)) ≤
        C * (cNorm 0 X + cNorm 0 Y + cNorm 0 Z) * (cNorm s X + cNorm s Y + cNorm s Z) := by
  obtain ⟨K₂, hK₂, Kd, hKd, hfac⟩ := bch_factor_tame s
  have hlog_sm : ContDiffOn ℝ (⊤ : ℕ∞) su2LogTail
      (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) :=
    (analyticOnNhd_su2LogTail.restrictScalars (𝕜 := ℝ)).contDiffOn
      Metric.isOpen_ball.uniqueDiffOn
  obtain ⟨L₀, hL₀, Ls, hLs, hlog_bd⟩ := comp_compact_cNorm_bound Metric.isOpen_ball
    (Metric.closedBall_subset_ball (show (1 / 2 : ℝ) < 1 by norm_num))
    (isCompact_closedBall (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2)) hlog_sm s
  set Kxy : ℝ := kMul s * (4 * Kd)
  set Kxyz : ℝ := kMul s * (3 * Kd + 2 * (Kd + Kxy))
  set KQ : ℝ := 3 * K₂ + Kxy + Kxyz
  set KΔ : ℝ := 2 + KQ
  set Klog : ℝ := kMul s * (2 * Ls + L₀)
  set C : ℝ := KQ + kMul s * (2 * (Klog + L₀) * KΔ)
  have hKxy_nn : 0 ≤ Kxy := mul_nonneg (kMul_nonneg s) (by positivity)
  have hKxyz_nn : 0 ≤ Kxyz := mul_nonneg (kMul_nonneg s) (by positivity)
  have hKQ_nn : 0 ≤ KQ := by linarith [hK₂]
  have hKΔ_nn : 0 ≤ KΔ := by linarith
  have hKlog_nn : 0 ≤ Klog := mul_nonneg (kMul_nonneg s) (by positivity)
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos hKQ_nn (mul_pos (kMul_pos s) (by positivity))
  refine ⟨C, hC_pos, fun {D} _ _ X Y Z hX hY hZ hX0 hY0 hZ0 ↦ ?_⟩
  set N0 := cNorm 0 X + cNorm 0 Y + cNorm 0 Z
  set Ns := cNorm s X + cNorm s Y + cNorm s Z
  have hN0_nn : 0 ≤ N0 := add_nonneg (add_nonneg (cNorm_nonneg 0 X) (cNorm_nonneg 0 Y))
    (cNorm_nonneg 0 Z)
  have hNs_nn : 0 ≤ Ns := add_nonneg (add_nonneg (cNorm_nonneg s X) (cNorm_nonneg s Y))
    (cNorm_nonneg s Z)
  have hN0_one : N0 ≤ 1 := by linarith
  have hX0N : cNorm 0 X ≤ N0 := by linarith [cNorm_nonneg 0 Y, cNorm_nonneg 0 Z]
  have hY0N : cNorm 0 Y ≤ N0 := by linarith [cNorm_nonneg 0 X, cNorm_nonneg 0 Z]
  have hZ0N : cNorm 0 Z ≤ N0 := by linarith [cNorm_nonneg 0 X, cNorm_nonneg 0 Y]
  have hXsN : cNorm s X ≤ Ns := by linarith [cNorm_nonneg s Y, cNorm_nonneg s Z]
  have hYsN : cNorm s Y ≤ Ns := by linarith [cNorm_nonneg s X, cNorm_nonneg s Z]
  have hZsN : cNorm s Z ≤ Ns := by linarith [cNorm_nonneg s X, cNorm_nonneg s Y]
  obtain ⟨hAx_sb, hAx_s, hδ2x_sb, hδ2x_s, hδx_sb, hδx_0, hδx_s⟩ :=
    hfac X hN0_nn hNs_nn hN0_one hX hX0 hX0N hXsN
  obtain ⟨hAy_sb, hAy_s, hδ2y_sb, hδ2y_s, hδy_sb, hδy_0, hδy_s⟩ :=
    hfac Y hN0_nn hNs_nn hN0_one hY hY0 hY0N hYsN
  obtain ⟨hAz_sb, hAz_s, hδ2z_sb, hδ2z_s, hδz_sb, hδz_0, hδz_s⟩ :=
    hfac Z hN0_nn hNs_nn hN0_one hZ hZ0 hZ0N hZsN
  obtain ⟨hδxy_sb, _, hδxy_s⟩ := cNorm_mul_scale_le s hN0_nn hNs_nn
    (a0 := 2) (as := Kd) (b0 := 2) (bs := Kd) (by norm_num) hKd.le hδx_sb hδy_sb
    (hδx_0.trans (by linarith)) (hδx_s.trans (mul_le_mul_of_nonneg_left hXsN hKd.le))
    (hδy_0.trans (by linarith)) (hδy_s.trans (mul_le_mul_of_nonneg_left hYsN hKd.le))
  have hδxy_s' : cNorm s (fun t ↦ matδ X t * matδ Y t) ≤ Kxy * N0 * Ns :=
    hδxy_s.trans_eq (by simp only [Kxy]; ring)
  have hδxy_0' : cNorm 0 (fun t ↦ matδ X t * matδ Y t) ≤ 4 * cNorm 0 X * cNorm 0 Y :=
    (cNorm_matrix_mul_le s hδx_sb hδy_sb).2.1.trans
      ((mul_le_mul hδx_0 hδy_0 (cNorm_nonneg 0 _)
        (mul_nonneg (by norm_num) (cNorm_nonneg 0 X))).trans_eq (by ring))
  let Pxy : D → Matrix (Fin 2) (Fin 2) ℂ :=
    matδ X + matδ Y + fun t ↦ matδ X t * matδ Y t
  obtain ⟨hPxy_sb, hPxy_0le⟩ := cNorm_add_three_le 0 hδx_sb hδy_sb hδxy_sb
  obtain ⟨_, hPxy_sle⟩ := cNorm_add_three_le s hδx_sb hδy_sb hδxy_sb
  have hPxy_0 : cNorm 0 Pxy ≤ 3 * N0 := by
    have hxy_lin : cNorm 0 (fun t ↦ matδ X t * matδ Y t) ≤ N0 :=
      hδxy_0'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hX0 (by norm_num)) hY0N
        (cNorm_nonneg 0 Y) (by norm_num)).trans (by linarith))
    have hN0_eq : N0 = cNorm 0 X + cNorm 0 Y + cNorm 0 Z := rfl
    linarith [hPxy_0le, hδx_0, hδy_0, hxy_lin, cNorm_nonneg 0 Z]
  have hPxy_s : cNorm s Pxy ≤ (Kd + Kxy) * Ns := by
    have hxy_lin : cNorm s (fun t ↦ matδ X t * matδ Y t) ≤ Kxy * Ns :=
      hδxy_s'.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN0_one hKxy_nn) hNs_nn).trans_eq (by ring))
    have hxy_sum : cNorm s (matδ X) + cNorm s (matδ Y) ≤ Kd * Ns :=
      ((add_le_add hδx_s hδy_s).trans_eq (mul_add Kd _ _).symm).trans
        (mul_le_mul_of_nonneg_left (by linarith [cNorm_nonneg s Z]) hKd.le)
    calc cNorm s Pxy ≤ cNorm s (matδ X) + cNorm s (matδ Y) +
          cNorm s (fun t ↦ matδ X t * matδ Y t) := hPxy_sle
      _ ≤ Kd * Ns + Kxy * Ns := add_le_add hxy_sum hxy_lin
      _ = (Kd + Kxy) * Ns := by ring
  obtain ⟨hPxyz_sb, _, hPxyz_s⟩ := cNorm_mul_scale_le s hN0_nn hNs_nn
    (a0 := 3) (as := Kd + Kxy) (b0 := 2) (bs := Kd) (by norm_num) (add_nonneg hKd.le hKxy_nn)
    hPxy_sb hδz_sb hPxy_0 hPxy_s (hδz_0.trans (by linarith))
    (hδz_s.trans (mul_le_mul_of_nonneg_left hZsN hKd.le))
  have hPxyz_s' : cNorm s (fun t ↦ Pxy t * matδ Z t) ≤ Kxyz * N0 * Ns :=
    hPxyz_s.trans_eq (by simp only [Kxyz]; ring)
  let Q : D → Matrix (Fin 2) (Fin 2) ℂ :=
    matδ₂ X + matδ₂ Y + matδ₂ Z + (fun t ↦ matδ X t * matδ Y t) + fun t ↦ Pxy t * matδ Z t
  obtain ⟨h123_sb, h123_sle⟩ := cNorm_add_three_le s hδ2x_sb hδ2y_sb hδ2z_sb
  obtain ⟨hQ_sb, hQ_sle⟩ := cNorm_add_three_le s h123_sb hδxy_sb hPxyz_sb
  have hQ_s : cNorm s Q ≤ KQ * N0 * Ns := by
    have hsum := hQ_sle.trans (add_le_add (add_le_add h123_sle hδxy_s') hPxyz_s')
    refine hsum.trans ?_
    have hKQeq : KQ * N0 * Ns =
        K₂ * N0 * Ns + K₂ * N0 * Ns + K₂ * N0 * Ns + Kxy * N0 * Ns + Kxyz * N0 * Ns := by
      simp only [KQ]; ring
    rw [hKQeq]
    linarith [hδ2x_s, hδ2y_s, hδ2z_s]
  let Δ : D → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
    (su2Exp (X t).1 (X t).2 : _) * (su2Exp (Y t).1 (Y t).2 : _) *
      (su2Exp (Z t).1 (Z t).2 : _) - 1
  have hΔ_eq : Δ = matBr X + matBr Y + matBr Z + Q := by
    funext t
    have hδ : ∀ W : D → ℝ × ℂ, (su2Exp (W t).1 (W t).2 : Matrix (Fin 2) (Fin 2) ℂ) =
        matδ W t + 1 := fun W ↦ by simp only [matδ, sub_add_cancel]
    simp only [Δ, hδ, Pi.add_apply, Q, Pxy, matδ_eq]; noncomm_ring
  obtain ⟨hB_sb, hB_sle⟩ := cNorm_add_three_le s hAx_sb hAy_sb hAz_sb
  have hΔ_sb : IsSmoothBounded Δ := hΔ_eq ▸ hB_sb.add hQ_sb
  have hΔ_0 : cNorm 0 Δ ≤ 2 * N0 := cNorm_zero_le fun t ↦
    (l2_opNorm_su2Exp_mul₃_sub_one_le (X t) (Y t) (Z t)).trans <| by
      have h1 := (su2BracketRadius_le_two_mul_norm (X t).1 (X t).2).trans
        (mul_le_mul_of_nonneg_left (norm_apply_le_cNorm_zero hX t) (by norm_num))
      have h2 := (su2BracketRadius_le_two_mul_norm (Y t).1 (Y t).2).trans
        (mul_le_mul_of_nonneg_left (norm_apply_le_cNorm_zero hY t) (by norm_num))
      have h3 := (su2BracketRadius_le_two_mul_norm (Z t).1 (Z t).2).trans
        (mul_le_mul_of_nonneg_left (norm_apply_le_cNorm_zero hZ t) (by norm_num))
      linarith
  have hΔ_s : cNorm s Δ ≤ KΔ * Ns := by
    rw [hΔ_eq]
    have hQ_lin : cNorm s Q ≤ KQ * Ns := hQ_s.trans <|
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hKQ_nn hN0_one) hNs_nn
    have hA_sum : cNorm s (matBr X) + cNorm s (matBr Y) + cNorm s (matBr Z) ≤ 2 * Ns := by
      have : Ns = cNorm s X + cNorm s Y + cNorm s Z := rfl
      linarith [hAx_s, hAy_s, hAz_s]
    calc cNorm s (matBr X + matBr Y + matBr Z + Q)
        ≤ cNorm s (matBr X + matBr Y + matBr Z) + cNorm s Q := cNorm_add_le s hB_sb hQ_sb
      _ ≤ 2 * Ns + KQ * Ns := add_le_add (hB_sle.trans hA_sum) hQ_lin
      _ = KΔ * Ns := by simp only [KΔ]; ring
  have hΔ_one : cNorm 0 Δ ≤ 1 := hΔ_0.trans (by linarith)
  have hΔ_K : ∀ t, Δ t ∈ Metric.closedBall (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2) := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_apply_le_cNorm_zero hΔ_sb t).trans (hΔ_0.trans (by linarith))
  obtain ⟨hLT_sb, hLT0, hLTs⟩ := hlog_bd Δ hΔ_sb hΔ_one hΔ_K
  obtain ⟨hΔLT_sb, hΔLT0, hΔLTs⟩ := cNorm_mul_tail_le s hLs.le hΔ_sb hLT_sb hΔ_one hLT0 hLTs
  have hΔLT0N : cNorm 0 (fun t ↦ Δ t * su2LogTail (Δ t)) ≤ (2 * L₀) * N0 :=
    hΔLT0.trans ((mul_le_mul_of_nonneg_left hΔ_0 hL₀.le).trans_eq (by ring))
  have hΔLTsN : cNorm s (fun t ↦ Δ t * su2LogTail (Δ t)) ≤ (Klog * KΔ) * Ns :=
    hΔLTs.trans ((mul_le_mul_of_nonneg_left hΔ_s hKlog_nn).trans_eq (by simp only [Klog]; ring))
  obtain ⟨hLog2_sb, _, hLog2_s⟩ := cNorm_mul_scale_le s hN0_nn hNs_nn
    (a0 := 2) (as := KΔ) (b0 := 2 * L₀) (bs := Klog * KΔ) (by norm_num) hKΔ_nn
    hΔ_sb hΔLT_sb hΔ_0 hΔ_s hΔLT0N hΔLTsN
  have hrem_fun : (fun t ↦ bchRemainderCoord (X t) (Y t) (Z t)) =
      fun t ↦ su2CoordCLM (Q t + Δ t * (Δ t * su2LogTail (Δ t))) := by
    funext t
    have hΔ_lt : ‖Δ t‖ < 1 := by
      have hm := hΔ_K t; rw [Metric.mem_closedBall, dist_zero_right] at hm; linarith
    have hcoord : su2Coord (matBr X t + matBr Y t + matBr Z t) = X t + Y t + Z t := by
      simp [matBr]
    change bchRemainderCoord (X t) (Y t) (Z t) =
      su2Coord (Q t + Δ t * (Δ t * su2LogTail (Δ t)))
    rw [bchRemainderCoord_def, bchCoord_def, su2LogCoord_def, su2Log_def]
    simp only [Submonoid.coe_mul, ← hcoord, ← su2Coord_sub]
    congr 1
    change su2LogSeries (Δ t) - (matBr X t + matBr Y t + matBr Z t) =
      Q t + Δ t * (Δ t * su2LogTail (Δ t))
    rw [su2LogSeries_eq_add_mul_tail hΔ_lt]
    have h1 := congrFun hΔ_eq t
    simp only [Pi.add_apply] at h1
    rw [h1, add_assoc (matBr X t + matBr Y t + matBr Z t) (Q t), add_sub_cancel_left]
  have hSum_sb : IsSmoothBounded (fun t ↦ Q t + Δ t * (Δ t * su2LogTail (Δ t))) :=
    hQ_sb.add hLog2_sb
  rw [hrem_fun]
  refine ⟨hSum_sb.comp_clm_left su2CoordCLM, ?_⟩
  refine (cNorm_comp_clm_left_le s su2CoordCLM hSum_sb).trans ?_
  refine (mul_le_of_le_one_left (cNorm_nonneg s _) norm_su2CoordCLM_le_one).trans ?_
  refine (cNorm_add_le s hQ_sb hLog2_sb).trans ?_
  calc cNorm s Q + cNorm s (fun t ↦ Δ t * (Δ t * su2LogTail (Δ t)))
      ≤ KQ * N0 * Ns + kMul s * (2 * (Klog + L₀) * KΔ) * N0 * Ns := by
        refine add_le_add hQ_s (hLog2_s.trans_eq (by ring))
    _ = C * N0 * Ns := by simp only [C]; ring

end MatrixTame
end TameHelpers

/-- Quadratic bound on `bchRemainderCoord x y z` for `‖x‖, ‖y‖, ‖z‖ ≤ 1 / 16`. -/
theorem norm_bchRemainderCoord_le :
    ∃ C₀ > 0, ∀ x y z : ℝ × ℂ, ‖x‖ ≤ 1 / 16 → ‖y‖ ≤ 1 / 16 → ‖z‖ ≤ 1 / 16 →
      ‖bchRemainderCoord x y z‖ ≤ C₀ * (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
  obtain ⟨C, hC, hcore⟩ := bch_matrix_tame_core 0
  refine ⟨C, hC, fun x y z hx hy hz ↦ ?_⟩
  have hc := (hcore (fun _ : ℝ ↦ x) (fun _ : ℝ ↦ y) (fun _ : ℝ ↦ z)
    (isSmoothBounded_const x) (isSmoothBounded_const y) (isSmoothBounded_const z)
    (by simpa [cNorm_const] using hx) (by simpa [cNorm_const] using hy)
    (by simpa [cNorm_const] using hz)).2
  simpa [cNorm_const, sq, mul_assoc] using hc

/-- Vanishing of the first Fréchet derivative of `bchRemainderCoord` at `0`. -/
theorem fderiv_bchRemainderCoord_zero :
    fderiv ℝ (fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) ↦ bchRemainderCoord p.1 p.2.1 p.2.2) 0 = 0 := by
  obtain ⟨C₀, hC₀, hpt⟩ := norm_bchRemainderCoord_le
  let F : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) → ℝ × ℂ := fun p ↦ bchRemainderCoord p.1 p.2.1 p.2.2
  have hbig : F =O[nhds 0] fun p ↦ ‖p‖ ^ 2 := by
    refine Asymptotics.isBigO_iff.2 ⟨9 * C₀, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ))
      (show (0 : ℝ) < 1 / 16 by norm_num)] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have h2 : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
    have h3 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
    have hrem := hpt p.1 p.2.1 p.2.2 (h1.trans hp.le) (h2.trans hp.le) (h3.trans hp.le)
    have hsum : (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) ^ 2 ≤ (3 * ‖p‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ‖F p‖ ≤ C₀ * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) ^ 2 := hrem
      _ ≤ C₀ * (3 * ‖p‖) ^ 2 := mul_le_mul_of_nonneg_left hsum hC₀.le
      _ = 9 * C₀ * ‖‖p‖ ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
  have hlittle : (fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) ↦ F p - 0 - (0 : _ →L[ℝ] _) p)
      =o[nhds 0] fun p ↦ p := by
    simp only [sub_zero, zero_apply]
    have hpow : (fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) ↦ ‖p‖ ^ 2) =o[nhds 0] fun p ↦ p := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ)) hc] with p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hp.le (norm_nonneg p)
    exact hbig.trans_isLittleO hpow
  exact (hasFDerivAt_iff_isLittleO_nhds_zero.2 (by simpa [F] using hlittle)).fderiv

end BCHCoord

/-! ### Section 4: Tame $C^k$ Estimates for the BCH Remainder -/

section TameBCH

/-- Smooth boundedness of `t ↦ bchRemainderCoord (X t) (Y t) (Z t)` when `X, Y, Z` are smooth
bounded with `cNorm 0 ≤ 1 / 16`. -/
theorem isSmoothBounded_bchRemainderCoord
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {X Y Z : D → ℝ × ℂ}
    (hX : IsSmoothBounded X) (hY : IsSmoothBounded Y) (hZ : IsSmoothBounded Z)
    (hX0 : cNorm 0 X ≤ 1 / 16) (hY0 : cNorm 0 Y ≤ 1 / 16) (hZ0 : cNorm 0 Z ≤ 1 / 16) :
    IsSmoothBounded (fun t ↦ bchRemainderCoord (X t) (Y t) (Z t)) := by
  obtain ⟨_, _, hcore⟩ := bch_matrix_tame_core 0
  exact (hcore X Y Z hX hY hZ hX0 hY0 hZ0).1

/-- Quadratic `cNorm 0` estimate for the BCH remainder `bchRemainderCoord (X t) (Y t) (Z t)`. -/
theorem cNorm_zero_bchRemainderCoord_le :
    ∃ C₀ > 0, ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X Y Z : D → ℝ × ℂ), IsSmoothBounded X → IsSmoothBounded Y → IsSmoothBounded Z →
      cNorm 0 X ≤ 1 / 16 → cNorm 0 Y ≤ 1 / 16 → cNorm 0 Z ≤ 1 / 16 →
      cNorm 0 (fun t ↦ bchRemainderCoord (X t) (Y t) (Z t)) ≤
        C₀ * (cNorm 0 X + cNorm 0 Y + cNorm 0 Z) ^ 2 := by
  obtain ⟨C₀, hC₀, hpt⟩ := norm_bchRemainderCoord_le
  refine ⟨C₀, hC₀, fun {D} _ _ X Y Z hX hY hZ hX0 hY0 hZ0 ↦ cNorm_zero_le fun t ↦ ?_⟩
  have hx := norm_apply_le_cNorm_zero hX t
  have hy := norm_apply_le_cNorm_zero hY t
  have hz := norm_apply_le_cNorm_zero hZ t
  refine (hpt (X t) (Y t) (Z t) (hx.trans hX0) (hy.trans hY0) (hz.trans hZ0)).trans ?_
  have hsum : ‖X t‖ + ‖Y t‖ + ‖Z t‖ ≤ cNorm 0 X + cNorm 0 Y + cNorm 0 Z := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) hC₀.le

/-- Tame `C^s` estimate for the three-factor BCH remainder `bchRemainderCoord (X t) (Y t) (Z t)`. -/
theorem cNorm_bchRemainderCoord_le (s : ℕ) :
    ∃ C > 0, ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X Y Z : D → ℝ × ℂ), IsSmoothBounded X → IsSmoothBounded Y → IsSmoothBounded Z →
      cNorm 0 X ≤ 1 / 16 → cNorm 0 Y ≤ 1 / 16 → cNorm 0 Z ≤ 1 / 16 →
      cNorm s (fun t ↦ bchRemainderCoord (X t) (Y t) (Z t)) ≤
        C * (cNorm 0 X + cNorm 0 Y + cNorm 0 Z) * (cNorm s X + cNorm s Y + cNorm s Z) := by
  obtain ⟨C, hC, hcore⟩ := bch_matrix_tame_core s
  exact ⟨C, hC, fun X Y Z hX hY hZ hX0 hY0 hZ0 ↦ (hcore X Y Z hX hY hZ hX0 hY0 hZ0).2⟩

end TameBCH
end Dynamics
