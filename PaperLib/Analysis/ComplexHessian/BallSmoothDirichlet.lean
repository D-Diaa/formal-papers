/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BallVariation
public import PaperLib.Analysis.Convex.SemiConcave

import PaperLib.Analysis.ComplexHessian.BedfordTaylor
import PaperLib.Analysis.ComplexHessian.GardingCone
import PaperLib.Analysis.ComplexHessian.Minkowski
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Smooth Perron Envelope for the Complex Monge–Ampère Dirichlet Problem on the Unit Ball

Standard Lean axioms for the smooth subsolution Perron class `Complex.smoothBallPerronSet` and
envelope `Complex.smoothBallPerronEnvelope` for the Dirichlet problem
$(2^n \det L_u) \ge f$ on the unit ball $B_1(0) \subset \mathbb{C}^n$ with boundary data $g$ on
$\partial B_1(0)$.

## Main declarations

* **Perron class and global barriers**: `Complex.smoothBallPerronSet`,
  `Complex.smoothBallPerronEnvelope`, `Complex.lowerBarrier_mem_smoothBallPerronSet`,
  `Complex.le_harmonicBarrier_of_mem_smoothBallPerronSet`, `Complex.smoothBallPerronSet_nonempty`,
  `Complex.bddAbove_smoothBallPerronSet_at`, `Complex.le_smoothBallPerronEnvelope`, and
  `Complex.eqOn_smoothBallPerronEnvelope_sphere`.
* **Interior Lipschitz regularity and semiconcavity**:
  `Complex.lipschitzOnWith_smoothBallPerronEnvelope_closedBall` and
  `Complex.isSemiConcaveOn_smoothBallPerronEnvelope`.
* **Global continuity, plurisubharmonicity, and combined summary**:
  `Complex.continuousOn_smoothBallPerronEnvelope_closedBall`,
  `Complex.isPlurisubharmonicOn_smoothBallPerronEnvelope`, and
  `Complex.smoothBallPerronEnvelope_dirichlet_data`.
-/

public section

noncomputable section

open ComplexConjugate Filter Function Matrix Metric Set
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace NNReal Real Topology

namespace Complex

/-! ### Section 1: Perron Class, Smooth Envelope & Global Barriers -/

section PerronClassAndBarriers

variable {n : ℕ}

/-- The smooth Perron subsolution class on the unit ball `ball 0 1 ⊆ EuclideanSpace ℂ (Fin n)` for
Monge–Ampère lower bound `f` and boundary data `g`: functions continuous on `closedBall 0 1`,
`C²` plurisubharmonic on `ball 0 1`, satisfying `f z ≤ 2 ^ n * complexHessianOp n v z` on
`ball 0 1` and `v z ≤ g z` on `sphere 0 1`. -/
def smoothBallPerronSet (n : ℕ) (f g : EuclideanSpace ℂ (Fin n) → ℝ) :
    Set (EuclideanSpace ℂ (Fin n) → ℝ) :=
  {v : EuclideanSpace ℂ (Fin n) → ℝ |
    ContinuousOn v (closedBall 0 1) ∧
    ContDiffOn ℝ 2 v (ball 0 1) ∧
    IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) (ball 0 1) ∧
    (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, f z ≤ (2 : ℝ) ^ n * complexHessianOp n v z) ∧
    (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, v z ≤ g z)}

/-- Explicit unfolding of `Complex.smoothBallPerronSet`. -/
theorem smoothBallPerronSet_def (n : ℕ) (f g : EuclideanSpace ℂ (Fin n) → ℝ) :
    smoothBallPerronSet n f g =
      {v : EuclideanSpace ℂ (Fin n) → ℝ |
        ContinuousOn v (closedBall 0 1) ∧
        ContDiffOn ℝ 2 v (ball 0 1) ∧
        IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) (ball 0 1) ∧
        (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
          f z ≤ (2 : ℝ) ^ n * complexHessianOp n v z) ∧
        (∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, v z ≤ g z)} := by rfl

/-- The pointwise supremum of the smooth Perron subsolution class `Complex.smoothBallPerronSet`. -/
def smoothBallPerronEnvelope (n : ℕ) (f g : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℂ (Fin n) → ℝ ↦ v z) '' smoothBallPerronSet n f g)

/-- Explicit unfolding of `Complex.smoothBallPerronEnvelope`. -/
theorem smoothBallPerronEnvelope_def (n : ℕ) (f g : EuclideanSpace ℂ (Fin n) → ℝ) :
    smoothBallPerronEnvelope n f g =
      fun z ↦ sSup ((fun v : EuclideanSpace ℂ (Fin n) → ℝ ↦ v z) ''
        smoothBallPerronSet n f g) := by rfl

/-- Pointwise evaluation of `Complex.smoothBallPerronEnvelope`. -/
@[simp]
theorem smoothBallPerronEnvelope_apply (n : ℕ) (f g : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    smoothBallPerronEnvelope n f g z =
      sSup ((fun v : EuclideanSpace ℂ (Fin n) → ℝ ↦ v z) '' smoothBallPerronSet n f g) := by rfl

private lemma dotProduct_one_mulVec_eq_norm_sq (u : Fin n → ℂ) :
    star u ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ u) = ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := dotProduct_leviMatrix_mulVec (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) 0 u u
  rw [leviMatrix_norm_sq] at h1
  rw [h1]
  have hneg : TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦ -‖w‖ ^ 2) 0
      (WithLp.toLp 2 u) (WithLp.toLp 2 u) = -((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
    rw [leviForm_neg_norm_sq]
    simp [inner_self_eq_norm_sq_to_K]
  have hneg2 : TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦ -‖w‖ ^ 2) 0 =
      -TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) 0 :=
    TauCeti.leviForm_neg (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) 0
  exact neg_inj.mp (by simpa [hneg2] using hneg)

private lemma posSemidef_smul_one {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      eq_comm]
    split_ifs <;> simp
  · rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_one_mulVec_eq_norm_sq, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.le_def]
    exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact mul_nonneg hc (sq_nonneg _),
      by rw [Complex.zero_im, Complex.ofReal_im]⟩

private lemma leviMatrix_add_mul_norm_sq_sub_one {g : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : ContDiffAt ℝ 2 g z) (A : ℝ) :
    leviMatrix (fun w : EuclideanSpace ℂ (Fin n) ↦ g w + A * (‖w‖ ^ 2 - 1)) z =
      leviMatrix g z + (A : ℂ) • 1 := by
  have hq : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - 1) z :=
    ((contDiff_norm_sq ℝ).contDiffAt.of_le le_top).sub contDiffAt_const
  have hAq : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin n) ↦ A * (‖w‖ ^ 2 - 1)) z :=
    contDiffAt_const.mul hq
  change leviMatrix (g + (fun w : EuclideanSpace ℂ (Fin n) ↦ A * (‖w‖ ^ 2 - 1))) z = _
  rw [leviMatrix_add hg hAq]
  congr 1
  change leviMatrix (A • fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - 1) z = _
  rw [leviMatrix_smul, leviMatrix_norm_sq_sub_const]

private lemma isPlurisubharmonicOn_of_posSemidef_leviMatrix
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (hpsd : ∀ z ∈ U, (leviMatrix φ z).PosSemidef) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U := by
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hφ]
  intro z hz v
  have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd z hz)).2 v.ofLp
  rw [dotProduct_leviMatrix_mulVec] at hv
  exact (Complex.le_def.mp hv).1

private lemma two_pow_mul_rpow_det_re (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    ((2 : ℝ) ^ n * A.det.re) ^ (1 / (n : ℝ)) = 2 * A.det.re ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.mul_rpow (by positivity) (det_re_nonneg_of_posSemidef hA)]
  congr 1
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_one_div_cancel hn_pos.ne', Real.rpow_one]

private lemma rpow_det_re_smul_one (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re) ^ (1 / (n : ℝ)) = c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← hermitianElemSymm_self, hermitianElemSymm_smul, hermitianElemSymm_one_matrix,
    Nat.choose_self, Nat.cast_one, mul_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hc, mul_one_div_cancel hn_pos.ne', Real.rpow_one]

private lemma le_two_pow_mul_complexHessianOp_of_rpow_le (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 ≤ c) {w : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hpsd : (leviMatrix w z).PosSemidef)
    (hrpow : c ^ (1 / (n : ℝ)) ≤ 2 * (leviMatrix w z).det.re ^ (1 / (n : ℝ))) :
    c ≤ (2 : ℝ) ^ n * complexHessianOp n w z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMA_nn : 0 ≤ (2 : ℝ) ^ n * complexHessianOp n w z := by
    rw [complexHessianOp_def, hermitianElemSymm_self]
    exact mul_nonneg (by positivity) (det_re_nonneg_of_posSemidef hpsd)
  have hrpow' : c ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n * complexHessianOp n w z) ^ (1 / (n : ℝ)) := by
    rw [complexHessianOp_def, hermitianElemSymm_self, two_pow_mul_rpow_det_re hn hpsd]
    exact hrpow
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hc _) hrpow' n
  have hlhs : (c ^ (1 / (n : ℝ))) ^ n = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hrhs : (((2 : ℝ) ^ n * complexHessianOp n w z) ^ (1 / (n : ℝ))) ^ n =
      (2 : ℝ) ^ n * complexHessianOp n w z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMA_nn, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  rwa [hlhs, hrhs] at hpow

/-- A smooth quadratic lower barrier `g z + A * (‖z‖ ^ 2 - 1)` lies in `smoothBallPerronSet n f g`
whenever `1 ≤ n`, `f` is continuous on `closedBall 0 1`, and `g` is globally `C²`. -/
theorem lowerBarrier_mem_smoothBallPerronSet (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContDiff ℝ 2 g) :
    ∃ A : ℝ, 0 ≤ A ∧
      (fun z ↦ g z + A * (‖z‖ ^ 2 - 1)) ∈ smoothBallPerronSet n f g := by
  let E := EuclideanSpace ℂ (Fin n)
  obtain ⟨Cf, hCf⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf
  let Mf : ℝ := max Cf 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hf_le : ∀ z ∈ closedBall (0 : E) 1, f z ≤ Mf := fun z hz ↦
    (le_abs_self (f z)).trans ((hCf z hz).trans (le_max_left _ _))
  have hg2_cont : Continuous (fun z : E ↦ fderiv ℝ (fderiv ℝ g) z) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  obtain ⟨Cg, hCg⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hg2_cont.continuousOn
  let B : ℝ := max Cg 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB_bd : ∀ z ∈ closedBall (0 : E) 1, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ B := fun z hz ↦
    (hCg z hz).trans (le_max_left _ _)
  let c : ℝ := Mf ^ (1 / (n : ℝ)) / 2 + 1
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let A : ℝ := B + c
  let b : E → ℝ := fun z ↦ g z + A * (‖z‖ ^ 2 - 1)
  have hb_cd : ContDiff ℝ 2 b :=
    hg.add (contDiff_const.mul (((contDiff_norm_sq ℝ).of_le le_top).sub contDiff_const))
  have hlevi_b : ∀ z : E, leviMatrix b z =
      (leviMatrix g z + (B : ℂ) • 1) + (c : ℂ) • 1 := fun z ↦ by
    rw [leviMatrix_add_mul_norm_sq_sub_one hg.contDiffAt A]
    simp only [A, Complex.ofReal_add, add_smul, add_assoc]
  have hpsd_gB : ∀ z ∈ closedBall (0 : E) 1, (leviMatrix g z + (B : ℂ) • 1).PosSemidef := by
    intro z hz
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_leviMatrix hg.contDiffAt).add (posSemidef_smul_one hB_nn).isHermitian,
      fun u ↦ ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_leviMatrix_mulVec, dotProduct_one_mulVec_eq_norm_sq, smul_eq_mul,
      ← Complex.ofReal_mul]
    set v : E := WithLp.toLp 2 u
    have hre_bd : |(TauCeti.leviForm g z v v).re| ≤ B * ‖v‖ ^ 2 / 2 := by
      rw [TauCeti.leviForm_def]
      calc |((fderiv ℝ (fderiv ℝ g) z).toBilinForm.leviForm v v).re|
          ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ ^ 2 / 2 :=
            ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le _ v
        _ ≤ B * ‖v‖ ^ 2 / 2 := by nlinarith [hB_bd z hz, sq_nonneg ‖v‖]
    have him : (TauCeti.leviForm g z v v).im = 0 := by
      rw [TauCeti.leviForm_apply_self hg.contDiffAt v, Complex.ofReal_im]
    rw [Complex.le_def]
    refine ⟨?_, by rw [Complex.add_im, him, Complex.ofReal_im, add_zero, Complex.zero_im]⟩
    simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re]
    nlinarith [neg_abs_le (TauCeti.leviForm g z v v).re, sq_nonneg ‖v‖]
  have hpsd_c : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
    posSemidef_smul_one hc_pos.le
  have hpsd_b : ∀ z ∈ ball (0 : E) 1, (leviMatrix b z).PosSemidef := fun z hz ↦ by
    rw [hlevi_b z]
    exact (hpsd_gB z (ball_subset_closedBall hz)).add hpsd_c
  refine ⟨A, by dsimp only [A]; linarith, ?_⟩
  rw [smoothBallPerronSet_def]
  refine ⟨hb_cd.continuous.continuousOn, hb_cd.contDiffOn,
    isPlurisubharmonicOn_of_posSemidef_leviMatrix isOpen_ball hb_cd.contDiffOn hpsd_b, ?_, ?_⟩
  · intro z hz
    have hmono : hermitianElemSymm n ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ≤
        complexHessianOp n b z := by
      rw [complexHessianOp_def, hlevi_b z, add_comm]
      exact hermitianElemSymm_le_add_posSemidef hn le_rfl le_rfl
        (isHermitianGarding_of_posSemidef n hpsd_c) (hpsd_gB z (ball_subset_closedBall hz))
    rw [hermitianElemSymm_smul, hermitianElemSymm_one_matrix, Nat.choose_self, Nat.cast_one,
      mul_one] at hmono
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_le : (Mf ^ (1 / (n : ℝ)) / 2) ^ n ≤ c ^ n :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [c]; linarith) n
    have h2pow : (2 : ℝ) ^ n * (Mf ^ (1 / (n : ℝ)) / 2) ^ n = Mf := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_natCast,
        ← Real.rpow_mul hMf_nn, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hfz : f z ≤ Mf := hf_le z (ball_subset_closedBall hz)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  · intro z hz
    have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    dsimp only [b]
    rw [hz1]
    norm_num

/-- Every function in `smoothBallPerronSet n f g` is bounded above on `closedBall 0 1` by the
harmonic extension of `g` from `sphere 0 1`. -/
theorem le_harmonicBarrier_of_mem_smoothBallPerronSet (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ∃ h : EuclideanSpace ℂ (Fin n) → ℝ,
      ContinuousOn h (closedBall 0 1) ∧
      EqOn h g (sphere 0 1) ∧
      ∀ v ∈ smoothBallPerronSet n f g, ∀ z ∈ closedBall 0 1, v z ≤ h z := by
  let E := EuclideanSpace ℂ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (c := (0 : E)) (r := (1 : ℝ)) hg
  refine ⟨h, hh_cont, hh_eq, fun v hv z hz ↦ ?_⟩
  rw [smoothBallPerronSet_def] at hv
  rcases hv with ⟨hv_cont, hv_c2, hv_psh, -, hv_bdry⟩
  have hint : interior (closedBall (0 : E) 1) = ball (0 : E) 1 :=
    interior_closedBall 0 one_ne_zero
  have hfront : frontier (closedBall (0 : E) 1) = sphere (0 : E) 1 :=
    frontier_closedBall 0 one_ne_zero
  refine TauCeti.le_of_laplacian_le_of_le_frontier (isCompact_closedBall 0 1) hv_cont hh_cont
    (fun x hx ↦ hv_c2.contDiffAt (isOpen_ball.mem_nhds (hint ▸ hx)))
    (fun x hx ↦ (hh_harm x (hint ▸ hx)).1)
    (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) hz
  · have hx_b : x ∈ ball (0 : E) 1 := hint ▸ hx
    have hlap_h : Laplacian.laplacian h x = 0 := (hh_harm x hx_b).2.self_of_nhds
    have hpsd := posSemidef_leviMatrix_of_isPlurisubharmonicOn isOpen_ball hv_c2 hv_psh hx_b
    have htr_nn : 0 ≤ complexHessianOp 1 v x := by
      rw [complexHessianOp_def]
      exact ((isHermitianGarding_iff 1 (leviMatrix v x)).mp
        (isHermitianGarding_of_posSemidef 1 hpsd)).2 1 le_rfl le_rfl
    rw [complexHessianOp_one_eq_quarter_laplacian] at htr_nn
    linarith
  · have hx_s : x ∈ sphere (0 : E) 1 := hfront ▸ hx
    rw [hh_eq hx_s]
    exact hv_bdry x hx_s

/-- Under `1 ≤ n`, continuity of `f` on `closedBall 0 1`, and `ContDiff ℝ 2 g`, the smooth Perron
set `smoothBallPerronSet n f g` is nonempty. -/
theorem smoothBallPerronSet_nonempty (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContDiff ℝ 2 g) : (smoothBallPerronSet n f g).Nonempty := by
  obtain ⟨A, -, hmem⟩ := lowerBarrier_mem_smoothBallPerronSet hn hf hg
  exact ⟨_, hmem⟩

/-- At every point `z ∈ closedBall 0 1`, the pointwise values of `smoothBallPerronSet n f g` are
bounded above whenever `g` is continuous on `sphere 0 1`. -/
theorem bddAbove_smoothBallPerronSet_at (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (sphere 0 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ closedBall 0 1) :
    BddAbove ((fun v : EuclideanSpace ℂ (Fin n) → ℝ ↦ v z) '' smoothBallPerronSet n f g) := by
  obtain ⟨h, -, -, hle⟩ := le_harmonicBarrier_of_mem_smoothBallPerronSet hn (f := f) hg
  refine ⟨h z, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hle v hv z hz

/-- Every function in `smoothBallPerronSet n f g` lies below `smoothBallPerronEnvelope n f g` on
`closedBall 0 1`. -/
theorem le_smoothBallPerronEnvelope (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (sphere 0 1))
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv : v ∈ smoothBallPerronSet n f g)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ closedBall 0 1) :
    v z ≤ smoothBallPerronEnvelope n f g z :=
  le_csSup (bddAbove_smoothBallPerronSet_at hn hg hz) ⟨v, hv, rfl⟩

/-- The smooth Perron envelope agrees with `g` on the unit sphere `sphere 0 1`. -/
theorem eqOn_smoothBallPerronEnvelope_sphere (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContDiff ℝ 2 g) :
    EqOn (smoothBallPerronEnvelope n f g) g (sphere 0 1) := by
  obtain ⟨A, -, hmem⟩ := lowerBarrier_mem_smoothBallPerronSet hn hf hg
  intro z hz
  have hz_cb : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 := sphere_subset_closedBall hz
  have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  apply le_antisymm
  · rw [smoothBallPerronEnvelope_apply]
    refine csSup_le ((smoothBallPerronSet_nonempty hn hf hg).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [smoothBallPerronSet_def] at hv
    exact hv.2.2.2.2 z hz
  · have hle := le_smoothBallPerronEnvelope hn hg.continuous.continuousOn hmem hz_cb
    simpa [hz_norm] using hle

end PerronClassAndBarriers

/-! ### Section 2: Regularized Maximum Closure, Interior Lipschitz & Semiconcavity -/

section InteriorRegularity

variable {n : ℕ}

private lemma smoothMax_mem_smoothBallPerronSet (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {v₁ v₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hv₁ : v₁ ∈ smoothBallPerronSet n f g) (hv₂ : v₂ ∈ smoothBallPerronSet n f g) :
    smoothMax γ v₁ v₂ ∈ smoothBallPerronSet n f g := by
  rw [smoothBallPerronSet_def] at hv₁ hv₂ ⊢
  rcases hv₁ with ⟨hv₁_cont, hv₁_c2, hv₁_psh, hv₁_ma, hv₁_bdry⟩
  rcases hv₂ with ⟨hv₂_cont, hv₂_c2, hv₂_psh, hv₂_ma, hv₂_bdry⟩
  refine ⟨?_, contDiffOn_smoothMax (by simp) hγ.ne' hv₁_c2 hv₂_c2,
    isPlurisubharmonicOn_smoothMax hγ isOpen_ball hv₁_c2 hv₂_c2 hv₁_psh hv₂_psh, ?_, ?_⟩
  · exact contDiffOn_zero.mp
      (contDiffOn_smoothMax (by simp) hγ.ne'
        (contDiffOn_zero.mpr hv₁_cont) (contDiffOn_zero.mpr hv₂_cont))
  · intro z hz
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle := le_complexHessianOp_smoothMax_of_isPlurisubharmonicOn hn hγ isOpen_ball
      (c := f z / (2 : ℝ) ^ n) hv₁_c2 hv₂_c2 hv₁_psh hv₂_psh hz
      ((div_le_iff₀' h2pos).mpr (hv₁_ma z hz)) ((div_le_iff₀' h2pos).mpr (hv₂_ma z hz))
    exact (div_le_iff₀' h2pos).mp hle
  · intro z hz
    exact (smoothMax_le_max hγ z).trans (max_le (hv₁_bdry z hz) (hv₂_bdry z hz))

private lemma abs_sub_le_and_midpoint_le_of_contDiffOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set F} (hU : IsOpen U) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hKU : K ⊆ U) {φ : F → ℝ} (hφ : ContDiffOn ℝ 2 φ U) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
      (∀ x ∈ K, ∀ y ∈ K, |φ x - φ y| ≤ L * ‖x - y‖) ∧
      (∀ x ∈ K, ∀ y ∈ K, |φ x + φ y - 2 * φ ((1 / 2 : ℝ) • (x + y))| ≤ C * ‖x - y‖ ^ 2) := by
  have hφ_cd1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U :=
    (hφ.fderivWithin hU.uniqueDiffOn (by norm_num)).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have hd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) K :=
    ((hφ_cd1.continuousOn_fderivWithin hU.uniqueDiffOn (by norm_num)).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm).mono hKU
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn (hφ_cd1.continuousOn.mono hKU)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hd2_cont
  let L : ℝ := max L₀ 0
  let M : ℝ := max M₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hdiff_φ : ∀ x ∈ K, DifferentiableAt ℝ φ x := fun x hx ↦
    (hφ.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by norm_num)
  have hdiff_dφ : ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ φ) x := fun x hx ↦
    (hφ_cd1.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by norm_num)
  have hlip_φ : ∀ x ∈ K, ∀ y ∈ K, |φ x - φ y| ≤ L * ‖x - y‖ := by
    let Lnn : ℝ≥0 := ⟨L, hL_nn⟩
    have hL' : LipschitzOnWith Lnn φ K :=
      hK_conv.lipschitzOnWith_of_nnNorm_fderiv_le hdiff_φ fun x hx ↦
        (hL₀ x hx).trans (le_max_left _ _)
    intro x hx y hy
    change |φ x - φ y| ≤ (Lnn : ℝ) * ‖x - y‖
    simpa only [Real.norm_eq_abs] using hL'.norm_sub_le hx hy
  have hlip_dφ : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M * ‖x - y‖ := by
    let Mnn : ℝ≥0 := ⟨M, hM_nn⟩
    have hM' : LipschitzOnWith Mnn (fderiv ℝ φ) K :=
      hK_conv.lipschitzOnWith_of_nnNorm_fderiv_le hdiff_dφ fun x hx ↦
        (hM₀ x hx).trans (le_max_left _ _)
    intro x hx y hy
    change ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ (Mnn : ℝ) * ‖x - y‖
    exact hM'.norm_sub_le hx hy
  refine ⟨L, M / 2, hL_nn, by positivity, hlip_φ, fun x hx y hy ↦ ?_⟩
  let m : F := (1 / 2 : ℝ) • (x + y)
  let d : F := (1 / 2 : ℝ) • (x - y)
  let ψ : ℝ → ℝ := fun t ↦ φ (m + t • d) + φ (m - t • d)
  let ψ' : ℝ → ℝ := fun t ↦ (fderiv ℝ φ (m + t • d) - fderiv ℝ φ (m - t • d)) d
  have hmem_plus : ∀ t ∈ Icc (0 : ℝ) 1, m + t • d ∈ K := fun t ht ↦ by
    have heq : m + t • d = ((1 + t) / 2) • x + ((1 - t) / 2) • y := by dsimp only [m, d]; module
    rw [heq]
    exact hK_conv hx hy (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by ring)
  have hmem_minus : ∀ t ∈ Icc (0 : ℝ) 1, m - t • d ∈ K := fun t ht ↦ by
    have heq : m - t • d = ((1 - t) / 2) • x + ((1 + t) / 2) • y := by dsimp only [m, d]; module
    rw [heq]
    exact hK_conv hx hy (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by ring)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ m + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add m
    have h2 : HasDerivAt (fun s : ℝ ↦ m - s • d) (-d) t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_sub m
    have hsum := ((hdiff_φ _ (hmem_plus t ht)).hasFDerivAt.comp_hasDerivAt t h1).add
      ((hdiff_φ _ (hmem_minus t ht)).hasFDerivAt.comp_hasDerivAt t h2)
    have hval : fderiv ℝ φ (m + t • d) d + fderiv ℝ φ (m - t • d) (-d) = ψ' t := by
      simp [ψ', map_neg, sub_eq_add_neg]
    rw [hval] at hsum
    exact hsum.hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ (M / 2) * ‖x - y‖ ^ 2 := by
    intro t ht
    have hdiff_pt : (m + t • d) - (m - t • d) = t • (x - y) := by dsimp only [m, d]; module
    have hd_norm : ‖d‖ = ‖x - y‖ / 2 := by
      dsimp only [d]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    calc ‖ψ' t‖
        ≤ ‖fderiv ℝ φ (m + t • d) - fderiv ℝ φ (m - t • d)‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm _ d
      _ ≤ (M * ‖(m + t • d) - (m - t • d)‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (hlip_dφ _ (hmem_plus t ht) _ (hmem_minus t ht))
            (norm_nonneg d)
      _ = M * (t * ‖x - y‖) * (‖x - y‖ / 2) := by
          rw [hdiff_pt, norm_smul, Real.norm_of_nonneg ht.1, hd_norm]
      _ ≤ M * (1 * ‖x - y‖) * (‖x - y‖ / 2) := by
          nlinarith [ht.2, mul_nonneg (mul_nonneg hM_nn (norm_nonneg (x - y)))
            (div_nonneg (norm_nonneg (x - y)) (by norm_num : (0 : ℝ) ≤ 2))]
      _ = (M / 2) * ‖x - y‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have hψ1 : ψ 1 = φ x + φ y := by
    have hmx : m + d = x := by dsimp only [m, d]; module
    have hmy : m - d = y := by dsimp only [m, d]; module
    simp only [ψ, one_smul, hmx, hmy]
  have hψ0 : ψ 0 = 2 * φ m := by simp [ψ]; ring
  rw [hψ1, hψ0, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  exact hmvt

private lemma continuousOn_ballVar_closedBall {z₁ b : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ContinuousOn (ballVar z₁ b) (closedBall 0 1) := by
  intro z hz
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hnz₁_lt : ‖-z₁‖ < 1 := by rw [norm_neg]; exact hz₁_lt
  have hnz₁_b : -z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := mem_ball_zero_iff.mpr hnz₁_lt
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hw₁_cb := mapsTo_ballMoebius_closedBall hnz₁_b hz
  have hw₂_cb := mapsTo_ballMoebius_closedBall hb hw₁_cb
  have h1 := contDiffAt_ballMoebius hnz₁_lt
    (one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hnz₁_lt (mem_closedBall_zero_iff.mp hz))
  have h2 := contDiffAt_ballMoebius hb_lt
    (one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hb_lt (mem_closedBall_zero_iff.mp hw₁_cb))
  have h3 := contDiffAt_ballMoebius hz₁_lt
    (one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hz₁_lt
      (mem_closedBall_zero_iff.mp hw₂_cb))
  have hcomp : ContDiffAt ℂ ⊤ (ballVar z₁ b) z := by
    rw [ballVar_def]
    exact h3.comp z (h2.comp z h1)
  exact hcomp.continuousAt.continuousWithinAt

private lemma contDiffOn_comp_ballVar {z₁ b : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (ball 0 1)) :
    ContDiffOn ℝ 2 (fun z ↦ v (ballVar z₁ b z)) (ball 0 1) := fun z hz ↦
  ((hv_c2.contDiffAt (isOpen_ball.mem_nhds (mapsTo_ballVar_ball hz₁ hb hz))).comp z
    (((contDiffAt_ballVar hz₁ hb hz).of_le le_top).restrict_scalars ℝ)).contDiffWithinAt

private lemma exists_ball_pos_of_pos_on_closedBall {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_cont : Continuous f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z) :
    ∃ r_f : ℝ, 1 < r_f ∧ ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r_f, 0 < f z := by
  let E := EuclideanSpace ℂ (Fin n)
  obtain ⟨ε, hε_pos, hε_sub⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open
    (isOpen_lt continuous_const hf_cont) hf_pos
  refine ⟨1 + ε, by linarith, fun z hz ↦ hε_sub ?_⟩
  rw [mem_ball_zero_iff] at hz
  rw [Metric.mem_thickening_iff]
  by_cases h1 : ‖z‖ ≤ 1
  · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hε_pos⟩
  · push Not at h1
    have hnorm_pos : 0 < ‖z‖ := by linarith
    refine ⟨(1 / ‖z‖) • z, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        one_div_mul_cancel hnorm_pos.ne']
    · rw [dist_eq_norm]
      have hsub : z - (1 / ‖z‖) • z = (1 - 1 / ‖z‖) • z := by rw [sub_smul, one_smul]
      have hnn : 0 ≤ 1 - 1 / ‖z‖ := by rw [sub_nonneg, div_le_one hnorm_pos]; exact h1.le
      rw [hsub, norm_smul, Real.norm_of_nonneg hnn]
      have hcalc : (1 - 1 / ‖z‖) * ‖z‖ = ‖z‖ - 1 := by field_simp [hnorm_pos.ne']
      linarith

private lemma exists_rpow_prod_bounds
    {f : EuclideanSpace ℂ (Fin n) → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z) :
    let Φ : ℝ × EuclideanSpace ℂ (Fin n) → ℝ :=
      fun p ↦ p.1 ^ (1 / (n : ℝ)) * (f p.2) ^ (1 / (n : ℝ))
    let K : Set (ℝ × EuclideanSpace ℂ (Fin n)) :=
      Icc (1 / 2 : ℝ) (3 / 2) ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1
    ∃ L_Φ C_Φ : ℝ, 0 ≤ L_Φ ∧ 0 ≤ C_Φ ∧
      (∀ p ∈ K, ∀ q ∈ K, |Φ p - Φ q| ≤ L_Φ * ‖p - q‖) ∧
      (∀ p ∈ K, ∀ q ∈ K, |Φ p + Φ q - 2 * Φ ((1 / 2 : ℝ) • (p + q))| ≤ C_Φ * ‖p - q‖ ^ 2) := by
  intro Φ K
  let E := EuclideanSpace ℂ (Fin n)
  obtain ⟨r_f, hr_f, hrf_pos⟩ := exists_ball_pos_of_pos_on_closedBall hf_c2.continuous hf_pos
  let U : Set (ℝ × E) := Ioo (1 / 4 : ℝ) 2 ×ˢ ball (0 : E) r_f
  have hKU : K ⊆ U := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr_f)⟩
  have hΦ_cd : ContDiffOn ℝ 2 Φ U := by
    have h1 : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ p.1 ^ (1 / (n : ℝ))) U :=
      contDiffOn_fst.rpow_const_of_ne fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ (f p.2) ^ (1 / (n : ℝ))) U :=
      (hf_c2.contDiffOn.comp contDiffOn_snd fun _ _ ↦ Set.mem_univ _).rpow_const_of_ne
        fun p hp ↦ (hrf_pos p.2 hp.2).ne'
    exact h1.mul h2
  exact abs_sub_le_and_midpoint_le_of_contDiffOn (isOpen_Ioo.prod isOpen_ball)
    (isCompact_Icc.prod (isCompact_closedBall (0 : E) 1))
    ((convex_Icc (1 / 2 : ℝ) (3 / 2)).prod (convex_closedBall (0 : E) 1)) hKU hΦ_cd

private lemma posSemidef_leviMatrix_comp_ballVar
    {z₁ b z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (ball 0 1))
    (hv_psh : IsPlurisubharmonicOn (fun w ↦ (v w : EReal)) (ball 0 1)) :
    (leviMatrix (fun w ↦ v (ballVar z₁ b w)) z).PosSemidef := by
  have hvar_b := mapsTo_ballVar_ball hz₁ hb hz
  rw [leviMatrix_comp_contDiffAt (hv_c2.contDiffAt (isOpen_ball.mem_nhds hvar_b))
    ((contDiffAt_ballVar hz₁ hb hz).of_le le_top)]
  exact (posSemidef_leviMatrix_of_isPlurisubharmonicOn isOpen_ball hv_c2 hv_psh hvar_b
    ).conjTranspose_mul_mul_same _

private lemma rpow_le_two_mul_rpow_det_re_comp_ballVar (hn : 1 ≤ n)
    {z₁ b z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {f v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (ball 0 1))
    (hv_psh : IsPlurisubharmonicOn (fun w ↦ (v w : EReal)) (ball 0 1))
    (hv_ma : f (ballVar z₁ b z) ≤ (2 : ℝ) ^ n * complexHessianOp n v (ballVar z₁ b z))
    (hf_nn : 0 ≤ f (ballVar z₁ b z)) :
    (ballVarDetSq z₁ b z) ^ (1 / (n : ℝ)) * (f (ballVar z₁ b z)) ^ (1 / (n : ℝ)) ≤
      2 * (leviMatrix (fun x ↦ v (ballVar z₁ b x)) z).det.re ^ (1 / (n : ℝ)) := by
  have hpsd := posSemidef_leviMatrix_comp_ballVar hz₁ hb hz hv_c2 hv_psh
  have hvar_b := mapsTo_ballVar_ball hz₁ hb hz
  have hdet_nn : 0 ≤ ballVarDetSq z₁ b z :=
    ballVarDetSq_nonneg (mem_ball_zero_iff.mp hz₁).le (mem_ball_zero_iff.mp hb).le
  rw [← two_pow_mul_rpow_det_re hn hpsd, ← hermitianElemSymm_self, ← complexHessianOp_def,
    complexHessianOp_comp_ballVar hz₁ hb hz (hv_c2.contDiffAt (isOpen_ball.mem_nhds hvar_b)),
    ← Real.mul_rpow hdet_nn hf_nn]
  exact Real.rpow_le_rpow (mul_nonneg hdet_nn hf_nn) (by nlinarith) (by positivity)

private lemma ballVar_apply_self {z₁ b : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ballVar z₁ b z₁ = ballMoebius z₁ b := by
  rw [ballVar_apply]
  have hnz₁ : ‖-z₁‖ < 1 := by rw [norm_neg]; exact mem_ball_zero_iff.mp hz₁
  have h0 : ballMoebius (-z₁) z₁ = 0 := by
    simpa only [neg_neg] using ballMoebius_neg_self (a := -z₁) hnz₁
  rw [h0, ballMoebius_zero]

private lemma exists_abs_bound_smoothBallPerronEnvelope (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContDiff ℝ 2 g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
      |smoothBallPerronEnvelope n f g z| ≤ M := by
  let E := EuclideanSpace ℂ (Fin n)
  obtain ⟨A, -, hmem⟩ := lowerBarrier_mem_smoothBallPerronSet hn hf hg
  obtain ⟨h, hh_cont, -, hh_le⟩ :=
    le_harmonicBarrier_of_mem_smoothBallPerronSet hn (f := f) hg.continuous.continuousOn
  let b : E → ℝ := fun z ↦ g z + A * (‖z‖ ^ 2 - 1)
  have hb_cont : ContinuousOn b (closedBall 0 1) :=
    (hg.continuous.add
      (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const))).continuousOn
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hb_cont
  obtain ⟨Mh, hMh⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hh_cont
  refine ⟨max (max Mb Mh) 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have hlo : b z ≤ smoothBallPerronEnvelope n f g z :=
    le_smoothBallPerronEnvelope hn hg.continuous.continuousOn hmem hz
  have hhi : smoothBallPerronEnvelope n f g z ≤ h z := by
    rw [smoothBallPerronEnvelope_apply]
    refine csSup_le ((smoothBallPerronSet_nonempty hn hf hg).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hh_le v hv z hz
  have h1 := abs_le.mp (hMb z hz)
  have h2 := abs_le.mp (hMh z hz)
  exact abs_le.mpr ⟨by linarith [le_max_left Mb Mh, le_max_left (max Mb Mh) 0],
    by linarith [le_max_right Mb Mh, le_max_left (max Mb Mh) 0]⟩

private lemma prod_norm_le_add {E : Type*} [NormedAddCommGroup E] (t : ℝ) (z : E) :
    ‖(t, z)‖ ≤ |t| + ‖z‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (norm_nonneg z)) (le_add_of_nonneg_left (abs_nonneg t))

private lemma mul_le_half_of_le_div {L x : ℝ} (hL : 0 ≤ L) (hx : x ≤ 1 / (2 * (L + 1))) :
    L * x ≤ 1 / 2 := by
  have hpos : (0 : ℝ) < L + 1 := by linarith
  calc L * x ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hx hL
    _ ≤ (L + 1) * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 2 := by field_simp [hpos.ne']

/-- On every compact subball `closedBall 0 R₁` (`0 ≤ R₁ < 1`), the smooth Perron envelope
`smoothBallPerronEnvelope n f g` is Lipschitz continuous whenever `f` is `C²` and strictly positive
on `closedBall 0 1` and `g` is `C²`. -/
theorem lipschitzOnWith_smoothBallPerronEnvelope_closedBall (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g)
    {R₁ : ℝ} (hR₀ : 0 ≤ R₁) (hR₁ : R₁ < 1) :
    ∃ K_lip : ℝ≥0,
      LipschitzOnWith K_lip (smoothBallPerronEnvelope n f g) (closedBall 0 R₁) := by
  let E := EuclideanSpace ℂ (Fin n)
  let u := smoothBallPerronEnvelope n f g
  have hf_cont : ContinuousOn f (closedBall 0 1) := hf_c2.continuous.continuousOn
  have hg_cont : ContinuousOn g (sphere 0 1) := hg_c2.continuous.continuousOn
  obtain ⟨δ₁, hδ₁, L_var, hL_var, _C_var, _, L_det, hL_det, _C_det, _,
      _C_m, _, L_m, hL_m, hvar_bd⟩ :=
    exists_ballVar_uniform_bounds (n := n) hR₀ hR₁
  obtain ⟨L_g, _, hL_g, -, hg_lip, -⟩ := abs_sub_le_and_midpoint_le_of_contDiffOn
    isOpen_univ (isCompact_closedBall (0 : E) 1) (convex_closedBall (0 : E) 1)
    (subset_univ _) hg_c2.contDiffOn
  obtain ⟨L_Φ, _, hL_Φ, -, hΦ_lip, -⟩ := exists_rpow_prod_bounds hf_c2 hf_pos
  obtain ⟨Mu, hMu_nn, hMu⟩ := exists_abs_bound_smoothBallPerronEnvelope hn hf_cont hg_c2
  let δ_lip : ℝ := min δ₁ (1 / (2 * (L_det + 1)))
  have hδ_lip_pos : 0 < δ_lip := lt_min hδ₁.1 (div_pos one_pos (by positivity))
  have hδ_lip_le : δ_lip ≤ δ₁ := min_le_left _ _
  let c₂ : ℝ := L_Φ * (L_det + L_var) / 2
  let c₃ : ℝ := L_g * L_var
  have hc₂_nn : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hc₃_nn : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  have hnear : ∀ z₁ ∈ closedBall (0 : E) R₁, ∀ z₂ ∈ closedBall (0 : E) R₁,
      L_m * ‖z₂ - z₁‖ ≤ δ_lip → u z₂ - u z₁ ≤ (c₂ + c₃) * L_m * ‖z₂ - z₁‖ := by
    intro z₁ hz₁ z₂ hz₂ hsmall
    have hz₁_b : z₁ ∈ ball (0 : E) 1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₁).trans_lt hR₁)
    have hz₂_cb : z₂ ∈ closedBall (0 : E) 1 :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₂).trans hR₁.le)
    let b : E := ballMoebius (-z₁) z₂
    have hb_le : ‖b‖ ≤ L_m * ‖z₂ - z₁‖ :=
      (hvar_bd z₁ hz₁ 0 (mem_closedBall_zero_iff.mpr (by simp [hδ₁.1.le]))
        0 (mem_closedBall_zero_iff.mpr (by simp)) z₂ hz₂).2.2.2.2.2.2
    have hb_δlip : ‖b‖ ≤ δ_lip := hb_le.trans hsmall
    have hb_cb : b ∈ closedBall (0 : E) δ₁ :=
      mem_closedBall_zero_iff.mpr (hb_δlip.trans hδ_lip_le)
    have hb_b : b ∈ ball (0 : E) 1 :=
      mem_ball_zero_iff.mpr ((hb_δlip.trans hδ_lip_le).trans_lt hδ₁.2)
    have hvar_z₁ : ballVar z₁ b z₁ = z₂ := by
      rw [ballVar_apply_self hz₁_b]
      exact ballMoebius_apply_neg_apply hz₁_b hz₂_cb
    have hstep : ∀ v ∈ smoothBallPerronSet n f g, v z₂ ≤ u z₁ + (c₂ + c₃) * ‖b‖ := by
      intro v hv
      let w : E → ℝ := fun z ↦ v (ballVar z₁ b z) + c₂ * ‖b‖ * (‖z‖ ^ 2 - 1) - c₃ * ‖b‖
      have hw_mem : w ∈ smoothBallPerronSet n f g := by
        rw [smoothBallPerronSet_def] at hv ⊢
        rcases hv with ⟨hv_cont, hv_c2, hv_psh, hv_ma, hv_bdry⟩
        have hw_cont : ContinuousOn w (closedBall 0 1) :=
          ((hv_cont.comp (continuousOn_ballVar_closedBall hz₁_b hb_b)
            (mapsTo_ballVar_closedBall hz₁_b hb_b)).add
            (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).continuousOn
          ).sub continuousOn_const
        have hcomp_c2 := contDiffOn_comp_ballVar hz₁_b hb_b hv_c2
        have hw_c2 : ContDiffOn ℝ 2 w (ball 0 1) :=
          (hcomp_c2.add (contDiffOn_const.mul
            ((((contDiff_norm_sq ℝ).of_le le_top).sub contDiff_const).contDiffOn))).sub
            contDiffOn_const
        have hlevi_w : ∀ z ∈ ball (0 : E) 1,
            leviMatrix w z = leviMatrix (fun x ↦ v (ballVar z₁ b x)) z +
              ((c₂ * ‖b‖ : ℝ) : ℂ) • 1 := fun z hz ↦ by
          have hw_eq : w = fun x ↦
              (v (ballVar z₁ b x) + c₂ * ‖b‖ * (‖x‖ ^ 2 - 1)) + (-c₃ * ‖b‖) := by
            ext x; dsimp only [w]; ring
          rw [hw_eq, leviMatrix_add_const,
            leviMatrix_add_mul_norm_sq_sub_one (hcomp_c2.contDiffAt (isOpen_ball.mem_nhds hz))]
        have hpsd_w : ∀ z ∈ ball (0 : E) 1, (leviMatrix w z).PosSemidef := fun z hz ↦ by
          rw [hlevi_w z hz]
          exact (posSemidef_leviMatrix_comp_ballVar hz₁_b hb_b hz hv_c2 hv_psh).add
            (posSemidef_smul_one (by positivity))
        refine ⟨hw_cont, hw_c2,
          isPlurisubharmonicOn_of_posSemidef_leviMatrix isOpen_ball hw_c2 hpsd_w, ?_, ?_⟩
        · intro z hz
          have hz_cb : z ∈ closedBall (0 : E) 1 := ball_subset_closedBall hz
          have hA_psd := posSemidef_leviMatrix_comp_ballVar hz₁_b hb_b hz hv_c2 hv_psh
          have hB_psd : (((c₂ * ‖b‖ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
            posSemidef_smul_one (by positivity)
          have hmink := rpow_det_re_add_ge (by omega : 0 < n) hA_psd hB_psd
          have hbd_z := hvar_bd z₁ hz₁ b hb_cb z hz_cb z₂ hz₂
          have hdet_half : L_det * ‖b‖ ≤ 1 / 2 :=
            mul_le_half_of_le_div hL_det (hb_δlip.trans (min_le_right _ _))
          have hdet_Icc : ballVarDetSq z₁ b z ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
            have hab := abs_le.mp (hbd_z.2.2.1.trans hdet_half)
            exact ⟨by linarith, by linarith⟩
          have hp_mem : (ballVarDetSq z₁ b z, ballVar z₁ b z) ∈
              Icc (1 / 2 : ℝ) (3 / 2) ×ˢ closedBall (0 : E) 1 :=
            ⟨hdet_Icc, mapsTo_ballVar_closedBall hz₁_b hb_b hz_cb⟩
          have hq_mem : ((1 : ℝ), z) ∈ Icc (1 / 2 : ℝ) (3 / 2) ×ˢ closedBall (0 : E) 1 :=
            ⟨⟨by norm_num, by norm_num⟩, hz_cb⟩
          have hnorm_pq : ‖((1 : ℝ), z) - (ballVarDetSq z₁ b z, ballVar z₁ b z)‖ ≤
              (L_det + L_var) * ‖b‖ := by
            change ‖(1 - ballVarDetSq z₁ b z, z - ballVar z₁ b z)‖ ≤ _
            calc ‖(1 - ballVarDetSq z₁ b z, z - ballVar z₁ b z)‖
                ≤ |1 - ballVarDetSq z₁ b z| + ‖z - ballVar z₁ b z‖ := prod_norm_le_add _ _
              _ = |ballVarDetSq z₁ b z - 1| + ‖ballVar z₁ b z - z‖ := by
                  rw [abs_sub_comm, norm_sub_rev]
              _ ≤ L_det * ‖b‖ + L_var * ‖b‖ := add_le_add hbd_z.2.2.1 hbd_z.1
              _ = (L_det + L_var) * ‖b‖ := by ring
          have hΦ_bound : (f z) ^ (1 / (n : ℝ)) -
              (ballVarDetSq z₁ b z) ^ (1 / (n : ℝ)) * (f (ballVar z₁ b z)) ^ (1 / (n : ℝ)) ≤
              2 * c₂ * ‖b‖ := by
            have h1 : (1 : ℝ) ^ (1 / (n : ℝ)) = 1 := Real.one_rpow _
            have hΦ_diff := hΦ_lip _ hq_mem _ hp_mem
            have hmul := mul_le_mul_of_nonneg_left hnorm_pq hL_Φ
            have heq : L_Φ * ((L_det + L_var) * ‖b‖) = 2 * c₂ * ‖b‖ := by dsimp only [c₂]; ring
            have hle := (le_abs_self _).trans (hΦ_diff.trans (hmul.trans_eq heq))
            simpa only [h1, one_mul] using hle
          have hA_ge := rpow_le_two_mul_rpow_det_re_comp_ballVar hn hz₁_b hb_b hz hv_c2 hv_psh
            (hv_ma _ (mapsTo_ballVar_ball hz₁_b hb_b hz))
            (hf_pos _ (mapsTo_ballVar_closedBall hz₁_b hb_b hz_cb)).le
          have hB_eq := rpow_det_re_smul_one hn (by positivity : 0 ≤ c₂ * ‖b‖)
          refine le_two_pow_mul_complexHessianOp_of_rpow_le hn (hf_pos z hz_cb).le (hpsd_w z hz) ?_
          rw [hlevi_w z hz]
          linarith
        · intro z hz
          have hz_cb : z ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hz
          have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
          have hvar_s := mapsTo_ballVar_sphere hz₁_b hb_b hz
          have hbd_z := hvar_bd z₁ hz₁ b hb_cb z hz_cb z₂ hz₂
          have hgv : g (ballVar z₁ b z) - g z ≤ L_g * ‖ballVar z₁ b z - z‖ :=
            (le_abs_self _).trans (hg_lip _ (sphere_subset_closedBall hvar_s) _ hz_cb)
          dsimp only [w, c₃]
          rw [hz_norm]
          nlinarith [hbd_z.1, hv_bdry _ hvar_s]
      have hw_le : w z₁ ≤ u z₁ :=
        le_smoothBallPerronEnvelope hn hg_cont hw_mem (ball_subset_closedBall hz₁_b)
      dsimp only [w] at hw_le
      rw [hvar_z₁] at hw_le
      have hc2_ge : -c₂ * ‖b‖ ≤ c₂ * ‖b‖ * (‖z₁‖ ^ 2 - 1) := by
        nlinarith [sq_nonneg ‖z₁‖, mul_nonneg hc₂_nn (norm_nonneg b)]
      linarith
    have hsup : u z₂ ≤ u z₁ + (c₂ + c₃) * ‖b‖ := by
      dsimp only [u]
      rw [smoothBallPerronEnvelope_apply]
      refine csSup_le ((smoothBallPerronSet_nonempty hn hf_cont hg_c2).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hstep v hv
    have hmul_b : (c₂ + c₃) * ‖b‖ ≤ (c₂ + c₃) * L_m * ‖z₂ - z₁‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb_le (by positivity)
    linarith
  let K_real : ℝ := max ((c₂ + c₃) * L_m) (2 * Mu * L_m / δ_lip)
  have hK_nn : 0 ≤ K_real := le_trans (by positivity) (le_max_left _ _)
  let K_nn : ℝ≥0 := ⟨K_real, hK_nn⟩
  refine ⟨K_nn, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z₂ hz₂ z₁ hz₁
  rw [Real.dist_eq, dist_eq_norm]
  change |u z₂ - u z₁| ≤ K_real * ‖z₂ - z₁‖
  by_cases hsmall : L_m * ‖z₂ - z₁‖ ≤ δ_lip
  · have hsmall' : L_m * ‖z₁ - z₂‖ ≤ δ_lip := by rw [norm_sub_rev]; exact hsmall
    have h1 := hnear z₁ hz₁ z₂ hz₂ hsmall
    have h2 := hnear z₂ hz₂ z₁ hz₁ hsmall'
    rw [norm_sub_rev] at h2
    have hK1 : (c₂ + c₃) * L_m * ‖z₂ - z₁‖ ≤ K_real * ‖z₂ - z₁‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at hsmall
    have hz₁_cb : z₁ ∈ closedBall (0 : E) 1 :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₁).trans hR₁.le)
    have hz₂_cb : z₂ ∈ closedBall (0 : E) 1 :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₂).trans hR₁.le)
    have hdiff : |u z₂ - u z₁| ≤ 2 * Mu := by
      have h1 := abs_le.mp (hMu z₂ hz₂_cb)
      have h2 := abs_le.mp (hMu z₁ hz₁_cb)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : 2 * Mu ≤ (2 * Mu * L_m / δ_lip) * ‖z₂ - z₁‖ := by
      have hmul : 2 * Mu * δ_lip ≤ 2 * Mu * (L_m * ‖z₂ - z₁‖) :=
        mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_lip_pos]
      linarith
    exact hdiff.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private lemma midpoint_ballMoebius_smoothBallPerronEnvelope (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g)
    {R₁' : ℝ} (hR₀' : 0 ≤ R₁') (hR₁' : R₁' < 1) :
    ∃ δ₂ ∈ Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C_m ≥ 0, ∃ L_m ≥ 0,
      ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁',
      ∀ b ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) δ₂,
      ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁',
        (smoothBallPerronEnvelope n f g (ballMoebius z₁ b) +
          smoothBallPerronEnvelope n f g (ballMoebius z₁ (-b))) / 2 - C₀ * ‖b‖ ^ 2 ≤
          smoothBallPerronEnvelope n f g z₁ ∧
        ‖ballMoebius z₁ b + ballMoebius z₁ (-b) - (2 : ℝ) • z₁‖ ≤ C_m * ‖b‖ ^ 2 ∧
        ‖ballMoebius (-z₁) z₂‖ ≤ L_m * ‖z₂ - z₁‖ := by
  let E := EuclideanSpace ℂ (Fin n)
  let u := smoothBallPerronEnvelope n f g
  have hf_cont : ContinuousOn f (closedBall 0 1) := hf_c2.continuous.continuousOn
  have hg_cont : ContinuousOn g (sphere 0 1) := hg_c2.continuous.continuousOn
  obtain ⟨δ₁, hδ₁, L_var, hL_var, C_var, hC_var, L_det, hL_det, C_det, hC_det,
      C_m, hC_m, L_m, hL_m, hvar_bd⟩ :=
    exists_ballVar_uniform_bounds (n := n) hR₀' hR₁'
  obtain ⟨L_g, C_g, hL_g, hC_g, hg_lip, hg_mid⟩ := abs_sub_le_and_midpoint_le_of_contDiffOn
    isOpen_univ (isCompact_closedBall (0 : E) 1) (convex_closedBall (0 : E) 1)
    (subset_univ _) hg_c2.contDiffOn
  obtain ⟨L_Φ, C_Φ, hL_Φ, hC_Φ, hΦ_lip, hΦ_mid⟩ := exists_rpow_prod_bounds hf_c2 hf_pos
  let δ₂ : ℝ := min δ₁ (1 / (2 * (L_det + 1)))
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁.1 (div_pos one_pos (by positivity))
  have hδ₂_lt : δ₂ < 1 := (min_le_left _ _).trans_lt hδ₁.2
  have hδ₂_le : δ₂ ≤ δ₁ := min_le_left _ _
  let C₂ : ℝ := (L_Φ * (C_det + C_var) / 2 + 2 * C_Φ * (L_det + L_var) ^ 2) / 2
  let C₃ : ℝ := 2 * C_g * L_var ^ 2 + L_g * C_var / 2
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  refine ⟨δ₂, ⟨hδ₂_pos, hδ₂_lt⟩, C₂ + C₃, by positivity, C_m, hC_m, L_m, hL_m,
    fun z₁ hz₁ b hb z₂ hz₂ ↦ ?_⟩
  have hz₁_b : z₁ ∈ ball (0 : E) 1 :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₁).trans_lt hR₁')
  have hb_δ₁ : b ∈ closedBall (0 : E) δ₁ :=
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hb).trans hδ₂_le)
  have hnb_δ₁ : -b ∈ closedBall (0 : E) δ₁ := by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp hb_δ₁
  have hb_b : b ∈ ball (0 : E) 1 :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hb).trans_lt hδ₂_lt)
  have hnb_b : -b ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hb_b
  have hbd0 := hvar_bd z₁ hz₁ b hb_δ₁ 0 (mem_closedBall_zero_iff.mpr (by simp)) z₂ hz₂
  refine ⟨?_, hbd0.2.2.2.2.2.1, hbd0.2.2.2.2.2.2⟩
  have hpair : ∀ v₁ ∈ smoothBallPerronSet n f g, ∀ v₂ ∈ smoothBallPerronSet n f g,
      (v₁ (ballMoebius z₁ b) + v₂ (ballMoebius z₁ (-b))) / 2 - (C₂ + C₃) * ‖b‖ ^ 2 ≤ u z₁ := by
    intro v₁ hv₁ v₂ hv₂
    let w : E → ℝ := fun z ↦
      (v₁ (ballVar z₁ b z) + v₂ (ballVar z₁ (-b) z)) / 2 +
        C₂ * ‖b‖ ^ 2 * (‖z‖ ^ 2 - 1) - C₃ * ‖b‖ ^ 2
    have hw_mem : w ∈ smoothBallPerronSet n f g := by
      rw [smoothBallPerronSet_def] at hv₁ hv₂ ⊢
      rcases hv₁ with ⟨hv₁_cont, hv₁_c2, hv₁_psh, hv₁_ma, hv₁_bdry⟩
      rcases hv₂ with ⟨hv₂_cont, hv₂_c2, hv₂_psh, hv₂_ma, hv₂_bdry⟩
      have hw_cont : ContinuousOn w (closedBall 0 1) :=
        ((((hv₁_cont.comp (continuousOn_ballVar_closedBall hz₁_b hb_b)
          (mapsTo_ballVar_closedBall hz₁_b hb_b)).add
          (hv₂_cont.comp (continuousOn_ballVar_closedBall hz₁_b hnb_b)
            (mapsTo_ballVar_closedBall hz₁_b hnb_b))).div_const 2).add
          (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).continuousOn
        ).sub continuousOn_const
      have hcomp₁_c2 := contDiffOn_comp_ballVar hz₁_b hb_b hv₁_c2
      have hcomp₂_c2 := contDiffOn_comp_ballVar hz₁_b hnb_b hv₂_c2
      have havg_c2 : ContDiffOn ℝ 2
          (fun z ↦ (v₁ (ballVar z₁ b z) + v₂ (ballVar z₁ (-b) z)) / 2) (ball 0 1) :=
        (hcomp₁_c2.add hcomp₂_c2).div_const 2
      have hw_c2 : ContDiffOn ℝ 2 w (ball 0 1) :=
        (havg_c2.add (contDiffOn_const.mul
          ((((contDiff_norm_sq ℝ).of_le le_top).sub contDiff_const).contDiffOn))).sub
          contDiffOn_const
      have hlevi_w : ∀ z ∈ ball (0 : E) 1,
          leviMatrix w z =
            (((1 / 2 : ℝ) : ℂ) • leviMatrix (fun x ↦ v₁ (ballVar z₁ b x)) z +
              ((1 / 2 : ℝ) : ℂ) • leviMatrix (fun x ↦ v₂ (ballVar z₁ (-b) x)) z) +
            ((C₂ * ‖b‖ ^ 2 : ℝ) : ℂ) • 1 := fun z hz ↦ by
        have hw_eq : w = fun x ↦
            ((v₁ (ballVar z₁ b x) + v₂ (ballVar z₁ (-b) x)) / 2 +
              C₂ * ‖b‖ ^ 2 * (‖x‖ ^ 2 - 1)) + (-C₃ * ‖b‖ ^ 2) := by
          ext x; dsimp only [w]; ring
        have havg_eq : (fun x ↦ (v₁ (ballVar z₁ b x) + v₂ (ballVar z₁ (-b) x)) / 2) =
            (1 / 2 : ℝ) • ((fun x ↦ v₁ (ballVar z₁ b x)) +
              (fun x ↦ v₂ (ballVar z₁ (-b) x))) := by
          ext x; simp [Pi.smul_apply, Pi.add_apply]; ring
        rw [hw_eq, leviMatrix_add_const,
          leviMatrix_add_mul_norm_sq_sub_one (havg_c2.contDiffAt (isOpen_ball.mem_nhds hz)),
          havg_eq, leviMatrix_smul,
          leviMatrix_add (hcomp₁_c2.contDiffAt (isOpen_ball.mem_nhds hz))
            (hcomp₂_c2.contDiffAt (isOpen_ball.mem_nhds hz)), smul_add]
      have hhalf_c : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) :=
        Complex.le_def.mpr ⟨by norm_num, by simp⟩
      have hpsd_w : ∀ z ∈ ball (0 : E) 1, (leviMatrix w z).PosSemidef := fun z hz ↦ by
        rw [hlevi_w z hz]
        exact (((posSemidef_leviMatrix_comp_ballVar hz₁_b hb_b hz hv₁_c2 hv₁_psh).smul
          hhalf_c).add
          ((posSemidef_leviMatrix_comp_ballVar hz₁_b hnb_b hz hv₂_c2 hv₂_psh).smul
            hhalf_c)).add (posSemidef_smul_one (by positivity))
      refine ⟨hw_cont, hw_c2,
        isPlurisubharmonicOn_of_posSemidef_leviMatrix isOpen_ball hw_c2 hpsd_w, ?_, ?_⟩
      · intro z hz
        have hz_cb : z ∈ closedBall (0 : E) 1 := ball_subset_closedBall hz
        set A₁ := leviMatrix (fun x ↦ v₁ (ballVar z₁ b x)) z
        set A₂ := leviMatrix (fun x ↦ v₂ (ballVar z₁ (-b) x)) z
        have hA₁_psd : A₁.PosSemidef :=
          posSemidef_leviMatrix_comp_ballVar hz₁_b hb_b hz hv₁_c2 hv₁_psh
        have hA₂_psd : A₂.PosSemidef :=
          posSemidef_leviMatrix_comp_ballVar hz₁_b hnb_b hz hv₂_c2 hv₂_psh
        have hH₁_psd : (((1 / 2 : ℝ) : ℂ) • A₁).PosSemidef := hA₁_psd.smul hhalf_c
        have hH₂_psd : (((1 / 2 : ℝ) : ℂ) • A₂).PosSemidef := hA₂_psd.smul hhalf_c
        have hB_psd : (((C₂ * ‖b‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
          posSemidef_smul_one (by positivity)
        have hmink1 := rpow_det_re_add_ge (by omega : 0 < n) (hH₁_psd.add hH₂_psd) hB_psd
        have hmink2 := rpow_det_re_add_ge (by omega : 0 < n) hH₁_psd hH₂_psd
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hhalf_rpow : ∀ {M : Matrix (Fin n) (Fin n) ℂ}, M.PosSemidef →
            ((((1 / 2 : ℝ) : ℂ) • M).det.re) ^ (1 / (n : ℝ)) =
              (1 / 2) * M.det.re ^ (1 / (n : ℝ)) := fun {M} hM ↦ by
          rw [← hermitianElemSymm_self, hermitianElemSymm_smul, hermitianElemSymm_self,
            Real.mul_rpow (by positivity) (det_re_nonneg_of_posSemidef hM),
            ← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
        have hB_eq := rpow_det_re_smul_one hn (by positivity : 0 ≤ C₂ * ‖b‖ ^ 2)
        have hbd₁ := hvar_bd z₁ hz₁ b hb_δ₁ z hz_cb z₂ hz₂
        have hbd₂ := hvar_bd z₁ hz₁ (-b) hnb_δ₁ z hz_cb z₂ hz₂
        have hdet_half : L_det * ‖b‖ ≤ 1 / 2 :=
          mul_le_half_of_le_div hL_det ((mem_closedBall_zero_iff.mp hb).trans (min_le_right _ _))
        let p₁ : ℝ × E := (ballVarDetSq z₁ b z, ballVar z₁ b z)
        let p₂ : ℝ × E := (ballVarDetSq z₁ (-b) z, ballVar z₁ (-b) z)
        let K_prod : Set (ℝ × E) := Icc (1 / 2 : ℝ) (3 / 2) ×ˢ closedBall (0 : E) 1
        have hp₁_mem : p₁ ∈ K_prod := by
          have hab := abs_le.mp (hbd₁.2.2.1.trans hdet_half)
          exact ⟨⟨by linarith only [hab.1], by linarith only [hab.2]⟩,
            mapsTo_ballVar_closedBall hz₁_b hb_b hz_cb⟩
        have hp₂_mem : p₂ ∈ K_prod := by
          have h1 : |ballVarDetSq z₁ (-b) z - 1| ≤ 1 / 2 := by
            have := hbd₂.2.2.1; rw [norm_neg] at this; exact this.trans hdet_half
          have hab := abs_le.mp h1
          exact ⟨⟨by linarith only [hab.1], by linarith only [hab.2]⟩,
            mapsTo_ballVar_closedBall hz₁_b hnb_b hz_cb⟩
        have hq_mem : ((1 : ℝ), z) ∈ K_prod := ⟨⟨by norm_num, by norm_num⟩, hz_cb⟩
        let mp : ℝ × E := (1 / 2 : ℝ) • (p₁ + p₂)
        have hmp_mem : mp ∈ K_prod := by
          have heq : mp = (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ := by dsimp only [mp]; rw [smul_add]
          rw [heq]
          exact ((convex_Icc (1 / 2 : ℝ) (3 / 2)).prod (convex_closedBall (0 : E) 1))
            hp₁_mem hp₂_mem (by norm_num) (by norm_num) (by norm_num)
        have hnorm_diff : ‖p₁ - p₂‖ ≤ 2 * (L_det + L_var) * ‖b‖ := by
          change ‖(p₁.1 - p₂.1, p₁.2 - p₂.2)‖ ≤ _
          have h1 : |p₁.1 - p₂.1| ≤ 2 * L_det * ‖b‖ := by
            have heq : p₁.1 - p₂.1 = (p₁.1 - 1) - (p₂.1 - 1) := by ring
            have h2 := hbd₂.2.2.1; rw [norm_neg] at h2
            have htri := heq ▸ abs_sub (p₁.1 - 1) (p₂.1 - 1)
            linarith only [htri, hbd₁.2.2.1, h2]
          have h2 : ‖p₁.2 - p₂.2‖ ≤ 2 * L_var * ‖b‖ := by
            have heq : p₁.2 - p₂.2 = (p₁.2 - z) - (p₂.2 - z) := by abel
            have h2' := hbd₂.1; rw [norm_neg] at h2'
            have htri := heq ▸ norm_sub_le (p₁.2 - z) (p₂.2 - z)
            linarith only [htri, hbd₁.1, h2']
          calc ‖(p₁.1 - p₂.1, p₁.2 - p₂.2)‖
              ≤ |p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖ := prod_norm_le_add _ _
            _ ≤ 2 * L_det * ‖b‖ + 2 * L_var * ‖b‖ := add_le_add h1 h2
            _ = 2 * (L_det + L_var) * ‖b‖ := by ring
        have hnorm_mid : ‖((1 : ℝ), z) - mp‖ ≤ ((C_det + C_var) / 2) * ‖b‖ ^ 2 := by
          change ‖(1 - mp.1, z - mp.2)‖ ≤ _
          have h1 : |1 - mp.1| ≤ (C_det / 2) * ‖b‖ ^ 2 := by
            have heq : 1 - mp.1 = -(1 / 2) * (p₁.1 + p₂.1 - 2) := by
              simp only [mp, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
            rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have hmul := mul_le_mul_of_nonneg_left hbd₁.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            linarith only [hmul]
          have h2 : ‖z - mp.2‖ ≤ (C_var / 2) * ‖b‖ ^ 2 := by
            have heq : z - mp.2 = (-(1 / 2 : ℝ)) • (p₁.2 + p₂.2 - (2 : ℝ) • z) := by
              simp only [mp, Prod.smul_snd, Prod.snd_add]; module
            rw [heq, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have hmul := mul_le_mul_of_nonneg_left hbd₁.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            linarith only [hmul]
          calc ‖(1 - mp.1, z - mp.2)‖
              ≤ |1 - mp.1| + ‖z - mp.2‖ := prod_norm_le_add _ _
            _ ≤ (C_det / 2) * ‖b‖ ^ 2 + (C_var / 2) * ‖b‖ ^ 2 := add_le_add h1 h2
            _ = ((C_det + C_var) / 2) * ‖b‖ ^ 2 := by ring
        let Φ : ℝ × E → ℝ := fun p ↦ p.1 ^ (1 / (n : ℝ)) * (f p.2) ^ (1 / (n : ℝ))
        have hΦ_lip1 : Φ ((1 : ℝ), z) - Φ mp ≤ L_Φ * (((C_det + C_var) / 2) * ‖b‖ ^ 2) :=
          ((le_abs_self _).trans (hΦ_lip _ hq_mem _ hmp_mem)).trans
            (mul_le_mul_of_nonneg_left hnorm_mid hL_Φ)
        have hΦ_mid1 : 2 * Φ mp - Φ p₁ - Φ p₂ ≤ C_Φ * (2 * (L_det + L_var) * ‖b‖) ^ 2 := by
          have hneg : 2 * Φ mp - Φ p₁ - Φ p₂ = -(Φ p₁ + Φ p₂ - 2 * Φ mp) := by ring
          rw [hneg]
          exact (neg_le_abs _).trans ((hΦ_mid _ hp₁_mem _ hp₂_mem).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2) hC_Φ))
        have hΦ_q : Φ ((1 : ℝ), z) = (f z) ^ (1 / (n : ℝ)) := by
          dsimp only [Φ]; rw [Real.one_rpow, one_mul]
        have hmid_avg : Φ mp - (Φ p₁ + Φ p₂) / 2 ≤
            (C_Φ / 2) * (2 * (L_det + L_var) * ‖b‖) ^ 2 := by
          linarith only [hΦ_mid1]
        have hC2_alg : L_Φ * (((C_det + C_var) / 2) * ‖b‖ ^ 2) +
            (C_Φ / 2) * (2 * (L_det + L_var) * ‖b‖) ^ 2 = 2 * C₂ * ‖b‖ ^ 2 := by
          dsimp only [C₂]; ring
        have hΦ_est : (f z) ^ (1 / (n : ℝ)) ≤ (Φ p₁ + Φ p₂) / 2 + 2 * C₂ * ‖b‖ ^ 2 := by
          linarith only [hΦ_lip1, hmid_avg, hΦ_q, hC2_alg]
        have hA₁_ge := rpow_le_two_mul_rpow_det_re_comp_ballVar hn hz₁_b hb_b hz hv₁_c2 hv₁_psh
          (hv₁_ma _ (mapsTo_ballVar_ball hz₁_b hb_b hz))
          (hf_pos _ (mapsTo_ballVar_closedBall hz₁_b hb_b hz_cb)).le
        have hA₂_ge := rpow_le_two_mul_rpow_det_re_comp_ballVar hn hz₁_b hnb_b hz hv₂_c2 hv₂_psh
          (hv₂_ma _ (mapsTo_ballVar_ball hz₁_b hnb_b hz))
          (hf_pos _ (mapsTo_ballVar_closedBall hz₁_b hnb_b hz_cb)).le
        refine le_two_pow_mul_complexHessianOp_of_rpow_le hn (hf_pos z hz_cb).le (hpsd_w z hz) ?_
        rw [hlevi_w z hz]
        change (f z) ^ (1 / (n : ℝ)) ≤
          2 * ((((1 / 2 : ℝ) : ℂ) • A₁ + ((1 / 2 : ℝ) : ℂ) • A₂) +
            ((C₂ * ‖b‖ ^ 2 : ℝ) : ℂ) • 1).det.re ^ (1 / (n : ℝ))
        have hH₁_eq := hhalf_rpow hA₁_psd
        have hH₂_eq := hhalf_rpow hA₂_psd
        have hΦ_sum : (Φ p₁ + Φ p₂) / 2 ≤
            A₁.det.re ^ (1 / (n : ℝ)) + A₂.det.re ^ (1 / (n : ℝ)) := by
          linarith only [hA₁_ge, hA₂_ge]
        have hmink2' : (1 / 2 : ℝ) * A₁.det.re ^ (1 / (n : ℝ)) +
            (1 / 2 : ℝ) * A₂.det.re ^ (1 / (n : ℝ)) ≤
            (((1 / 2 : ℝ) : ℂ) • A₁ + ((1 / 2 : ℝ) : ℂ) • A₂).det.re ^ (1 / (n : ℝ)) := by
          linarith only [hmink2, hH₁_eq, hH₂_eq]
        linarith only [hΦ_est, hΦ_sum, hmink2', hmink1, hB_eq]
      · intro z hz
        have hz_cb : z ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hz
        have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
        have hs₁ := mapsTo_ballVar_sphere hz₁_b hb_b hz
        have hs₂ := mapsTo_ballVar_sphere hz₁_b hnb_b hz
        have hcb₁ := sphere_subset_closedBall hs₁
        have hcb₂ := sphere_subset_closedBall hs₂
        have hbd₁ := hvar_bd z₁ hz₁ b hb_δ₁ z hz_cb z₂ hz₂
        have hbd₂ := hvar_bd z₁ hz₁ (-b) hnb_δ₁ z hz_cb z₂ hz₂
        let mz : E := (1 / 2 : ℝ) • (ballVar z₁ b z + ballVar z₁ (-b) z)
        have hmz_cb : mz ∈ closedBall (0 : E) 1 := by
          have heq : mz = (1 / 2 : ℝ) • ballVar z₁ b z + (1 / 2 : ℝ) • ballVar z₁ (-b) z := by
            dsimp only [mz]; rw [smul_add]
          rw [heq]
          exact (convex_closedBall (0 : E) 1) hcb₁ hcb₂
            (by norm_num) (by norm_num) (by norm_num)
        have hdiff_z : ‖ballVar z₁ b z - ballVar z₁ (-b) z‖ ≤ 2 * L_var * ‖b‖ := by
          have heq : ballVar z₁ b z - ballVar z₁ (-b) z =
              (ballVar z₁ b z - z) - (ballVar z₁ (-b) z - z) := by abel
          have h2 := hbd₂.1; rw [norm_neg] at h2
          have htri := heq ▸ norm_sub_le (ballVar z₁ b z - z) (ballVar z₁ (-b) z - z)
          linarith only [htri, hbd₁.1, h2]
        have hmid_z : ‖mz - z‖ ≤ (C_var / 2) * ‖b‖ ^ 2 := by
          have heq : mz - z =
              (1 / 2 : ℝ) • (ballVar z₁ b z + ballVar z₁ (-b) z - (2 : ℝ) • z) := by
            dsimp only [mz]; module
          rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hmul := mul_le_mul_of_nonneg_left hbd₁.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith only [hmul]
        have hg1 : g (ballVar z₁ b z) + g (ballVar z₁ (-b) z) - 2 * g mz ≤
            C_g * (2 * L_var * ‖b‖) ^ 2 :=
          ((le_abs_self _).trans (hg_mid _ hcb₁ _ hcb₂)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_z 2) hC_g)
        have hg2 : g mz - g z ≤ L_g * ((C_var / 2) * ‖b‖ ^ 2) :=
          ((le_abs_self _).trans (hg_lip _ hmz_cb _ hz_cb)).trans
            (mul_le_mul_of_nonneg_left hmid_z hL_g)
        have hw_val : w z = (v₁ (ballVar z₁ b z) + v₂ (ballVar z₁ (-b) z)) / 2 - C₃ * ‖b‖ ^ 2 := by
          dsimp only [w]; rw [hz_norm]; ring
        have hv12 : (v₁ (ballVar z₁ b z) + v₂ (ballVar z₁ (-b) z)) / 2 ≤
            (g (ballVar z₁ b z) + g (ballVar z₁ (-b) z)) / 2 := by
          linarith only [hv₁_bdry _ hs₁, hv₂_bdry _ hs₂]
        have hC3_alg : C_g * (2 * L_var * ‖b‖) ^ 2 / 2 + L_g * ((C_var / 2) * ‖b‖ ^ 2) =
            C₃ * ‖b‖ ^ 2 := by
          dsimp only [C₃]; ring
        linarith only [hw_val, hv12, hg1, hg2, hC3_alg]
    have hw_le : w z₁ ≤ u z₁ :=
      le_smoothBallPerronEnvelope hn hg_cont hw_mem (ball_subset_closedBall hz₁_b)
    dsimp only [w] at hw_le
    rw [ballVar_apply_self hz₁_b, ballVar_apply_self hz₁_b] at hw_le
    have hC2_alg : C₂ * ‖b‖ ^ 2 * (‖z₁‖ ^ 2 - 1) = C₂ * ‖b‖ ^ 2 * ‖z₁‖ ^ 2 - C₂ * ‖b‖ ^ 2 := by
      ring
    have hsq_nn : 0 ≤ C₂ * ‖b‖ ^ 2 * ‖z₁‖ ^ 2 :=
      mul_nonneg (mul_nonneg hC₂_nn (sq_nonneg _)) (sq_nonneg _)
    linarith only [hw_le, hC2_alg, hsq_nn]
  have hstep1 : ∀ v₂ ∈ smoothBallPerronSet n f g,
      (u (ballMoebius z₁ b) + v₂ (ballMoebius z₁ (-b))) / 2 - (C₂ + C₃) * ‖b‖ ^ 2 ≤ u z₁ := by
    intro v₂ hv₂
    have hle_sup : u (ballMoebius z₁ b) ≤
        2 * (u z₁ + (C₂ + C₃) * ‖b‖ ^ 2) - v₂ (ballMoebius z₁ (-b)) := by
      dsimp only [u]
      rw [smoothBallPerronEnvelope_apply]
      refine csSup_le ((smoothBallPerronSet_nonempty hn hf_cont hg_c2).image _) ?_
      rintro _ ⟨v₁, hv₁, rfl⟩
      linarith only [hpair v₁ hv₁ v₂ hv₂]
    linarith only [hle_sup]
  have hle_sup2 : u (ballMoebius z₁ (-b)) ≤
      2 * (u z₁ + (C₂ + C₃) * ‖b‖ ^ 2) - u (ballMoebius z₁ b) := by
    dsimp only [u]
    rw [smoothBallPerronEnvelope_apply]
    refine csSup_le ((smoothBallPerronSet_nonempty hn hf_cont hg_c2).image _) ?_
    rintro _ ⟨v₂, hv₂, rfl⟩
    linarith only [hstep1 v₂ hv₂]
  dsimp only [u] at hle_sup2
  linarith only [hle_sup2]

/-- On every subball `ball 0 R₁` (`0 ≤ R₁ < 1`), the smooth Perron envelope
`smoothBallPerronEnvelope n f g` is semiconcave whenever `f` is `C²` and strictly positive on
`closedBall 0 1` and `g` is `C²`. -/
theorem isSemiConcaveOn_smoothBallPerronEnvelope (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g)
    {R₁ : ℝ} (hR₀ : 0 ≤ R₁) (hR₁ : R₁ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ TauCeti.IsSemiConcaveOn K (ball 0 R₁) (smoothBallPerronEnvelope n f g) := by
  let E := EuclideanSpace ℂ (Fin n)
  let u := smoothBallPerronEnvelope n f g
  let R₁' : ℝ := (R₁ + 1) / 2
  have hR₁_lt' : R₁ < R₁' := by dsimp only [R₁']; linarith
  have hR₀' : 0 ≤ R₁' := by linarith
  have hR₁' : R₁' < 1 := by dsimp only [R₁']; linarith
  obtain ⟨K_lip, hlip⟩ :=
    lipschitzOnWith_smoothBallPerronEnvelope_closedBall hn hf_c2 hf_pos hg_c2 hR₀' hR₁'
  obtain ⟨δ₂, hδ₂, C₀, hC₀, C_m, hC_m, L_m, hL_m, hmid_bd⟩ :=
    midpoint_ballMoebius_smoothBallPerronEnvelope hn hf_c2 hf_pos hg_c2 hR₀' hR₁'
  let K : ℝ := (2 * C₀ + (K_lip : ℝ) * C_m) * L_m ^ 2
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK_nn, ?_⟩
  rw [TauCeti.isSemiConcaveOn_iff_convexOn isOpen_ball (convex_ball (0 : E) R₁)]
  have hu_cont : ContinuousOn u (ball (0 : E) R₁) :=
    hlip.continuousOn.mono fun z hz ↦
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans hR₁_lt'.le)
  have hφ_cont : ContinuousOn (fun z : E ↦ (K / 2) * ‖z‖ ^ 2 - u z) (ball (0 : E) R₁) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.sub hu_cont
  refine convexOn_of_continuousOn_of_local_midpoint (convex_ball (0 : E) R₁) hφ_cont ?_
  intro z₁ hz₁
  let δ_mid : ℝ := min (δ₂ / (L_m + 1)) (min 1 ((R₁' - R₁) / (C_m * L_m ^ 2 + 1)))
  have hδ_mid_pos : 0 < δ_mid :=
    lt_min (div_pos hδ₂.1 (by positivity))
      (lt_min one_pos (div_pos (by linarith) (by positivity)))
  refine ⟨δ_mid, hδ_mid_pos, fun h hh_lt hplus hminus ↦ ?_⟩
  have hz₁_cb' : z₁ ∈ closedBall (0 : E) R₁' :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz₁).le.trans hR₁_lt'.le)
  have hz₁_b : z₁ ∈ ball (0 : E) 1 :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz₁).trans hR₁)
  have hplus_cb' : z₁ + h ∈ closedBall (0 : E) R₁' :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hplus).le.trans hR₁_lt'.le)
  have hminus_cb' : z₁ - h ∈ closedBall (0 : E) R₁' :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hminus).le.trans hR₁_lt'.le)
  have hplus_cb1 : z₁ + h ∈ closedBall (0 : E) 1 :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hplus).le.trans hR₁.le)
  let b : E := ballMoebius (-z₁) (z₁ + h)
  have hb_le : ‖b‖ ≤ L_m * ‖h‖ := by
    have h0 := (hmid_bd z₁ hz₁_cb' 0 (mem_closedBall_zero_iff.mpr (by simp [hδ₂.1.le]))
      (z₁ + h) hplus_cb').2.2
    simpa [b] using h0
  have hb_δ₂ : b ∈ closedBall (0 : E) δ₂ := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖h‖ ≤ δ₂ / (L_m + 1) := hh_lt.le.trans (min_le_left _ _)
    have h2 : (0 : ℝ) < L_m + 1 := by linarith
    calc ‖b‖ ≤ L_m * ‖h‖ := hb_le
      _ ≤ L_m * (δ₂ / (L_m + 1)) := mul_le_mul_of_nonneg_left h1 hL_m
      _ ≤ (L_m + 1) * (δ₂ / (L_m + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ₂.1.le h2.le)
      _ = δ₂ := by field_simp [h2.ne']
  have hmoeb_plus : ballMoebius z₁ b = z₁ + h := ballMoebius_apply_neg_apply hz₁_b hplus_cb1
  have hmb := hmid_bd z₁ hz₁_cb' b hb_δ₂ (z₁ + h) hplus_cb'
  have hb_sq : ‖b‖ ^ 2 ≤ L_m ^ 2 * ‖h‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg b) hb_le 2
  have hdev : ‖ballMoebius z₁ (-b) - (z₁ - h)‖ ≤ C_m * L_m ^ 2 * ‖h‖ ^ 2 := by
    have heq : ballMoebius z₁ (-b) - (z₁ - h) =
        ballMoebius z₁ b + ballMoebius z₁ (-b) - (2 : ℝ) • z₁ := by
      rw [hmoeb_plus]; module
    rw [heq]
    exact hmb.2.1.trans (by nlinarith [mul_le_mul_of_nonneg_left hb_sq hC_m])
  have hmoeb_minus_cb' : ballMoebius z₁ (-b) ∈ closedBall (0 : E) R₁' := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖h‖ ≤ 1 := hh_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖h‖ ≤ (R₁' - R₁) / (C_m * L_m ^ 2 + 1) :=
      hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h]
    have hden : (0 : ℝ) < C_m * L_m ^ 2 + 1 := by nlinarith [mul_nonneg hC_m (sq_nonneg L_m)]
    have hdev_le : C_m * L_m ^ 2 * ‖h‖ ^ 2 ≤ R₁' - R₁ := by
      calc C_m * L_m ^ 2 * ‖h‖ ^ 2
          ≤ C_m * L_m ^ 2 * ‖h‖ :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg hC_m (sq_nonneg L_m))
        _ ≤ (C_m * L_m ^ 2 + 1) * ((R₁' - R₁) / (C_m * L_m ^ 2 + 1)) :=
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)).trans
              (mul_le_mul_of_nonneg_left h2 hden.le)
        _ = R₁' - R₁ := by field_simp [hden.ne']
    have htri : ‖ballMoebius z₁ (-b)‖ ≤ ‖z₁ - h‖ + ‖ballMoebius z₁ (-b) - (z₁ - h)‖ := by
      have heq : ballMoebius z₁ (-b) = (z₁ - h) + (ballMoebius z₁ (-b) - (z₁ - h)) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith [(mem_ball_zero_iff.mp hminus).le]
  have hlip_u : u (z₁ - h) - u (ballMoebius z₁ (-b)) ≤
      (K_lip : ℝ) * ‖ballMoebius z₁ (-b) - (z₁ - h)‖ := by
    have hdist := hlip.norm_sub_le hminus_cb' hmoeb_minus_cb'
    rw [Real.norm_eq_abs, norm_sub_rev] at hdist
    exact (le_abs_self _).trans hdist
  have hpara : ‖z₁ + h‖ ^ 2 + ‖z₁ - h‖ ^ 2 = 2 * ‖z₁‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
    linarith [parallelogram_law_with_norm (𝕜 := ℝ) z₁ h]
  have hu_mid : (u (z₁ + h) + u (z₁ - h)) / 2 - u z₁ ≤ (K / 2) * ‖h‖ ^ 2 := by
    have h1 := hmb.1
    rw [hmoeb_plus] at h1
    have h2 : C₀ * ‖b‖ ^ 2 ≤ C₀ * L_m ^ 2 * ‖h‖ ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hb_sq hC₀]
    have h3 : u (z₁ - h) - u (ballMoebius z₁ (-b)) ≤ (K_lip : ℝ) * (C_m * L_m ^ 2 * ‖h‖ ^ 2) :=
      hlip_u.trans (mul_le_mul_of_nonneg_left hdev K_lip.coe_nonneg)
    have hKalg : C₀ * L_m ^ 2 * ‖h‖ ^ 2 + (K_lip : ℝ) * (C_m * L_m ^ 2 * ‖h‖ ^ 2) / 2 =
        (K / 2) * ‖h‖ ^ 2 := by
      dsimp only [K]; ring
    dsimp only [u] at h3 ⊢
    linarith only [h1, h2, h3, hKalg]
  have hKpara : (K / 2) * ‖z₁ + h‖ ^ 2 + (K / 2) * ‖z₁ - h‖ ^ 2 =
      K * ‖z₁‖ ^ 2 + K * ‖h‖ ^ 2 := by
    linear_combination (K / 2) * hpara
  dsimp only [u] at hu_mid
  linarith only [hu_mid, hKpara]

end InteriorRegularity

/-! ### Section 3: Global Continuity, Plurisubharmonicity & Combined Dirichlet Data -/

section GlobalProperties

variable {n : ℕ}

/-- The smooth Perron envelope `smoothBallPerronEnvelope n f g` is continuous on the entire closed
unit ball `closedBall 0 1`. -/
theorem continuousOn_smoothBallPerronEnvelope_closedBall (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g) :
    ContinuousOn (smoothBallPerronEnvelope n f g) (closedBall 0 1) := by
  let E := EuclideanSpace ℂ (Fin n)
  let u := smoothBallPerronEnvelope n f g
  have hf_cont : ContinuousOn f (closedBall 0 1) := hf_c2.continuous.continuousOn
  have hg_cont : ContinuousOn g (sphere 0 1) := hg_c2.continuous.continuousOn
  obtain ⟨A, -, hmem⟩ := lowerBarrier_mem_smoothBallPerronSet hn hf_cont hg_c2
  obtain ⟨h, hh_cont, hh_eq, hh_le⟩ :=
    le_harmonicBarrier_of_mem_smoothBallPerronSet hn (f := f) hg_cont
  let b : E → ℝ := fun z ↦ g z + A * (‖z‖ ^ 2 - 1)
  have hb_cont : ContinuousOn b (closedBall 0 1) :=
    (hg_c2.continuous.add
      (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const))).continuousOn
  intro z₀ hz₀
  by_cases hlt : ‖z₀‖ < 1
  · let R₁ : ℝ := (‖z₀‖ + 1) / 2
    have hR₁_nn : 0 ≤ R₁ := by dsimp only [R₁]; positivity
    have hR₁_lt : R₁ < 1 := by dsimp only [R₁]; linarith
    obtain ⟨K_lip, hlip⟩ :=
      lipschitzOnWith_smoothBallPerronEnvelope_closedBall hn hf_c2 hf_pos hg_c2 hR₁_nn hR₁_lt
    have hz₀_b : z₀ ∈ ball (0 : E) R₁ := by
      rw [mem_ball_zero_iff]; dsimp only [R₁]; linarith
    exact ((hlip.continuousOn.mono ball_subset_closedBall).continuousAt
      (isOpen_ball.mem_nhds hz₀_b)).continuousWithinAt
  · push Not at hlt
    have hz₀_s : z₀ ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp hz₀) hlt
    have hu_eq : u z₀ = g z₀ := eqOn_smoothBallPerronEnvelope_sphere hn hf_cont hg_c2 hz₀_s
    have hb_eq : b z₀ = g z₀ := by
      have hz1 : ‖z₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz₀_s
      dsimp only [b]; rw [hz1]; norm_num
    have hh_eq0 : h z₀ = g z₀ := hh_eq hz₀_s
    change Tendsto u (𝓝[closedBall 0 1] z₀) (𝓝 (u z₀))
    rw [hu_eq]
    have hb_lim : Tendsto b (𝓝[closedBall (0 : E) 1] z₀) (𝓝 (g z₀)) := by
      rw [← hb_eq]
      exact hb_cont z₀ hz₀
    have hh_lim : Tendsto h (𝓝[closedBall (0 : E) 1] z₀) (𝓝 (g z₀)) := by
      rw [← hh_eq0]
      exact hh_cont z₀ hz₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb_lim hh_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact le_smoothBallPerronEnvelope hn hg_cont hmem hz
    · filter_upwards [self_mem_nhdsWithin] with z hz
      dsimp only [u]
      rw [smoothBallPerronEnvelope_apply]
      refine csSup_le ((smoothBallPerronSet_nonempty hn hf_cont hg_c2).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hh_le v hv z hz

/-- The smooth Perron envelope `smoothBallPerronEnvelope n f g` is plurisubharmonic on
`ball 0 1`. -/
theorem isPlurisubharmonicOn_smoothBallPerronEnvelope (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g) :
    IsPlurisubharmonicOn
      (fun z ↦ (smoothBallPerronEnvelope n f g z : EReal)) (ball 0 1) := by
  let E := EuclideanSpace ℂ (Fin n)
  let u := smoothBallPerronEnvelope n f g
  have hf_cont : ContinuousOn f (closedBall 0 1) := hf_c2.continuous.continuousOn
  have hg_cont : ContinuousOn g (sphere 0 1) := hg_c2.continuous.continuousOn
  have hu_cont : ContinuousOn u (ball (0 : E) 1) :=
    (continuousOn_smoothBallPerronEnvelope_closedBall hn hf_c2 hf_pos hg_c2).mono
      ball_subset_closedBall
  rw [isPlurisubharmonicOn_coe_iff hu_cont]
  intro z hz v hD
  dsimp only [u]
  rw [smoothBallPerronEnvelope_apply]
  refine csSup_le ((smoothBallPerronSet_nonempty hn hf_cont hg_c2).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  have hw' := hw
  rw [smoothBallPerronSet_def] at hw'
  rcases hw' with ⟨hw_cont, -, hw_psh, -, -⟩
  have hw_avg : w z ≤ Real.circleAverage (fun ζ ↦ w (z + ζ • v)) 0 1 :=
    hw_psh.le_circleAverage (hw_cont.mono ball_subset_closedBall) hz hD
  have hcirc_sub : sphere (0 : ℂ) (1 : ℝ) ⊆ {ζ : ℂ | z + ζ • v ∈ ball (0 : E) 1} := fun ζ hζ ↦ by
    apply hD
    refine ⟨ζ, ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    rw [mem_sphere_zero_iff_norm] at hζ
    exact hζ.le
  have hmap_cont : Continuous (fun ζ : ℂ ↦ z + ζ • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hw_ci : CircleIntegrable (fun ζ ↦ w (z + ζ • v)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((hw_cont.mono ball_subset_closedBall).comp hmap_cont.continuousOn hcirc_sub)
  have hu_ci : CircleIntegrable (fun ζ ↦ u (z + ζ • v)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (hu_cont.comp hmap_cont.continuousOn hcirc_sub)
  have hmono : Real.circleAverage (fun ζ ↦ w (z + ζ • v)) 0 1 ≤
      Real.circleAverage (fun ζ ↦ u (z + ζ • v)) 0 1 :=
    Real.circleAverage_mono hw_ci hu_ci fun ζ hζ ↦
      le_smoothBallPerronEnvelope hn hg_cont hw
        (ball_subset_closedBall (hcirc_sub (by simpa only [abs_one] using hζ)))
  exact hw_avg.trans hmono

/-- Combined Dirichlet properties of the smooth Perron envelope `smoothBallPerronEnvelope n f g`:
continuity on `closedBall 0 1`, plurisubharmonicity on `ball 0 1`, boundary agreement with `g` on
`sphere 0 1`, local semiconcavity on every concentric subball `ball 0 R` (`R ∈ (0, 1)`), and
domination of every member of `smoothBallPerronSet n f g`. -/
theorem smoothBallPerronEnvelope_dirichlet_data (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g) :
    ContinuousOn (smoothBallPerronEnvelope n f g) (closedBall 0 1) ∧
    IsPlurisubharmonicOn
      (fun z ↦ (smoothBallPerronEnvelope n f g z : EReal)) (ball 0 1) ∧
    EqOn (smoothBallPerronEnvelope n f g) g (sphere 0 1) ∧
    (∀ R ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
      TauCeti.IsSemiConcaveOn K (ball 0 R) (smoothBallPerronEnvelope n f g)) ∧
    (∀ v ∈ smoothBallPerronSet n f g, ∀ z ∈ closedBall 0 1,
      v z ≤ smoothBallPerronEnvelope n f g z) :=
  ⟨continuousOn_smoothBallPerronEnvelope_closedBall hn hf_c2 hf_pos hg_c2,
   isPlurisubharmonicOn_smoothBallPerronEnvelope hn hf_c2 hf_pos hg_c2,
   eqOn_smoothBallPerronEnvelope_sphere hn hf_c2.continuous.continuousOn hg_c2,
   fun _ hR ↦ isSemiConcaveOn_smoothBallPerronEnvelope hn hf_c2 hf_pos hg_c2 hR.1.le hR.2,
   fun _ hv _ hz ↦ le_smoothBallPerronEnvelope hn hg_c2.continuous.continuousOn hv hz⟩

end GlobalProperties

end Complex
