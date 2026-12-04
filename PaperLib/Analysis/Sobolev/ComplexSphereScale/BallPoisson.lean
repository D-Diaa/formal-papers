/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallHarmonics

import PaperLib.Analysis.InnerProductSpace.ComplexGarding

/-!
# Complex Unit-Ball Harmonic Lift and $s = 0$ Dirichlet--Poisson Solver

Using the orthogonal homogeneous ball harmonics of `BallHarmonics`, this module constructs the
$H^{1/2}(S^d) \to W^{1,2}(B_d)$ harmonic lift `PaperLib.SphereSobolev.ballHarmonicLiftL` and solves
the full $s = 0$ unit-ball Dirichlet--Poisson problem (`PaperLib.SphereSobolev.ballDirichletZeroL`,
`PaperLib.SphereSobolev.ball_dirichlet_h1_solve`,
`PaperLib.SphereSobolev.ball_dirichlet_h1_estimate`).

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff ENNReal Gradient InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 3: $H^{1/2}(S^d) \to W^{1,2}(B_d)$ Harmonic Lift -/

section HarmonicLift

theorem ballHarmonicMode_energy_le_two_mul_sqrt_sphereWeight {d : ℕ} (hd : 1 ≤ d)
    (idx : SphereHarmonicIdx d) :
    (2 * (idx.1 : ℝ) + d + 1)⁻¹ + idx.1 ≤ 2 * (sphereWeight d idx) ^ (1 / 2 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← Real.sqrt_eq_rpow]
  rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
  · have hinv : (2 * ((0 : ℕ) : ℝ) + d + 1)⁻¹ ≤ 2 :=
      (inv_anti₀ zero_lt_one (by linarith)).trans (by norm_num)
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (sphereWeight d idx) :=
      Real.le_sqrt_of_sq_le (by linarith [one_le_sphereWeight d idx])
    rw [h0]; simp only [Nat.cast_zero, add_zero]; linarith
  · have hl' : (1 : ℝ) ≤ idx.1 := by exact_mod_cast hpos
    have hinv : (2 * (idx.1 : ℝ) + d + 1)⁻¹ ≤ idx.1 :=
      (inv_anti₀ zero_lt_one (by linarith)).trans (by linarith)
    have hsq : (idx.1 : ℝ) ^ 2 ≤ sphereWeight d idx := by
      rw [sphereWeight_def, sphereEigenvalue_def]; nlinarith
    have hle : (idx.1 : ℝ) ≤ Real.sqrt (sphereWeight d idx) := Real.le_sqrt_of_sq_le hsq
    linarith

private def ballHarmonicUnit (d : ℕ) (idx : SphereHarmonicIdx d) : ComplexBallW12 d :=
  (((‖ballHarmonicMode d idx‖ : ℝ)⁻¹ : ℂ)) • ballHarmonicMode d idx

private lemma norm_ballHarmonicUnit (d : ℕ) (idx : SphereHarmonicIdx d) :
    ‖ballHarmonicUnit d idx‖ = 1 := by
  rw [ballHarmonicUnit, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ballHarmonicMode_ne_zero d idx))]

private def ballHarmonicSpanIso (d : ℕ) (idx : SphereHarmonicIdx d) :
    ℂ →ₗᵢ[ℂ] ComplexBallW12 d where
  toFun c := c • ballHarmonicUnit d idx
  map_add' c₁ c₂ := add_smul c₁ c₂ _
  map_smul' c₁ c₂ := by simp [mul_smul]
  norm_map' c := by
    change ‖c • ballHarmonicUnit d idx‖ = ‖c‖
    rw [norm_smul, norm_ballHarmonicUnit, mul_one]

private lemma orthogonalFamily_ballHarmonicSpanIso (d : ℕ) :
    OrthogonalFamily ℂ (fun _ : SphereHarmonicIdx d ↦ ℂ) (ballHarmonicSpanIso d) := by
  intro i j hij c₁ c₂
  change ⟪c₁ • ballHarmonicUnit d i, c₂ • ballHarmonicUnit d j⟫_ℂ = 0
  simp only [ballHarmonicUnit, smul_smul, inner_smul_left, inner_smul_right,
    inner_ballHarmonicMode d i j, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), mul_zero]

private lemma memℓp_ballHarmonicLift {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    Memℓp (fun idx ↦ (‖ballHarmonicMode d idx‖ : ℂ) * ξ.coeff idx) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), mul_pow, norm_sq_ballHarmonicMode]
  refine Summable.of_nonneg_of_le (fun idx ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (fun idx ↦ ?_) (ξ.mem.mul_left 2)
  exact (mul_le_mul_of_nonneg_right
    (ballHarmonicMode_energy_le_two_mul_sqrt_sphereWeight hd idx) (sq_nonneg _)).trans_eq (by ring)

private def ballHarmonicLiftWeightFun {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 :=
  ⟨fun idx ↦ (‖ballHarmonicMode d idx‖ : ℂ) * ξ.coeff idx, memℓp_ballHarmonicLift hd ξ⟩

private lemma ballHarmonicLiftWeightFun_apply {d : ℕ} (hd : 1 ≤ d)
    (ξ : SphereHs d (1 / 2 : ℝ)) (idx : SphereHarmonicIdx d) :
    ballHarmonicLiftWeightFun hd ξ idx = (‖ballHarmonicMode d idx‖ : ℂ) * ξ.coeff idx := rfl

private lemma norm_sq_lp_ballHarmonicLift {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    ‖ballHarmonicLiftWeightFun hd ξ‖ ^ 2 =
      ∑' idx, ((2 * (idx.1 : ℝ) + d + 1)⁻¹ + idx.1) * ‖ξ.coeff idx‖ ^ 2 := by
  have h1 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (ballHarmonicLiftWeightFun hd ξ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [h1, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine tsum_congr fun idx ↦ ?_
  rw [ballHarmonicLiftWeightFun_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), mul_pow, norm_sq_ballHarmonicMode]

private lemma ballHarmonicLiftWeightFun_add {d : ℕ} (hd : 1 ≤ d)
    (ξ₁ ξ₂ : SphereHs d (1 / 2 : ℝ)) :
    ballHarmonicLiftWeightFun hd (ξ₁ + ξ₂) =
      ballHarmonicLiftWeightFun hd ξ₁ + ballHarmonicLiftWeightFun hd ξ₂ := by
  ext idx
  rw [lp.coeFn_add, Pi.add_apply, ballHarmonicLiftWeightFun_apply,
    ballHarmonicLiftWeightFun_apply, ballHarmonicLiftWeightFun_apply, SphereHs.coeff_add]
  exact mul_add _ _ _

private lemma ballHarmonicLiftWeightFun_smul {d : ℕ} (hd : 1 ≤ d) (c : ℂ)
    (ξ : SphereHs d (1 / 2 : ℝ)) :
    ballHarmonicLiftWeightFun hd (c • ξ) = c • ballHarmonicLiftWeightFun hd ξ := by
  ext idx
  rw [lp.coeFn_smul, Pi.smul_apply, ballHarmonicLiftWeightFun_apply,
    ballHarmonicLiftWeightFun_apply, SphereHs.coeff_smul, smul_eq_mul]
  ring

private lemma ballHarmonicLiftWeightFun_bound {d : ℕ} (hd : 1 ≤ d)
    (ξ : SphereHs d (1 / 2 : ℝ)) :
    ‖ballHarmonicLiftWeightFun hd ξ‖ ≤ Real.sqrt 2 * ‖ξ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    norm_sq_lp_ballHarmonicLift hd ξ, SphereHs.norm_sq_eq_tsum, ← tsum_mul_left]
  have hsumm : Summable fun idx ↦
      ((2 * (idx.1 : ℝ) + d + 1)⁻¹ + idx.1) * ‖ξ.coeff idx‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun idx ↦ mul_nonneg (by positivity) (sq_nonneg _))
      (fun idx ↦ (mul_le_mul_of_nonneg_right
        (ballHarmonicMode_energy_le_two_mul_sqrt_sphereWeight hd idx)
        (sq_nonneg _)).trans_eq (by ring)) (ξ.mem.mul_left 2)
  exact hsumm.tsum_le_tsum (fun idx ↦ (mul_le_mul_of_nonneg_right
    (ballHarmonicMode_energy_le_two_mul_sqrt_sphereWeight hd idx)
    (sq_nonneg _)).trans_eq (by ring)) (ξ.mem.mul_left 2)

private def ballHarmonicLiftWeightL (d : ℕ) (hd : 1 ≤ d) :
    SphereHs d (1 / 2 : ℝ) →L[ℂ] lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 where
  toFun := ballHarmonicLiftWeightFun hd
  map_add' := ballHarmonicLiftWeightFun_add hd
  map_smul' := ballHarmonicLiftWeightFun_smul hd
  cont := continuous_of_linear_of_bound
    (ballHarmonicLiftWeightFun_add hd)
    (ballHarmonicLiftWeightFun_smul hd)
    (ballHarmonicLiftWeightFun_bound hd)

/-- Continuous `ℂ`-linear harmonic lift `H^{1/2}(S^d; \mathbb{C}) →L[ℂ] W^{1,2}(B_d; \mathbb{C})`
for `1 ≤ d`, mapping a boundary datum `ξ` to the orthogonal sum
`∑' idx, ξ.coeff idx • ballHarmonicMode d idx`. -/
def ballHarmonicLiftL (d : ℕ) (hd : 1 ≤ d) :
    SphereHs d (1 / 2 : ℝ) →L[ℂ] ComplexBallW12 d :=
  (orthogonalFamily_ballHarmonicSpanIso d).linearIsometry.toContinuousLinearMap.comp
    (ballHarmonicLiftWeightL d hd)

theorem ballHarmonicLiftL_hasSum {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    HasSum (fun idx ↦ ξ.coeff idx • ballHarmonicMode d idx) (ballHarmonicLiftL d hd ξ) := by
  have h := (orthogonalFamily_ballHarmonicSpanIso d).hasSum_linearIsometry
    (ballHarmonicLiftWeightL d hd ξ)
  refine h.congr_fun fun idx ↦ Eq.symm ?_
  change (((‖ballHarmonicMode d idx‖ : ℂ) * ξ.coeff idx)) •
      ((((‖ballHarmonicMode d idx‖ : ℝ)⁻¹ : ℂ)) • ballHarmonicMode d idx) =
    ξ.coeff idx • ballHarmonicMode d idx
  rw [smul_smul, mul_assoc, mul_comm (ξ.coeff idx), ← mul_assoc,
    mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ballHarmonicMode_ne_zero d idx))),
    one_mul]

theorem ballHarmonicLiftL_def {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    ballHarmonicLiftL d hd ξ = ∑' idx, ξ.coeff idx • ballHarmonicMode d idx :=
  (ballHarmonicLiftL_hasSum hd ξ).tsum_eq.symm

theorem norm_sq_ballHarmonicLiftL {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    ‖ballHarmonicLiftL d hd ξ‖ ^ 2 =
      ∑' idx, ((2 * (idx.1 : ℝ) + d + 1)⁻¹ + idx.1) * ‖ξ.coeff idx‖ ^ 2 := by
  rw [show ‖ballHarmonicLiftL d hd ξ‖ = ‖ballHarmonicLiftWeightL d hd ξ‖ from
    (orthogonalFamily_ballHarmonicSpanIso d).linearIsometry.norm_map _]
  exact norm_sq_lp_ballHarmonicLift hd ξ

theorem norm_ballHarmonicLiftL_le {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    ‖ballHarmonicLiftL d hd ξ‖ ≤ Real.sqrt 2 * ‖ξ‖ := by
  rw [show ‖ballHarmonicLiftL d hd ξ‖ = ‖ballHarmonicLiftWeightL d hd ξ‖ from
    (orthogonalFamily_ballHarmonicSpanIso d).linearIsometry.norm_map _]
  exact ballHarmonicLiftWeightFun_bound hd ξ

theorem opNorm_ballHarmonicLiftL_le {d : ℕ} (hd : 1 ≤ d) :
    ‖ballHarmonicLiftL d hd‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) (norm_ballHarmonicLiftL_le hd)

/-- Every harmonic lift `ballHarmonicLiftL d hd ξ` is weakly harmonic in `B_d`. -/
theorem ballHarmonicLiftL_weakHarmonic {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ))
    (v₀ : ComplexBallW120 d) :
    complexBallBilinearGrad (ballHarmonicLiftL d hd ξ) (complexBallW120InclL d v₀) = 0 := by
  let L : ComplexBallW12 d →L[ℂ] ℂ :=
    (innerSL ℂ (complexBallGradL d (complexBallW12Conj (complexBallW120InclL d v₀)))).comp
      (complexBallGradL d)
  have hL : ∀ w : ComplexBallW12 d,
      complexBallBilinearGrad w (complexBallW120InclL d v₀) = L w := fun w ↦
    (complexBallBilinearGrad_comm w (complexBallW120InclL d v₀)).trans
      (complexBallBilinearGrad_def (complexBallW120InclL d v₀) w)
  have hsum := (ballHarmonicLiftL_hasSum hd ξ).map L L.continuous
  have hzero : (⇑L ∘ fun idx ↦ ξ.coeff idx • ballHarmonicMode d idx) = 0 := by
    ext idx
    dsimp only [Function.comp_apply, Pi.zero_apply]
    rw [← hL, complexBallBilinearGrad_smul_left, complexBallBilinearGrad_ballHarmonicMode_w120,
      mul_zero]
  rw [hzero] at hsum
  exact (hL (ballHarmonicLiftL d hd ξ)).trans (hsum.unique hasSum_zero)

/-- The $L^2(S^d)$ boundary trace of `ballHarmonicLiftL d hd ξ` equals `ξ` embedded into
`SphereHs d 0`. -/
@[simp]
theorem complexBallTraceL2_ballHarmonicLiftL {d : ℕ} (hd : 1 ≤ d) (ξ : SphereHs d (1 / 2 : ℝ)) :
    complexBallTraceL2 d hd (ballHarmonicLiftL d hd ξ) = SphereHs.inclCLM d (by norm_num) ξ := by
  have hsum : HasSum (fun idx ↦ ξ.coeff idx • complexBallTraceL2 d hd (ballHarmonicMode d idx))
      (complexBallTraceL2 d hd (ballHarmonicLiftL d hd ξ)) :=
    ((ballHarmonicLiftL_hasSum hd ξ).map (complexBallTraceL2 d hd)
      (complexBallTraceL2 d hd).continuous).congr_fun fun idx ↦ by
        dsimp only [Function.comp_apply]
        exact (map_smul (complexBallTraceL2 d hd) (ξ.coeff idx) (ballHarmonicMode d idx)).symm
  have hsum_rhs : HasSum (fun idx ↦ ξ.coeff idx • SphereHs.basisVec d 0 idx)
      (SphereHs.inclCLM d (by norm_num) ξ) := by
    refine ((SphereHs.hilbertBasis d 0).hasSum_repr
      (SphereHs.inclCLM d (by norm_num) ξ)).congr_fun fun idx ↦ ?_
    have hcoeff : (SphereHs.hilbertBasis d 0).repr (SphereHs.inclCLM d (by norm_num) ξ) idx =
        ξ.coeff idx := by
      rw [HilbertBasis.repr_apply_apply, sphereHs_hilbertBasis_zero_eq_basisVec,
        SphereHs.inner_eq_tsum]
      have hterm : (fun j ↦ (((sphereWeight d j) ^ (0 : ℝ) : ℝ) : ℂ) *
          star ((SphereHs.basisVec d 0 idx).coeff j) *
          (SphereHs.inclCLM d (by norm_num : (0 : ℝ) ≤ 1 / 2) ξ).coeff j) =
          Pi.single idx (ξ.coeff idx) := by
        ext j
        rw [SphereHs.coeff_basisVec,
          SphereHs.coeff_inclCLM_apply d (by norm_num : (0 : ℝ) ≤ 1 / 2) ξ j, Pi.single_apply]
        split_ifs with h
        · subst h; simp
        · simp
      rw [hterm, tsum_pi_single]
    rw [hcoeff, sphereHs_hilbertBasis_zero_eq_basisVec]
  have hfun : (fun idx ↦ ξ.coeff idx • complexBallTraceL2 d hd (ballHarmonicMode d idx)) =
      fun idx ↦ ξ.coeff idx • SphereHs.basisVec d 0 idx := by
    ext idx; rw [complexBallTraceL2_ballHarmonicMode hd idx]
  rw [hfun] at hsum
  exact hsum.unique hsum_rhs

@[simp]
theorem ballHarmonicLiftL_basisVec {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicIdx d) :
    ballHarmonicLiftL d hd (SphereHs.basisVec d (1 / 2 : ℝ) idx) = ballHarmonicMode d idx := by
  have hsum := ballHarmonicLiftL_hasSum hd (SphereHs.basisVec d (1 / 2 : ℝ) idx)
  have hterm : (fun j ↦ (SphereHs.basisVec d (1 / 2 : ℝ) idx).coeff j •
      ballHarmonicMode d j) = Pi.single idx (ballHarmonicMode d idx) := by
    classical
    funext j
    rw [SphereHs.coeff_basisVec, Pi.single_apply]
    split_ifs with h
    · subst h; simp only [one_smul]
    · simp only [zero_smul]
  rw [hterm] at hsum
  exact (hsum.unique (hasSum_single idx (fun j hj ↦ Pi.single_eq_of_ne hj _))).trans
    (Pi.single_eq_same idx _)

end HarmonicLift

/-! ### Section 4: Full $s = 0$ Ball Dirichlet--Poisson Solver and Estimate -/

section DirichletSolver

private def ballGradIncl (d : ℕ) : ComplexBallW120 d →L[ℂ] BallGradL2Complex d :=
  (complexBallGradL d).comp (complexBallW120InclL d)

private def ballGradForm (d : ℕ) : ComplexBallW120 d →L⋆[ℂ] ComplexBallW120 d →L[ℂ] ℂ :=
  (ContinuousLinearMap.toSesqForm (ballGradIncl d)).comp (ballGradIncl d)

private lemma ballGradForm_apply (d : ℕ) (u v : ComplexBallW120 d) :
    ballGradForm d u v =
      complexBallBilinearGrad (complexBallW120InclL d (complexBallW120Conj u))
        (complexBallW120InclL d v) := by
  have h1 : ballGradForm d u v =
      ⟪complexBallGradL d (complexBallW120InclL d u),
        complexBallGradL d (complexBallW120InclL d v)⟫_ℂ := rfl
  have h2 := (complexBallBilinearGrad_conj_left
    (complexBallW120InclL d u) (complexBallW120InclL d v)).symm
  have h3 := congrArg (fun w ↦ complexBallBilinearGrad w (complexBallW120InclL d v))
    (complexBallW12Conj_incl d u)
  exact h1.trans (h2.trans h3)

private lemma ballGradForm_coer_const (d : ℕ) (v : ComplexBallW120 d) :
    (1 / 5 : ℝ) * ‖v‖ ^ 2 ≤ RCLike.re (ballGradForm d v v) := by
  have h1 : RCLike.re (ballGradForm d v v) =
      ‖complexBallGradL d (complexBallW120InclL d v)‖ ^ 2 :=
    inner_self_eq_norm_sq (ballGradIncl d v)
  have h2 := norm_sq_complexBallW120_le_poincare v
  linarith

private lemma ballGradForm_isSesqCoercive (d : ℕ) : (ballGradForm d).IsSesqCoercive :=
  ⟨1 / 5, by norm_num, ballGradForm_coer_const d⟩

private lemma norm_complexBallW120Conj (d : ℕ) (w : ComplexBallW120 d) :
    ‖complexBallW120Conj w‖ = ‖w‖ := by
  rw [← norm_complexBallW120InclL d (complexBallW120Conj w), ← complexBallW12Conj_incl d w,
    complexBallW12Conj.norm_map, norm_complexBallW120InclL d w]

private lemma eq_zero_of_forall_complexBallBilinearGrad_eq_zero (d : ℕ) {w : ComplexBallW120 d}
    (hw : ∀ v₀ : ComplexBallW120 d,
      complexBallBilinearGrad (complexBallW120InclL d w) (complexBallW120InclL d v₀) = 0) :
    w = 0 := by
  have hform : ballGradForm d (complexBallW120Conj w) (complexBallW120Conj w) = 0 := by
    have ha := ballGradForm_apply d (complexBallW120Conj w) (complexBallW120Conj w)
    have hb := congrArg
      (fun z ↦ complexBallBilinearGrad (complexBallW120InclL d z)
        (complexBallW120InclL d (complexBallW120Conj w)))
      (complexBallW120Conj_conj w)
    exact ha.trans (hb.trans (hw (complexBallW120Conj w)))
  have hre0 :
      RCLike.re (ballGradForm d (complexBallW120Conj w) (complexBallW120Conj w)) = 0 :=
    (congrArg RCLike.re hform).trans (map_zero _)
  have hcoer := ballGradForm_coer_const d (complexBallW120Conj w)
  have hnm : ‖complexBallW120Conj w‖ = ‖w‖ := norm_complexBallW120Conj d w
  have hw2' : (1 / 5 : ℝ) * ‖complexBallW120Conj w‖ ^ 2 ≤ 0 := hcoer.trans_eq hre0
  rw [hnm] at hw2'
  have hsq0 : ‖w‖ ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (hw2'.trans_eq (mul_zero (1 / 5 : ℝ)).symm) (by norm_num)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg ‖w‖)))

/-- Continuous `ℂ`-linear homogeneous Dirichlet--Poisson solver
`H^{-1}(B_d; \mathbb{C}) →L[ℂ] W^{1,2}_0(B_d; \mathbb{C})` sending `F` to the unique
`u ∈ W^{1,2}_0` satisfying `B(u, v₀) = -F(v₀)` for all `v₀ ∈ W^{1,2}_0(B_d; \mathbb{C})`. -/
def ballDirichletZeroL (d : ℕ) : ComplexBallHMinusOne d →L[ℂ] ComplexBallW120 d :=
  ((complexBallW120Conj (d := d)).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ballGradForm_isSesqCoercive d).solutionOfFunctional.comp
      (-ContinuousLinearMap.id ℂ (ComplexBallHMinusOne d)))

private lemma ballDirichletZeroL_eq (d : ℕ) (F : ComplexBallHMinusOne d) :
    ballDirichletZeroL d F =
      complexBallW120Conj ((ballGradForm_isSesqCoercive d).solutionOfFunctional (-F)) :=
  rfl

theorem ballDirichletZeroL_spec (d : ℕ) (F : ComplexBallHMinusOne d) (v₀ : ComplexBallW120 d) :
    complexBallBilinearGrad (complexBallW120InclL d (ballDirichletZeroL d F))
      (complexBallW120InclL d v₀) = -F v₀ := by
  have hdef := congrArg
    (fun w ↦ complexBallBilinearGrad (complexBallW120InclL d w) (complexBallW120InclL d v₀))
    (ballDirichletZeroL_eq d F)
  have happ := (ballGradForm_apply d
    ((ballGradForm_isSesqCoercive d).solutionOfFunctional (-F)) v₀).symm
  have hsol := (ballGradForm_isSesqCoercive d).apply_solutionOfFunctional_eq (-F) v₀
  exact hdef.trans (happ.trans hsol)

theorem ballDirichletZeroL_unique (d : ℕ) {F : ComplexBallHMinusOne d} {u : ComplexBallW120 d}
    (hu : ∀ v₀ : ComplexBallW120 d,
      complexBallBilinearGrad (complexBallW120InclL d u) (complexBallW120InclL d v₀) = -F v₀) :
    u = ballDirichletZeroL d F := by
  have hconj : complexBallW120Conj u =
      (ballGradForm_isSesqCoercive d).solutionOfFunctional (-F) := by
    refine (ballGradForm_isSesqCoercive d).eq_solutionOfFunctional fun v₀ ↦ ?_
    have happ := ballGradForm_apply d (complexBallW120Conj u) v₀
    have hw := congrArg
      (fun z ↦ complexBallBilinearGrad (complexBallW120InclL d z) (complexBallW120InclL d v₀))
      (complexBallW120Conj_conj u)
    exact happ.trans (hw.trans (hu v₀))
  have hu' := (complexBallW120Conj_conj u).symm.trans (congrArg complexBallW120Conj hconj)
  exact hu'.trans (ballDirichletZeroL_eq d F).symm

theorem norm_ballDirichletZeroL_le_five (d : ℕ) (F : ComplexBallHMinusOne d) :
    ‖ballDirichletZeroL d F‖ ≤ 5 * ‖F‖ := by
  have hnm : ‖ballDirichletZeroL d F‖ =
      ‖(ballGradForm_isSesqCoercive d).solutionOfFunctional (-F)‖ :=
    (congrArg norm (ballDirichletZeroL_eq d F)).trans (norm_complexBallW120Conj d _)
  have hle := (ballGradForm_isSesqCoercive d).norm_solutionOfFunctional_apply_le
    (by norm_num : (0 : ℝ) < 1 / 5) (ballGradForm_coer_const d) (-F)
  have hnorm : ‖-F‖ / (1 / 5 : ℝ) = 5 * ‖F‖ := by
    rw [norm_neg, one_div, div_inv_eq_mul, mul_comm]
  exact hnm.trans_le (hle.trans_eq hnorm)

theorem norm_ballDirichletZeroL_le (d : ℕ) :
    ∃ C_B > (0 : ℝ), ∀ F : ComplexBallHMinusOne d, ‖ballDirichletZeroL d F‖ ≤ C_B * ‖F‖ :=
  ⟨5, by norm_num, norm_ballDirichletZeroL_le_five d⟩

/-- Explicit solution `Φ + V` of the inhomogeneous $s = 0$ ball Dirichlet--Poisson problem
`-Δw = F` in $B_d$, `γw = ξ` on $S^d$. -/
def ballDirichletH1Sol (d : ℕ) (hd : 1 ≤ d) (F : ComplexBallHMinusOne d)
    (ξ : SphereHs d (1 / 2 : ℝ)) : ComplexBallW12 d :=
  ballHarmonicLiftL d hd ξ + complexBallW120InclL d (ballDirichletZeroL d F)

theorem ballDirichletH1Sol_def (d : ℕ) (hd : 1 ≤ d) (F : ComplexBallHMinusOne d)
    (ξ : SphereHs d (1 / 2 : ℝ)) :
    ballDirichletH1Sol d hd F ξ =
      ballHarmonicLiftL d hd ξ + complexBallW120InclL d (ballDirichletZeroL d F) := by
  unfold ballDirichletH1Sol; rfl

theorem ballDirichletH1Sol_weakEq {d : ℕ} (hd : 1 ≤ d) (F : ComplexBallHMinusOne d)
    (ξ : SphereHs d (1 / 2 : ℝ)) (v₀ : ComplexBallW120 d) :
    complexBallBilinearGrad (ballDirichletH1Sol d hd F ξ)
      (complexBallW120InclL d v₀) = -F v₀ := by
  have h0 := congrArg (fun w ↦ complexBallBilinearGrad w (complexBallW120InclL d v₀))
    (ballDirichletH1Sol_def d hd F ξ)
  exact h0.trans <| (complexBallBilinearGrad_add_left _ _ _).trans <|
    (congrArg₂ (· + ·) (ballHarmonicLiftL_weakHarmonic hd ξ v₀)
      (ballDirichletZeroL_spec d F v₀)).trans (zero_add (-F v₀))

@[simp]
theorem complexBallTraceL2_ballDirichletH1Sol {d : ℕ} (hd : 1 ≤ d) (F : ComplexBallHMinusOne d)
    (ξ : SphereHs d (1 / 2 : ℝ)) :
    complexBallTraceL2 d hd (ballDirichletH1Sol d hd F ξ) =
      SphereHs.inclCLM d (by norm_num) ξ := by
  have hker : complexBallTraceL2 d hd (complexBallW120InclL d (ballDirichletZeroL d F)) = 0 := by
    have hmem : complexBallW120InclL d (ballDirichletZeroL d F) ∈
        LinearMap.range (complexBallW120InclL d).toLinearMap := ⟨ballDirichletZeroL d F, rfl⟩
    have hker_iff := congrArg (complexBallW120InclL d (ballDirichletZeroL d F) ∈ ·)
      (ker_complexBallTraceL2 d hd)
    exact LinearMap.mem_ker.mp (hker_iff.mpr hmem)
  have h0 := congrArg (complexBallTraceL2 d hd) (ballDirichletH1Sol_def d hd F ξ)
  exact h0.trans <| ((complexBallTraceL2 d hd).map_add _ _).trans <|
    (congrArg₂ (· + ·) (complexBallTraceL2_ballHarmonicLiftL hd ξ) hker).trans (add_zero _)

theorem norm_ballDirichletH1Sol_le {d : ℕ} (hd : 1 ≤ d) (F : ComplexBallHMinusOne d)
    (ξ : SphereHs d (1 / 2 : ℝ)) :
    ‖ballDirichletH1Sol d hd F ξ‖ ≤ Real.sqrt 2 * ‖ξ‖ + 5 * ‖F‖ := by
  have h0 := congrArg norm (ballDirichletH1Sol_def d hd F ξ)
  calc ‖ballDirichletH1Sol d hd F ξ‖
      = ‖ballHarmonicLiftL d hd ξ + complexBallW120InclL d (ballDirichletZeroL d F)‖ := h0
    _ ≤ ‖ballHarmonicLiftL d hd ξ‖ + ‖complexBallW120InclL d (ballDirichletZeroL d F)‖ :=
        norm_add_le _ _
    _ = ‖ballHarmonicLiftL d hd ξ‖ + ‖ballDirichletZeroL d F‖ :=
        congrArg (‖ballHarmonicLiftL d hd ξ‖ + ·) (norm_complexBallW120InclL d _)
    _ ≤ Real.sqrt 2 * ‖ξ‖ + 5 * ‖F‖ :=
        add_le_add (norm_ballHarmonicLiftL_le hd ξ) (norm_ballDirichletZeroL_le_five d F)

/-- Uniqueness of the `ComplexBallW12 d` solution to the $s = 0$ unit-ball
Dirichlet--Poisson problem (`Δw = -F` in `H⁻¹` with boundary trace `γw = ξ`). -/
theorem ballDirichletH1Sol_unique {d : ℕ} (hd : 1 ≤ d) {F : ComplexBallHMinusOne d}
    {ξ : SphereHs d (1 / 2 : ℝ)} {w : ComplexBallW12 d}
    (hw_pde : ∀ v₀ : ComplexBallW120 d,
      complexBallBilinearGrad w (complexBallW120InclL d v₀) = -F v₀)
    (hw_tr : complexBallTraceL2 d hd w = SphereHs.inclCLM d (by norm_num) ξ) :
    w = ballDirichletH1Sol d hd F ξ := by
  have htr0 : complexBallTraceL2 d hd (w - ballDirichletH1Sol d hd F ξ) = 0 :=
    ((complexBallTraceL2 d hd).map_sub w _).trans
      ((congrArg₂ (· - ·) hw_tr (complexBallTraceL2_ballDirichletH1Sol hd F ξ)).trans
        (sub_self _))
  have hker_iff := congrArg (w - ballDirichletH1Sol d hd F ξ ∈ ·) (ker_complexBallTraceL2 d hd)
  obtain ⟨u, hu⟩ := hker_iff.mp (LinearMap.mem_ker.mpr htr0)
  have hu0 : u = 0 := eq_zero_of_forall_complexBallBilinearGrad_eq_zero d fun v₀ ↦ by
    have hb := congrArg (fun z ↦ complexBallBilinearGrad z (complexBallW120InclL d v₀)) hu
    exact hb.trans <| (complexBallBilinearGrad_sub_left _ _ _).trans <|
      (congrArg₂ (· - ·) (hw_pde v₀) (ballDirichletH1Sol_weakEq hd F ξ v₀)).trans
        (sub_self (-F v₀))
  have hw_sub : w - ballDirichletH1Sol d hd F ξ = 0 :=
    hu.symm.trans ((congrArg (complexBallW120InclL d) hu0).trans (map_zero _))
  exact sub_eq_zero.mp hw_sub

/-- Existence and uniqueness for the full $s = 0$ unit-ball Dirichlet--Poisson problem
`Δw = -F` in $H^{-1}(B_d; \mathbb{C})$ with boundary trace `γw = ξ` in
$H^{1/2}(S^d; \mathbb{C})$. -/
theorem ball_dirichlet_h1_solve (d : ℕ) (hd : 1 ≤ d) (F : ComplexBallHMinusOne d)
    (ξ : SphereHs d (1 / 2 : ℝ)) :
    ∃! w : ComplexBallW12 d,
      (∀ v₀ : ComplexBallW120 d, complexBallBilinearGrad w (complexBallW120InclL d v₀) = -F v₀) ∧
      complexBallTraceL2 d hd w = SphereHs.inclCLM d (by norm_num) ξ :=
  ⟨ballDirichletH1Sol d hd F ξ,
    ⟨ballDirichletH1Sol_weakEq hd F ξ, complexBallTraceL2_ballDirichletH1Sol hd F ξ⟩,
    fun _ ⟨h1, h2⟩ ↦ ballDirichletH1Sol_unique hd h1 h2⟩

/-- Explicit constant-`5` bound for `ballDirichletH1Sol`:
`‖ballDirichletH1Sol d hd F ξ‖ ≤ 5 * (‖F‖ + ‖ξ‖)`. -/
theorem norm_ballDirichletH1Sol_le_five {d : ℕ} (hd : 1 ≤ d) (F : ComplexBallHMinusOne d)
    (ξ : SphereHs d (1 / 2 : ℝ)) :
    ‖ballDirichletH1Sol d hd F ξ‖ ≤ 5 * (‖F‖ + ‖ξ‖) := by
  have hsqrt2_le : Real.sqrt 2 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : Real.sqrt 2 * ‖ξ‖ ≤ 5 * ‖ξ‖ := mul_le_mul_of_nonneg_right hsqrt2_le (norm_nonneg ξ)
  have h2 : Real.sqrt 2 * ‖ξ‖ + 5 * ‖F‖ ≤ 5 * (‖F‖ + ‖ξ‖) :=
    (add_le_add h1 (le_refl (5 * ‖F‖))).trans_eq
      ((add_comm (5 * ‖ξ‖) (5 * ‖F‖)).trans (mul_add 5 ‖F‖ ‖ξ‖).symm)
  exact (norm_ballDirichletH1Sol_le hd F ξ).trans h2

/-- **Full $s = 0$ unit-ball Dirichlet--Poisson regularity estimate**: there exists a uniform
constant `K₀ > 0` (explicitly `K₀ = 5`) such that for every `F ∈ H^{-1}(B_d; \mathbb{C})` and
`ξ ∈ H^{1/2}(S^d; \mathbb{C})`, there exists a unique `w ∈ W^{1,2}(B_d; \mathbb{C})` solving
`-Δw = F` weakly with boundary trace `γw = ξ` and norm estimate `‖w‖ ≤ K₀ (‖F‖ + ‖ξ‖)`. -/
theorem ball_dirichlet_h1_estimate (d : ℕ) (hd : 1 ≤ d) :
    ∃ K₀ > (0 : ℝ), ∀ (F : ComplexBallHMinusOne d) (ξ : SphereHs d (1 / 2 : ℝ)),
      ∃! w : ComplexBallW12 d,
        (∀ v₀ : ComplexBallW120 d,
          complexBallBilinearGrad w (complexBallW120InclL d v₀) = -F v₀) ∧
        complexBallTraceL2 d hd w = SphereHs.inclCLM d (by norm_num) ξ ∧
        ‖w‖ ≤ K₀ * (‖F‖ + ‖ξ‖) := by
  refine ⟨5, by norm_num, fun F ξ ↦ ?_⟩
  refine ⟨ballDirichletH1Sol d hd F ξ,
    ⟨ballDirichletH1Sol_weakEq hd F ξ, complexBallTraceL2_ballDirichletH1Sol hd F ξ,
      norm_ballDirichletH1Sol_le_five hd F ξ⟩, ?_⟩
  rintro w ⟨h1, h2, _⟩
  exact ballDirichletH1Sol_unique hd h1 h2

end DirichletSolver

end PaperLib.SphereSobolev

end

end
