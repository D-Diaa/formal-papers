module

public import PaperLib.Statistics.HighDimensional.GaussianDesignTail

import PaperLib.Statistics.HighDimensional.GaussianDesignShell
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large-Sample Gaussian Design RSC/RSM via Dyadic $\ell_1$-Shell Peeling

This module proves the large-sample (`d ≥ 2`, `N ≥ 6000`) Raskutti–Wainwright–Yu RSC/RSM
probability bound `ProbabilityTheory.stdGaussianMatrix_largeN_rsc_rsm` by applying a dyadic
$\ell_1$-shell union bound (`badL0 ∪ badU0 ∪ ⋃ k, badLK k ∪ ⋃ k, badUK k`) to the finite-shell
Gordon and Borell–TIS bounds in `GaussianDesignShell`, followed by unit-sphere scaling.

## Main declarations

* `ProbabilityTheory.stdGaussianMatrix_largeN_rsc_rsm`: large-sample (`2 ≤ d`, `6000 ≤ N`)
  Gaussian RSC/RSM bound with probability `> 1 - exp(-c₀ N)` under `stdGaussianMatrix N d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal

namespace ProbabilityTheory

section LargeNHelpers

private lemma largeN_quad_lower_bridge {y b : ℝ} (hlo : 11 / 15 - y ≤ b) :
    1 / 2 - 14 * y ^ 2 ≤ b ^ 2 := by
  by_cases hy : 11 / 15 - y ≤ 0
  · have h11 : (11 / 15 : ℝ) ≤ y := by linarith
    have h14 : 1 / 2 - 14 * y ^ 2 ≤ 0 := by nlinarith
    exact h14.trans (sq_nonneg b)
  · have h0 : 0 ≤ 11 / 15 - y := by linarith
    have hsq : (11 / 15 - y) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h0 hlo 2
    nlinarith [sq_nonneg (y - 11 / 225)]

private lemma largeN_quad_upper_bridge {y b : ℝ} (hb : 0 ≤ b) (hhi : b ≤ 5 / 4 + y) :
    b ^ 2 ≤ 2 + 6 * y ^ 2 := by
  have hsq : b ^ 2 ≤ (5 / 4 + y) ^ 2 := pow_le_pow_left₀ hb hhi 2
  nlinarith [sq_nonneg (y - 1 / 4)]

private lemma four_pow_ge_succ (k : ℕ) : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    calc (k : ℝ) + 1 + 1 ≤ (k : ℝ) + 4 := by linarith
      _ ≤ 4 * ((k : ℝ) + 1) := by linarith
      _ ≤ 4 * (4 : ℝ) ^ k := by gcongr
      _ = (4 : ℝ) ^ (k + 1) := by rw [pow_succ']

private lemma largeN_quad_of_unit_shell_bounds {N d : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {Cov : Matrix (Fin d) (Fin d) ℝ} (hCov : Cov.PosSemidef) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (G : Matrix (Fin N) (Fin d) ℝ)
    (hunit : ∀ v : EuclideanSpace ℝ (Fin d), ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1 →
      let y : ℝ := 30 * Real.sqrt (ζ * (Real.log d / N)) * PaperLib.Matrix.vecL1Norm v.ofLp
      let b : ℝ := (1 / Real.sqrt N) * ‖G.toEuclideanLin ((CFC.sqrt Cov).toEuclideanLin v)‖
      11 / 15 - y ≤ b ∧ 0 ≤ b ∧ b ≤ 5 / 4 + y) :
    (∀ u : Fin d → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
        gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
        PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u) ∧
    (∀ u : Fin d → ℝ, PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
        gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2) := by
  let S := CFC.sqrt Cov
  let ε₀ : ℝ := Real.sqrt (ζ * (Real.log d / N))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hstep (u : Fin d → ℝ) :
      (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
          gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
          PaperLib.Matrix.designNormSq (G * S) u ∧
      PaperLib.Matrix.designNormSq (G * S) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
          gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
    set u_lp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
    by_cases hs0 : ‖S.toEuclideanLin u_lp‖ = 0
    · have hquad0 : u ⬝ᵥ (Cov *ᵥ u) = 0 := by
        have hs0' : ‖(CFC.sqrt Cov).toEuclideanLin (WithLp.toLp 2 u)‖ = 0 := hs0
        rw [Matrix.dotProduct_mulVec_eq_norm_sq_sqrt hCov u, hs0', zero_pow (by norm_num)]
      have hSu0 : S.mulVec u = 0 := by
        have h0 : S.toEuclideanLin u_lp = 0 := norm_eq_zero.mp hs0
        ext i
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, u_lp] using
          congr_fun (congrArg WithLp.ofLp h0) i
      have hdesign0 : PaperLib.Matrix.designNormSq (G * S) u = 0 := by
        rw [PaperLib.Matrix.designNormSq_def]
        have hmv : (G * S).mulVec u = 0 := by rw [← Matrix.mulVec_mulVec, hSu0, Matrix.mulVec_zero]
        simp [hmv]
      have hpen_nn : 0 ≤ gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
          (PaperLib.Matrix.vecL1Norm u) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg gaussianRSCPenaltyConst_pos.le hζ)
          (div_nonneg hlog_nn hNpos.le)) (sq_nonneg _)
      rw [hquad0, hdesign0]
      constructor <;> linarith
    · have hs_pos : 0 < ‖S.toEuclideanLin u_lp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
      let s : ℝ := ‖S.toEuclideanLin u_lp‖
      let v : EuclideanSpace ℝ (Fin d) := s⁻¹ • u_lp
      have hv1 : ‖S.toEuclideanLin v‖ = 1 := by
        dsimp [v, s]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_mul_cancel₀ hs_pos.ne']
      obtain ⟨hlo, hb_nn, hhi⟩ := hunit v hv1
      have hy_sq : (30 * ε₀ * PaperLib.Matrix.vecL1Norm v.ofLp) ^ 2 =
          900 * (ζ * (Real.log d / N)) * (PaperLib.Matrix.vecL1Norm v.ofLp) ^ 2 := by
        have hnn : 0 ≤ ζ * (Real.log d / N) := mul_nonneg hζ (div_nonneg hlog_nn hNpos.le)
        calc (30 * Real.sqrt (ζ * (Real.log d / N)) * PaperLib.Matrix.vecL1Norm v.ofLp) ^ 2
            = 900 * (Real.sqrt (ζ * (Real.log d / N))) ^ 2 *
                (PaperLib.Matrix.vecL1Norm v.ofLp) ^ 2 := by
              ring
          _ = 900 * (ζ * (Real.log d / N)) * (PaperLib.Matrix.vecL1Norm v.ofLp) ^ 2 := by
              rw [Real.sq_sqrt hnn]
      have hb_sq : ((1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖) ^ 2 =
          PaperLib.Matrix.designNormSq (G * S) v.ofLp := by
        rw [mul_pow, one_div_pow, Real.sq_sqrt hNpos.le, PaperLib.Matrix.designNormSq_def,
          Fintype.card_fin]
        have hnorm_GS : ‖G.toEuclideanLin (S.toEuclideanLin v)‖ ^ 2 =
            ∑ i : Fin N, ((G * S).mulVec v.ofLp i) ^ 2 := by
          have heq : G.toEuclideanLin (S.toEuclideanLin v) =
              WithLp.toLp 2 ((G * S).mulVec v.ofLp) := by
            ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
          rw [heq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hnorm_GS]
      have hv_design : PaperLib.Matrix.designNormSq (G * S) v.ofLp =
        s⁻¹ ^ 2 * PaperLib.Matrix.designNormSq (G * S) u := by
        have hvof : v.ofLp = s⁻¹ • u := rfl
        rw [hvof, PaperLib.Matrix.designNormSq_def, PaperLib.Matrix.designNormSq_def,
          Fintype.card_fin]
        have hmv (i : Fin N) : ((G * S).mulVec (s⁻¹ • u) i) ^ 2 =
            s⁻¹ ^ 2 * ((G * S).mulVec u i) ^ 2 := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
        simp_rw [hmv, ← Finset.mul_sum]
        ring
      have hv_l1 : (PaperLib.Matrix.vecL1Norm v.ofLp) ^ 2 =
        s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
        have hvof : v.ofLp = s⁻¹ • u := rfl
        rw [hvof, PaperLib.Matrix.vecL1Norm_def, PaperLib.Matrix.vecL1Norm_def]
        have hterm (j : Fin d) : |(s⁻¹ • u) j| = s⁻¹ * |u j| := by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs_pos.le)]
        simp_rw [hterm, ← Finset.mul_sum, mul_pow]
      have hfac_nn : 0 ≤ ζ * (Real.log d / N) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) :=
        mul_nonneg (mul_nonneg hζ (div_nonneg hlog_nn hNpos.le))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hs_cancel : s ^ 2 * s⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow]
      have hcancel : s ^ 2 * (s⁻¹ ^ 2 * PaperLib.Matrix.designNormSq (G * S) u) =
        PaperLib.Matrix.designNormSq (G * S) u := by
        rw [← mul_assoc, hs_cancel, one_mul]
      have hquad_eq : s ^ 2 = u ⬝ᵥ (Cov *ᵥ u) :=
        (Matrix.dotProduct_mulVec_eq_norm_sq_sqrt hCov u).symm
      constructor
      · have hq := largeN_quad_lower_bridge hlo
        rw [hb_sq, hv_design, hy_sq, hv_l1] at hq
        have h12600 :
            14 * (900 * (ζ * (Real.log d / N)) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) ≤
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) := by
          rw [gaussianRSCPenaltyConst_def]
          calc 14 * (900 * (ζ * (Real.log d / N)) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2))
              = 12600 * (ζ * (Real.log d / N) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) := by
                ring
            _ ≤ 20000 * (ζ * (Real.log d / N) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hfac_nn
            _ = 20000 * ζ * (Real.log d / N) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) := by
              ring
        have hq' : (1 / 2 : ℝ) - gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
            (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) ≤
              s⁻¹ ^ 2 * PaperLib.Matrix.designNormSq (G * S) u := by
          linarith
        calc (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2
            = (1 / 2 : ℝ) * s ^ 2 - (s ^ 2 * s⁻¹ ^ 2) *
                (gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                  (PaperLib.Matrix.vecL1Norm u) ^ 2) := by rw [← hquad_eq, hs_cancel, one_mul]
          _ = s ^ 2 * ((1 / 2 : ℝ) - gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) := by ring
          _ ≤ s ^ 2 * (s⁻¹ ^ 2 * PaperLib.Matrix.designNormSq (G * S) u) :=
              mul_le_mul_of_nonneg_left hq' (sq_nonneg s)
          _ = PaperLib.Matrix.designNormSq (G * S) u := hcancel
      · have hq := largeN_quad_upper_bridge hb_nn hhi
        rw [hb_sq, hv_design, hy_sq, hv_l1] at hq
        have h5400 :
            6 * (900 * (ζ * (Real.log d / N)) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) ≤
            gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) := by
          rw [gaussianRSCPenaltyConst_def]
          calc 6 * (900 * (ζ * (Real.log d / N)) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2))
              = 5400 * (ζ * (Real.log d / N) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) := by
                ring
            _ ≤ 20000 * (ζ * (Real.log d / N) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hfac_nn
            _ = 20000 * ζ * (Real.log d / N) * (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) := by
              ring
        have hq' : s⁻¹ ^ 2 * PaperLib.Matrix.designNormSq (G * S) u ≤
            2 + gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
              (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2) := by linarith
        calc PaperLib.Matrix.designNormSq (G * S) u
            = s ^ 2 * (s⁻¹ ^ 2 * PaperLib.Matrix.designNormSq (G * S) u) := hcancel.symm
          _ ≤ s ^ 2 * (2 + gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                (s⁻¹ ^ 2 * (PaperLib.Matrix.vecL1Norm u) ^ 2)) :=
              mul_le_mul_of_nonneg_left hq' (sq_nonneg s)
          _ = 2 * s ^ 2 + (s ^ 2 * s⁻¹ ^ 2) *
                (gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                  (PaperLib.Matrix.vecL1Norm u) ^ 2) := by ring
          _ = 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
                gaussianRSCPenaltyConst * ζ * (Real.log d / N) *
                  (PaperLib.Matrix.vecL1Norm u) ^ 2 := by
              rw [hs_cancel, one_mul, ← hquad_eq]
  exact ⟨fun u ↦ (hstep u).1, fun u ↦ (hstep u).2⟩

end LargeNHelpers

section LargeNTheorem

/-- **Large-sample Gaussian RSC/RSM bound**: whenever `2 ≤ d` and `6000 ≤ N`, for every `d × d`
positive semidefinite covariance `Cov`, `(G * CFC.sqrt Cov)` satisfies the quadratic RSC/RSM
inequalities with penalty `c₁ ζ (log d / N)` and probability greater than `1 - exp(-c₀ N)` under
`stdGaussianMatrix N d`. -/
theorem stdGaussianMatrix_largeN_rsc_rsm {N d : ℕ} (hd : 2 ≤ d) (hN : 6000 ≤ N)
    (Cov : Matrix (Fin d) (Fin d) ℝ) (hCov : Cov.PosSemidef) :
    let ζ : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ Cov j j
    1 - Real.exp (-gaussianRSCExpRate * N) <
      (TauCeti.Probability.stdGaussianMatrix N d).real
        { G : Matrix (Fin N) (Fin d) ℝ |
          (∀ u : Fin d → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u) ∧
          (∀ u : Fin d →
            ℝ, PaperLib.Matrix.designNormSq (G * CFC.sqrt Cov) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2) }
                := by
  intro ζ
  have hne_d : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let S := CFC.sqrt Cov
  let good : Set (Matrix (Fin N) (Fin d) ℝ) :=
    { G | (∀ u : Fin d → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2 ≤
              PaperLib.Matrix.designNormSq (G * S) u) ∧
          (∀ u : Fin d → ℝ, PaperLib.Matrix.designNormSq (G * S) u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
              gaussianRSCPenaltyConst * ζ * (Real.log d / N) * (PaperLib.Matrix.vecL1Norm u) ^ 2) }
  have hgood_meas : MeasurableSet good := by
    have hmap := Matrix.measurableSet_rsc_rsm (M := Fin N) (J := Fin d) Cov
      (gaussianRSCPenaltyConst * ζ * (Real.log d / N))
    exact hmap.preimage (continuous_id.matrix_mul continuous_const).measurable
  have hζ_nn : 0 ≤ ζ :=
    (hCov.diag_nonneg (i := ⟨0, by omega⟩)).trans
      (Finset.le_sup' (fun j ↦ Cov j j) (Finset.mem_univ _))
  by_cases hζ0 : ζ = 0
  · have huniv : good = Set.univ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, good]
      have hquad0 (u : Fin d → ℝ) : u ⬝ᵥ (Cov *ᵥ u) = 0 := by
        have h1 := Matrix.dotProduct_mulVec_le_supDiag_mul_vecL1Norm_sq hCov u
        change u ⬝ᵥ (Cov *ᵥ u) ≤ ζ * (PaperLib.Matrix.vecL1Norm u) ^ 2 at h1
        rw [hζ0, zero_mul] at h1
        exact le_antisymm h1 (hCov.dotProduct_mulVec_nonneg u)
      have hdesign0 (u : Fin d → ℝ) : PaperLib.Matrix.designNormSq (G * S) u = 0 := by
        have hS0 (k j : Fin d) : S k j = 0 := by
          have hdiag_j : Cov j j = 0 := by
            have hle : Cov j j ≤ ζ := Finset.le_sup' (fun k' ↦ Cov k' k') (Finset.mem_univ j)
            rw [hζ0] at hle
            exact le_antisymm hle (hCov.diag_nonneg (i := j))
          have hcol0 : S.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) = 0 := by
            rw [← norm_eq_zero, ← sq_eq_zero_iff]
            have hsingle :
                EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := rfl
            rw [hsingle, ← Matrix.dotProduct_mulVec_eq_norm_sq_sqrt hCov]
            simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdiag_j
          have hk := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) hcol0
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            EuclideanSpace.single, Pi.single_apply] using hk
        have hGS0 : G * S = 0 := by ext i j; simp [Matrix.mul_apply, hS0]
        simp [hGS0, PaperLib.Matrix.zero_designNormSq]
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩ <;> simp [hquad0, hdesign0, hζ0]
    change 1 - Real.exp (-gaussianRSCExpRate * N) <
      (TauCeti.Probability.stdGaussianMatrix N d).real good
    rw [huniv, probReal_univ]
    linarith [Real.exp_pos (-gaussianRSCExpRate * N)]
  · have hζ_pos : 0 < ζ := lt_of_le_of_ne hζ_nn (Ne.symm hζ0)
    have hlog_pos : 0 < Real.log d := by
      have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log (by norm_num) h2d)
    let ε₀ : ℝ := Real.sqrt (ζ * (Real.log d / N))
    have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (mul_pos hζ_pos (div_pos hlog_pos hNpos))
    let r₀ : ℝ := 1 / (500 * ε₀)
    have hr₀_pos : 0 < r₀ := by positivity
    have hε₀r₀ : ε₀ * r₀ = 1 / 500 := by
      dsimp [r₀]; field_simp [hε₀_pos.ne']
    let rk : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * r₀
    have hrk_pos (k : ℕ) : 0 < rk k := by dsimp [rk]; positivity
    have hdiag : ∀ j : Fin d, Cov j j ≤ ζ :=
      fun j ↦ Finset.le_sup' (fun k ↦ Cov k k) (Finset.mem_univ j)
    let lo0 : ℝ := 11 / 15
    let hi0 : ℝ := 5 / 4
    let loK : ℕ → ℝ := fun k ↦ 11 / 15 - 30 * ε₀ * rk k
    let hiK : ℕ → ℝ := fun k ↦ 5 / 4 + 30 * ε₀ * rk k
    let badL0 : Set (Matrix (Fin N) (Fin d) ℝ) :=
      { G | ∃ v : EuclideanSpace ℝ (Fin d),
        ‖S.toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r₀ ∧
          (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ < lo0 }
    let badU0 : Set (Matrix (Fin N) (Fin d) ℝ) :=
      { G | ∃ v : EuclideanSpace ℝ (Fin d),
        ‖S.toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r₀ ∧
          hi0 < (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ }
    let badLK : ℕ → Set (Matrix (Fin N) (Fin d) ℝ) := fun k ↦
      { G | ∃ v : EuclideanSpace ℝ (Fin d),
        ‖S.toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ 2 * rk k ∧
          (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ < loK k }
    let badUK : ℕ → Set (Matrix (Fin N) (Fin d) ℝ) := fun k ↦
      { G | ∃ v : EuclideanSpace ℝ (Fin d),
        ‖S.toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ 2 * rk k ∧
          hiK k < (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ }
    let bad : Set (Matrix (Fin N) (Fin d) ℝ) :=
      badL0 ∪ badU0 ∪ (⋃ k : ℕ, badLK k) ∪ (⋃ k : ℕ, badUK k)
    have hcont_v (G : Matrix (Fin N) (Fin d) ℝ) : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ := by fun_prop
    have hbadL0_le : (TauCeti.Probability.stdGaussianMatrix N d) badL0 ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000)) := by
      refine stdGaussianMatrix_shell_measure_le_of_finite Cov r₀ _
        (fun G ↦ isOpen_lt (hcont_v G) continuous_const) _ fun I hI hsub ↦ ?_
      refine (stdGaussianMatrix_lower_shell_tail hd (by omega) hCov hζ_nn hr₀_pos.le hdiag
        (by norm_num : (0 : ℝ) < 1 / 18) ?_ I hI (fun v hv ↦ (hsub v hv).1)
        (fun v hv ↦ (hsub v hv).2)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      · dsimp [lo0]; linarith [hε₀r₀]
      · have h1620 : -(N : ℝ) * (1 / 18 : ℝ) ^ 2 / 5 = -(N : ℝ) / 1620 := by ring
        rw [h1620]; linarith
    have hbadU0_le : (TauCeti.Probability.stdGaussianMatrix N d) badU0 ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000)) := by
      refine stdGaussianMatrix_shell_measure_le_of_finite Cov r₀ _
        (fun G ↦ isOpen_lt continuous_const (hcont_v G)) _ fun I hI hsub ↦ ?_
      refine (stdGaussianMatrix_upper_shell_tail hd (by omega) hCov hζ_nn hr₀_pos.le hdiag
        (by norm_num : (0 : ℝ) < 1 / 18) ?_ I hI (fun v hv ↦ (hsub v hv).1)
        (fun v hv ↦ (hsub v hv).2)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      · dsimp [hi0]; linarith [hε₀r₀]
      · have h1620 : -(N : ℝ) * (1 / 18 : ℝ) ^ 2 / 5 = -(N : ℝ) / 1620 := by ring
        rw [h1620]; linarith
    have hδk_exp (k : ℕ) :
        Real.exp (-(N : ℝ) * ((1 + (2 : ℝ) ^ k) / 20) ^ 2 / 5) ≤
          Real.exp (-(N : ℝ) / 2000 - 3 * ((k : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have h4 : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := four_pow_ge_succ k
      have hN6000 : (6000 : ℝ) ≤ N := by exact_mod_cast hN
      have hpow4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hexp_ge : (N : ℝ) / 2000 + 3 * ((k : ℝ) + 1) ≤
          (N : ℝ) * ((1 + (2 : ℝ) ^ k) / 20) ^ 2 / 5 := by
        have h1 : 1 + (4 : ℝ) ^ k ≤ (1 + (2 : ℝ) ^ k) ^ 2 := by
          have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
          nlinarith [hpow4]
        have h2 : (N : ℝ) * ((1 + (4 : ℝ) ^ k) / 2000) ≤
            (N : ℝ) * ((1 + (2 : ℝ) ^ k) / 20) ^ 2 / 5 := by
          have : (1 + (4 : ℝ) ^ k) / 2000 ≤ ((1 + (2 : ℝ) ^ k) / 20) ^ 2 / 5 := by linarith
          exact (mul_le_mul_of_nonneg_left this hNpos.le).trans_eq (by ring)
        have h3 : (N : ℝ) / 2000 + 3 * ((k : ℝ) + 1) ≤
            (N : ℝ) * ((1 + (4 : ℝ) ^ k) / 2000) := by
          have hNk : 3 * ((k : ℝ) + 1) ≤ (N : ℝ) * ((4 : ℝ) ^ k / 2000) := by
            calc 3 * ((k : ℝ) + 1) ≤ 3 * (4 : ℝ) ^ k := by linarith
              _ = 6000 * ((4 : ℝ) ^ k / 2000) := by ring
              _ ≤ (N : ℝ) * ((4 : ℝ) ^ k / 2000) :=
                  mul_le_mul_of_nonneg_right hN6000 (by positivity)
          linarith [show (N : ℝ) * ((1 + (4 : ℝ) ^ k) / 2000) =
            (N : ℝ) / 2000 + (N : ℝ) * ((4 : ℝ) ^ k / 2000) by ring]
        exact h3.trans h2
      linarith
    have hbadLK_le (k : ℕ) : (TauCeti.Probability.stdGaussianMatrix N d) (badLK k) ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000 - 3 * ((k : ℝ) + 1))) := by
      refine stdGaussianMatrix_shell_measure_le_of_finite Cov (2 * rk k) _
        (fun G ↦ isOpen_lt (hcont_v G) continuous_const) _ fun I hI hsub ↦ ?_
      refine (stdGaussianMatrix_lower_shell_tail hd (by omega) hCov hζ_nn (by positivity) hdiag
        (by positivity : (0 : ℝ) < (1 + (2 : ℝ) ^ k) / 20) ?_ I hI (fun v hv ↦ (hsub v hv).1)
        (fun v hv ↦ (hsub v hv).2)).trans (ENNReal.ofReal_le_ofReal (hδk_exp k))
      have hεrk : Real.sqrt (ζ * (Real.log d / N)) * rk k = (2 : ℝ) ^ k / 500 := by
        change ε₀ * rk k = (2 : ℝ) ^ k / 500
        dsimp [rk]; rw [mul_left_comm, hε₀r₀]; ring
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      dsimp [loK]
      rw [show 2 * Real.sqrt (ζ * (Real.log d / N)) * (2 * rk k) =
          4 * (Real.sqrt (ζ * (Real.log d / N)) * rk k) by ring,
        show 30 * ε₀ * rk k = 30 * (ε₀ * rk k) by ring,
        show ε₀ * rk k = Real.sqrt (ζ * (Real.log d / N)) * rk k from rfl, hεrk]
      linarith
    have hbadUK_le (k : ℕ) : (TauCeti.Probability.stdGaussianMatrix N d) (badUK k) ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000 - 3 * ((k : ℝ) + 1))) := by
      refine stdGaussianMatrix_shell_measure_le_of_finite Cov (2 * rk k) _
        (fun G ↦ isOpen_lt continuous_const (hcont_v G)) _ fun I hI hsub ↦ ?_
      refine (stdGaussianMatrix_upper_shell_tail hd (by omega) hCov hζ_nn (by positivity) hdiag
        (by positivity : (0 : ℝ) < (1 + (2 : ℝ) ^ k) / 20) ?_ I hI (fun v hv ↦ (hsub v hv).1)
        (fun v hv ↦ (hsub v hv).2)).trans (ENNReal.ofReal_le_ofReal (hδk_exp k))
      have hεrk : Real.sqrt (ζ * (Real.log d / N)) * rk k = (2 : ℝ) ^ k / 500 := by
        change ε₀ * rk k = (2 : ℝ) ^ k / 500
        dsimp [rk]; rw [mul_left_comm, hε₀r₀]; ring
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      dsimp [hiK]
      rw [show 2 * Real.sqrt (ζ * (Real.log d / N)) * (2 * rk k) =
          4 * (Real.sqrt (ζ * (Real.log d / N)) * rk k) by ring,
        show 30 * ε₀ * rk k = 30 * (ε₀ * rk k) by ring,
        show ε₀ * rk k = Real.sqrt (ζ * (Real.log d / N)) * rk k from rfl, hεrk]
      linarith
    have htsum_bound : ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000 - 3 * ((k : ℝ) + 1))) ≤
        ENNReal.ofReal ((1 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000)) := by
      have hexp3 : Real.exp (-3 : ℝ) < 1 / 20 := by
        have he1 : (2.718 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
        have he3 : (20 : ℝ) < Real.exp 3 := by
          have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          have : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1.le 3
          linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
        rw [Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) he3
      have hterm_le (k : ℕ) :
          Real.exp (-(N : ℝ) / 2000 - 3 * ((k : ℝ) + 1)) ≤
            Real.exp (-(N : ℝ) / 2000) * (1 / 20 : ℝ) ^ (k + 1) := by
        have hid : Real.exp (-(N : ℝ) / 2000 - 3 * ((k : ℝ) + 1)) =
            Real.exp (-(N : ℝ) / 2000) * (Real.exp (-3)) ^ (k + 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        rw [hid]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le hexp3.le (k + 1)) (Real.exp_pos _).le
      have hsumm : Summable fun k : ℕ ↦ Real.exp (-(N : ℝ) / 2000) * (1 / 20 : ℝ) ^ (k + 1) :=
        ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 20 : ℝ) < 1)).comp_injective Nat.succ_injective).mul_left _
      have htsum_real :
          (∑' k : ℕ, Real.exp (-(N : ℝ) / 2000) * (1 / 20 : ℝ) ^ (k + 1)) =
            (1 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000) := by
        have hpow : ∀ k : ℕ, Real.exp (-(N : ℝ) / 2000) * (1 / 20 : ℝ) ^ (k + 1) =
            (Real.exp (-(N : ℝ) / 2000) * (1 / 20 : ℝ)) * (1 / 20 : ℝ) ^ k := fun k ↦ by
          rw [pow_succ']; ring
        have hgeo : (∑' k : ℕ, (1 / 20 : ℝ) ^ k) = (1 - (1 / 20 : ℝ))⁻¹ :=
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)
        simp_rw [hpow, tsum_mul_left, hgeo]
        ring
      calc ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000 - 3 * ((k : ℝ) + 1)))
          ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000) * (1 / 20 : ℝ) ^ (k + 1)) :=
            tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal (hterm_le k))
        _ = ENNReal.ofReal (∑' k : ℕ, Real.exp (-(N : ℝ) / 2000) * (1 / 20 : ℝ) ^ (k + 1)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm).symm
        _ = ENNReal.ofReal ((1 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000)) := by rw [htsum_real]
    have hbad_lt : (TauCeti.Probability.stdGaussianMatrix N d).real bad <
        Real.exp (-gaussianRSCExpRate * N) := by
      have hbad_enn : (TauCeti.Probability.stdGaussianMatrix N d) bad ≤
          ENNReal.ofReal ((40 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000)) := by
        calc (TauCeti.Probability.stdGaussianMatrix N d) bad
            ≤ (TauCeti.Probability.stdGaussianMatrix N d) badL0 +
                (TauCeti.Probability.stdGaussianMatrix N d) badU0 +
                (TauCeti.Probability.stdGaussianMatrix N d) (⋃ k : ℕ, badLK k) +
                (TauCeti.Probability.stdGaussianMatrix N d) (⋃ k : ℕ, badUK k) := by
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              exact measure_union_le _ _
          _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000)) +
                ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000)) +
                (∑' k : ℕ, (TauCeti.Probability.stdGaussianMatrix N d) (badLK k)) +
                (∑' k : ℕ, (TauCeti.Probability.stdGaussianMatrix N d) (badUK k)) :=
              add_le_add (add_le_add (add_le_add hbadL0_le hbadU0_le) (measure_iUnion_le _))
                (measure_iUnion_le _)
          _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000)) +
                ENNReal.ofReal (Real.exp (-(N : ℝ) / 2000)) +
                ENNReal.ofReal ((1 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000)) +
                ENNReal.ofReal ((1 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000)) := by
              have hsL := (tsum_le_tsum hbadLK_le).trans htsum_bound
              have hsU := (tsum_le_tsum hbadUK_le).trans htsum_bound
              exact add_le_add (add_le_add (add_le_add le_rfl le_rfl) hsL) hsU
          _ = ENNReal.ofReal ((40 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000)) := by
              repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hbad_real_le : (TauCeti.Probability.stdGaussianMatrix N d).real bad ≤
          (40 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000) := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbad_enn
      have hN6000 : (6000 : ℝ) ≤ N := by exact_mod_cast hN
      have hc0_le : gaussianRSCExpRate ≤ 1 / 4000 := by
        rw [gaussianRSCExpRate_def]
        exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
      have hdiff : (1 : ℝ) ≤ (N : ℝ) / 2000 - gaussianRSCExpRate * N := by
        have := mul_le_mul_of_nonneg_right hc0_le hNpos.le
        linarith
      have hexp_gt : (40 / 19 : ℝ) < Real.exp ((N : ℝ) / 2000 - gaussianRSCExpRate * N) := by
        have he : (40 / 19 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact he.trans_le (Real.exp_le_exp.mpr hdiff)
      have hstrict : (40 / 19 : ℝ) * Real.exp (-(N : ℝ) / 2000) <
          Real.exp (-gaussianRSCExpRate * N) := by
        rw [show Real.exp (-gaussianRSCExpRate * N) =
            Real.exp ((N : ℝ) / 2000 - gaussianRSCExpRate * N) * Real.exp (-(N : ℝ) / 2000) by
          rw [← Real.exp_add]; congr 1; ring]
        exact mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos _)
      exact hbad_real_le.trans_lt hstrict
    have hsub_compl : badᶜ ⊆ good := by
      intro G hG
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
        not_exists, not_and, not_lt, bad, badL0, badU0, badLK, badUK] at hG
      rcases hG with ⟨⟨⟨hL0, hU0⟩, hLK⟩, hUK⟩
      refine largeN_quad_of_unit_shell_bounds hd (by omega) hCov hζ_nn G fun v hv1 ↦ ?_
      intro y b
      have hb_nn : 0 ≤ b := by positivity
      by_cases hr0 : PaperLib.Matrix.vecL1Norm v.ofLp ≤ r₀
      · have hL := hL0 v hv1 hr0
        have hU := hU0 v hv1 hr0
        have hy_nn : 0 ≤ y := mul_nonneg (by positivity) (PaperLib.Matrix.vecL1Norm_nonneg _)
        dsimp [b, lo0, hi0] at hL hU ⊢
        exact ⟨by linarith, hb_nn, by linarith⟩
      · have hr0_lt : r₀ < PaperLib.Matrix.vecL1Norm v.ofLp := lt_of_not_ge hr0
        have hex : ∃ k : ℕ, PaperLib.Matrix.vecL1Norm v.ofLp ≤ 2 * rk k := by
          obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (PaperLib.Matrix.vecL1Norm v.ofLp / r₀)
            (by norm_num : (1 : ℝ) < 2)
          refine ⟨k, ?_⟩
          have hle : PaperLib.Matrix.vecL1Norm v.ofLp ≤ (2 : ℝ) ^ k * r₀ :=
            (div_lt_iff₀ hr₀_pos).mp hk |>.le
          dsimp [rk]
          linarith [show 0 ≤ (2 : ℝ) ^ k * r₀ by positivity]
        let k : ℕ := Nat.find hex
        have hk_le : PaperLib.Matrix.vecL1Norm v.ofLp ≤ 2 * rk k := Nat.find_spec hex
        have hrk_lt : rk k < PaperLib.Matrix.vecL1Norm v.ofLp := by
          cases hk_eq : k with
          | zero => simpa [rk] using hr0_lt
          | succ k' =>
            have hk_eq' : Nat.find hex = k' + 1 := hk_eq
            have hk_lt : k' < Nat.find hex := hk_eq'.symm ▸ Nat.lt_succ_self k'
            have hnot := Nat.find_min hex hk_lt
            push Not at hnot
            simpa [rk, pow_succ', mul_assoc] using hnot
        have hlo_k := hLK k v hv1 hk_le
        have hhi_k := hUK k v hv1 hk_le
        have h30_lt : 30 * ε₀ * rk k < y := by
          change 30 * ε₀ * rk k < 30 * ε₀ * PaperLib.Matrix.vecL1Norm v.ofLp
          exact mul_lt_mul_of_pos_left hrk_lt (by positivity)
        dsimp [b, loK, hiK] at hlo_k hhi_k ⊢
        exact ⟨by linarith, hb_nn, by linarith⟩
    have hgood_compl : (TauCeti.Probability.stdGaussianMatrix N d).real goodᶜ ≤
        (TauCeti.Probability.stdGaussianMatrix N d).real bad :=
      measureReal_mono fun G hG ↦ by_contra fun hn ↦ hG (hsub_compl hn)
    have hcompl_lt : (TauCeti.Probability.stdGaussianMatrix N d).real goodᶜ <
        Real.exp (-gaussianRSCExpRate * N) := hgood_compl.trans_lt hbad_lt
    rw [probReal_compl_eq_one_sub hgood_meas] at hcompl_lt
    linarith

end LargeNTheorem

end ProbabilityTheory
