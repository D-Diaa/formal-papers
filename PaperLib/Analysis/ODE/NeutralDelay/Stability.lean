module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RetardedEquation
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Abscissa, Rank-One Operator Norms, and Neutral Delay Exponential Stability

Finite-dimensional matrix spectral abscissa bounds (on `Matrix.spectralAbscissa`), exact Euclidean
operator `2`-norms for rank-one and sparse matrices, Hale's integral formulation and step-by-step
global existence for linear neutral delay differential systems, and the Chen--Lien--Fan--Cheng
delay-dependent logarithmic-norm exponential stability criterion.

## Main definitions

* `PaperLib.ODE.IsNeutralHaleSol`: Hale's integral formulation of linear neutral delay solutions.
* `PaperLib.ODE.neutralDiffOp`: Hale's augmented neutral difference operator.
* `PaperLib.ODE.coupledNeutralMatrixA`: coupled non-diagonal `2 × 2` drift witness matrix.

## Main results

* `PaperLib.ODE.re_le_spectralAbscissa_of_aeval_charpoly_eq_zero`,
  `PaperLib.ODE.exists_aeval_charpoly_eq_zero_re_eq_spectralAbscissa`,
  `PaperLib.ODE.spectralAbscissa_diagonal`, `PaperLib.ODE.spectralAbscissa_fin_one`,
  `PaperLib.ODE.spectralAbscissa_le_lpLogNorm_two`.
* `PaperLib.Matrix.norm_toLpCLM_two_vecMulVec`, `PaperLib.Matrix.norm_toLpCLM_two_singleRow`,
  `PaperLib.Matrix.norm_toLpCLM_two_singleCol`, `PaperLib.Matrix.norm_toLpCLM_two_single`,
  `PaperLib.Matrix.norm_toLpCLM_two_singleEntry`, `PaperLib.Matrix.norm_toLpCLM_two_transpose`.
* `PaperLib.ODE.isNeutralHaleSol_def`, `PaperLib.ODE.isNeutralHaleSol_iff`,
  `PaperLib.ODE.IsNeutralHaleSol.continuousOn`, `PaperLib.ODE.IsNeutralHaleSol.sub_eq`,
  `PaperLib.ODE.isNeutralHaleSol_zero`, `PaperLib.ODE.IsNeutralHaleSol.add`,
  `PaperLib.ODE.IsNeutralHaleSol.sub`, `PaperLib.ODE.IsNeutralHaleSol.smul`,
  `PaperLib.ODE.IsNeutralHaleSol.neg`, `PaperLib.ODE.IsNeutralHaleSol.of_hasDerivWithinAt`,
  `PaperLib.ODE.IsNeutralHaleSol.of_hasDerivAt`, `PaperLib.ODE.neutralDiffOp_def`,
  `PaperLib.ODE.neutralDiffOp_apply`,
  `PaperLib.ODE.IsNeutralHaleSol.neutralDiffOp_eq_add_integral`,
  `PaperLib.ODE.IsNeutralHaleSol.hasDerivWithinAt_neutralDiffOp`,
  `PaperLib.ODE.exists_isNeutralHaleSol`.
* `PaperLib.ODE.isSchurStable_of_delay_norm_lt_one`,
  `PaperLib.ODE.isHurwitzStable_add_of_lpLogNorm_lt_zero`,
  `PaperLib.ODE.spectralAbscissa_add_lt_zero_of_lpLogNorm_lt_zero`,
  `PaperLib.ODE.exists_exp_decay_of_neutralHale`,
  `PaperLib.ODE.exists_exp_decay_of_neutralClassical`.
* `PaperLib.ODE.coupledNeutralMatrixA_def`, `PaperLib.ODE.coupledNeutralMatrixA_apply`,
  `PaperLib.ODE.exists_exp_decay_coupledNeutralMatrixA`,
  `PaperLib.ODE.exists_not_exp_decay_of_lpLogNorm_pos`.

## References

* Jack K. Hale and Sjoerd M. Verduyn Lunel, *Introduction to Functional Differential Equations*,
  Applied Mathematical Sciences 99, Springer, 1993, `doi:10.1007/978-1-4612-4342-7`.
* Odo Diekmann, Sjoerd M. Verduyn Lunel, Stephan A. van Gils, and Hanns-Otto Walther,
  *Delay Equations: Functional-, Complex-, and Nonlinear Analysis*, Applied Mathematical Sciences
  110, Springer, 1995, `doi:10.1007/978-1-4612-4206-2`.
* Chang-Hua Lien, Ker-Wei Yu, and Jer-Guang Hsieh, *Stability Conditions for a Class of Neutral
  Systems with Multiple Time Delays*, Journal of Mathematical Analysis and Applications 245 (2000),
  no. 1, 20–27, `doi:10.1006/jmaa.2000.6716`.
* Ju-Hyun Park, *A new delay-dependent criterion for neutral systems with multiple delays*,
  Journal of Computational and Applied Mathematics 136 (2001), no. 1–2, 177–184,
  `doi:10.1016/s0377-0427(00)00583-5`.
* Kuo-Kuang Fan, Jenq-Der Chen, Chang-Hua Lien, and Jer-Guang Hsieh, *Delay-dependent stability
  criterion for neutral time-delay systems via linear matrix inequality approach*, Journal of
  Mathematical Analysis and Applications 273 (2002), no. 2, 580–589,
  `doi:10.1016/s0022-247x(02)00275-5`.
-/

public section

open Filter Function MeasureTheory ODE Polynomial Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace PaperLib.ODE

section SpectralAbscissa
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex root `z` of `M.charpoly` satisfies `z.re ≤ M.spectralAbscissa`. -/
theorem re_le_spectralAbscissa_of_aeval_charpoly_eq_zero {M : Matrix n n ℝ} {z : ℂ}
    (hz : Polynomial.aeval z M.charpoly = 0) : z.re ≤ M.spectralAbscissa :=
  Matrix.re_le_spectralAbscissa ((Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M z).mpr hz)

/-- **Attained maximum for the spectral abscissa** on nonempty `n` in terms of `M.charpoly`. -/
theorem exists_aeval_charpoly_eq_zero_re_eq_spectralAbscissa [Nonempty n] (M : Matrix n n ℝ) :
    ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ z.re = M.spectralAbscissa := by
  obtain ⟨z, hz, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa M
  exact ⟨z, (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M z).mp hz, hre⟩

/-- **Spectral abscissa of a diagonal matrix**: equals `Finset.univ.sup' Finset.univ_nonempty d`. -/
theorem spectralAbscissa_diagonal [Nonempty n] (d : n → ℝ) :
    (Matrix.diagonal d).spectralAbscissa = Finset.univ.sup' Finset.univ_nonempty d := by
  have hset : Complex.re '' {z : ℂ | Polynomial.aeval z (Matrix.diagonal d).charpoly = 0} =
      d '' (↑(Finset.univ : Finset n) : Set n) := Set.ext fun r ↦ by
    simp only [mem_image, mem_ofPred_eq, Matrix.charpoly_diagonal, map_prod, map_sub, aeval_X,
      aeval_C, Complex.coe_algebraMap, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      sub_eq_zero, Finset.coe_univ, mem_univ]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hre⟩ ↦ ⟨i, (Complex.ofReal_re (d i)).symm.trans hre⟩,
      fun ⟨i, hi⟩ ↦ ⟨(d i : ℂ), ⟨i, rfl⟩, (Complex.ofReal_re (d i)).trans hi⟩⟩
  rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly, hset, ← Finset.sup'_eq_csSup_image]

/-- **Dahlquist spectral-abscissa bound**: `M.spectralAbscissa ≤ M.lpLogNorm 2` on nonempty `n`. -/
theorem spectralAbscissa_le_lpLogNorm_two [Nonempty n] (M : Matrix n n ℝ) :
    M.spectralAbscissa ≤ M.lpLogNorm 2 := by
  have hle := Matrix.spectralAbscissa_le_reactivity M
  rw [Matrix.reactivity_real_eq_logNorm] at hle
  have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) M = Matrix.toLpCLM 2 M := by
    ext x i
    simp [Matrix.toEuclideanCLM, Matrix.toLpCLM_apply, Matrix.toLin_apply, Matrix.mulVec,
      dotProduct, Pi.single_apply]
  exact hle.trans_eq (by rw [Matrix.lpLogNorm_def, heq])

end SpectralAbscissa

/-- For `M : Matrix (Fin 1) (Fin 1) ℝ`, `M.spectralAbscissa = M 0 0`. -/
theorem spectralAbscissa_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.spectralAbscissa = M 0 0 := by
  rw [show M = Matrix.diagonal (fun i ↦ M i i) by ext i j; fin_cases i; fin_cases j; rfl,
    spectralAbscissa_diagonal]; simp

end PaperLib.ODE

namespace PaperLib.Matrix

open _root_.Matrix

section RankOneNorms

private lemma inner_euclideanSpace_eq_dotProduct {n : Type*} [Fintype n]
    (x y : EuclideanSpace ℝ n) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toLpCLM_two_transpose (M : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪toLpCLM 2 Mᵀ x, y⟫_ℝ = ⟪x, toLpCLM 2 M y⟫_ℝ := by
  rw [inner_euclideanSpace_eq_dotProduct, inner_euclideanSpace_eq_dotProduct, toLpCLM_apply,
    toLpCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_mulVec x.ofLp M y.ofLp,
    mulVec_transpose]

private lemma norm_toLp_two_single (i₀ : n) (c : ℝ) :
    ‖WithLp.toLp 2 (Pi.single (M := fun _ : n ↦ ℝ) i₀ c)‖ = |c| := by
  rw [show WithLp.toLp 2 (Pi.single (M := fun _ : n ↦ ℝ) i₀ c) = PiLp.single 2 i₀ c by
    ext i; simp [Pi.single_apply], PiLp.norm_single, Real.norm_eq_abs]

/-- **Euclidean operator `2`-norm of a rank-one outer product `Matrix.vecMulVec u v`**. -/
theorem norm_toLpCLM_two_vecMulVec (u v : n → ℝ) :
    ‖Matrix.toLpCLM 2 (Matrix.vecMulVec u v)‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let u₂ : EuclideanSpace ℝ n := WithLp.toLp 2 u
  let v₂ : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have happ : ∀ x : EuclideanSpace ℝ n,
      toLpCLM 2 (Matrix.vecMulVec u v) x = ⟪v₂, x⟫_ℝ • u₂ := fun x ↦ by
    ext i; simp only [toLpCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      vecMulVec_apply, mulVec, dotProduct, inner_euclideanSpace_eq_dotProduct, u₂, v₂,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg u₂) (norm_nonneg v₂)) fun x ↦ ?_) ?_
  · rw [happ x, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v₂ x) (norm_nonneg u₂)).trans_eq
      (by ring)
  · rcases eq_or_ne v₂ 0 with hv0 | hv_ne
    · simp [v₂, hv0, norm_nonneg]
    · have hle := (toLpCLM 2 (Matrix.vecMulVec u v)).le_opNorm v₂
      rw [happ v₂, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (sq_nonneg ‖v₂‖)] at hle
      exact le_of_mul_le_mul_right (by linarith : (‖u₂‖ * ‖v₂‖) * ‖v₂‖ ≤ _) (norm_pos_iff.mpr hv_ne)

/-- **Euclidean operator `2`-norm of a single-row matrix**: equals `‖WithLp.toLp 2 r‖`. -/
theorem norm_toLpCLM_two_singleRow (i₀ : n) (r : n → ℝ) :
    ‖Matrix.toLpCLM 2 (Matrix.of fun i j ↦ if i = i₀ then r j else 0)‖ = ‖WithLp.toLp 2 r‖ := by
  rw [show (Matrix.of fun i j ↦ if i = i₀ then r j else 0) =
    Matrix.vecMulVec (Pi.single i₀ (1 : ℝ)) r by ext i j; by_cases hi : i = i₀ <;>
      simp [vecMulVec_apply, hi], norm_toLpCLM_two_vecMulVec, norm_toLp_two_single, abs_one,
    one_mul]

/-- **Euclidean operator `2`-norm of a single-column matrix**: equals `‖WithLp.toLp 2 c‖`. -/
theorem norm_toLpCLM_two_singleCol (j₀ : n) (c : n → ℝ) :
    ‖Matrix.toLpCLM 2 (Matrix.of fun i j ↦ if j = j₀ then c i else 0)‖ = ‖WithLp.toLp 2 c‖ := by
  rw [show (Matrix.of fun i j ↦ if j = j₀ then c i else 0) =
    Matrix.vecMulVec c (Pi.single j₀ (1 : ℝ)) by ext i j; by_cases hj : j = j₀ <;>
      simp [vecMulVec_apply, hj], norm_toLpCLM_two_vecMulVec, norm_toLp_two_single, abs_one,
    mul_one]

/-- **Euclidean operator `2`-norm of `Matrix.single i₀ j₀ c`**: equals `|c|`. -/
theorem norm_toLpCLM_two_single (i₀ j₀ : n) (c : ℝ) :
    ‖Matrix.toLpCLM 2 (Matrix.single i₀ j₀ c)‖ = |c| := by
  have heq : Matrix.single i₀ j₀ c = Matrix.vecMulVec (Pi.single i₀ c) (Pi.single j₀ (1 : ℝ)) := by
    ext i j; by_cases hi : i₀ = i <;> by_cases hj : j₀ = j
    · subst hi hj; simp [vecMulVec_apply]
    · simp [vecMulVec_apply, hi, hj, Ne.symm hj]
    · simp [vecMulVec_apply, hi, Ne.symm hi]
    · simp [vecMulVec_apply, hi, Ne.symm hi]
  rw [heq, norm_toLpCLM_two_vecMulVec, norm_toLp_two_single, norm_toLp_two_single, abs_one, mul_one]

/-- **Euclidean operator `2`-norm of an explicit single-entry `Matrix.of` matrix**: equals `|c|`. -/
theorem norm_toLpCLM_two_singleEntry (i₀ j₀ : n) (c : ℝ) :
    ‖Matrix.toLpCLM 2 (Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then c else 0)‖ = |c| := by
  rw [show (Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then c else 0) = Matrix.single i₀ j₀ c by
    ext i j; simp [Matrix.single_apply, eq_comm], norm_toLpCLM_two_single]

/-- **Transpose invariance of the Euclidean operator `2`-norm**. -/
theorem norm_toLpCLM_two_transpose (M : Matrix n n ℝ) :
    ‖Matrix.toLpCLM 2 Mᵀ‖ = ‖Matrix.toLpCLM 2 M‖ := by
  have hle : ∀ N : Matrix n n ℝ, ‖Matrix.toLpCLM 2 Nᵀ‖ ≤ ‖Matrix.toLpCLM 2 N‖ := fun N ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      let y := toLpCLM 2 Nᵀ x
      rcases eq_or_ne y 0 with hy0 | hy_ne
      · simpa [y, hy0] using mul_nonneg (norm_nonneg (toLpCLM 2 N)) (norm_nonneg x)
      · have hsq : ‖y‖ * ‖y‖ ≤ (‖toLpCLM 2 N‖ * ‖x‖) * ‖y‖ := by
          calc ‖y‖ * ‖y‖ = ⟪y, y⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
            _ = ⟪x, toLpCLM 2 N y⟫_ℝ := inner_toLpCLM_two_transpose N x y
            _ ≤ ‖x‖ * (‖toLpCLM 2 N‖ * ‖y‖) := (real_inner_le_norm x _).trans
                (mul_le_mul_of_nonneg_left ((toLpCLM 2 N).le_opNorm y) (norm_nonneg x))
            _ = (‖toLpCLM 2 N‖ * ‖x‖) * ‖y‖ := by ring
        exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hy_ne)
  exact le_antisymm (hle M) (by simpa only [transpose_transpose] using hle Mᵀ)

end RankOneNorms
end PaperLib.Matrix

namespace PaperLib.ODE

section LinearVolterraHelper

private lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hb : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t := by
  have hint : IntervalIntegrable g volume a t :=
    (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma exists_linear_volterra_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) {a b : ℝ} (hab : a ≤ b) {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ∃ u : ℝ → E, ContinuousOn u (Icc a b) ∧ u a = g a ∧
      ∀ t ∈ Icc a b, u t = g t + ∫ s in a..t, L (u s) := by
  have hLg_cont : ContinuousOn (fun s ↦ L (g s)) (Icc a b) := L.continuous.comp_continuousOn hg
  have hf : IsCaratheodoryLipschitzOn (fun s w ↦ L w + L (g s)) a b (fun _ ↦ ‖L‖) := by
    rw [isCaratheodoryLipschitzOn_iff]
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ norm_nonneg L,
      fun _ ↦ (continuousOn_const.add hLg_cont).aestronglyMeasurable measurableSet_Icc,
      by simpa using hLg_cont.integrableOn_Icc (μ := volume),
      Eventually.of_forall fun _ x y ↦ by
        rw [add_sub_add_right_eq_sub, ← map_sub]; exact L.le_opNorm (x - y)⟩
  let u : ℝ → E := fun t ↦ g t + hf.forwardSol 0 t
  have hwa : hf.forwardSol 0 a = 0 := by
    have h0 := hf.forwardSol_eq_add_intervalIntegral 0 a (left_mem_Icc.mpr hab)
    rwa [intervalIntegral.integral_same, add_zero] at h0
  refine ⟨u, hg.add (hf.continuousOn_forwardSol 0), by dsimp [u]; rw [hwa, add_zero], fun t ht ↦ ?_⟩
  have hwt := hf.forwardSol_eq_add_intervalIntegral 0 t ht; rw [zero_add] at hwt
  have hint_eq : (∫ s in a..t, (L (hf.forwardSol 0 s) + L (g s))) = ∫ s in a..t, L (u s) :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [u, map_add, add_comm]
  change g t + hf.forwardSol 0 t = g t + ∫ s in a..t, L (u s); rw [hwt, hint_eq]

end LinearVolterraHelper

section HaleNeutralSol
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A curve `Y : ℝ → EuclideanSpace ℝ n` is a **Hale integral solution** of the linear neutral
delay differential system $\dot{Y}(t) - D \dot{Y}(t - \tau) = A Y(t) + B Y(t - \tau)$. -/
def IsNeutralHaleSol (D A B : Matrix n n ℝ) (τ : ℝ) (Y : ℝ → EuclideanSpace ℝ n) : Prop :=
  ContinuousOn Y (Set.Ici (-τ)) ∧ ∀ t : ℝ, 0 ≤ t →
    Y t - Matrix.toLpCLM 2 D (Y (t - τ)) = (Y 0 - Matrix.toLpCLM 2 D (Y (-τ))) +
      ∫ s in (0 : ℝ)..t, (Matrix.toLpCLM 2 A (Y s) + Matrix.toLpCLM 2 B (Y (s - τ)))

/-- Definitional unfolding of `PaperLib.ODE.IsNeutralHaleSol`. -/
theorem isNeutralHaleSol_def (D A B : Matrix n n ℝ) (τ : ℝ) (Y : ℝ → EuclideanSpace ℝ n) :
    IsNeutralHaleSol D A B τ Y =
      (ContinuousOn Y (Set.Ici (-τ)) ∧ ∀ t : ℝ, 0 ≤ t →
        Y t - Matrix.toLpCLM 2 D (Y (t - τ)) = (Y 0 - Matrix.toLpCLM 2 D (Y (-τ))) +
          ∫ s in (0 : ℝ)..t, (Matrix.toLpCLM 2 A (Y s) + Matrix.toLpCLM 2 B (Y (s - τ)))) := by
  rfl

/-- Characterization of `PaperLib.ODE.IsNeutralHaleSol`. -/
theorem isNeutralHaleSol_iff {D A B : Matrix n n ℝ} {τ : ℝ} {Y : ℝ → EuclideanSpace ℝ n} :
    IsNeutralHaleSol D A B τ Y ↔
      ContinuousOn Y (Set.Ici (-τ)) ∧ ∀ t : ℝ, 0 ≤ t →
        Y t - Matrix.toLpCLM 2 D (Y (t - τ)) = (Y 0 - Matrix.toLpCLM 2 D (Y (-τ))) +
          ∫ s in (0 : ℝ)..t, (Matrix.toLpCLM 2 A (Y s) + Matrix.toLpCLM 2 B (Y (s - τ))) := by
  rfl

/-- A Hale neutral solution is continuous on `[-τ, ∞)`. -/
theorem IsNeutralHaleSol.continuousOn {D A B : Matrix n n ℝ} {τ : ℝ}
    {Y : ℝ → EuclideanSpace ℝ n} (hY : IsNeutralHaleSol D A B τ Y) :
    ContinuousOn Y (Set.Ici (-τ)) := hY.1

/-- Integral equation satisfied by a Hale neutral solution for `t ≥ 0`. -/
theorem IsNeutralHaleSol.sub_eq {D A B : Matrix n n ℝ} {τ : ℝ}
    {Y : ℝ → EuclideanSpace ℝ n} (hY : IsNeutralHaleSol D A B τ Y) {t : ℝ} (ht : 0 ≤ t) :
    Y t - Matrix.toLpCLM 2 D (Y (t - τ)) = (Y 0 - Matrix.toLpCLM 2 D (Y (-τ))) +
      ∫ s in (0 : ℝ)..t, (Matrix.toLpCLM 2 A (Y s) + Matrix.toLpCLM 2 B (Y (s - τ))) := hY.2 t ht

private noncomputable abbrev neutralRhs (A B : Matrix n n ℝ) (τ : ℝ)
    (Y : ℝ → EuclideanSpace ℝ n) (s : ℝ) : EuclideanSpace ℝ n :=
  Matrix.toLpCLM 2 A (Y s) + Matrix.toLpCLM 2 B (Y (s - τ))

private lemma continuousOn_neutralRhs_Icc (A B : Matrix n n ℝ) {τ T : ℝ} (hτ : 0 ≤ τ)
    {Y : ℝ → EuclideanSpace ℝ n} (hY : ContinuousOn Y (Icc (-τ) T)) :
    ContinuousOn (neutralRhs A B τ Y) (Icc 0 T) :=
  ((Matrix.toLpCLM 2 A).continuous.comp_continuousOn
    (hY.mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ)))).add
    ((Matrix.toLpCLM 2 B).continuous.comp_continuousOn
      (hY.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩))

/-- The identically zero trajectory is a Hale neutral solution. -/
theorem isNeutralHaleSol_zero (D A B : Matrix n n ℝ) (τ : ℝ) : IsNeutralHaleSol D A B τ 0 := by
  rw [isNeutralHaleSol_iff]; exact ⟨continuousOn_const, fun _ _ ↦ by simp⟩

/-- Scalar multiplication preserves Hale neutral solutions. -/
theorem IsNeutralHaleSol.smul {D A B : Matrix n n ℝ} {τ : ℝ}
    {Y : ℝ → EuclideanSpace ℝ n} (hY : IsNeutralHaleSol D A B τ Y) (c : ℝ) :
    IsNeutralHaleSol D A B τ (c • Y) := by
  refine ⟨hY.continuousOn.const_smul c, fun t ht ↦ ?_⟩
  have h := congrArg (c • ·) (hY.sub_eq ht)
  simp only [Pi.smul_apply, map_smul, smul_sub, smul_add, ← intervalIntegral.integral_smul] at h ⊢
  exact h

/-- Negation preserves Hale neutral solutions. -/
theorem IsNeutralHaleSol.neg {D A B : Matrix n n ℝ} {τ : ℝ}
    {Y : ℝ → EuclideanSpace ℝ n} (hY : IsNeutralHaleSol D A B τ Y) :
    IsNeutralHaleSol D A B τ (-Y) := by simpa only [neg_one_smul] using hY.smul (-1)

/-- Addition of two Hale neutral solutions for delay `τ ≥ 0`. -/
theorem IsNeutralHaleSol.add {D A B : Matrix n n ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Y₁ Y₂ : ℝ → EuclideanSpace ℝ n} (h₁ : IsNeutralHaleSol D A B τ Y₁)
    (h₂ : IsNeutralHaleSol D A B τ Y₂) : IsNeutralHaleSol D A B τ (Y₁ + Y₂) := by
  refine ⟨h₁.continuousOn.add h₂.continuousOn, fun t ht ↦ ?_⟩
  have hi₁ : IntervalIntegrable (neutralRhs A B τ Y₁) volume 0 t :=
    (uIcc_of_le ht ▸ continuousOn_neutralRhs_Icc A B hτ
      (h₁.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable
  have hi₂ : IntervalIntegrable (neutralRhs A B τ Y₂) volume 0 t :=
    (uIcc_of_le ht ▸ continuousOn_neutralRhs_Icc A B hτ
      (h₂.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable
  have hsum := congrArg₂ (· + ·) (h₁.sub_eq ht) (h₂.sub_eq ht)
  have hint_sum : (∫ s in (0 : ℝ)..t, neutralRhs A B τ Y₁ s) +
      (∫ s in (0 : ℝ)..t, neutralRhs A B τ Y₂ s) =
      ∫ s in (0 : ℝ)..t, neutralRhs A B τ (Y₁ + Y₂) s := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [neutralRhs, Pi.add_apply, map_add]; abel
  change (Y₁ t + Y₂ t) - Matrix.toLpCLM 2 D (Y₁ (t - τ) + Y₂ (t - τ)) =
    (Y₁ 0 + Y₂ 0 - Matrix.toLpCLM 2 D (Y₁ (-τ) + Y₂ (-τ))) +
      ∫ s in (0 : ℝ)..t, neutralRhs A B τ (Y₁ + Y₂) s
  rw [map_add, map_add, ← hint_sum]
  calc (Y₁ t + Y₂ t) - (Matrix.toLpCLM 2 D (Y₁ (t - τ)) + Matrix.toLpCLM 2 D (Y₂ (t - τ)))
      = (Y₁ t - Matrix.toLpCLM 2 D (Y₁ (t - τ))) + (Y₂ t - Matrix.toLpCLM 2 D (Y₂ (t - τ))) := by
          abel
    _ = _ := hsum
    _ = _ := by abel

/-- Subtraction of two Hale neutral solutions for delay `τ ≥ 0`. -/
theorem IsNeutralHaleSol.sub {D A B : Matrix n n ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Y₁ Y₂ : ℝ → EuclideanSpace ℝ n} (h₁ : IsNeutralHaleSol D A B τ Y₁)
    (h₂ : IsNeutralHaleSol D A B τ Y₂) : IsNeutralHaleSol D A B τ (Y₁ - Y₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hτ h₂.neg

/-- **Right-derivative bridge to `PaperLib.ODE.IsNeutralHaleSol`** for delay `τ ≥ 0`. -/
theorem IsNeutralHaleSol.of_hasDerivWithinAt {D A B : Matrix n n ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Y : ℝ → EuclideanSpace ℝ n} (hcont : ContinuousOn Y (Set.Ici (-τ)))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ Y s - Matrix.toLpCLM 2 D (Y (s - τ)))
      (Matrix.toLpCLM 2 A (Y t) + Matrix.toLpCLM 2 B (Y (t - τ))) (Set.Ici 0) t) :
    IsNeutralHaleSol D A B τ Y := by
  refine ⟨hcont, fun t ht ↦ ?_⟩
  have hW_cont : ContinuousOn (fun s ↦ Y s - Matrix.toLpCLM 2 D (Y (s - τ))) (Icc 0 t) :=
    (hcont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1])).sub
      ((Matrix.toLpCLM 2 D).continuous.comp_continuousOn
        (hcont.comp (continuous_id.sub continuous_const).continuousOn
          fun s hs ↦ mem_Ici.mpr (by linarith [hs.1])))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hW_cont
    (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (uIcc_of_le ht ▸ continuousOn_neutralRhs_Icc A B hτ
      (hcont.mono Icc_subset_Ici_self)).intervalIntegrable
  exact eq_add_of_sub_eq' (by simpa only [zero_sub] using hftc.symm)

/-- **Classical-derivative bridge to `PaperLib.ODE.IsNeutralHaleSol`**. -/
theorem IsNeutralHaleSol.of_hasDerivAt {D A B : Matrix n n ℝ} {τ : ℝ}
    {Y Y' : ℝ → EuclideanSpace ℝ n} (hderiv : ∀ t : ℝ, HasDerivAt Y (Y' t) t)
    (heq : ∀ t : ℝ, 0 ≤ t → Y' t - Matrix.toLpCLM 2 D (Y' (t - τ)) =
      Matrix.toLpCLM 2 A (Y t) + Matrix.toLpCLM 2 B (Y (t - τ))) :
    IsNeutralHaleSol D A B τ Y := by
  have hY_cont : Continuous Y := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  refine ⟨hY_cont.continuousOn, fun t ht ↦ ?_⟩
  have hW_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ Y r - Matrix.toLpCLM 2 D (Y (r - τ)))
      (neutralRhs A B τ Y s) s := fun s hs ↦ by
    have hd_shift : HasDerivAt (fun r ↦ Y (r - τ)) (Y' (s - τ)) s := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hderiv (s - τ)).scomp s ((hasDerivAt_id s).sub_const τ)
    exact ((hderiv s).sub ((Matrix.toLpCLM 2 D).hasFDerivAt.comp_hasDerivAt s
      hd_shift)).congr_deriv (heq s hs.1.le)
  have hG_cont : Continuous (neutralRhs A B τ Y) :=
    ((Matrix.toLpCLM 2 A).continuous.comp hY_cont).add
      ((Matrix.toLpCLM 2 B).continuous.comp (hY_cont.comp (continuous_id.sub continuous_const)))
  have hW_cont : Continuous (fun r ↦ Y r - Matrix.toLpCLM 2 D (Y (r - τ))) :=
    hY_cont.sub ((Matrix.toLpCLM 2 D).continuous.comp
      (hY_cont.comp (continuous_id.sub continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hW_cont.continuousOn
    hW_deriv (hG_cont.intervalIntegrable 0 t)
  exact eq_add_of_sub_eq' (by simpa only [zero_sub] using hftc.symm)

/-- **Hale's augmented neutral difference operator**
$\mathcal{D}(Y)(t) = Y(t) - D Y(t - \tau) + \int_{t - \tau}^t B Y(s)\,\mathrm{d}s$. -/
noncomputable def neutralDiffOp (D B : Matrix n n ℝ) (τ : ℝ)
    (Y : ℝ → EuclideanSpace ℝ n) (t : ℝ) : EuclideanSpace ℝ n :=
  Y t - Matrix.toLpCLM 2 D (Y (t - τ)) + ∫ s in (t - τ)..t, Matrix.toLpCLM 2 B (Y s)

/-- Definitional unfolding of `PaperLib.ODE.neutralDiffOp`. -/
theorem neutralDiffOp_def (D B : Matrix n n ℝ) (τ : ℝ) (Y : ℝ → EuclideanSpace ℝ n) :
    neutralDiffOp D B τ Y = fun t ↦
      Y t - Matrix.toLpCLM 2 D (Y (t - τ)) + ∫ s in (t - τ)..t, Matrix.toLpCLM 2 B (Y s) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ODE.neutralDiffOp`. -/
@[grind =]
theorem neutralDiffOp_apply (D B : Matrix n n ℝ) (τ : ℝ)
    (Y : ℝ → EuclideanSpace ℝ n) (t : ℝ) :
    neutralDiffOp D B τ Y t =
      Y t - Matrix.toLpCLM 2 D (Y (t - τ)) + ∫ s in (t - τ)..t, Matrix.toLpCLM 2 B (Y s) := by
  rfl

/-- **Integral evolution of Hale's augmented difference operator** for delay `τ ≥ 0`. -/
theorem IsNeutralHaleSol.neutralDiffOp_eq_add_integral {D A B : Matrix n n ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) {Y : ℝ → EuclideanSpace ℝ n} (hY : IsNeutralHaleSol D A B τ Y)
    {t : ℝ} (ht : 0 ≤ t) :
    neutralDiffOp D B τ Y t =
      neutralDiffOp D B τ Y 0 + ∫ s in (0 : ℝ)..t, Matrix.toLpCLM 2 (A + B) (Y s) := by
  let gA : ℝ → EuclideanSpace ℝ n := fun s ↦ Matrix.toLpCLM 2 A (Y s)
  let gB : ℝ → EuclideanSpace ℝ n := fun s ↦ Matrix.toLpCLM 2 B (Y s)
  have hgB_Icc : ContinuousOn gB (Icc (-τ) t) :=
    ((Matrix.toLpCLM 2 B).continuous.comp_continuousOn hY.continuousOn).mono Icc_subset_Ici_self
  have hgA_0t : ContinuousOn gA (uIcc 0 t) := uIcc_of_le ht ▸
    ((Matrix.toLpCLM 2 A).continuous.comp_continuousOn hY.continuousOn).mono
      fun s hs ↦ mem_Ici.mpr (by linarith [hs.1])
  have hgB_sh : ContinuousOn (fun s ↦ gB (s - τ)) (uIcc 0 t) := uIcc_of_le ht ▸
    hgB_Icc.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint_B : ∀ {a b : ℝ}, a ∈ Icc (-τ) t → b ∈ Icc (-τ) t →
      IntervalIntegrable gB volume a b := fun ha hb ↦
    (hgB_Icc.mono (ordConnected_Icc.uIcc_subset ha hb)).intervalIntegrable
  have hmτ : -τ ∈ Icc (-τ) t := ⟨le_rfl, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) t := ⟨by linarith, ht⟩
  have htτ_mem : t - τ ∈ Icc (-τ) t := ⟨by linarith, by linarith⟩
  have ht_mem : t ∈ Icc (-τ) t := ⟨by linarith, le_rfl⟩
  have hshift : (∫ s in (0 : ℝ)..t, gB (s - τ)) = ∫ u in (-τ)..(t - τ), gB u := by
    simpa only [zero_sub] using intervalIntegral.integral_comp_sub_right gB τ (a := 0) (b := t)
  have hB_rearr : (∫ u in (-τ)..(t - τ), gB u) + (∫ s in (t - τ)..t, gB s) =
      (∫ s in (-τ)..(0 : ℝ), gB s) + ∫ s in (0 : ℝ)..t, gB s :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_B hmτ htτ_mem)
      (hint_B htτ_mem ht_mem)).trans
      (intervalIntegral.integral_add_adjacent_intervals (hint_B hmτ h0_mem)
        (hint_B h0_mem ht_mem)).symm
  have hsplit_AB : (∫ s in (0 : ℝ)..t, (gA s + gB (s - τ))) =
      (∫ s in (0 : ℝ)..t, gA s) + ∫ s in (0 : ℝ)..t, gB (s - τ) :=
    intervalIntegral.integral_add hgA_0t.intervalIntegrable hgB_sh.intervalIntegrable
  have hsum_AB : (∫ s in (0 : ℝ)..t, gA s) + (∫ s in (0 : ℝ)..t, gB s) =
      ∫ s in (0 : ℝ)..t, Matrix.toLpCLM 2 (A + B) (Y s) := by
    rw [← intervalIntegral.integral_add hgA_0t.intervalIntegrable (hint_B h0_mem ht_mem)]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [gA, gB, Matrix.toLpCLM_add]
  rw [neutralDiffOp_apply, neutralDiffOp_apply, zero_sub, hY.sub_eq ht, hsplit_AB, hshift,
    ← hsum_AB]
  calc ((Y 0 - Matrix.toLpCLM 2 D (Y (-τ))) +
        ((∫ s in (0 : ℝ)..t, gA s) + ∫ u in (-τ)..(t - τ), gB u)) + ∫ s in (t - τ)..t, gB s
      = (Y 0 - Matrix.toLpCLM 2 D (Y (-τ))) + (∫ s in (0 : ℝ)..t, gA s) +
          ((∫ u in (-τ)..(t - τ), gB u) + ∫ s in (t - τ)..t, gB s) := by abel
    _ = _ := by rw [hB_rearr]; abel

/-- **Right-differentiability of Hale's augmented difference operator** within `[0, ∞)`. -/
theorem IsNeutralHaleSol.hasDerivWithinAt_neutralDiffOp {D A B : Matrix n n ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) {Y : ℝ → EuclideanSpace ℝ n} (hY : IsNeutralHaleSol D A B τ Y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (neutralDiffOp D B τ Y)
      (Matrix.toLpCLM 2 (A + B) (Y t)) (Set.Ici 0) t := by
  have hg_cont : ContinuousOn (fun s ↦ Matrix.toLpCLM 2 (A + B) (Y s)) (Icc 0 (t + 1)) :=
    ((Matrix.toLpCLM 2 (A + B)).continuous.comp_continuousOn hY.continuousOn).mono
      fun s hs ↦ mem_Ici.mpr (by linarith [hs.1])
  have hd := (hasDerivWithinAt_integral_of_continuousOn_Icc hg_cont
    ⟨ht, by linarith⟩).const_add (neutralDiffOp D B τ Y 0)
  exact (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))).congr
    (fun u hu ↦ hY.neutralDiffOp_eq_add_integral hτ hu) (hY.neutralDiffOp_eq_add_integral hτ ht)

private def IsNeutralStepSol (D A B : Matrix n n ℝ) (τ a : ℝ)
    (φ Y : ℝ → EuclideanSpace ℝ n) : Prop :=
  EqOn Y φ (Icc (-τ) 0) ∧ ContinuousOn Y (Icc (-τ) a) ∧
    ∀ t ∈ Icc 0 a, Y t - Matrix.toLpCLM 2 D (Y (t - τ)) = (Y 0 - Matrix.toLpCLM 2 D (Y (-τ))) +
      ∫ s in (0 : ℝ)..t, neutralRhs A B τ Y s

private lemma exists_neutral_step_Icc (D A B : Matrix n n ℝ) {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a)
    {φ Y₀ : ℝ → EuclideanSpace ℝ n} (hsol : IsNeutralStepSol D A B τ a φ Y₀) :
    ∃ Y₁ : ℝ → EuclideanSpace ℝ n,
      EqOn Y₁ Y₀ (Iic a) ∧ IsNeutralStepSol D A B τ (a + τ) φ Y₁ := by
  obtain ⟨heq, hY₀, hint⟩ := hsol
  have ha_le : a ≤ a + τ := by linarith
  have hY₀_shift : ContinuousOn (fun s ↦ Y₀ (s - τ)) (Icc a (a + τ)) :=
    hY₀.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hBY_cont : ContinuousOn (fun s ↦ Matrix.toLpCLM 2 B (Y₀ (s - τ))) (uIcc a (a + τ)) :=
    uIcc_of_le ha_le ▸ (Matrix.toLpCLM 2 B).continuous.comp_continuousOn hY₀_shift
  let g : ℝ → EuclideanSpace ℝ n := fun t ↦
    Matrix.toLpCLM 2 D (Y₀ (t - τ)) + (Y₀ a - Matrix.toLpCLM 2 D (Y₀ (a - τ))) +
      ∫ s in a..t, Matrix.toLpCLM 2 B (Y₀ (s - τ))
  have hg_cont : ContinuousOn g (Icc a (a + τ)) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (hBY_cont.integrableOn_uIcc (μ := volume))
    rw [uIcc_of_le ha_le] at hprim
    exact (((Matrix.toLpCLM 2 D).continuous.comp_continuousOn hY₀_shift).add
      continuousOn_const).add hprim
  obtain ⟨u, hu_cont, hua, hu_int⟩ :=
    exists_linear_volterra_on_Icc (Matrix.toLpCLM 2 A) ha_le hg_cont
  let Y₁ : ℝ → EuclideanSpace ℝ n := fun t ↦ if t ≤ a then Y₀ t else u t
  have heq_Iic : EqOn Y₁ Y₀ (Iic a) := fun s (hs : s ≤ a) ↦ by simp [Y₁, hs]
  have heq_right : EqOn Y₁ u (Icc a (a + τ)) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hlt
    · simp [Y₁, hua, g]
    · simp [Y₁, not_le.mpr hlt]
  have hcont_Y₁ : ContinuousOn Y₁ (Icc (-τ) (a + τ)) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : -τ ≤ a) ha_le]
    exact (hY₀.congr fun s hs ↦ heq_Iic hs.2).union_of_isClosed
      (hu_cont.congr heq_right) isClosed_Icc isClosed_Icc
  refine ⟨Y₁, heq_Iic, fun s hs ↦ (heq_Iic (hs.2.trans ha)).trans (heq hs), hcont_Y₁, fun t ht ↦ ?_⟩
  have h0_eq : Y₁ 0 = Y₀ 0 := heq_Iic (mem_Iic.mpr ha)
  have hmτ_eq : Y₁ (-τ) = Y₀ (-τ) := heq_Iic (mem_Iic.mpr (by linarith))
  by_cases hta : t ≤ a
  · rw [heq_Iic (mem_Iic.mpr hta), heq_Iic (mem_Iic.mpr (by linarith)), h0_eq, hmτ_eq,
      hint t ⟨ht.1, hta⟩]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; dsimp only [neutralRhs]
    rw [heq_Iic (mem_Iic.mpr (hs.2.trans hta)), heq_Iic (mem_Iic.mpr (by linarith [hs.2]))]
  · have ht_gt : a < t := not_le.mp hta
    have ht_mem : t ∈ Icc a (a + τ) := ⟨ht_gt.le, ht.2⟩
    have hRHS_cont := continuousOn_neutralRhs_Icc A B hτ.le hcont_Y₁
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := a)
      (c := t) ((hRHS_cont.mono (uIcc_of_le ha ▸ Icc_subset_Icc_right ha_le)).intervalIntegrable)
      ((hRHS_cont.mono (uIcc_of_le ht_gt.le ▸ Icc_subset_Icc ha ht.2)).intervalIntegrable)
    have hint_0_a : (∫ s in (0 : ℝ)..a, neutralRhs A B τ Y₁ s) =
        ∫ s in (0 : ℝ)..a, neutralRhs A B τ Y₀ s := intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ha] at hs; dsimp only [neutralRhs]
      rw [heq_Iic (mem_Iic.mpr hs.2), heq_Iic (mem_Iic.mpr (by linarith [hs.2]))]
    have hint_a_t : (∫ s in a..t, neutralRhs A B τ Y₁ s) =
        (∫ s in a..t, Matrix.toLpCLM 2 A (u s)) + ∫ s in a..t, Matrix.toLpCLM 2 B (Y₀ (s - τ)) := by
      have hA_i : IntervalIntegrable (fun s ↦ Matrix.toLpCLM 2 A (u s)) volume a t :=
        (((Matrix.toLpCLM 2 A).continuous.comp_continuousOn hu_cont).mono
          (uIcc_of_le ht_gt.le ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hB_i : IntervalIntegrable (fun s ↦ Matrix.toLpCLM 2 B (Y₀ (s - τ))) volume a t :=
        (hBY_cont.mono (by rw [uIcc_of_le ht_gt.le, uIcc_of_le ha_le]; exact
          Icc_subset_Icc_right ht.2)).intervalIntegrable
      rw [← intervalIntegral.integral_add hA_i hB_i]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht_gt.le] at hs; dsimp only [neutralRhs]
      rw [heq_right ⟨hs.1, hs.2.trans ht.2⟩, heq_Iic (mem_Iic.mpr (by linarith [hs.2, ht.2]))]
    have hut : u t - Matrix.toLpCLM 2 D (Y₀ (t - τ)) = (Y₀ a - Matrix.toLpCLM 2 D (Y₀ (a - τ))) +
        ((∫ s in a..t, Matrix.toLpCLM 2 A (u s)) + ∫ s in a..t, Matrix.toLpCLM 2 B (Y₀ (s - τ))) :=
      by have h1 := hu_int t ht_mem; dsimp only [g] at h1; rw [h1]; abel
    rw [heq_right ht_mem, heq_Iic (mem_Iic.mpr (by linarith [ht.2])), hut, hint a ⟨ha, le_rfl⟩,
      h0_eq, hmτ_eq, ← hadj, hint_0_a, hint_a_t]; abel

/-- **Global step-by-step existence for linear neutral Hale delay systems** when `τ > 0`. -/
theorem exists_isNeutralHaleSol (D A B : Matrix n n ℝ) {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EuclideanSpace ℝ n} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∃ Y : ℝ → EuclideanSpace ℝ n,
      Set.EqOn Y φ (Set.Icc (-τ) 0) ∧ IsNeutralHaleSol D A B τ Y := by
  let step : ∀ k : ℕ, {Yk // IsNeutralStepSol D A B τ (k * τ) φ Yk} := fun k ↦ Nat.recOn k
    ⟨φ, eqOn_refl _ _, by simpa using hφ, fun t ht ↦ by
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1; subst ht0; simp⟩
    fun j pj ↦
      let hstep := exists_neutral_step_Icc D A B hτ (mul_nonneg (Nat.cast_nonneg j) hτ.le) pj.2
      have hcast : ((j + 1 : ℕ) : ℝ) * τ = j * τ + τ := by push_cast; ring
      ⟨hstep.choose, by rw [hcast]; exact hstep.choose_spec.2⟩
  have hcompat_succ : ∀ k : ℕ, EqOn (step (k + 1)).1 (step k).1 (Iic ((k : ℝ) * τ)) := fun k ↦
    (exists_neutral_step_Icc D A B hτ (mul_nonneg (Nat.cast_nonneg k) hτ.le)
      (step k).2).choose_spec.1
  have hcompat : ∀ {m k : ℕ}, m ≤ k → EqOn (step k).1 (step m).1 (Iic ((m : ℝ) * τ)) := by
    intro m k hmk; induction k, hmk using Nat.le_induction with
    | base => exact eqOn_refl _ _
    | succ k hmk ih => exact fun s hs ↦ (hcompat_succ k (hs.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hmk) hτ.le))).trans (ih hs)
  let Y : ℝ → EuclideanSpace ℝ n := fun t ↦ if t ≤ 0 then φ t else (step (⌊t / τ⌋₊ + 1)).1 t
  have hY_agree : ∀ m : ℕ, EqOn Y (step m).1 (Icc (-τ) ((m : ℝ) * τ)) := fun m t ht ↦ by
    by_cases ht0 : t ≤ 0
    · simp only [Y, ht0, ↓reduceIte]; exact ((step m).2.1 ⟨ht.1, ht0⟩).symm
    · simp only [Y, ht0, ↓reduceIte]
      let r : ℕ := ⌊t / τ⌋₊ + 1
      have htr : t ≤ (r : ℝ) * τ :=
        ((div_lt_iff₀ hτ).mp (by dsimp [r]; push_cast; exact Nat.lt_floor_add_one (t / τ))).le
      rcases le_total r m with hrm | hmr
      · exact (hcompat hrm htr).symm
      · exact hcompat hmr ht.2
  have hY_cont : ContinuousOn Y (Ici (-τ)) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt (t / τ)
    have htm : t < (m : ℝ) * τ := (div_lt_iff₀ hτ).mp hm
    exact (((step m).2.2.1.congr (hY_agree m)) t ⟨ht, htm.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt htm)
  refine ⟨Y, fun t ht ↦ by simp [Y, ht.2], hY_cont, fun t ht ↦ ?_⟩
  let m : ℕ := ⌊t / τ⌋₊ + 1
  have htm : t ≤ (m : ℝ) * τ :=
    ((div_lt_iff₀ hτ).mp (by dsimp [m]; push_cast; exact Nat.lt_floor_add_one (t / τ))).le
  have h0m : (0 : ℝ) ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.le
  rw [hY_agree m ⟨by linarith, htm⟩, hY_agree m ⟨by linarith, by linarith⟩,
    hY_agree m ⟨by linarith, h0m⟩, hY_agree m ⟨le_rfl, by linarith⟩, (step m).2.2.2 t ⟨ht, htm⟩]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs; dsimp only [neutralRhs]
  rw [hY_agree m ⟨by linarith [hs.1], hs.2.trans htm⟩,
    hY_agree m ⟨by linarith [hs.1], by linarith [hs.2, htm]⟩]

end HaleNeutralSol

section ChenStability

private lemma hasDerivWithinAt_delay_integral {h : ℝ → ℝ} {τ t : ℝ} (hτ : 0 ≤ τ)
    (hh : ContinuousOn h (Ici (-τ))) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ u in (s - τ)..s, h u) (h t - h (t - τ)) (Ici 0) t := by
  have hd := hasDerivWithinAt_dampedDelayIntegral hτ hh (H := 0) continuousOn_const ht
  have heq : dampedDelayIntegral h 0 τ = fun s ↦ ∫ u in (s - τ)..s, h u := by
    ext s; simp [dampedDelayIntegral_def]
  exact (hd.congr_deriv (by simp)).congr (fun s _ ↦ (congrFun heq s).symm) (congrFun heq t).symm

private lemma hasDerivWithinAt_krasovskii_kernel {g : ℝ → ℝ} {τ t : ℝ} (hτ : 0 ≤ τ)
    (hg : ContinuousOn g (Ici (-τ))) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ u in (s - τ)..s, (u + τ - s) * g u)
      (τ * g t - ∫ u in (t - τ)..t, g u) (Ici 0) t := by
  let g₁ : ℝ → ℝ := fun u ↦ (u + τ) * g u
  have hg₁ : ContinuousOn g₁ (Ici (-τ)) := (continuousOn_id.add continuousOn_const).mul hg
  have hd₁ := hasDerivWithinAt_delay_integral hτ hg₁ ht
  have hd₂ := (hasDerivWithinAt_id t (Ici 0)).mul (hasDerivWithinAt_delay_integral hτ hg ht)
  have heq : ∀ s ∈ Ici (0 : ℝ), (∫ u in (s - τ)..s, (u + τ - s) * g u) =
      (∫ u in (s - τ)..s, g₁ u) - s * ∫ u in (s - τ)..s, g u := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs
    have hsub : uIcc (s - τ) s ⊆ Ici (-τ) := by
      rw [uIcc_of_le (by linarith)]; exact fun u hu ↦ mem_Ici.mpr (by linarith [hu.1])
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hg₁.mono hsub).intervalIntegrable ((hg.mono hsub).intervalIntegrable.const_mul s)]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [g₁]; ring
  exact ((hd₁.sub hd₂).congr_deriv (by dsimp [g₁]; ring)).congr heq (heq t ht)

private lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  let L : ℝ := b - a
  let I : ℝ := ∫ s in a..b, f s
  have hf_i : IntervalIntegrable f volume a b := (uIcc_of_le hab.le ▸ hf).intervalIntegrable
  have hf2_i : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b :=
    (uIcc_of_le hab.le ▸ hf.pow 2).intervalIntegrable
  have hnn : 0 ≤ ∫ s in a..b, (L * f s - I) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hexp : (∫ s in a..b, (L * f s - I) ^ 2) = L * (L * (∫ s in a..b, (f s) ^ 2) - I ^ 2) := by
    have hc : (∫ s in a..b, (L * f s - I) ^ 2) =
        ∫ s in a..b, ((L ^ 2 * (f s) ^ 2 - (2 * L * I) * f s) + I ^ 2) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hc, intervalIntegral.integral_add ((hf2_i.const_mul _).sub (hf_i.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (hf2_i.const_mul _)
      (hf_i.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [L, I]; ring
  nlinarith [nonneg_of_mul_nonneg_right (hexp ▸ hnn) (sub_pos.mpr hab)]

private lemma mul_le_half_sq_add {c x y : ℝ} (hc : 0 ≤ c) :
    x * (c * y) ≤ (c / 2) * x ^ 2 + (c / 2) * y ^ 2 := by nlinarith [sq_nonneg (x - y)]

private lemma add_three_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable abbrev opNorm2 (M : Matrix n n ℝ) : ℝ := ‖Matrix.toLpCLM 2 M‖

private lemma inner_toLpCLM_two_mul_left (M N : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪Matrix.toLpCLM 2 N x, Matrix.toLpCLM 2 M y⟫_ℝ = ⟪y, Matrix.toLpCLM 2 (Mᵀ * N) x⟫_ℝ := by
  rw [Matrix.toLpCLM_mul, ContinuousLinearMap.comp_apply, real_inner_comm, PiLp.inner_apply,
    PiLp.inner_apply]
  simp only [Matrix.toLpCLM_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  have hdot : (N *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ y.ofLp) = (Mᵀ *ᵥ (N *ᵥ x.ofLp)) ⬝ᵥ y.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simpa only [dotProduct, mul_comm] using hdot

private lemma norm_integral_toLpCLM_le (B : Matrix n n ℝ) {τ t : ℝ} (hτ : 0 ≤ τ)
    {Y : ℝ → EuclideanSpace ℝ n} (hY : ContinuousOn Y (Icc (t - τ) t)) :
    ‖∫ u in (t - τ)..t, Matrix.toLpCLM 2 B (Y u)‖ ≤ opNorm2 B * ∫ u in (t - τ)..t, ‖Y u‖ := by
  have hle : t - τ ≤ t := by linarith
  have hBY : IntervalIntegrable (fun u ↦ Matrix.toLpCLM 2 B (Y u)) volume (t - τ) t :=
    (uIcc_of_le hle ▸ (Matrix.toLpCLM 2 B).continuous.comp_continuousOn hY).intervalIntegrable
  have hnY : IntervalIntegrable (fun u ↦ ‖Y u‖) volume (t - τ) t :=
    (uIcc_of_le hle ▸ continuous_norm.comp_continuousOn hY).intervalIntegrable
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
  simpa only [intervalIntegral.integral_const_mul] using
    intervalIntegral.integral_mono_on hle hBY.norm (hnY.const_mul _)
      fun u _ ↦ (Matrix.toLpCLM 2 B).le_opNorm (Y u)

private lemma norm_neutralDiffOp_bounds (D B : Matrix n n ℝ) {τ t : ℝ} (hτ : 0 ≤ τ)
    {Y : ℝ → EuclideanSpace ℝ n} (hY : ContinuousOn Y (Icc (t - τ) t)) :
    ‖neutralDiffOp D B τ Y t‖ ≤ ‖Y t‖ + opNorm2 D * ‖Y (t - τ)‖ +
        opNorm2 B * (∫ u in (t - τ)..t, ‖Y u‖) ∧
      ‖Y t‖ ≤ ‖neutralDiffOp D B τ Y t‖ + opNorm2 D * ‖Y (t - τ)‖ +
        opNorm2 B * ∫ u in (t - τ)..t, ‖Y u‖ := by
  have hi := norm_integral_toLpCLM_le B hτ hY
  have hD := (Matrix.toLpCLM 2 D).le_opNorm (Y (t - τ))
  have h1 : ‖neutralDiffOp D B τ Y t‖ ≤ (‖Y t‖ + ‖Matrix.toLpCLM 2 D (Y (t - τ))‖) +
      ‖∫ u in (t - τ)..t, Matrix.toLpCLM 2 B (Y u)‖ := by
    rw [neutralDiffOp_apply]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hY_eq : Y t = (neutralDiffOp D B τ Y t + Matrix.toLpCLM 2 D (Y (t - τ))) -
      ∫ u in (t - τ)..t, Matrix.toLpCLM 2 B (Y u) := by rw [neutralDiffOp_apply]; abel
  have h2 : ‖Y t‖ ≤ (‖neutralDiffOp D B τ Y t‖ + ‖Matrix.toLpCLM 2 D (Y (t - τ))‖) +
      ‖∫ u in (t - τ)..t, Matrix.toLpCLM 2 B (Y u)‖ := by
    rw [hY_eq]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact ⟨by linarith, by linarith⟩

private lemma neutral_pointwise_bounds (D A B : Matrix n n ℝ) {τ t : ℝ} (hτ : 0 < τ)
    {Y : ℝ → EuclideanSpace ℝ n} (hY : ContinuousOn Y (Icc (t - τ) t)) :
    let M := A + B
    let Z := neutralDiffOp D B τ Y t
    ⟪Z, Matrix.toLpCLM 2 M (Y t)⟫_ℝ ≤
      (M.lpLogNorm 2 + opNorm2 (Mᵀ * D) / 2 + τ * opNorm2 (Mᵀ * B) / 2) * ‖Y t‖ ^ 2 +
        (opNorm2 (Mᵀ * D) / 2) * ‖Y (t - τ)‖ ^ 2 +
        (opNorm2 (Mᵀ * B) / 2) * (∫ u in (t - τ)..t, ‖Y u‖ ^ 2) ∧
    ‖Z‖ ^ 2 ≤ 3 * ‖Y t‖ ^ 2 + 3 * opNorm2 D ^ 2 * ‖Y (t - τ)‖ ^ 2 +
      3 * opNorm2 B ^ 2 * τ * ∫ u in (t - τ)..t, ‖Y u‖ ^ 2 := by
  intro M Z
  let LM := Matrix.toLpCLM 2 M
  let LB := Matrix.toLpCLM 2 B
  have hle : t - τ ≤ t := by linarith
  have hBY_int : IntervalIntegrable (fun u ↦ LB (Y u)) volume (t - τ) t :=
    (uIcc_of_le hle ▸ LB.continuous.comp_continuousOn hY).intervalIntegrable
  have hnY2_int : IntervalIntegrable (fun u ↦ ‖Y u‖ ^ 2) volume (t - τ) t :=
    (uIcc_of_le hle ▸ (continuous_norm.comp_continuousOn hY).pow 2).intervalIntegrable
  constructor
  · have hexpZ : ⟪Z, LM (Y t)⟫_ℝ =
        ⟪Y t, LM (Y t)⟫_ℝ - ⟪Matrix.toLpCLM 2 D (Y (t - τ)), LM (Y t)⟫_ℝ +
          ⟪∫ u in (t - τ)..t, LB (Y u), LM (Y t)⟫_ℝ := by
      change ⟪(Y t - Matrix.toLpCLM 2 D (Y (t - τ))) + ∫ u in (t - τ)..t, LB (Y u), LM (Y t)⟫_ℝ = _
      rw [inner_add_left, inner_sub_left]
    have h1 : ⟪Y t, LM (Y t)⟫_ℝ ≤ M.lpLogNorm 2 * ‖Y t‖ ^ 2 := by
      simpa only [Matrix.lpLogNorm_def, LM] using
        ContinuousLinearMap.inner_le_logNorm_mul_norm_sq LM (Y t)
    have h2 : -⟪Matrix.toLpCLM 2 D (Y (t - τ)), LM (Y t)⟫_ℝ ≤
        (opNorm2 (Mᵀ * D) / 2) * ‖Y t‖ ^ 2 + (opNorm2 (Mᵀ * D) / 2) * ‖Y (t - τ)‖ ^ 2 := by
      rw [inner_toLpCLM_two_mul_left M D (Y (t - τ)) (Y t)]
      exact ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((Matrix.toLpCLM 2 (Mᵀ * D)).le_opNorm _)
          (norm_nonneg _)))).trans (mul_le_half_sq_add (norm_nonneg _))
    have h3 : ⟪∫ u in (t - τ)..t, LB (Y u), LM (Y t)⟫_ℝ ≤
        (τ * opNorm2 (Mᵀ * B) / 2) * ‖Y t‖ ^ 2 +
          (opNorm2 (Mᵀ * B) / 2) * ∫ u in (t - τ)..t, ‖Y u‖ ^ 2 := by
      rw [real_inner_comm, ← innerSL_apply_apply ℝ (LM (Y t)),
        ← (innerSL ℝ (LM (Y t))).intervalIntegral_comp_comm hBY_int]
      have hL_cont : ContinuousOn (fun u ↦ (innerSL ℝ (LM (Y t))) (LB (Y u))) (uIcc (t - τ) t) :=
        uIcc_of_le hle ▸
          (innerSL ℝ (LM (Y t))).continuous.comp_continuousOn (LB.continuous.comp_continuousOn hY)
      have hle_int := intervalIntegral.integral_mono_on hle hL_cont.intervalIntegrable
        (intervalIntegrable_const.add (hnY2_int.const_mul _)) fun u _ ↦ by
          change ⟪LM (Y t), LB (Y u)⟫_ℝ ≤ (opNorm2 (Mᵀ * B) / 2) * ‖Y t‖ ^ 2 +
            (opNorm2 (Mᵀ * B) / 2) * ‖Y u‖ ^ 2
          rw [real_inner_comm, inner_toLpCLM_two_mul_left M B (Y u) (Y t)]
          exact ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((Matrix.toLpCLM 2 (Mᵀ * B)).le_opNorm _) (norm_nonneg _))).trans
            (mul_le_half_sq_add (norm_nonneg _))
      rw [intervalIntegral.integral_add intervalIntegrable_const (hnY2_int.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
        show t - (t - τ) = τ by ring] at hle_int
      linarith
    linarith
  · let I₁ : ℝ := ∫ u in (t - τ)..t, ‖Y u‖
    have htri := (norm_neutralDiffOp_bounds D B hτ.le hY).1
    have hZ2 : ‖Z‖ ^ 2 ≤ 3 * ‖Y t‖ ^ 2 + 3 * opNorm2 D ^ 2 * ‖Y (t - τ)‖ ^ 2 +
        3 * ‖LB‖ ^ 2 * I₁ ^ 2 :=
      ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (add_three_sq_le ‖Y t‖ (opNorm2 D * ‖Y (t - τ)‖) (‖LB‖ * I₁))).trans_eq (by ring)
    have hcs_int : I₁ ^ 2 ≤ τ * ∫ u in (t - τ)..t, ‖Y u‖ ^ 2 := by
      simpa only [I₁, Function.comp_apply, show t - (t - τ) = τ by ring] using
        sq_intervalIntegral_le (by linarith : t - τ < t) (continuous_norm.comp_continuousOn hY)
    linarith [mul_le_mul_of_nonneg_left hcs_int (by positivity : 0 ≤ 3 * ‖LB‖ ^ 2)]

/-- **Automatic Schur stability of `D`** when `τ > 0` and `τ * ‖B‖₂ + ‖D‖₂ < 1`. -/
theorem isSchurStable_of_delay_norm_lt_one {D B : Matrix n n ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hBD : τ * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 D‖ < 1) : D.IsSchurStable := by
  have hD_lt : opNorm2 D < 1 := by linarith [mul_nonneg hτ.le (norm_nonneg (Matrix.toLpCLM 2 B))]
  let γ : ℝ := max (opNorm2 D) (1 / 2)
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_right (by norm_num), max_lt hD_lt (by norm_num)⟩
  rw [Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
  refine ⟨1, zero_lt_one, γ, hγ, fun k x ↦ ?_⟩
  have hpow : ∀ m : ℕ, ‖Matrix.toLpCLM 2 (D ^ m) (WithLp.toLp 2 x)‖ ≤
      γ ^ m * ‖WithLp.toLp 2 x‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.toLpCLM_mul, ContinuousLinearMap.comp_apply, pow_succ']
      exact ((Matrix.toLpCLM 2 D).le_opNorm _).trans
        ((mul_le_mul (le_max_left _ _) ih (norm_nonneg _) hγ.1.le).trans_eq (mul_assoc _ _ _).symm)
  simpa only [one_mul, Matrix.toLpCLM_apply, WithLp.ofLp_toLp] using hpow k

/-- **Automatic Hurwitz stability of `A + B`** under the logarithmic-norm dissipation condition. -/
theorem isHurwitzStable_add_of_lpLogNorm_lt_zero {D A B : Matrix n n ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hmu : (A + B).lpLogNorm 2 + τ * ‖Matrix.toLpCLM 2 ((A + B)ᵀ * B)‖ +
      ‖Matrix.toLpCLM 2 ((A + B)ᵀ * D)‖ < 0) : (A + B).IsHurwitzStable := by
  by_cases hne : Nonempty n
  · have hlog : (A + B).lpLogNorm 2 < 0 := by
      linarith [mul_nonneg hτ.le (norm_nonneg (Matrix.toLpCLM 2 ((A + B)ᵀ * B))),
        norm_nonneg (Matrix.toLpCLM 2 ((A + B)ᵀ * D))]
    exact (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero (A + B)).mpr
      ((spectralAbscissa_le_lpLogNorm_two (A + B)).trans_lt hlog)
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Matrix.isHurwitzStable_iff]; intro z hz; simp [Matrix.charpoly] at hz

/-- **Negative spectral abscissa of `A + B`** on nonempty index sets. -/
theorem spectralAbscissa_add_lt_zero_of_lpLogNorm_lt_zero [Nonempty n] {D A B : Matrix n n ℝ}
    {τ : ℝ} (hτ : 0 < τ)
    (hmu : (A + B).lpLogNorm 2 + τ * ‖Matrix.toLpCLM 2 ((A + B)ᵀ * B)‖ +
      ‖Matrix.toLpCLM 2 ((A + B)ᵀ * D)‖ < 0) : (A + B).spectralAbscissa < 0 :=
  (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero (A + B)).mp
    (isHurwitzStable_add_of_lpLogNorm_lt_zero hτ hmu)

private lemma krasovskii_init_bound (D B : Matrix n n ℝ) {τ σ pD pB : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hpD : 0 ≤ pD) (hpB : 0 ≤ pB) {Y : ℝ → EuclideanSpace ℝ n}
    (hY0 : ContinuousOn Y (Icc (-τ) 0)) :
    let g := fun s ↦ Real.exp (2 * σ * s) * ‖Y s‖ ^ 2
    2 * ((1 / 2 : ℝ) * ‖neutralDiffOp D B τ Y 0‖ ^ 2 + pD * (∫ u in (-τ)..(0 : ℝ), g u) +
        pB * ∫ u in (-τ)..(0 : ℝ), (u + τ - 0) * g u) ≤
      (Real.sqrt ((1 + opNorm2 D + τ * opNorm2 B) ^ 2 + 2 * pD * τ + 2 * pB * τ ^ 2 + 1) *
        historySupNorm τ Y) ^ 2 := by
  intro g
  let M₀ : ℝ := historySupNorm τ Y
  have hY_init : ∀ s ∈ Icc (-τ) 0, ‖Y s‖ ≤ M₀ := fun s hs ↦ norm_apply_le_historySupNorm hY0 hs
  have hY0' : ContinuousOn Y (Icc ((0 : ℝ) - τ) 0) := by simpa only [zero_sub] using hY0
  have hint_M : ∫ u in (-τ)..(0 : ℝ), ‖Y u‖ ≤ τ * M₀ :=
    (intervalIntegral.integral_mono_on (by linarith)
      (uIcc_of_le (by linarith : -τ ≤ 0) ▸ continuous_norm.comp_continuousOn hY0).intervalIntegrable
      intervalIntegrable_const hY_init).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hZ0_le : ‖neutralDiffOp D B τ Y 0‖ ≤ (1 + opNorm2 D + τ * opNorm2 B) * M₀ := by
    have hbnd := (norm_neutralDiffOp_bounds D B hτ.le hY0').1; rw [zero_sub] at hbnd
    linarith [hY_init 0 ⟨by linarith, le_rfl⟩,
      mul_le_mul_of_nonneg_left (hY_init (-τ) ⟨le_rfl, by linarith⟩)
        (norm_nonneg (Matrix.toLpCLM 2 D)),
      mul_le_mul_of_nonneg_left hint_M (norm_nonneg (Matrix.toLpCLM 2 B))]
  have hg_cont : ContinuousOn g (Icc (-τ) 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_norm.comp_continuousOn hY0).pow 2)
  have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hg_init : ∀ u ∈ Icc (-τ) 0, g u ≤ M₀ ^ 2 := fun u hu ↦
    (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hu.2]))
      (pow_le_pow_left₀ (norm_nonneg _) (hY_init u hu) 2) (sq_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hi₂ : ∫ u in (-τ)..(0 : ℝ), g u ≤ τ * M₀ ^ 2 :=
    (intervalIntegral.integral_mono_on (by linarith)
      (uIcc_of_le (by linarith : -τ ≤ 0) ▸ hg_cont).intervalIntegrable
      intervalIntegrable_const hg_init).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hg1_i : IntervalIntegrable (fun u ↦ (u + τ - 0) * g u) volume (-τ) 0 :=
    (uIcc_of_le (by linarith : -τ ≤ 0) ▸
      (((continuousOn_id.add continuousOn_const).sub continuousOn_const).mul
        hg_cont)).intervalIntegrable
  have hi₃ : ∫ u in (-τ)..(0 : ℝ), (u + τ - 0) * g u ≤ τ ^ 2 * M₀ ^ 2 :=
    (intervalIntegral.integral_mono_on (by linarith) hg1_i intervalIntegrable_const
      fun u hu ↦ mul_le_mul (by linarith [hu.2]) (hg_init u hu) (hg_nn u) hτ.le).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hZ0_sq : ‖neutralDiffOp D B τ Y 0‖ ^ 2 ≤ (1 + opNorm2 D + τ * opNorm2 B) ^ 2 * M₀ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hZ0_le 2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hi₂ hpD, mul_le_mul_of_nonneg_left hi₃ hpB, sq_nonneg M₀]

private lemma neutral_krasovskii_decay (D A B : Matrix n n ℝ) {τ σ pD pB : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ)
    (hpD : (opNorm2 ((A + B)ᵀ * D) / 2 + 3 * σ * opNorm2 D ^ 2) * Real.exp (2 * σ * τ) = pD)
    (hpB : (opNorm2 ((A + B)ᵀ * B) / 2 + 3 * σ * opNorm2 B ^ 2 * τ) * Real.exp (2 * σ * τ) = pB)
    (hΦ : (A + B).lpLogNorm 2 + opNorm2 ((A + B)ᵀ * D) / 2 + τ * opNorm2 ((A + B)ᵀ * B) / 2 +
      3 * σ + pD + τ * pB ≤ 0)
    {Y : ℝ → EuclideanSpace ℝ n} (hY : IsNeutralHaleSol D A B τ Y) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (σ * t) * ‖neutralDiffOp D B τ Y t‖ ≤
      Real.sqrt ((1 + opNorm2 D + τ * opNorm2 B) ^ 2 + 2 * pD * τ + 2 * pB * τ ^ 2 + 1) *
        historySupNorm τ Y := by
  have hpD_nn : 0 ≤ pD := hpD ▸ by positivity
  have hpB_nn : 0 ≤ pB := hpB ▸ by positivity
  let Z : ℝ → EuclideanSpace ℝ n := neutralDiffOp D B τ Y
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * σ * s) * ‖Y s‖ ^ 2
  have hg_cont : ContinuousOn g (Ici (-τ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_norm.comp_continuousOn hY.continuousOn).pow 2)
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  let W₁ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.exp (2 * σ * s) * ‖Z s‖ ^ 2
  let W₂ : ℝ → ℝ := fun s ↦ pD * ∫ u in (s - τ)..s, g u
  let W₃ : ℝ → ℝ := fun s ↦ pB * ∫ u in (s - τ)..s, (u + τ - s) * g u
  let W : ℝ → ℝ := fun s ↦ W₁ s + W₂ s + W₃ s
  let W' : ℝ → ℝ := fun s ↦ σ * Real.exp (2 * σ * s) * ‖Z s‖ ^ 2 +
    Real.exp (2 * σ * s) * ⟪Z s, Matrix.toLpCLM 2 (A + B) (Y s)⟫_ℝ +
    pD * (g s - g (s - τ)) + pB * (τ * g s - ∫ u in (s - τ)..s, g u)
  have hW_deriv : ∀ r ≥ 0, HasDerivWithinAt W (W' r) (Ici 0) r := fun r hr ↦ by
    have hdZ := hY.hasDerivWithinAt_neutralDiffOp hτ.le hr
    have hdZ_sq : HasDerivWithinAt (fun s ↦ ‖Z s‖ ^ 2)
        (2 * ⟪Z r, Matrix.toLpCLM 2 (A + B) (Y r)⟫_ℝ) (Ici 0) r := by
      simp_rw [fun s ↦ (real_inner_self_eq_norm_sq (Z s)).symm]
      exact (hdZ.inner ℝ hdZ).congr_deriv
        (by rw [real_inner_comm (Matrix.toLpCLM 2 (A + B) (Y r))]; ring)
    have hd_arg : HasDerivWithinAt (fun s ↦ 2 * σ * s) (2 * σ) (Ici 0) r :=
      ((hasDerivWithinAt_id r (Ici 0)).const_mul (2 * σ)).congr_deriv (mul_one _)
    have hd_exp : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * Real.exp (2 * σ * s))
        (σ * Real.exp (2 * σ * r)) (Ici 0) r :=
      (hd_arg.exp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd₁ : HasDerivWithinAt W₁ (σ * Real.exp (2 * σ * r) * ‖Z r‖ ^ 2 +
        Real.exp (2 * σ * r) * ⟪Z r, Matrix.toLpCLM 2 (A + B) (Y r)⟫_ℝ) (Ici 0) r :=
      (hd_exp.mul hdZ_sq).congr_deriv (by ring)
    exact (hd₁.add ((hasDerivWithinAt_delay_integral hτ.le hg_cont hr).const_mul pD)).add
      ((hasDerivWithinAt_krasovskii_kernel hτ.le hg_cont hr).const_mul pB)
  have hW'_np : ∀ r ≥ 0, W' r ≤ 0 := fun r hr ↦ by
    have hY_r : ContinuousOn Y (Icc (r - τ) r) :=
      hY.continuousOn.mono fun u hu ↦ mem_Ici.mpr (by linarith [hu.1])
    obtain ⟨hZ_in, hZ_sq⟩ := neutral_pointwise_bounds D A B hτ hY_r
    have hexp_sh : Real.exp (2 * σ * r) * ‖Y (r - τ)‖ ^ 2 = Real.exp (2 * σ * τ) * g (r - τ) := by
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_i : Real.exp (2 * σ * r) * (∫ u in (r - τ)..r, ‖Y u‖ ^ 2) ≤
        Real.exp (2 * σ * τ) * ∫ u in (r - τ)..r, g u := by
      have hle : r - τ ≤ r := by linarith
      have hnY2_i : IntervalIntegrable (fun u ↦ ‖Y u‖ ^ 2) volume (r - τ) r :=
        (uIcc_of_le hle ▸ (continuous_norm.comp_continuousOn hY_r).pow 2).intervalIntegrable
      have hg_sub : uIcc (r - τ) r ⊆ Ici (-τ) :=
        uIcc_of_le hle ▸ fun u hu ↦ mem_Ici.mpr (by linarith [hu.1])
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle (hnY2_i.const_mul _)
        ((hg_cont.mono hg_sub).intervalIntegrable.const_mul _) fun u hu ↦ ?_
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hu.1])) (sq_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hZ_in (Real.exp_nonneg (2 * σ * r))
    have hm2 := mul_le_mul_of_nonneg_left hZ_sq (mul_nonneg hσ.le (Real.exp_nonneg (2 * σ * r)))
    have hm3 : (opNorm2 ((A + B)ᵀ * B) / 2 + 3 * σ * opNorm2 B ^ 2 * τ) *
        (Real.exp (2 * σ * r) * ∫ u in (r - τ)..r, ‖Y u‖ ^ 2) ≤ pB * ∫ u in (r - τ)..r, g u :=
      (mul_le_mul_of_nonneg_left hexp_i
        (by positivity : 0 ≤ opNorm2 ((A + B)ᵀ * B) / 2 + 3 * σ * opNorm2 B ^ 2 * τ)).trans_eq
        (by rw [← hpB]; ring)
    have hm_sh : (opNorm2 ((A + B)ᵀ * D) / 2 + 3 * σ * opNorm2 D ^ 2) *
        (Real.exp (2 * σ * r) * ‖Y (r - τ)‖ ^ 2) = pD * g (r - τ) := by
      rw [hexp_sh, ← mul_assoc, hpD]
    have hmul_Φ := mul_nonpos_of_nonpos_of_nonneg hΦ (hg_nn r)
    dsimp only [W', Z, g] at hm1 hm2 hm3 hm_sh hmul_Φ ⊢
    linarith [show Real.exp (2 * σ * r) * (opNorm2 ((A + B)ᵀ * D) / 2 * ‖Y (r - τ)‖ ^ 2) +
        σ * Real.exp (2 * σ * r) * (3 * opNorm2 D ^ 2 * ‖Y (r - τ)‖ ^ 2) =
        (opNorm2 ((A + B)ᵀ * D) / 2 + 3 * σ * opNorm2 D ^ 2) *
          (Real.exp (2 * σ * r) * ‖Y (r - τ)‖ ^ 2) by ring,
      show Real.exp (2 * σ * r) * (opNorm2 ((A + B)ᵀ * B) / 2 * ∫ u in (r - τ)..r, ‖Y u‖ ^ 2) +
          σ * Real.exp (2 * σ * r) * (3 * opNorm2 B ^ 2 * τ * ∫ u in (r - τ)..r, ‖Y u‖ ^ 2) =
        (opNorm2 ((A + B)ᵀ * B) / 2 + 3 * σ * opNorm2 B ^ 2 * τ) *
          (Real.exp (2 * σ * r) * ∫ u in (r - τ)..r, ‖Y u‖ ^ 2) by ring]
  have hW_anti : AntitoneOn W (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun r hr ↦ (hW_deriv r hr).continuousWithinAt)
      (fun r hr ↦ by rw [interior_Ici] at hr ⊢; exact (hW_deriv r hr.le).mono Ioi_subset_Ici_self)
      (fun r hr ↦ by rw [interior_Ici] at hr; exact hW'_np r hr.le)
  let CZ := Real.sqrt ((1 + opNorm2 D + τ * opNorm2 B) ^ 2 + 2 * pD * τ + 2 * pB * τ ^ 2 + 1)
  have hW0_le' : 2 * W 0 ≤ (CZ * historySupNorm τ Y) ^ 2 := by
    have h0 := krasovskii_init_bound D B hτ hσ hpD_nn hpB_nn
      (hY.continuousOn.mono Icc_subset_Ici_self)
    simpa only [W, W₁, W₂, W₃, Z, g, CZ, zero_sub, mul_zero, Real.exp_zero, mul_one] using h0
  have hW2_nn : 0 ≤ W₂ t := mul_nonneg hpD_nn
    (intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hg_nn u)
  have hW3_nn : 0 ≤ W₃ t := mul_nonneg hpB_nn
    (intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
      mul_nonneg (by linarith [hu.1]) (hg_nn u))
  have hWt_le : W t ≤ W 0 := hW_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hlhs : (Real.exp (σ * t) * ‖Z t‖) ^ 2 = 2 * W₁ t := by
    dsimp only [W₁]
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (σ * t) = 2 * σ * t by push_cast; ring]; ring
  exact le_of_sq_le_sq (hlhs ▸ (by linarith : 2 * W₁ t ≤ 2 * W 0).trans hW0_le')
    (mul_nonneg (Real.sqrt_nonneg _) (historySupNorm_nonneg τ Y))

/-- **Chen--Lien--Fan--Cheng delay-dependent exponential stability theorem** (2000) for Hale
linear neutral delay systems. -/
theorem exists_exp_decay_of_neutralHale (D A B : Matrix n n ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hBD : τ * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 D‖ < 1)
    (hmu : (A + B).lpLogNorm 2 + τ * ‖Matrix.toLpCLM 2 ((A + B)ᵀ * B)‖ +
      ‖Matrix.toLpCLM 2 ((A + B)ᵀ * D)‖ < 0) :
    ∃ κ > 0, ∃ σ > 0, ∀ Y : ℝ → EuclideanSpace ℝ n,
      IsNeutralHaleSol D A B τ Y →
      ∀ t : ℝ, 0 ≤ t → ‖Y t‖ ≤ historySupNorm τ Y * κ * Real.exp (-σ * t) := by
  let b : ℝ := opNorm2 B
  let d : ℝ := opNorm2 D
  let cB : ℝ := opNorm2 ((A + B)ᵀ * B)
  let cD : ℝ := opNorm2 ((A + B)ᵀ * D)
  let pD_fn (σ : ℝ) : ℝ := (cD / 2 + 3 * σ * d ^ 2) * Real.exp (2 * σ * τ)
  let pB_fn (σ : ℝ) : ℝ := (cB / 2 + 3 * σ * b ^ 2 * τ) * Real.exp (2 * σ * τ)
  let Φ (σ : ℝ) : ℝ := (A + B).lpLogNorm 2 + cD / 2 + τ * cB / 2 + 3 * σ + pD_fn σ + τ * pB_fn σ
  let Ψ (σ : ℝ) : ℝ := (d + τ * b) * Real.exp (σ * τ)
  have hΦ_cont : Continuous Φ := by dsimp [Φ, pD_fn, pB_fn]; fun_prop
  have hΨ_cont : Continuous Ψ := by dsimp [Ψ]; fun_prop
  have hΦ0 : Φ 0 < 0 := by
    have h0 : Φ 0 = (A + B).lpLogNorm 2 + τ * cB + cD := by dsimp [Φ, pD_fn, pB_fn]; norm_num; ring
    exact h0.trans_lt hmu
  have hΨ0 : Ψ 0 < 1 := (show Ψ 0 = τ * b + d by dsimp [Ψ]; norm_num; ring).trans_lt hBD
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
    ((hΦ_cont.tendsto 0).eventually (gt_mem_nhds hΦ0)).and
      ((hΨ_cont.tendsto 0).eventually (gt_mem_nhds hΨ0))
  let σ : ℝ := δ / 2
  have hσ_pos : 0 < σ := half_pos hδ_pos
  have hσ_spec : Φ σ < 0 ∧ Ψ σ < 1 := hδ (y := σ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ_pos]; exact half_lt_self hδ_pos)
  let pD : ℝ := pD_fn σ
  let pB : ℝ := pB_fn σ
  let q : ℝ := Ψ σ
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hσ_spec.2
  let CZ : ℝ := Real.sqrt ((1 + d + τ * b) ^ 2 + 2 * pD * τ + 2 * pB * τ ^ 2 + 1)
  have hCZ_ge_one : 1 ≤ CZ := Real.sqrt_one ▸ Real.sqrt_le_sqrt
    (by linarith [show 0 ≤ (1 + d + τ * b) ^ 2 + 2 * pD * τ + 2 * pB * τ ^ 2 by positivity])
  let κ : ℝ := CZ / (1 - q)
  have hκ_ge_one : 1 ≤ κ := (le_div_iff₀ h1q_pos).mpr
    (by linarith [show 0 ≤ q by dsimp [q, Ψ, d, b]; positivity])
  refine ⟨κ, zero_lt_one.trans_le hκ_ge_one, σ, hσ_pos, fun Y hY T hT ↦ ?_⟩
  let M₀ : ℝ := historySupNorm τ Y
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (σ * s) * ‖Y s‖
  have hψ_cont : ContinuousOn ψ (Icc (-τ) T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuous_norm.comp_continuousOn hY.continuousOn)).mono Icc_subset_Ici_self
  obtain ⟨tStar, htStar_mem, htStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, by linarith, hT⟩ hψ_cont
  have hψ_star_le : ψ tStar ≤ κ * M₀ := by
    by_cases ht0 : tStar ≤ 0
    · have hinit := norm_apply_le_historySupNorm
        (hY.continuousOn.mono Icc_subset_Ici_self) ⟨htStar_mem.1, ht0⟩
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) hinit (norm_nonneg _)
        zero_le_one).trans (mul_le_mul_of_nonneg_right hκ_ge_one (historySupNorm_nonneg τ Y))
    · have ht_pos : 0 ≤ tStar := (not_le.mp ht0).le
      have hZ_dec : Real.exp (σ * tStar) * ‖neutralDiffOp D B τ Y tStar‖ ≤ CZ * M₀ :=
        neutral_krasovskii_decay D A B hτ hσ_pos rfl rfl hσ_spec.1.le hY ht_pos
      have hY_s : ContinuousOn Y (Icc (tStar - τ) tStar) :=
        hY.continuousOn.mono fun u hu ↦ mem_Ici.mpr (by linarith [hu.1])
      have hnY_i : IntervalIntegrable (fun u ↦ ‖Y u‖) volume (tStar - τ) tStar :=
        (uIcc_of_le (by linarith : tStar - τ ≤ tStar) ▸
          continuous_norm.comp_continuousOn hY_s).intervalIntegrable
      have hY_tri := (norm_neutralDiffOp_bounds D B hτ.le hY_s).2
      have hd_term : Real.exp (σ * tStar) * (d * ‖Y (tStar - τ)‖) ≤
          d * Real.exp (σ * τ) * ψ tStar := by
        have hrew : Real.exp (σ * tStar) * (d * ‖Y (tStar - τ)‖) =
            d * Real.exp (σ * τ) * ψ (tStar - τ) := by
          dsimp only [ψ]
          rw [show Real.exp (σ * tStar) = Real.exp (σ * τ) * Real.exp (σ * (tStar - τ))
            by rw [← Real.exp_add]; congr 1; ring]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (htStar_max ⟨by linarith, by linarith [htStar_mem.2]⟩)
          (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      have hb_term : Real.exp (σ * tStar) * (b * ∫ u in (tStar - τ)..tStar, ‖Y u‖) ≤
          τ * b * Real.exp (σ * τ) * ψ tStar := by
        rw [← mul_assoc, mul_comm (Real.exp (σ * tStar)) b, mul_assoc,
          ← intervalIntegral.integral_const_mul]
        have hint_le : ∫ u in (tStar - τ)..tStar, Real.exp (σ * tStar) * ‖Y u‖ ≤
            τ * Real.exp (σ * τ) * ψ tStar := by
          calc ∫ u in (tStar - τ)..tStar, Real.exp (σ * tStar) * ‖Y u‖
              ≤ ∫ _ in (tStar - τ)..tStar, Real.exp (σ * τ) * ψ tStar :=
                intervalIntegral.integral_mono_on (by linarith) (hnY_i.const_mul _)
                  intervalIntegrable_const fun u hu ↦ by
                    have hrew : Real.exp (σ * tStar) * ‖Y u‖ =
                        Real.exp (σ * (tStar - u)) * ψ u := by
                      dsimp only [ψ]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
                    rw [hrew]
                    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hu.1]))
                      (htStar_max ⟨by linarith [hu.1], hu.2.trans htStar_mem.2⟩)
                      (by dsimp only [ψ]; positivity) (Real.exp_nonneg _)
            _ = τ * Real.exp (σ * τ) * ψ tStar := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        exact (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)).trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_left hY_tri (Real.exp_nonneg (σ * tStar))
      have hψ_self : ψ tStar ≤ CZ * M₀ + q * ψ tStar := by
        dsimp only [ψ, q, Ψ, d, b] at hmul hd_term hb_term ⊢; linarith [hZ_dec]
      exact ((le_div_iff₀ h1q_pos).mpr (by linarith only [hψ_self] :
        ψ tStar * (1 - q) ≤ CZ * M₀)).trans_eq (by dsimp only [κ]; ring)
  have hψT_le : Real.exp (σ * T) * ‖Y T‖ ≤ κ * M₀ :=
    (htStar_max ⟨by linarith, le_rfl⟩).trans hψ_star_le
  have hmul_exp := mul_le_mul_of_nonneg_right hψT_le (Real.exp_nonneg (-σ * T))
  rw [mul_right_comm, ← Real.exp_add, show σ * T + -σ * T = 0 by ring, Real.exp_zero,
    one_mul] at hmul_exp
  exact hmul_exp.trans_eq (by ring)

/-- **Classical-derivative corollary of the Chen--Lien--Fan--Cheng stability theorem**. -/
theorem exists_exp_decay_of_neutralClassical (D A B : Matrix n n ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hBD : τ * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 D‖ < 1)
    (hmu : (A + B).lpLogNorm 2 + τ * ‖Matrix.toLpCLM 2 ((A + B)ᵀ * B)‖ +
      ‖Matrix.toLpCLM 2 ((A + B)ᵀ * D)‖ < 0) :
    ∃ κ > 0, ∃ σ > 0, ∀ Y Y' : ℝ → EuclideanSpace ℝ n,
      (∀ t : ℝ, HasDerivAt Y (Y' t) t) →
      (∀ t : ℝ, 0 ≤ t → Y' t - Matrix.toLpCLM 2 D (Y' (t - τ)) =
        Matrix.toLpCLM 2 A (Y t) + Matrix.toLpCLM 2 B (Y (t - τ))) →
      ∀ t : ℝ, 0 ≤ t → ‖Y t‖ ≤ historySupNorm τ Y * κ * Real.exp (-σ * t) := by
  obtain ⟨κ, hκ, σ, hσ, hdecay⟩ := exists_exp_decay_of_neutralHale D A B hτ hBD hmu
  exact ⟨κ, hκ, σ, hσ, fun Y Y' hderiv heq ↦ hdecay Y (IsNeutralHaleSol.of_hasDerivAt hderiv heq)⟩

end ChenStability

section Witnesses

/-- Coupled non-diagonal `2 × 2` drift matrix with `-3` on the diagonal and `±1` off-diagonal. -/
def coupledNeutralMatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -3 else if i = 0 then 1 else -1

/-- Definitional unfolding of `PaperLib.ODE.coupledNeutralMatrixA`. -/
theorem coupledNeutralMatrixA_def :
    coupledNeutralMatrixA =
      Matrix.of fun i j : Fin 2 ↦ if i = j then -3 else if i = 0 then 1 else -1 := by
  rfl

/-- Entrywise evaluation of `PaperLib.ODE.coupledNeutralMatrixA`. -/
@[grind =]
theorem coupledNeutralMatrixA_apply (i j : Fin 2) :
    coupledNeutralMatrixA i j = if i = j then -3 else if i = 0 then 1 else -1 := by
  rfl

/-- **Positive non-vacuity witness on `Fin 2`** satisfying all Chen--Lien--Fan--Cheng hypotheses. -/
theorem exists_exp_decay_coupledNeutralMatrixA :
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
    coupledNeutralMatrixA 0 1 ≠ 0 ∧
      (1 : ℝ) * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 D‖ < 1 ∧
      (coupledNeutralMatrixA + B).lpLogNorm 2 +
        (1 : ℝ) * ‖Matrix.toLpCLM 2 ((coupledNeutralMatrixA + B)ᵀ * B)‖ +
        ‖Matrix.toLpCLM 2 ((coupledNeutralMatrixA + B)ᵀ * D)‖ < 0 ∧
      D.IsSchurStable ∧ (coupledNeutralMatrixA + B).IsHurwitzStable ∧
      ∃ κ > 0, ∃ σ > 0, ∀ Y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsNeutralHaleSol D coupledNeutralMatrixA B 1 Y →
        ∀ t : ℝ, 0 ≤ t → ‖Y t‖ ≤ historySupNorm 1 Y * κ * Real.exp (-σ * t) := by
  intro B D
  have h1_norm : ‖Matrix.toLpCLM 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ 1) by
      ext i j; fin_cases i <;> fin_cases j <;> rfl, Matrix.norm_toLpCLM_diagonal]; simp
  have hB_norm : ‖Matrix.toLpCLM 2 B‖ = 1 / 10 := by
    dsimp [B]
    rw [Matrix.toLpCLM_smul, norm_smul, h1_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
  have hBD : (1 : ℝ) * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 D‖ < 1 := by
    change (1 : ℝ) * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 B‖ < 1; rw [hB_norm]; norm_num
  have hAB_decomp : coupledNeutralMatrixA + B =
      -Matrix.planarSkewMatrix + (-29 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coupledNeutralMatrixA_apply, B, Matrix.planarSkewMatrix_apply] <;> norm_num
  have hAB_log : (coupledNeutralMatrixA + B).lpLogNorm 2 = -29 / 10 := by
    rw [Matrix.lpLogNorm_def, hAB_decomp, Matrix.toLpCLM_add, Matrix.toLpCLM_smul,
      Matrix.toLpCLM_one, ContinuousLinearMap.logNorm_add_smul_one, ← Matrix.lpLogNorm_def,
      Matrix.lpLogNorm_two_neg_planarSkewMatrix, zero_add]
  have hAB_norm_le : ‖Matrix.toLpCLM 2 (coupledNeutralMatrixA + B)‖ ≤ 39 / 10 := by
    rw [hAB_decomp, Matrix.toLpCLM_add, Matrix.toLpCLM_neg, Matrix.toLpCLM_smul]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_neg, Matrix.norm_toLpCLM_two_planarSkewMatrix, norm_smul, h1_norm, Real.norm_eq_abs]
    norm_num
  have hprod_le : ‖Matrix.toLpCLM 2 ((coupledNeutralMatrixA + B)ᵀ * B)‖ ≤ 39 / 100 := by
    rw [show (coupledNeutralMatrixA + B)ᵀ * B = (1 / 10 : ℝ) • (coupledNeutralMatrixA + B)ᵀ by
      dsimp [B]; rw [Matrix.mul_smul, Matrix.mul_one], Matrix.toLpCLM_smul, norm_smul,
      Matrix.norm_toLpCLM_two_transpose, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have hmu : (coupledNeutralMatrixA + B).lpLogNorm 2 +
      (1 : ℝ) * ‖Matrix.toLpCLM 2 ((coupledNeutralMatrixA + B)ᵀ * B)‖ +
      ‖Matrix.toLpCLM 2 ((coupledNeutralMatrixA + B)ᵀ * D)‖ < 0 := by
    change (coupledNeutralMatrixA + B).lpLogNorm 2 +
      (1 : ℝ) * ‖Matrix.toLpCLM 2 ((coupledNeutralMatrixA + B)ᵀ * B)‖ +
      ‖Matrix.toLpCLM 2 ((coupledNeutralMatrixA + B)ᵀ * B)‖ < 0
    rw [hAB_log]; linarith
  exact ⟨by simp [coupledNeutralMatrixA_apply], hBD, hmu,
    isSchurStable_of_delay_norm_lt_one zero_lt_one hBD,
    isHurwitzStable_add_of_lpLogNorm_lt_zero zero_lt_one hmu,
    exists_exp_decay_of_neutralHale D coupledNeutralMatrixA B zero_lt_one hBD hmu⟩

/-- **Sharpness of the logarithmic-norm dissipation condition** on `Fin 1`. -/
theorem exists_not_exp_decay_of_lpLogNorm_pos :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp t)
    (1 : ℝ) * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 D‖ < 1 ∧
      0 < (A + B).lpLogNorm 2 ∧ IsNeutralHaleSol D A B 1 Y ∧
      ∀ κ > 0, ∀ σ > 0, ∃ t ≥ 0, ¬ (‖Y t‖ ≤ historySupNorm 1 Y * κ * Real.exp (-σ * t)) := by
  intro D A B Y
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hY_eq_smul : Y = fun t ↦ Real.exp t • e₀ := by ext t i; simp [Y, e₀]
  have hY_deriv : ∀ t : ℝ, HasDerivAt Y (Y t) t := fun t ↦ by
    have hd := (Real.hasDerivAt_exp t).smul_const e₀
    rwa [← hY_eq_smul, ← congrFun hY_eq_smul t] at hd
  have hY_norm : ∀ t : ℝ, ‖Y t‖ = Real.exp t := fun t ↦ by
    rw [show Y t = PiLp.single 2 0 (Real.exp t) by ext i; fin_cases i; rfl, PiLp.norm_single,
      Real.norm_of_nonneg (Real.exp_nonneg t)]
  have hsup_le : historySupNorm 1 Y ≤ 1 :=
    historySupNorm_le_of_forall_le zero_le_one fun θ hθ ↦ by
      rw [hY_norm]; exact Real.exp_le_one_iff.mpr hθ.2
  refine ⟨by simp [B, D], by simp [A, B],
    IsNeutralHaleSol.of_hasDerivAt hY_deriv fun _ _ ↦ by simp [D, A, B], fun κ hκ σ hσ ↦ ?_⟩
  let t : ℝ := max 0 (Real.log (κ + 1))
  refine ⟨t, le_max_left _ _, fun hle ↦ ?_⟩
  have hexp_neg : Real.exp (-σ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have ht0 : 0 ≤ t := le_max_left _ _; nlinarith)
  have hrhs_le : historySupNorm 1 Y * κ * Real.exp (-σ * t) ≤ κ :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hsup_le hκ.le) hexp_neg (Real.exp_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hlhs_ge : κ + 1 ≤ ‖Y t‖ := by
    rw [hY_norm, ← Real.exp_log (by linarith : 0 < κ + 1)]
    exact Real.exp_le_exp.mpr (le_max_right _ _)
  linarith

end Witnesses
end PaperLib.ODE
