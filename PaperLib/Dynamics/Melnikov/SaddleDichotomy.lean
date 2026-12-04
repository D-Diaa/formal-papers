module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Analysis.ODE.LyapunovPerron.Local

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Planar Hyperbolic Saddle Linearization, Dichotomy, and Crossing Estimates

This module develops the reusable planar hyperbolic saddle linearization, exponential dichotomy,
uniform exponential decay, coordinate contraction, two-sided Grönwall comparison, and quantitative
transverse crossing theorems on `ℝ × ℝ` for planar second-order systems.

## Main declarations

* `Dynamics.planarSecondOrderField`, `Dynamics.saddleLinearCLM`, `Dynamics.saddleStableProj`,
  `Dynamics.saddleCoord`, `Dynamics.saddleDichotomyConst`: planar second-order vector field,
  linearization `(u, v) ↦ (v, a * u)`, stable projection, scalar stable coordinate, and explicit
  exponential dichotomy bounds (`Dynamics.exp_saddleLinearCLM_apply_stable`,
  `Dynamics.exp_saddleLinearCLM_apply_unstable`).
* `Dynamics.norm_lyapunovPerronSolution_saddle_le`,
  `Dynamics.antitoneOn_exp_mul_saddleCoord_sq`,
  `Dynamics.exists_timeShift_eq_of_confined_saddle`: uniform rate `ω / 2` exponential decay,
  monotonicity of `exp (ω * t) * s(t) ^ 2`, and time-shift matching for confined saddle tails.
* `Dynamics.dist_globalSolution_le_of_dist_field`, `Dynamics.existsUnique_transverseCrossing`,
  `Dynamics.abs_transverseCrossing_le`, `Dynamics.abs_sub_le_of_transverseCrossing`: two-sided
  vector-field Grönwall estimate and quantitative implicit-crossing theorems.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006, Ch. 4.
* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Math. 629, Springer, 1978.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer, 1983, §4.5.
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal

namespace Dynamics

/-! ### Planar Second-Order Field, Saddle Linearization, and Exponential Dichotomy -/

section SaddleLinearization

/-- Planar second-order autonomous vector field `(z, y) ↦ (y, f z)`. -/
def planarSecondOrderField (f : ℝ → ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (u.2, f u.1)

/-- Definitional expansion of `Dynamics.planarSecondOrderField`. -/
lemma planarSecondOrderField_def (f : ℝ → ℝ) (u : ℝ × ℝ) :
    planarSecondOrderField f u = (u.2, f u.1) := rfl

/-- Evaluation of `Dynamics.planarSecondOrderField` on coordinates. -/
@[simp, grind =]
theorem planarSecondOrderField_apply (f : ℝ → ℝ) (z y : ℝ) :
    planarSecondOrderField f (z, y) = (y, f z) := rfl

/-- If `f` is `L`-Lipschitz, then `planarSecondOrderField f` is `max 1 L`-Lipschitz. -/
theorem lipschitzWith_planarSecondOrderField {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith (max 1 L) (planarSecondOrderField f) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, planarSecondOrderField_def, planarSecondOrderField_def]
  simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, NNReal.coe_max, NNReal.coe_one]
  refine max_le ((le_max_right _ _).trans (le_mul_of_one_le_left
    (le_max_of_le_left (abs_nonneg _)) (le_max_left _ _))) ?_
  have hfd : |f u.1 - f v.1| ≤ (L : ℝ) * |u.1 - v.1| := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using hf.dist_le_mul u.1 v.1
  exact hfd.trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _) (by positivity))

/-- Planar hyperbolic saddle linearization `(u, v) ↦ (v, a * u)`. -/
noncomputable def saddleLinearCLM (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (a • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Definitional expansion of `Dynamics.saddleLinearCLM`. -/
lemma saddleLinearCLM_def (a : ℝ) :
    saddleLinearCLM a =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (a • ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl

/-- Coordinate formula for `Dynamics.saddleLinearCLM`. -/
@[simp, grind =]
theorem saddleLinearCLM_apply (a u v : ℝ) : saddleLinearCLM a (u, v) = (v, a * u) := rfl

/-- Stable projection `(u, v) ↦ ((u - v / ω) / 2, -(ω * u - v) / 2)` for `z'' = ω^2 z`. -/
noncomputable def saddleStableProj (ω : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (1 / (2 * ω)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-(ω / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional expansion of `Dynamics.saddleStableProj`. -/
lemma saddleStableProj_def (ω : ℝ) :
    saddleStableProj ω =
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (1 / (2 * ω)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(ω / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

/-- Coordinate formula for `Dynamics.saddleStableProj`. -/
@[simp, grind =]
theorem saddleStableProj_apply (ω u v : ℝ) :
    saddleStableProj ω (u, v) = ((u - v / ω) / 2, -(ω * u - v) / 2) := by
  simp only [saddleStableProj_def, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ext <;> dsimp <;> ring

/-- Scalar stable coordinate `s(u, v) = (u - v / ω) / 2` along the stable eigenspace. -/
noncomputable def saddleCoord (ω : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - (1 / (2 * ω)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Definitional expansion of `Dynamics.saddleCoord`. -/
lemma saddleCoord_def (ω : ℝ) :
    saddleCoord ω =
      (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (1 / (2 * ω)) • ContinuousLinearMap.snd ℝ ℝ ℝ := rfl

/-- Coordinate evaluation of `Dynamics.saddleCoord`. -/
@[simp, grind =]
theorem saddleCoord_apply (ω u v : ℝ) : saddleCoord ω (u, v) = (u - v / ω) / 2 := by
  simp only [saddleCoord_def, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-- Action of `saddleCoord ω` on `saddleLinearCLM (ω ^ 2)`. -/
@[simp]
theorem saddleCoord_saddleLinearCLM {ω : ℝ} (hω : ω ≠ 0) (v : ℝ × ℝ) :
    saddleCoord ω (saddleLinearCLM (ω ^ 2) v) = -ω * saddleCoord ω v := by
  rcases v with ⟨u, y⟩; simp only [saddleLinearCLM_apply, saddleCoord_apply]; field_simp; ring

/-- The stable projection spans the 1D stable eigenspace generated by `(1, -ω)`. -/
theorem saddleStableProj_eq_smul {ω : ℝ} (hω : ω ≠ 0) (v : ℝ × ℝ) :
    saddleStableProj ω v = saddleCoord ω v • (1, -ω) := by
  rcases v with ⟨u, y⟩
  simp only [saddleStableProj_apply, saddleCoord_apply, Prod.smul_mk, smul_eq_mul, mul_one]
  ext <;> [ring; (dsimp; field_simp)]

/-- The complementary projection spans the 1D unstable eigenspace generated by `(1, ω)`. -/
theorem sub_saddleStableProj_eq_smul {ω : ℝ} (hω : ω ≠ 0) (v : ℝ × ℝ) :
    v - saddleStableProj ω v = ((v.1 + v.2 / ω) / 2) • (1, ω) := by
  rcases v with ⟨u, y⟩
  simp only [saddleStableProj_apply, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, mul_one]
  ext <;> [ring; (dsimp; field_simp; ring)]

/-- Norm of `saddleStableProj ω v` in terms of `saddleCoord ω v`. -/
theorem norm_saddleStableProj_apply {ω : ℝ} (hω : ω ≠ 0) (v : ℝ × ℝ) :
    ‖saddleStableProj ω v‖ = |saddleCoord ω v| * max 1 |ω| := by
  rw [saddleStableProj_eq_smul hω v, norm_smul, Real.norm_eq_abs, Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_neg]

/-- `saddleStableProj ω` is idempotent whenever `ω ≠ 0`. -/
theorem isIdempotentElem_saddleStableProj {ω : ℝ} (hω : ω ≠ 0) :
    IsIdempotentElem (saddleStableProj ω) := by
  rw [IsIdempotentElem]; refine ContinuousLinearMap.ext fun ⟨u, y⟩ ↦ ?_
  simp only [mul_apply_eq_comp, saddleStableProj_apply]
  ext <;> dsimp <;> field_simp <;> ring

/-- `saddleLinearCLM (ω ^ 2)` commutes with `saddleStableProj ω`. -/
theorem commute_saddleLinearCLM_saddleStableProj (ω : ℝ) :
    Commute (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω) := by
  rw [Commute, SemiconjBy]; refine ContinuousLinearMap.ext fun ⟨u, y⟩ ↦ ?_
  simp only [mul_apply_eq_comp, saddleLinearCLM_apply, saddleStableProj_apply]
  by_cases hω : ω = 0
  · simp [hω]
  · ext <;> dsimp <;> field_simp <;> ring

/-- Eigenvector relation `A (P v) = (-ω) • P v` on the stable subspace. -/
theorem saddleLinearCLM_apply_saddleStableProj {ω : ℝ} (hω : ω ≠ 0) (v : ℝ × ℝ) :
    saddleLinearCLM (ω ^ 2) (saddleStableProj ω v) = (-ω) • saddleStableProj ω v := by
  rcases v with ⟨u, y⟩
  simp only [saddleStableProj_apply, saddleLinearCLM_apply, Prod.smul_mk, smul_eq_mul]
  ext <;> dsimp
  · field_simp
  · field_simp

/-- Eigenvector relation `A (v - P v) = ω • (v - P v)` on the unstable subspace. -/
theorem saddleLinearCLM_apply_sub_saddleStableProj {ω : ℝ} (hω : ω ≠ 0) (v : ℝ × ℝ) :
    saddleLinearCLM (ω ^ 2) (v - saddleStableProj ω v) = ω • (v - saddleStableProj ω v) := by
  rcases v with ⟨u, y⟩
  simp only [saddleStableProj_apply, Prod.mk_sub_mk, saddleLinearCLM_apply, Prod.smul_mk,
    smul_eq_mul]
  ext <;> dsimp <;> field_simp <;> ring

/-- Exact exponential formula `exp (t • A) (P v) = exp (-ω * t) • P v`. -/
theorem exp_saddleLinearCLM_apply_stable {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) (v : ℝ × ℝ) :
    NormedSpace.exp (t • saddleLinearCLM (ω ^ 2)) (saddleStableProj ω v) =
      Real.exp (-ω * t) • saddleStableProj ω v := by
  have heig : (t • saddleLinearCLM (ω ^ 2)) (saddleStableProj ω v) =
      (-ω * t) • saddleStableProj ω v := by
    rw [smul_apply, saddleLinearCLM_apply_saddleStableProj hω v, smul_smul, mul_comm t (-ω)]
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, Real.exp_eq_exp_ℝ]

/-- Exact exponential formula `exp (t • A) (v - P v) = exp (ω * t) • (v - P v)`. -/
theorem exp_saddleLinearCLM_apply_unstable {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) (v : ℝ × ℝ) :
    NormedSpace.exp (t • saddleLinearCLM (ω ^ 2)) (v - saddleStableProj ω v) =
      Real.exp (ω * t) • (v - saddleStableProj ω v) := by
  have heig : (t • saddleLinearCLM (ω ^ 2)) (v - saddleStableProj ω v) =
      (ω * t) • (v - saddleStableProj ω v) := by
    rw [smul_apply, saddleLinearCLM_apply_sub_saddleStableProj hω v, smul_smul, mul_comm t ω]
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, Real.exp_eq_exp_ℝ]

/-- Explicit exponential dichotomy constant `max ‖P‖₊ ‖1 - P‖₊` for the planar saddle. -/
noncomputable def saddleDichotomyConst (ω : ℝ) : ℝ≥0 :=
  max ‖saddleStableProj ω‖₊ ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖₊

/-- Definitional expansion of `Dynamics.saddleDichotomyConst`. -/
lemma saddleDichotomyConst_def (ω : ℝ) :
    saddleDichotomyConst ω =
      max ‖saddleStableProj ω‖₊ ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖₊ := rfl

/-- The dichotomy constant satisfies `1 / 2 ≤ K`, hence is strictly positive. -/
theorem half_le_saddleDichotomyConst (ω : ℝ) : (1 / 2 : ℝ) ≤ saddleDichotomyConst ω := by
  have htri : (1 : ℝ) ≤ ‖saddleStableProj ω‖ +
      ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖ := by
    calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := by simp
      _ = ‖saddleStableProj ω + (ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have h1 : ‖saddleStableProj ω‖ ≤ (saddleDichotomyConst ω : ℝ) := by
    rw [saddleDichotomyConst_def]; exact_mod_cast le_max_left ‖saddleStableProj ω‖₊
      ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖₊
  have h2 : ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖ ≤
      (saddleDichotomyConst ω : ℝ) := by
    rw [saddleDichotomyConst_def]; exact_mod_cast le_max_right ‖saddleStableProj ω‖₊
      ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖₊
  linarith

/-- The dichotomy constant `saddleDichotomyConst ω` is strictly positive. -/
theorem pos_saddleDichotomyConst (ω : ℝ) : 0 < saddleDichotomyConst ω :=
  by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_saddleDichotomyConst ω)

/-- Forward exponential dichotomy bound for the planar saddle linearization (`t ≥ 0`). -/
theorem norm_exp_saddleLinearCLM_stable_le {ω : ℝ} (hω : 0 < ω) {t : ℝ} (_ht : 0 ≤ t)
    (v : ℝ × ℝ) :
    ‖NormedSpace.exp (t • saddleLinearCLM (ω ^ 2)) (saddleStableProj ω v)‖ ≤
      (saddleDichotomyConst ω : ℝ) *
        Real.exp (-((Real.toNNReal ω : ℝ≥0) : ℝ) * t) * ‖v‖ := by
  rw [exp_saddleLinearCLM_apply_stable hω.ne' t v, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle : ‖saddleStableProj ω‖ ≤ (saddleDichotomyConst ω : ℝ) := by
    rw [saddleDichotomyConst_def]; exact_mod_cast le_max_left ‖saddleStableProj ω‖₊
      ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖₊
  have hP := ((saddleStableProj ω).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  exact (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le).trans_eq
    (by rw [Real.coe_toNNReal ω hω.le]; ring)

/-- Backward exponential dichotomy bound for the planar saddle linearization (`t ≤ 0`). -/
theorem norm_exp_saddleLinearCLM_unstable_le {ω : ℝ} (hω : 0 < ω) {t : ℝ} (_ht : t ≤ 0)
    (v : ℝ × ℝ) :
    ‖NormedSpace.exp (t • saddleLinearCLM (ω ^ 2)) (v - saddleStableProj ω v)‖ ≤
      (saddleDichotomyConst ω : ℝ) *
        Real.exp (((Real.toNNReal ω : ℝ≥0) : ℝ) * t) * ‖v‖ := by
  rw [exp_saddleLinearCLM_apply_unstable hω.ne' t v, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle : ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖ ≤
      (saddleDichotomyConst ω : ℝ) := by
    rw [saddleDichotomyConst_def]; exact_mod_cast le_max_right ‖saddleStableProj ω‖₊
      ‖ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω‖₊
  have hQ : ‖v - saddleStableProj ω v‖ ≤ (saddleDichotomyConst ω : ℝ) * ‖v‖ :=
    ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleStableProj ω).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  exact (mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le).trans_eq
    (by rw [Real.coe_toNNReal ω hω.le]; ring)

end SaddleLinearization

/-! ### Uniform Exponential Decay and Coordinate Contraction at a Planar Saddle -/

section LocalSaddleDecay

/-- Forward Lyapunov--Perron solutions at a planar saddle decay at rate `ω / 2` whenever
`2 * K * (2 * ε_lip) < ω / 2`. -/
theorem norm_lyapunovPerronSolution_saddle_le {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0} {r : ℝ}
    (hr : 0 ≤ r) {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0)
    (hN : LipschitzOnWith ε_lip N (closedBall 0 r))
    (hsmall : 2 * saddleDichotomyConst ω * (ε_lip * 2) < Real.toNNReal ω / 2)
    (ξ : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖ContinuousLinearMap.lyapunovPerronSolution
        (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω)
        (N ∘ TauCeti.radialRetraction r)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
        (Real.toNNReal_pos.2 hω) (hN.comp_radialRetraction hr)
        (lt_trans hsmall (NNReal.half_lt_self (Real.toNNReal_pos.2 hω).ne'))
        ξ t.toNNReal‖ ≤
      (saddleDichotomyConst ω : ℝ) /
          (1 - 2 * saddleDichotomyConst ω * ((ε_lip : ℝ) * 2) / (ω / 2)) *
        Real.exp (-(ω / 2) * t) * ‖ξ‖ := by
  have h1 : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) < ω / 2 := by
    simpa [Real.coe_toNNReal ω hω.le] using (NNReal.coe_lt_coe.2 hsmall)
  have hβα : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) <
      ((Real.toNNReal ω : ℝ≥0) : ℝ) - ω / 2 := by rw [Real.coe_toNNReal ω hω.le]; linarith
  have h := ContinuousLinearMap.norm_lyapunovPerronSolution_le
    (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
    (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
    (hα := Real.toNNReal_pos.2 hω) (hN := hN.comp_radialRetraction hr)
    (hsmall := lt_trans hsmall (NNReal.half_lt_self (Real.toNNReal_pos.2 hω).ne'))
    (by simp [hN0]) (β := ω / 2) (by positivity) hβα ξ t.toNNReal
  rw [Real.coe_toNNReal t ht] at h
  convert h using 1; push_cast; rw [Real.coe_toNNReal ω hω.le]; ring

/-- Any forward solution of `y' = saddleLinearCLM (ω^2) y + N y` confined to `closedBall 0 r`
satisfies the rate `ω / 2` exponential decay estimate. -/
theorem norm_le_exp_of_isIntegralCurveOn_saddle {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0} {r : ℝ}
    {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0)
    (hN : LipschitzOnWith ε_lip N (closedBall 0 r))
    (hsmall : 2 * saddleDichotomyConst ω * (ε_lip * 2) < Real.toNNReal ω / 2)
    {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Ici 0))
    (hmaps : MapsTo y (Ici 0) (closedBall 0 r)) {t : ℝ} (ht : 0 ≤ t) :
    ‖y t‖ ≤ (saddleDichotomyConst ω : ℝ) /
        (1 - 2 * saddleDichotomyConst ω * ((ε_lip : ℝ) * 2) / (ω / 2)) *
      Real.exp (-(ω / 2) * t) * ‖y 0‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 (hmaps (mem_Ici.2 le_rfl)))
  have h1 : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) < ω / 2 := by
    simpa [Real.coe_toNNReal ω hω.le] using (NNReal.coe_lt_coe.2 hsmall)
  have hβα : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) <
      ((Real.toNNReal ω : ℝ≥0) : ℝ) - ω / 2 := by rw [Real.coe_toNNReal ω hω.le]; linarith
  have hbound := ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded
    (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
    (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
    (α := Real.toNNReal ω) (hN := hN.comp_radialRetraction hr) (by simp [hN0])
    (isIdempotentElem_saddleStableProj hω.ne') (commute_saddleLinearCLM_saddleStableProj ω)
    (by positivity) hβα
    ((ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hmaps).1 hy)
    (B := r) (fun s hs ↦ mem_closedBall_zero_iff.1 (hmaps hs)) ht
  convert hbound using 1; push_cast; rw [Real.coe_toNNReal ω hω.le]; ring

/-- Any backward solution of `y' = saddleLinearCLM (ω^2) y + N y` confined to `closedBall 0 r`
satisfies the rate `ω / 2` backward exponential decay estimate. -/
theorem norm_le_exp_of_isIntegralCurveOn_Iic_saddle {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0} {r : ℝ}
    {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0)
    (hN : LipschitzOnWith ε_lip N (closedBall 0 r))
    (hsmall : 2 * saddleDichotomyConst ω * (ε_lip * 2) < Real.toNNReal ω / 2)
    {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Iic 0))
    (hmaps : MapsTo y (Iic 0) (closedBall 0 r)) {t : ℝ} (ht : t ≤ 0) :
    ‖y t‖ ≤ (saddleDichotomyConst ω : ℝ) /
        (1 - 2 * saddleDichotomyConst ω * ((ε_lip : ℝ) * 2) / (ω / 2)) *
      Real.exp ((ω / 2) * t) * ‖y 0‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 (hmaps (mem_Iic.2 le_rfl)))
  have hy_rev : IsIntegralCurveOn (fun s ↦ y (-s))
      (fun _ z ↦ (-saddleLinearCLM (ω ^ 2)) z + ((-N) ∘ TauCeti.radialRetraction r) z)
      (Ici 0) := by
    refine (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff
      (fun s hs ↦ hmaps (by simpa using hs))).1 fun s hs ↦ ?_
    refine ((hy (-s) (by simpa using hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt
      (fun u hu ↦ by simpa using hu)).congr_deriv ?_
    simp only [smul_add, neg_smul, one_smul, neg_apply, Pi.neg_apply]
  have h1 : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) < ω / 2 := by
    simpa [Real.coe_toNNReal ω hω.le] using (NNReal.coe_lt_coe.2 hsmall)
  have hβα : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) <
      ((Real.toNNReal ω : ℝ≥0) : ℝ) - ω / 2 := by rw [Real.coe_toNNReal ω hω.le]; linarith
  have hbound := ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded
    (hs := fun _s hs v ↦ by
      simpa only [sub_apply, one_apply_eq_self, smul_neg, neg_smul, neg_neg, mul_neg, neg_mul] using
        norm_exp_saddleLinearCLM_unstable_le hω (neg_nonpos.2 hs) v)
    (hu := fun _s hs v ↦ by
      simpa only [sub_apply, one_apply_eq_self, sub_sub_cancel, smul_neg, neg_smul, neg_neg,
        mul_neg, neg_mul] using norm_exp_saddleLinearCLM_stable_le hω (neg_nonneg.2 hs) v)
    (α := Real.toNNReal ω) (hN := hN.neg.comp_radialRetraction hr) (by simp [hN0])
    (isIdempotentElem_saddleStableProj hω.ne').one_sub
    ((Commute.one_right _).sub_right (commute_saddleLinearCLM_saddleStableProj ω)).neg_left
    (by positivity) hβα hy_rev (B := r)
    (fun s hs ↦ mem_closedBall_zero_iff.1 (hmaps (by simpa using hs))) (neg_nonneg.2 ht)
  simp only [neg_neg, neg_zero] at hbound
  rw [show -(ω / 2) * -t = (ω / 2) * t by ring] at hbound
  convert hbound using 1; push_cast; rw [Real.coe_toNNReal ω hω.le]; ring

/-- Smallness transfer from `2 * K * (2 * ε_lip) ≤ ω / (4 * (K + 1))` to
`2 * K * (2 * ε_lip) < ω`. -/
lemma saddle_small_alpha {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0}
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1))) :
    2 * saddleDichotomyConst ω * (ε_lip * 2) < Real.toNNReal ω := by
  have hK : (0 : ℝ) < saddleDichotomyConst ω := pos_saddleDichotomyConst ω
  have hden : (4 : ℝ) ≤ 4 * ((saddleDichotomyConst ω : ℝ) + 1) := by linarith
  have hlt : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) < ω :=
    hsmall₁.trans_lt ((div_le_div_of_nonneg_left hω.le (by norm_num) hden).trans_lt (by linarith))
  exact_mod_cast (by simpa [Real.coe_toNNReal ω hω.le] using hlt :
    ((2 * saddleDichotomyConst ω * (ε_lip * 2) : ℝ≥0) : ℝ) < (Real.toNNReal ω : ℝ))

private theorem saddle_cone_and_coord_bounds {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0} {r : ℝ}
    {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0)
    (hN : LipschitzOnWith ε_lip N (closedBall 0 r))
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)))
    (hsmall₂ : (ε_lip : ℝ) * (max 1 ω) ^ 2 ≤ ω ^ 2 / 8)
    {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Ici 0))
    (hmaps : MapsTo y (Ici 0) (closedBall 0 r)) {t : ℝ} (ht : 0 ≤ t) :
    ‖y t‖ ≤ 2 * max 1 ω * |saddleCoord ω (y t)| ∧
      |saddleCoord ω (N (y t))| ≤ (ω / 4) * |saddleCoord ω (y t)| ∧
      y t = saddleStableProj ω (y t) +
        ContinuousLinearMap.lyapunovPerronGraphMap (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω)
          (N ∘ TauCeti.radialRetraction r)
          (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
          (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
          (Real.toNNReal_pos.2 hω) (hN.comp_radialRetraction ((norm_nonneg _).trans
            (mem_closedBall_zero_iff.1 (hmaps (mem_Ici.2 le_rfl)))))
          (saddle_small_alpha hω hsmall₁) (saddleStableProj ω (y t)) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 (hmaps (mem_Ici.2 le_rfl)))
  let K : ℝ≥0 := saddleDichotomyConst ω
  let α : ℝ≥0 := Real.toNNReal ω
  have hsmall_alpha := saddle_small_alpha hω hsmall₁
  have hKpos : (0 : ℝ) < K := pos_saddleDichotomyConst ω
  have hshift : IsIntegralCurveOn (fun s ↦ y (t + s))
      (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + (N ∘ TauCeti.radialRetraction r) z) (Ici 0) :=
    (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff
      (fun s hs ↦ hmaps (add_nonneg ht hs))).1 fun s hs ↦ by
      simpa only [Function.comp_def, one_smul] using (hy (t + s) (add_nonneg ht hs)).scomp s
        ((by simpa using ((hasDerivAt_id s).const_add t).hasDerivWithinAt) :
          HasDerivWithinAt (fun u ↦ t + u) 1 (Ici 0) s) (fun u hu ↦ add_nonneg ht hu)
  have hfix := (ContinuousLinearMap.exists_isIntegralCurveOn_bounded_iff
    (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
    (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
    (hα := Real.toNNReal_pos.2 hω) (hN := hN.comp_radialRetraction hr)
    (hsmall := hsmall_alpha) (isIdempotentElem_saddleStableProj hω.ne')
    (commute_saddleLinearCLM_saddleStableProj ω) (y t)).1
    ⟨fun s ↦ y (t + s), hshift, by simp, r, fun s hs ↦ mem_closedBall_zero_iff.1
      (hmaps (add_nonneg ht hs))⟩
  have hgraph : y t = saddleStableProj ω (y t) + ContinuousLinearMap.lyapunovPerronGraphMap
      (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω) (N ∘ TauCeti.radialRetraction r)
      (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
      (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
      (Real.toNNReal_pos.2 hω) (hN.comp_radialRetraction hr) hsmall_alpha
      (saddleStableProj ω (y t)) :=
    ((ContinuousLinearMap.invOn_add_lyapunovPerronGraphMap
      (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
      (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
      (hα := Real.toNNReal_pos.2 hω) (hN := hN.comp_radialRetraction hr)
      (hsmall := hsmall_alpha) (isIdempotentElem_saddleStableProj hω.ne')
      (commute_saddleLinearCLM_saddleStableProj ω)).1 hfix).symm
  have hcone := ContinuousLinearMap.norm_lyapunovPerronGraphMap_le
    (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
    (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
    (hα := Real.toNNReal_pos.2 hω) (hN := hN.comp_radialRetraction hr) hsmall_alpha
    (by simp [hN0]) (saddleStableProj ω (y t))
  have htheta_le :
      ((2 * K * (ε_lip * 2) / α * (K / (1 - 2 * K * (ε_lip * 2) / α)) : ℝ≥0) : ℝ) ≤ 1 := by
    have hden_ge : (4 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by linarith
    have hlt1 : 2 * (K : ℝ) * ((ε_lip : ℝ) * 2) / ω ≤ 1 / (4 * ((K : ℝ) + 1)) :=
      (div_le_div_of_nonneg_right (show 2 * (K : ℝ) * ((ε_lip : ℝ) * 2) ≤
        ω / (4 * ((K : ℝ) + 1)) from hsmall₁) hω.le).trans_eq (by field_simp)
    have hsub_ge : (3 / 4 : ℝ) ≤ 1 - 2 * (K : ℝ) * ((ε_lip : ℝ) * 2) / ω := by
      linarith [hlt1.trans (one_div_le_one_div_of_le (by norm_num) hden_ge)]
    have hcoe_lt : 2 * K * (ε_lip * 2) / α < 1 :=
      (div_lt_one (Real.toNNReal_pos.2 hω)).2 hsmall_alpha
    rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub hcoe_lt.le, NNReal.coe_one]
    push_cast; rw [Real.coe_toNNReal ω hω.le]
    calc (2 * (K : ℝ) * ((ε_lip : ℝ) * 2) / ω) *
          ((K : ℝ) / (1 - 2 * (K : ℝ) * ((ε_lip : ℝ) * 2) / ω))
        ≤ (1 / (4 * ((K : ℝ) + 1))) * ((K : ℝ) / (3 / 4)) := by gcongr
      _ = (K : ℝ) / (3 * ((K : ℝ) + 1)) := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hyP : ‖y t‖ ≤ 2 * ‖saddleStableProj ω (y t)‖ := by
    have h1 := norm_add_le (saddleStableProj ω (y t))
      (ContinuousLinearMap.lyapunovPerronGraphMap (saddleLinearCLM (ω ^ 2)) (saddleStableProj ω)
        (N ∘ TauCeti.radialRetraction r)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
        (fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
        (Real.toNNReal_pos.2 hω) (hN.comp_radialRetraction hr) hsmall_alpha
        (saddleStableProj ω (y t)))
    rw [← hgraph] at h1
    linarith [hcone.trans (mul_le_mul_of_nonneg_right htheta_le (norm_nonneg _))]
  have hynorm : ‖y t‖ ≤ 2 * max 1 ω * |saddleCoord ω (y t)| := by
    have hPnorm : ‖saddleStableProj ω (y t)‖ = |saddleCoord ω (y t)| * max 1 ω := by
      simpa [abs_of_pos hω] using norm_saddleStableProj_apply hω.ne' (y t)
    rw [hPnorm] at hyP; linarith
  refine ⟨hynorm, ?_, hgraph⟩
  have hNnorm : ‖N (y t)‖ ≤ (ε_lip : ℝ) * ‖y t‖ := by
    simpa [hN0, dist_zero_right] using hN.dist_le_mul (y t) (hmaps ht) 0 (by simp [hr])
  have hcoord_le : |saddleCoord ω (N (y t))| ≤ (max 1 ω / ω) * ‖N (y t)‖ := by
    rcases N (y t) with ⟨v₁, v₂⟩
    rw [saddleCoord_apply, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have hcomb : (1 + 1 / ω) / 2 ≤ max 1 ω / ω := by
      rw [div_le_div_iff₀ zero_lt_two hω, show (1 + 1 / ω) * ω = ω + 1 by field_simp]
      linarith [le_max_left 1 ω, le_max_right 1 ω]
    calc |v₁ - v₂ / ω| / 2 ≤ (|v₁| + |v₂| / ω) / 2 := by
          gcongr; simpa [abs_div, abs_of_pos hω] using abs_sub v₁ (v₂ / ω)
      _ ≤ (‖(v₁, v₂)‖ + ‖(v₁, v₂)‖ / ω) / 2 := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = ((1 + 1 / ω) / 2) * ‖(v₁, v₂)‖ := by ring
      _ ≤ (max 1 ω / ω) * ‖(v₁, v₂)‖ := by gcongr
  calc |saddleCoord ω (N (y t))| ≤ (max 1 ω / ω) * ‖N (y t)‖ := hcoord_le
    _ ≤ (max 1 ω / ω) * ((ε_lip : ℝ) * (2 * max 1 ω * |saddleCoord ω (y t)|)) := by
        gcongr; exact hNnorm.trans (mul_le_mul_of_nonneg_left hynorm ε_lip.coe_nonneg)
    _ = (2 * ((ε_lip : ℝ) * (max 1 ω) ^ 2) / ω) * |saddleCoord ω (y t)| := by ring
    _ ≤ (2 * (ω ^ 2 / 8) / ω) * |saddleCoord ω (y t)| := by gcongr
    _ = (ω / 4) * |saddleCoord ω (y t)| := by field_simp; ring

/-- Derivative bound for `s(t) = saddleCoord ω (y t)` along confined forward saddle solutions:
`t ↦ exp (ω * t) * s(t) ^ 2` is antitone on `[0, ∞)`. -/
theorem antitoneOn_exp_mul_saddleCoord_sq {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0} {r : ℝ}
    {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0)
    (hN : LipschitzOnWith ε_lip N (closedBall 0 r))
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)))
    (hsmall₂ : (ε_lip : ℝ) * (max 1 ω) ^ 2 ≤ ω ^ 2 / 8)
    {y : ℝ → ℝ × ℝ}
    (hy : IsIntegralCurveOn y (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Ici 0))
    (hmaps : MapsTo y (Ici 0) (closedBall 0 r)) :
    AntitoneOn (fun t ↦ Real.exp (ω * t) * (saddleCoord ω (y t)) ^ 2) (Ici 0) := by
  let s : ℝ → ℝ := fun t ↦ saddleCoord ω (y t)
  have hs_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt s (-ω * s t + saddleCoord ω (N (y t))) (Ici 0) t := fun t ht ↦ by
    have hcomp := (saddleCoord ω).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
    rwa [map_add, saddleCoord_saddleLinearCLM hω.ne'] at hcomp
  have hs_cont : ContinuousOn s (Ici 0) := fun t ht ↦ (hs_deriv t ht).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦
      Real.exp (ω * t) * (-ω * s t ^ 2 + 2 * s t * saddleCoord ω (N (y t))))
    (convex_Ici 0) ((Continuous.continuousOn (by fun_prop)).mul (hs_cont.pow 2)) (fun t ht ↦ ?_) ?_
  · rw [interior_Ici] at ht
    have hst := (hs_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hexp : HasDerivAt (fun u ↦ Real.exp (ω * u)) (ω * Real.exp (ω * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).exp
    refine (hexp.mul (hst.pow 2)).hasDerivWithinAt.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.reduceSub, pow_one]; ring
  · rw [interior_Ici]; intro t ht
    have hbd := (saddle_cone_and_coord_bounds hω hN0 hN hsmall₁ hsmall₂ hy hmaps ht.le).2.1
    have h2 : |2 * s t * saddleCoord ω (N (y t))| ≤ (ω / 2) * s t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by rw [← sq_abs]; ring)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by nlinarith [(abs_le.mp h2).2, mul_nonneg hω.le (sq_nonneg (s t))])

private theorem exists_first_hit_pos {s : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hs0 : c₀ < s 0)
    (hs_cont : ContinuousOn s (Ici 0)) (hs_tend : Tendsto s atTop (𝓝 0)) :
    ∃ T > 0, ∃ t₁ ∈ Ioo 0 T, s t₁ = c₀ ∧ ∀ u ∈ Ico 0 t₁, c₀ < s u := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hs_tend.eventually (gt_mem_nhds hc₀))
  let T : ℝ := max M 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let S : Set ℝ := Icc 0 T ∩ s ⁻¹' Iic c₀
  have hS_closed : IsClosed S :=
    (hs_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S :=
    hS_closed.csInf_mem ⟨T, ⟨hT_pos.le, le_rfl⟩, (hM T (le_max_left _ _)).le⟩ hbdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    have hle : s t₁ ≤ c₀ := ht₁_mem.2; rw [← h0] at hle; linarith
  have hnot_mem : ∀ u ∈ Ico 0 t₁, c₀ < s u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (csInf_le hbdd ⟨⟨hu.1, hu.2.le.trans ht₁_mem.1.2⟩, hle⟩) hu.2
  have ht₁_eq : s t₁ = c₀ := by
    by_contra hne
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.1
      ((hs_cont t₁ (Icc_subset_Ici_self ht₁_mem.1)).mono Icc_subset_Ici_self)
      (c₀ - s t₁) (sub_pos.2 (lt_of_le_of_ne ht₁_mem.2 hne))
    let u := max 0 (t₁ - min (δ / 2) (t₁ / 2))
    have hu_mem : u ∈ Ico 0 t₁ := ⟨le_max_left _ _, max_lt ht₁_pos
      (by linarith [lt_min (half_pos hδ) (half_pos ht₁_pos)])⟩
    have hd := hδ_ball ⟨hu_mem.1, hu_mem.2.le.trans ht₁_mem.1.2⟩ (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (t₁ - min (δ / 2) (t₁ / 2)),
        min_le_left (δ / 2) (t₁ / 2)], by linarith [hu_mem.2]⟩)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hnot_mem u hu_mem]
  have ht₁_lt : t₁ < T := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦ by
    linarith [hM T (le_max_left _ _), hEq ▸ ht₁_eq]
  exact ⟨T, hT_pos, t₁, ⟨ht₁_pos, ht₁_lt⟩, ht₁_eq, hnot_mem⟩

private theorem exists_timeShift_eq_of_le_abs {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0}
    {r : ℝ} {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0)
    (hN : LipschitzOnWith ε_lip N (closedBall 0 r))
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)))
    (hsmall₂ : (ε_lip : ℝ) * (max 1 ω) ^ 2 ≤ ω ^ 2 / 8)
    {y₁ y₂ : ℝ → ℝ × ℝ}
    (hy₁ : IsIntegralCurveOn y₁ (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Ici 0))
    (hmaps₁ : MapsTo y₁ (Ici 0) (closedBall 0 r))
    (hy₂ : IsIntegralCurveOn y₂ (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Ici 0))
    (hmaps₂ : MapsTo y₂ (Ici 0) (closedBall 0 r))
    (hs₂0 : saddleCoord ω (y₂ 0) ≠ 0)
    (hsame : 0 < saddleCoord ω (y₁ 0) * saddleCoord ω (y₂ 0))
    (hle : |saddleCoord ω (y₂ 0)| ≤ |saddleCoord ω (y₁ 0)|) :
    ∃ t₁ ≥ 0, y₁ t₁ = y₂ 0 ∧
      t₁ ≤ |saddleCoord ω (y₂ 0) - saddleCoord ω (y₁ 0)| /
        ((3 / 4) * ω * |saddleCoord ω (y₂ 0)|) := by
  let s₁ : ℝ → ℝ := fun t ↦ saddleCoord ω (y₁ t)
  have hs₁_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt s₁ (-ω * s₁ t + saddleCoord ω (N (y₁ t))) (Ici 0) t := fun t ht ↦ by
    have hcomp := (saddleCoord ω).hasFDerivAt.comp_hasDerivWithinAt t (hy₁ t ht)
    rwa [map_add, saddleCoord_saddleLinearCLM hω.ne'] at hcomp
  have hs₁_cont : ContinuousOn s₁ (Ici 0) :=
    (saddleCoord ω).continuous.continuousOn.comp hy₁.continuousOn (mapsTo_univ _ _)
  have hs₁_tend : Tendsto s₁ atTop (𝓝 0) := by
    have hyt := ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall
      (hs := fun _s hs v ↦ norm_exp_saddleLinearCLM_stable_le hω hs v)
      (hu := fun _s hs v ↦ norm_exp_saddleLinearCLM_unstable_le hω hs v)
      (α := Real.toNNReal ω) (hN := hN) (hsmall := saddle_small_alpha hω hsmall₁)
      (hN0 := hN0) (isIdempotentElem_saddleStableProj hω.ne')
      (commute_saddleLinearCLM_saddleStableProj ω) hy₁ hmaps₁
    have h0 := (saddleCoord ω).continuous.tendsto 0; rw [map_zero] at h0; exact h0.comp hyt
  by_cases heq0 : s₁ 0 = saddleCoord ω (y₂ 0)
  · refine ⟨0, le_rfl, ?_, by positivity⟩
    have hP_eq : saddleStableProj ω (y₁ 0) = saddleStableProj ω (y₂ 0) := by
      rw [saddleStableProj_eq_smul hω.ne', saddleStableProj_eq_smul hω.ne']
      exact congrArg (· • (1, -ω)) heq0
    rw [(saddle_cone_and_coord_bounds hω hN0 hN hsmall₁ hsmall₂ hy₁ hmaps₁ le_rfl).2.2,
      (saddle_cone_and_coord_bounds hω hN0 hN hsmall₁ hsmall₂ hy₂ hmaps₂ le_rfl).2.2, hP_eq]
  · let σ : ℝ := if 0 < saddleCoord ω (y₂ 0) then 1 else -1
    have hσ_sq : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    let s_pos : ℝ → ℝ := fun t ↦ σ * s₁ t
    let c₀ : ℝ := σ * saddleCoord ω (y₂ 0)
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀, σ]; split_ifs with hc
      · simpa using hc
      · linarith [lt_of_le_of_ne (not_lt.1 hc) hs₂0]
    have hs₀_gt : c₀ < s_pos 0 := by
      dsimp [c₀, s_pos, σ]; split_ifs with hc
      · have hs₁_pos : 0 < s₁ 0 := (mul_pos_iff.1 hsame).elim (fun h ↦ h.1)
          (fun h ↦ absurd hc (not_lt.2 h.2.le))
        rw [abs_of_pos hc, abs_of_pos hs₁_pos] at hle
        exact lt_of_le_of_ne (by simpa using hle) (fun h ↦ heq0 (by linarith))
      · have hc_neg : saddleCoord ω (y₂ 0) < 0 := lt_of_le_of_ne (not_lt.1 hc) hs₂0
        have hs₁_neg : s₁ 0 < 0 := (mul_pos_iff.1 hsame).elim
          (fun h ↦ absurd h.2 (not_lt.2 hc_neg.le)) (fun h ↦ h.1)
        rw [abs_of_neg hc_neg, abs_of_neg hs₁_neg] at hle
        exact lt_of_le_of_ne (by simpa using hle) (fun h ↦ heq0 (by linarith))
    obtain ⟨T, _, t₁, ht₁, ht₁_eq, habove⟩ := exists_first_hit_pos hc₀_pos hs₀_gt
      (continuousOn_const.mul hs₁_cont) (by simpa using hs₁_tend.const_mul σ)
    have ht₁_eq' : s₁ t₁ = saddleCoord ω (y₂ 0) := by
      dsimp [s_pos, c₀, σ] at ht₁_eq; split_ifs at ht₁_eq <;> linarith
    have hP_eq : saddleStableProj ω (y₁ t₁) = saddleStableProj ω (y₂ 0) := by
      rw [saddleStableProj_eq_smul hω.ne', saddleStableProj_eq_smul hω.ne']
      exact congrArg (· • (1, -ω)) ht₁_eq'
    have hy_eq : y₁ t₁ = y₂ 0 := by
      rw [(saddle_cone_and_coord_bounds hω hN0 hN hsmall₁ hsmall₂ hy₁ hmaps₁ ht₁.1.le).2.2,
        (saddle_cone_and_coord_bounds hω hN0 hN hsmall₁ hsmall₂ hy₂ hmaps₂ le_rfl).2.2, hP_eq]
    have hder : ∀ u ∈ interior (Icc 0 t₁), deriv s_pos u ≤ -((3 / 4) * ω * c₀) := fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [(((hs₁_deriv u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)).const_mul σ).deriv]
      have hgt : c₀ < s_pos u := habove u ⟨hu.1.le, hu.2⟩
      have hbd := (saddle_cone_and_coord_bounds hω hN0 hN hsmall₁ hsmall₂ hy₁ hmaps₁ hu.1.le).2.1
      have hbd' : |σ * saddleCoord ω (N (y₁ u))| ≤ (ω / 4) * s_pos u := by
        rw [abs_mul, hσ_sq, one_mul]
        exact hbd.trans_eq (by
          rw [← abs_of_pos (hc₀_pos.trans hgt),
            show |s_pos u| = |σ * s₁ u| from rfl, abs_mul, hσ_sq, one_mul])
      have hmul_c₀ : (3 / 4) * ω * c₀ ≤ (3 / 4) * ω * s_pos u :=
        mul_le_mul_of_nonneg_left hgt.le (by positivity)
      have heq_der : σ * (-ω * s₁ u + saddleCoord ω (N (y₁ u))) =
          -ω * s_pos u + σ * saddleCoord ω (N (y₁ u)) := by dsimp [s_pos]; ring
      linarith [(abs_le.1 hbd').2, hmul_c₀, heq_der]
    have hmv := (convex_Icc 0 t₁).image_sub_le_mul_sub_of_deriv_le
      ((continuousOn_const.mul hs₁_cont).mono (fun u hu ↦ hu.1))
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (((hs₁_deriv u hu.1.le).hasDerivAt
          (Ici_mem_nhds hu.1)).const_mul σ).differentiableAt.differentiableWithinAt)
      hder 0 ⟨le_rfl, ht₁.1.le⟩ t₁ ⟨ht₁.1.le, le_rfl⟩ ht₁.1.le
    change s_pos t₁ - s_pos 0 ≤ -((3 / 4) * ω * c₀) * (t₁ - 0) at hmv
    rw [ht₁_eq, sub_zero] at hmv
    have hc₀_abs : c₀ = |saddleCoord ω (y₂ 0)| := by
      dsimp [c₀, σ]; split_ifs with hc
      · rw [one_mul]; exact (abs_of_pos hc).symm
      · rw [neg_one_mul]; exact (abs_of_neg (lt_of_le_of_ne (not_lt.1 hc) hs₂0)).symm
    have hden_pos : 0 < (3 / 4) * ω * |saddleCoord ω (y₂ 0)| :=
      mul_pos (mul_pos (by norm_num) hω) (abs_pos.2 hs₂0)
    have hmul : t₁ * ((3 / 4) * ω * |saddleCoord ω (y₂ 0)|) ≤ |saddleCoord ω (y₂ 0) - s₁ 0| := by
      have h1 : (3 / 4) * ω * c₀ * t₁ ≤ s_pos 0 - c₀ := by linarith
      rw [hc₀_abs] at h1
      calc t₁ * ((3 / 4) * ω * |saddleCoord ω (y₂ 0)|)
          = (3 / 4) * ω * |saddleCoord ω (y₂ 0)| * t₁ := by ring
        _ ≤ s_pos 0 - |saddleCoord ω (y₂ 0)| := h1
        _ = -(σ * (saddleCoord ω (y₂ 0) - s₁ 0)) := by
            rw [← hc₀_abs]; dsimp [s_pos, c₀]; ring
        _ ≤ |σ * (saddleCoord ω (y₂ 0) - s₁ 0)| := neg_le_abs _
        _ = |saddleCoord ω (y₂ 0) - s₁ 0| := by rw [abs_mul, hσ_sq, one_mul]
    exact ⟨t₁, ht₁.1.le, hy_eq, (le_div_iff₀ hden_pos).2 hmul⟩

/-- Quantitative time-shift matching for two confined forward solutions of a planar saddle
whose stable coordinates are within half the base coordinate at `0`. -/
theorem exists_timeShift_eq_of_confined_saddle {ω : ℝ} (hω : 0 < ω) {ε_lip : ℝ≥0}
    {r : ℝ} {N : (ℝ × ℝ) → (ℝ × ℝ)} (hN0 : N 0 = 0)
    (hN : LipschitzOnWith ε_lip N (closedBall 0 r))
    (hsmall₁ : 2 * (saddleDichotomyConst ω : ℝ) * ((ε_lip : ℝ) * 2) ≤
      ω / (4 * ((saddleDichotomyConst ω : ℝ) + 1)))
    (hsmall₂ : (ε_lip : ℝ) * (max 1 ω) ^ 2 ≤ ω ^ 2 / 8)
    {y₁ y₂ : ℝ → ℝ × ℝ}
    (hy₁ : IsIntegralCurveOn y₁ (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Ici 0))
    (hmaps₁ : MapsTo y₁ (Ici 0) (closedBall 0 r))
    (hy₂ : IsIntegralCurveOn y₂ (fun _ z ↦ saddleLinearCLM (ω ^ 2) z + N z) (Ici 0))
    (hmaps₂ : MapsTo y₂ (Ici 0) (closedBall 0 r))
    (hs₁0 : saddleCoord ω (y₁ 0) ≠ 0)
    (hclose : |saddleCoord ω (y₂ 0) - saddleCoord ω (y₁ 0)| ≤ |saddleCoord ω (y₁ 0)| / 2) :
    ∃ t₁ ≥ 0, ∃ t₂ ≥ 0, y₁ t₁ = y₂ t₂ ∧
      |t₁ - t₂| ≤ |saddleCoord ω (y₂ 0) - saddleCoord ω (y₁ 0)| /
        ((3 / 8) * ω * |saddleCoord ω (y₁ 0)|) := by
  have hs₂0 : saddleCoord ω (y₂ 0) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, abs_neg] at hclose; linarith [abs_pos.2 hs₁0]
  have hs₂_ge : |saddleCoord ω (y₁ 0)| / 2 ≤ |saddleCoord ω (y₂ 0)| := by
    have := abs_sub_abs_le_abs_sub (saddleCoord ω (y₁ 0)) (saddleCoord ω (y₂ 0))
    rw [abs_sub_comm] at this; linarith
  have hsame : 0 < saddleCoord ω (y₁ 0) * saddleCoord ω (y₂ 0) := by
    rcases lt_or_gt_of_ne hs₁0 with hneg | hpos
    · exact mul_pos_of_neg_of_neg hneg
        (by rw [abs_of_neg hneg] at hclose; linarith [(abs_le.1 hclose).2])
    · exact mul_pos hpos (by rw [abs_of_pos hpos] at hclose; linarith [(abs_le.1 hclose).1])
  have hden_pos : 0 < (3 / 8) * ω * |saddleCoord ω (y₁ 0)| :=
    mul_pos (mul_pos (by norm_num) hω) (abs_pos.2 hs₁0)
  rcases le_total |saddleCoord ω (y₂ 0)| |saddleCoord ω (y₁ 0)| with h21 | h12
  · obtain ⟨t₁, ht₁, hy_eq, hbd⟩ := exists_timeShift_eq_of_le_abs hω hN0 hN hsmall₁ hsmall₂
      hy₁ hmaps₁ hy₂ hmaps₂ hs₂0 hsame h21
    have hden_le : (3 / 8) * ω * |saddleCoord ω (y₁ 0)| ≤ (3 / 4) * ω * |saddleCoord ω (y₂ 0)| :=
      (mul_le_mul_of_nonneg_left hs₂_ge (by positivity)).trans_eq' (by ring)
    exact ⟨t₁, ht₁, 0, le_rfl, hy_eq, by
      rw [sub_zero, abs_of_nonneg ht₁]
      exact hbd.trans (div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le)⟩
  · obtain ⟨t₂, ht₂, hy_eq, hbd⟩ := exists_timeShift_eq_of_le_abs hω hN0 hN hsmall₁ hsmall₂
      hy₂ hmaps₂ hy₁ hmaps₁ hs₁0 (by rwa [mul_comm]) h12
    have hden_le : (3 / 8) * ω * |saddleCoord ω (y₁ 0)| ≤ (3 / 4) * ω * |saddleCoord ω (y₁ 0)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hω.le) (abs_nonneg _)
    exact ⟨0, le_rfl, t₂, ht₂, hy_eq.symm, by
      rw [zero_sub, abs_neg, abs_of_nonneg ht₂, abs_sub_comm]
      exact hbd.trans (div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le)⟩

end LocalSaddleDecay

/-! ### Two-Sided Grönwall Comparison and Transverse Crossings -/

section GronwallAndCrossing

/-- Two-sided Grönwall comparison for global solutions of two globally Lipschitz ODEs. -/
theorem dist_globalSolution_le_of_dist_field {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V₁ V₂ : E → E} {L₁ L₂ : ℝ≥0}
    (h₁ : LipschitzWith L₁ V₁) (_h₂ : LipschitzWith L₂ V₂) {d : ℝ}
    (hd : ∀ x, ‖V₁ x - V₂ x‖ ≤ d) (x₁ x₂ : E) (t : ℝ) :
    ‖ODE.globalSolution V₁ h₁ x₁ t - ODE.globalSolution V₂ _h₂ x₂ t‖ ≤
      (‖x₁ - x₂‖ + d * |t|) * Real.exp ((L₁ : ℝ) * |t|) := by
  let γ₁ := ODE.globalSolution V₁ h₁ x₁
  let γ₂ := ODE.globalSolution V₂ _h₂ x₂
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun u ↦ γ₁ u - γ₂ u) (f' := fun u ↦ V₁ (γ₁ u) - V₂ (γ₂ u))
    (a := min 0 t) (b := max 0 t) (t₀ := 0) (δ := ‖x₁ - x₂‖) (K := L₁) (ε := d)
    ⟨min_le_left _ _, le_max_left _ _⟩
    (fun s _ ↦ ((ODE.hasDerivAt_globalSolution V₁ h₁ x₁ s).sub
      (ODE.hasDerivAt_globalSolution V₂ _h₂ x₂ s)).hasDerivWithinAt)
    (by simp [γ₁, γ₂])
    (fun s _ ↦ by
      rw [show V₁ (γ₁ s) - V₂ (γ₂ s) = (V₁ (γ₁ s) - V₁ (γ₂ s)) + (V₁ (γ₂ s) - V₂ (γ₂ s)) by abel]
      have hL : ‖V₁ (γ₁ s) - V₁ (γ₂ s)‖ ≤ (L₁ : ℝ) * ‖γ₁ s - γ₂ s‖ := by
        simpa [dist_eq_norm] using h₁.dist_le_mul (γ₁ s) (γ₂ s)
      exact (norm_add_le _ _).trans (add_le_add hL (hd (γ₂ s))))
    t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [sub_zero] at hgr; refine hgr.trans ?_
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0)
  rcases eq_or_lt_of_le (L₁.coe_nonneg) with hL0 | hLpos
  · rw [← hL0, zero_mul, Real.exp_zero, mul_one, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hLpos.ne']
    have hzero := TauCeti.gronwallBound_zero_le_mul_exp (K := L₁) (ε := d) (x := |t|)
      L₁.coe_nonneg hd0
    rw [gronwallBound_of_K_ne_0 hLpos.ne'] at hzero
    dsimp only at hzero ⊢; rw [zero_mul, zero_add] at hzero; linarith

private theorem mul_abs_sub_le_abs_sub_of_deriv_ge {φ : ℝ → ℝ} {a b m : ℝ}
    (hφ : ∀ t ∈ Icc a b, DifferentiableAt ℝ φ t)
    (hslope : (∀ t ∈ Icc a b, m ≤ deriv φ t) ∨ (∀ t ∈ Icc a b, deriv φ t ≤ -m))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    m * |t₁ - t₂| ≤ |φ t₁ - φ t₂| := by
  have hsub : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → m * (v - u) ≤ |φ v - φ u| := by
    intro u v hu hv huv
    have hc : ContinuousOn φ (Icc u v) := fun s hs ↦
      (hφ s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ φ (interior (Icc u v)) := fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hφ s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩).differentiableWithinAt
    rcases hslope with hpos | hneg
    · exact ((convex_Icc u v).mul_sub_le_image_sub_of_le_deriv hc hd (fun s hs ↦ by
        rw [interior_Icc] at hs; exact hpos s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩)
        u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv).trans (le_abs_self _)
    · have hmv := (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le hc hd (fun s hs ↦ by
        rw [interior_Icc] at hs; exact hneg s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩)
        u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv
      exact (show m * (v - u) ≤ -(φ v - φ u) by linarith).trans (neg_le_abs _)
  rcases le_total t₁ t₂ with h | h
  · rw [abs_sub_comm t₁ t₂, abs_sub_comm (φ t₁) (φ t₂), abs_of_nonneg (sub_nonneg.2 h)]
    exact hsub t₁ t₂ ht₁ ht₂ h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hsub t₂ t₁ ht₂ ht₁ h

/-- **Quantitative transverse crossing**: if `ℓ ∘ γ` has uniform slope magnitude `≥ m > 0` on
`[-δ, δ]` and starts within `m * δ` of `ℓ₀` at `0`, there exists a unique crossing `τ ∈ (-δ, δ)`
with `ℓ (γ τ) = ℓ₀`. -/
theorem existsUnique_transverseCrossing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (ℓ : E →L[ℝ] ℝ) {ℓ₀ δ m : ℝ} (hm : 0 < m)
    (hγ : ∀ t ∈ Icc (-δ) δ, DifferentiableAt ℝ γ t)
    (hslope : (∀ t ∈ Icc (-δ) δ, m ≤ deriv (ℓ ∘ γ) t) ∨
      (∀ t ∈ Icc (-δ) δ, deriv (ℓ ∘ γ) t ≤ -m))
    (hinit : |ℓ (γ 0) - ℓ₀| < m * δ) :
    ∃! τ, τ ∈ Ioo (-δ) δ ∧ ℓ (γ τ) = ℓ₀ := by
  have hδ : 0 < δ := (mul_pos_iff_of_pos_left hm).1 (lt_of_le_of_lt (abs_nonneg _) hinit)
  have hφdiff : ∀ t ∈ Icc (-δ) δ, DifferentiableAt ℝ (ℓ ∘ γ) t := fun t ht ↦
    ℓ.differentiableAt.comp t (hγ t ht)
  have h_pos_cross : ∀ φ : ℝ → ℝ, (∀ t ∈ Icc (-δ) δ, DifferentiableAt ℝ φ t) →
      (∀ t ∈ Icc (-δ) δ, m ≤ deriv φ t) → ∀ l₀ : ℝ, |φ 0 - l₀| < m * δ →
      ∃ τ ∈ Ioo (-δ) δ, φ τ = l₀ := by
    intro φ hφ hpos l₀ h0
    have hc : ContinuousOn φ (Icc (-δ) δ) := fun t ht ↦
      (hφ t ht).continuousAt.continuousWithinAt
    have hleft : φ (-δ) < l₀ := by
      have hmv := (convex_Icc (-δ) 0).mul_sub_le_image_sub_of_le_deriv
        (hc.mono (Icc_subset_Icc le_rfl hδ.le))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hφ t ⟨ht.1.le, ht.2.le.trans hδ.le⟩).differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact hpos t ⟨ht.1.le, ht.2.le.trans hδ.le⟩)
        (-δ) ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, le_rfl⟩ (by linarith)
      linarith [(abs_lt.1 h0).2]
    have hright : l₀ < φ δ := by
      have hmv := (convex_Icc 0 δ).mul_sub_le_image_sub_of_le_deriv
        (hc.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hφ t ⟨(by linarith : -δ ≤ 0).trans ht.1.le, ht.2.le⟩).differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact hpos t ⟨(by linarith : -δ ≤ 0).trans ht.1.le, ht.2.le⟩)
        0 ⟨le_rfl, hδ.le⟩ δ ⟨hδ.le, le_rfl⟩ hδ.le
      linarith [(abs_lt.1 h0).1]
    obtain ⟨τ, hτ_icc, hτ_eq⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ) hc
      ⟨hleft.le, hright.le⟩
    exact ⟨τ, ⟨lt_of_le_of_ne hτ_icc.1 fun heq ↦ by rw [← heq] at hτ_eq; exact hleft.ne hτ_eq,
      lt_of_le_of_ne hτ_icc.2 fun heq ↦ by rw [heq] at hτ_eq; exact hright.ne' hτ_eq⟩, hτ_eq⟩
  obtain ⟨τ, hτmem, hτeq⟩ : ∃ τ ∈ Ioo (-δ) δ, ℓ (γ τ) = ℓ₀ := by
    rcases hslope with hpos | hneg
    · exact h_pos_cross (ℓ ∘ γ) hφdiff hpos ℓ₀ hinit
    · obtain ⟨τ, hτm, hτe⟩ := h_pos_cross (fun s ↦ -(ℓ ∘ γ) s)
        (fun t ht ↦ (hφdiff t ht).neg) (fun t ht ↦ by rw [deriv.fun_neg]; linarith [hneg t ht])
        (-ℓ₀) (by rw [neg_sub_neg, abs_sub_comm]; exact hinit)
      exact ⟨τ, hτm, by change -(ℓ (γ τ)) = -ℓ₀ at hτe; linarith⟩
  refine ⟨τ, ⟨hτmem, hτeq⟩, fun τ' ⟨hτ'mem, hτ'eq⟩ ↦ ?_⟩
  have hb := mul_abs_sub_le_abs_sub_of_deriv_ge hφdiff hslope
    (Ioo_subset_Icc_self hτ'mem) (Ioo_subset_Icc_self hτmem)
  rw [show (ℓ ∘ γ) τ' = ℓ₀ from hτ'eq, show (ℓ ∘ γ) τ = ℓ₀ from hτeq, sub_self, abs_zero] at hb
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (by nlinarith))

/-- Quantitative bound on a single transverse crossing from `0`. -/
theorem abs_transverseCrossing_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (ℓ : E →L[ℝ] ℝ) {ℓ₀ δ m τ : ℝ} (hm : 0 < m)
    (hγ : ∀ t ∈ Icc (-δ) δ, DifferentiableAt ℝ γ t)
    (hslope : (∀ t ∈ Icc (-δ) δ, m ≤ deriv (ℓ ∘ γ) t) ∨
      (∀ t ∈ Icc (-δ) δ, deriv (ℓ ∘ γ) t ≤ -m))
    (hτ : τ ∈ Icc (-δ) δ) (h0 : (0 : ℝ) ∈ Icc (-δ) δ) (heq : ℓ (γ τ) = ℓ₀) :
    |τ| ≤ |ℓ (γ 0) - ℓ₀| / m := by
  have hb := mul_abs_sub_le_abs_sub_of_deriv_ge
    (fun t ht ↦ ℓ.differentiableAt.comp t (hγ t ht)) hslope hτ h0
  rw [sub_zero, show (ℓ ∘ γ) τ = ℓ₀ from heq, show (ℓ ∘ γ) 0 = ℓ (γ 0) from rfl,
    abs_sub_comm] at hb
  exact (le_div_iff₀ hm).2 (by linarith)

/-- Quantitative distance bound between transverse crossings of two curves. -/
theorem abs_sub_le_of_transverseCrossing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₂ : ℝ → E} (ℓ : E →L[ℝ] ℝ) {ℓ₀ δ m d τ₁ τ₂ : ℝ} (hm : 0 < m)
    (hγ₁ : ∀ t ∈ Icc (-δ) δ, DifferentiableAt ℝ γ₁ t)
    (hslope : (∀ t ∈ Icc (-δ) δ, m ≤ deriv (ℓ ∘ γ₁) t) ∨
      (∀ t ∈ Icc (-δ) δ, deriv (ℓ ∘ γ₁) t ≤ -m))
    (hτ₁ : τ₁ ∈ Icc (-δ) δ) (hτ₂ : τ₂ ∈ Icc (-δ) δ)
    (h1eq : ℓ (γ₁ τ₁) = ℓ₀) (h2eq : ℓ (γ₂ τ₂) = ℓ₀)
    (hdist : ∀ t ∈ Icc (-δ) δ, |ℓ (γ₁ t) - ℓ (γ₂ t)| ≤ d) :
    |τ₁ - τ₂| ≤ d / m := by
  have hb := mul_abs_sub_le_abs_sub_of_deriv_ge
    (fun t ht ↦ ℓ.differentiableAt.comp t (hγ₁ t ht)) hslope hτ₁ hτ₂
  have hd : |ℓ (γ₁ τ₁) - ℓ (γ₁ τ₂)| ≤ d := by
    rw [h1eq, ← h2eq, abs_sub_comm]; exact hdist τ₂ hτ₂
  exact (le_div_iff₀ hm).2 (by change |ℓ (γ₁ τ₁) - ℓ (γ₁ τ₂)| ≥ m * |τ₁ - τ₂| at hb; nlinarith)

end GronwallAndCrossing

end Dynamics
