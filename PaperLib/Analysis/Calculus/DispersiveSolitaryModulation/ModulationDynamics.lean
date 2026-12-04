module

public import PaperLib.Analysis.PDE.StabilityMultiSolitons.BarrierBootstrap
public import PaperLib.Analysis.PDE.StabilityMultiSolitons.Modulation

import PaperLib.Analysis.PDE.StabilityMultiSolitons.OrbitalStability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Dynamic Modulation Equations, Quadratic Parameter Drift, and Bootstrap Trapping

Around a modulated decomposition `u(t) = Φ(p(t)) + ε(t)` satisfying nonlinear orthogonality
`Λ(p(t))(ε(t)) = 0`, differentiating the constraint couples the modulation velocity deviation
`p'(t) - s₀` to the residual `ε(t)` through `PaperLib.ContinuousLinearMap.dynamicModulationOp`
(an `O(‖ε‖)` perturbation of `PaperLib.ContinuousLinearMap.modulationCouplingOp`). Under the
Euler–Lagrange adjoint cancellation `Λ' s₀ ε + Λ₀ w_lin = 0`, `‖p'(t) - s₀‖` is quadratic in
`‖ε(t)‖`, closing a coupled Weinstein–Lyapunov residual and drift bootstrap and yielding
asymptotic modulation convergence whenever `‖ε(t)‖` is `L²`-integrable in time.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ContinuousLinearMap.dynamicModulationOp`: the dynamic modulation operator
  `v ↦ Λ₀ (Φ' v) - Λ' v ε` in `P →L[ℝ] F` at residual `ε : E`.
- `PaperLib.ContinuousLinearMap.modulationForcing`: the effective modulation forcing
  `Λ' s₀ ε + Λ₀ (w_lin + n)` in `F`.
- `PaperLib.ContinuousLinearMap.dynamicModulationEquivOfNormLe`: continuous linear equivalence
  `P ≃L[ℝ] F` representing `dynamicModulationOp` in the small-residual Neumann regime.
- `PaperLib.MeasureTheory.asymptoticModulationParam`: the asymptotic modulation limit
  `q t₀ + ∫ s in Set.Ici t₀, q' s` in a real normed space `P`.
- `PaperLib.ContinuousLinearMap.euclideanSecondAxisTilt`: continuous bilinear tilt derivative
  `v ↦ v • EuclideanSpace.proj 1` on `ℝ × EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PaperLib.ContinuousLinearMap.norm_dynamicModulationOp_sub_modulationCouplingOp_le`:
  operator-norm perturbation bound `‖dynamicModulationOp Φ' Λ₀ Λ' ε - Λ₀ ∘L Φ'‖ ≤ ‖Λ'‖ * ‖ε‖`.
- `PaperLib.ContinuousLinearMap.modulationForcing_eq_of_add_eq_zero`,
  `PaperLib.ContinuousLinearMap.norm_modulationForcing_le`: adjoint cancellation reduction and
  norm bound for `modulationForcing`.
- `PaperLib.ContinuousLinearMap.dynamicModulationOp_sub_eq_modulationForcing`,
  `PaperLib.ContinuousLinearMap.dynamicModulationOp_sub_eq_modulationForcing_of_eventuallyEq`:
  differentiated orthogonality identity coupling `p' - s₀` to `modulationForcing`.
- `PaperLib.ContinuousLinearMap.isInvertible_dynamicModulationOp_of_norm_le`,
  `PaperLib.ContinuousLinearMap.norm_le_of_dynamicModulationOp_eq`,
  `PaperLib.ContinuousLinearMap.norm_inverse_dynamicModulationOp_le`: small-residual Neumann
  invertibility and quantitative drift / inverse-norm bounds.
- `PaperLib.ContinuousLinearMap.norm_sub_le_of_adjoint_cancellation`,
  `PaperLib.ContinuousLinearMap.norm_sub_le_of_eventuallyEq_of_adjoint_cancellation`: quadratic
  parameter drift `‖p' - s₀‖ ≤ 2 * ‖D.symm‖ * ‖Λ (p t)‖ * C_nl * ‖ε t‖ ^ 2` under adjoint
  cancellation.
- `PaperLib.Metric.modulated_lyapunov_drift_bootstrap_Icc`: finite-horizon coupled residual,
  Lyapunov functional, and parameter-drift bootstrap on `Set.Icc t₀ T` (including `ρ = 0`).
- `PaperLib.MeasureTheory.integrableOn_of_locallyIntegrableOn_of_norm_le_sq`,
  `PaperLib.MeasureTheory.tendsto_and_norm_sub_asymptoticModulationParam_le`: global Bochner
  integrability, asymptotic modulation convergence, and tail rate under `L²(t₀, ∞)` decay.
- `PaperLib.ContinuousLinearMap.dynamicModulationOp_euclidean_eq`,
  `PaperLib.ContinuousLinearMap.isInvertible_dynamicModulationOp_euclidean_half`,
  `PaperLib.ContinuousLinearMap.not_isInvertible_dynamicModulationOp_euclidean_one`: explicit
  invertibility and criticality threshold computations on `EuclideanSpace ℝ (Fin 2)`.

## References

* M. I. Weinstein, *Modulational stability of ground states of nonlinear Schrödinger equations*
  (1985), SIAM Journal on Mathematical Analysis 16(3), 472–491, Sections 2–4, doi:10.1137/0516034.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis* (2006), American Mathematical
  Society, Providence, RI, Chapters 1 and 5, ISBN 0-8218-4143-2.

## Tags

modulation equations, solitary waves, quadratic drift, Neumann invertibility, Lyapunov bootstrap
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Dynamic modulation operator and effective modulation forcing -/

section DynamicOperator

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The dynamic modulation operator `v ↦ Λ₀ (Φ' v) - Λ' v ε` in `P →L[ℝ] F` associated with a
profile derivative `Φ' : P →L[ℝ] E`, an orthogonality functional `Λ₀ : E →L[ℝ] F`, the Fréchet
derivative `Λ' : P →L[ℝ] E →L[ℝ] F` of the orthogonality map, and a residual `ε : E`. -/
noncomputable def dynamicModulationOp (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F)
    (Λ' : P →L[ℝ] E →L[ℝ] F) (ε : E) : P →L[ℝ] F :=
  Λ₀.comp Φ' - Λ'.flip ε

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.dynamicModulationOp`. -/
lemma dynamicModulationOp_def (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F)
    (Λ' : P →L[ℝ] E →L[ℝ] F) (ε : E) :
    dynamicModulationOp Φ' Λ₀ Λ' ε = Λ₀.comp Φ' - Λ'.flip ε := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.dynamicModulationOp`. -/
lemma dynamicModulationOp_apply (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F)
    (Λ' : P →L[ℝ] E →L[ℝ] F) (ε : E) (v : P) :
    dynamicModulationOp Φ' Λ₀ Λ' ε v = Λ₀ (Φ' v) - Λ' v ε := by rfl

/-- At zero residual `ε = 0`, the dynamic modulation operator collapses to the static coupling
operator `PaperLib.ContinuousLinearMap.modulationCouplingOp Λ₀ Φ'`. -/
@[simp]
lemma dynamicModulationOp_zero_right (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F)
    (Λ' : P →L[ℝ] E →L[ℝ] F) :
    dynamicModulationOp Φ' Λ₀ Λ' (0 : E) = modulationCouplingOp Λ₀ Φ' := by
  ext v
  simp [dynamicModulationOp_apply]

/-- When the orthogonality functional is parameter-independent (`Λ' = 0`), the dynamic modulation
operator coincides with `PaperLib.ContinuousLinearMap.modulationCouplingOp Λ₀ Φ'`. -/
@[simp]
lemma dynamicModulationOp_zero_deriv (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F) (ε : E) :
    dynamicModulationOp Φ' Λ₀ (0 : P →L[ℝ] E →L[ℝ] F) ε = modulationCouplingOp Λ₀ Φ' := by
  ext v
  simp [dynamicModulationOp_apply]

/-- Operator-norm perturbation estimate:
`PaperLib.ContinuousLinearMap.dynamicModulationOp Φ' Λ₀ Λ' ε` differs from
`PaperLib.ContinuousLinearMap.modulationCouplingOp Λ₀ Φ'` by at most `‖Λ'‖ * ‖ε‖`. -/
theorem norm_dynamicModulationOp_sub_modulationCouplingOp_le
    (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F) (Λ' : P →L[ℝ] E →L[ℝ] F) (ε : E) :
    ‖dynamicModulationOp Φ' Λ₀ Λ' ε - modulationCouplingOp Λ₀ Φ'‖ ≤ ‖Λ'‖ * ‖ε‖ := by
  have hdiff : dynamicModulationOp Φ' Λ₀ Λ' ε - modulationCouplingOp Λ₀ Φ' = -(Λ'.flip ε) := by
    ext v
    simp [dynamicModulationOp_apply]
  rw [hdiff, norm_neg]
  exact (le_opNorm Λ'.flip ε).trans_eq (by rw [opNorm_flip])

/-- The effective modulation forcing `Λ' s₀ ε + Λ₀ (w_lin + n)` in `F` generated by a secular
velocity `s₀ : P`, a linearized evolution term `w_lin : E`, and a nonlinear remainder `n : E` at
residual `ε : E`. -/
def modulationForcing (Λ₀ : E →L[ℝ] F) (Λ' : P →L[ℝ] E →L[ℝ] F) (ε : E) (s₀ : P)
    (w_lin n : E) : F :=
  Λ' s₀ ε + Λ₀ (w_lin + n)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.modulationForcing`. -/
lemma modulationForcing_def (Λ₀ : E →L[ℝ] F) (Λ' : P →L[ℝ] E →L[ℝ] F) (ε : E) (s₀ : P)
    (w_lin n : E) :
    modulationForcing Λ₀ Λ' ε s₀ w_lin n = Λ' s₀ ε + Λ₀ (w_lin + n) := by rfl

/-- When the residual, linearized term, and nonlinear remainder all vanish, the effective
modulation forcing vanishes. -/
@[simp]
lemma modulationForcing_zero (Λ₀ : E →L[ℝ] F) (Λ' : P →L[ℝ] E →L[ℝ] F) (s₀ : P) :
    modulationForcing Λ₀ Λ' (0 : E) s₀ (0 : E) (0 : E) = 0 := by
  simp [modulationForcing_def]

/-- Under the differentiated Euler–Lagrange adjoint cancellation `Λ' s₀ ε + Λ₀ w_lin = 0`, the
effective modulation forcing reduces to the purely nonlinear projection `Λ₀ n`. -/
theorem modulationForcing_eq_of_add_eq_zero {Λ₀ : E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F}
    {ε : E} {s₀ : P} {w_lin : E} (hcancel : Λ' s₀ ε + Λ₀ w_lin = 0) (n : E) :
    modulationForcing Λ₀ Λ' ε s₀ w_lin n = Λ₀ n := by
  rw [modulationForcing_def, map_add, ← add_assoc, hcancel, zero_add]

/-- Triangle and operator-norm upper bound on `PaperLib.ContinuousLinearMap.modulationForcing`. -/
theorem norm_modulationForcing_le (Λ₀ : E →L[ℝ] F) (Λ' : P →L[ℝ] E →L[ℝ] F) (ε : E) (s₀ : P)
    (w_lin n : E) :
    ‖modulationForcing Λ₀ Λ' ε s₀ w_lin n‖ ≤
      ‖Λ'‖ * ‖s₀‖ * ‖ε‖ + ‖Λ₀‖ * (‖w_lin‖ + ‖n‖) := by
  rw [modulationForcing_def]
  have hbil : ‖Λ' s₀ ε‖ ≤ ‖Λ'‖ * ‖s₀‖ * ‖ε‖ :=
    (le_opNorm (Λ' s₀) ε).trans
      ((mul_le_mul_of_nonneg_right (le_opNorm Λ' s₀) (norm_nonneg ε)).trans_eq (by ring))
  have hlin : ‖Λ₀ (w_lin + n)‖ ≤ ‖Λ₀‖ * (‖w_lin‖ + ‖n‖) :=
    (le_opNorm Λ₀ (w_lin + n)).trans
      (mul_le_mul_of_nonneg_left (norm_add_le w_lin n) (norm_nonneg Λ₀))
  exact (norm_add_le _ _).trans (add_le_add hbil hlin)

end DynamicOperator

/-! ### Differentiated orthogonality, Neumann invertibility, and quadratic drift -/

section DifferentiatedOrthogonality

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiated modulation orthogonality identity: if `p : ℝ → P` and `ε : ℝ → E` have
derivatives `p'` and `ε'` at `t`, `Λ : P → E →L[ℝ] F` has Fréchet derivative `Λ'` at `p t`, the
paired orthogonality curve `s ↦ Λ (p s) (ε s)` has derivative `0` at `t`, and the residual
velocity satisfies `ε' + Φ' (p' - s₀) = w_lin + n`, then `p' - s₀` solves the linear dynamic
modulation equation with right-hand side `modulationForcing (Λ (p t)) Λ' (ε t) s₀ w_lin n`. -/
theorem dynamicModulationOp_sub_eq_modulationForcing
    {p : ℝ → P} {p' : P} {ε : ℝ → E} {ε' : E} {t : ℝ}
    {Λ : P → E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F}
    {Φ' : P →L[ℝ] E} {s₀ : P} {w_lin n : E}
    (hp : HasDerivAt p p' t) (hε : HasDerivAt ε ε' t)
    (hΛ : HasFDerivAt Λ Λ' (p t))
    (horth : HasDerivAt (fun s ↦ Λ (p s) (ε s)) 0 t)
    (hevol : ε' + Φ' (p' - s₀) = w_lin + n) :
    dynamicModulationOp Φ' (Λ (p t)) Λ' (ε t) (p' - s₀) =
      modulationForcing (Λ (p t)) Λ' (ε t) s₀ w_lin n := by
  have hΛp : HasDerivAt (fun s ↦ Λ (p s)) (Λ' p') t := hΛ.comp_hasDerivAt t hp
  have hbil : HasDerivAt (fun s ↦ Λ (p s) (ε s)) (Λ' p' (ε t) + Λ (p t) ε') t := by
    simpa only [add_comm] using hΛp.clm_apply hε
  have hzero : Λ' p' (ε t) + Λ (p t) ε' = 0 := hbil.unique horth
  have hp_decomp : Λ' p' (ε t) = Λ' (p' - s₀) (ε t) + Λ' s₀ (ε t) := by
    have hadd := DFunLike.congr_fun (map_add Λ' (p' - s₀) s₀) (ε t)
    rwa [sub_add_cancel, add_apply] at hadd
  have hε'_decomp : Λ (p t) ε' = Λ (p t) (w_lin + n) - Λ (p t) (Φ' (p' - s₀)) := by
    rw [eq_sub_of_add_eq hevol, map_sub]
  rw [hp_decomp, hε'_decomp] at hzero
  rw [dynamicModulationOp_apply, modulationForcing_def]
  exact sub_eq_zero.mp (by
    calc
      Λ (p t) (Φ' (p' - s₀)) - Λ' (p' - s₀) (ε t) - (Λ' s₀ (ε t) + Λ (p t) (w_lin + n))
        = -(Λ' (p' - s₀) (ε t) + Λ' s₀ (ε t) +
            (Λ (p t) (w_lin + n) - Λ (p t) (Φ' (p' - s₀)))) := by abel
      _ = 0 := by rw [hzero, neg_zero])

/-- Eventual-orthogonality specialization of
`PaperLib.ContinuousLinearMap.dynamicModulationOp_sub_eq_modulationForcing`: if
`(fun s ↦ Λ (p s) (ε s)) =ᶠ[𝓝 t] 0`, its derivative at `t` vanishes automatically. -/
theorem dynamicModulationOp_sub_eq_modulationForcing_of_eventuallyEq
    {p : ℝ → P} {p' : P} {ε : ℝ → E} {ε' : E} {t : ℝ}
    {Λ : P → E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F}
    {Φ' : P →L[ℝ] E} {s₀ : P} {w_lin n : E}
    (hp : HasDerivAt p p' t) (hε : HasDerivAt ε ε' t)
    (hΛ : HasFDerivAt Λ Λ' (p t))
    (horth : (fun s ↦ Λ (p s) (ε s)) =ᶠ[𝓝 t] 0)
    (hevol : ε' + Φ' (p' - s₀) = w_lin + n) :
    dynamicModulationOp Φ' (Λ (p t)) Λ' (ε t) (p' - s₀) =
      modulationForcing (Λ (p t)) Λ' (ε t) s₀ w_lin n :=
  dynamicModulationOp_sub_eq_modulationForcing hp hε hΛ
    ((hasDerivAt_const t (0 : F)).congr_of_eventuallyEq horth) hevol

private lemma norm_comp_dynamicModulationOp_sub_le (D : P ≃L[ℝ] F)
    {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {ε : E} {θ₀ : ℝ}
    (hstat : ‖(D.symm : F →L[ℝ] P).comp (Λ₀.comp Φ' - (D : P →L[ℝ] F))‖ ≤ θ₀)
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε‖ ≤ (1 - θ₀) / 2) :
    ‖(D.symm : F →L[ℝ] P).comp (dynamicModulationOp Φ' Λ₀ Λ' ε - (D : P →L[ℝ] F))‖ ≤
      (1 + θ₀) / 2 := by
  have hsub : dynamicModulationOp Φ' Λ₀ Λ' ε - (D : P →L[ℝ] F) =
      (Λ₀.comp Φ' - (D : P →L[ℝ] F)) - Λ'.flip ε := by
    ext v
    simp only [sub_apply, dynamicModulationOp_apply, comp_apply, flip_apply]
    abel
  have hpert : ‖(D.symm : F →L[ℝ] P).comp (Λ'.flip ε)‖ ≤ (1 - θ₀) / 2 :=
    (opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)).trans
        (by rwa [opNorm_flip, ← mul_assoc]))
  rw [hsub, comp_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hstat hpert).trans_eq (by ring))

/-- Quantitative Neumann a priori estimate for solutions `q' : P` of the linear dynamic modulation
system `dynamicModulationOp Φ' Λ₀ Λ' ε q' = r`. -/
theorem norm_le_of_dynamicModulationOp_eq (D : P ≃L[ℝ] F)
    {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {ε : E} {θ₀ : ℝ}
    (hθ : θ₀ < 1)
    (hstat : ‖(D.symm : F →L[ℝ] P).comp (Λ₀.comp Φ' - (D : P →L[ℝ] F))‖ ≤ θ₀)
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε‖ ≤ (1 - θ₀) / 2)
    {q' : P} {r : F} (hqr : dynamicModulationOp Φ' Λ₀ Λ' ε q' = r) :
    ‖q'‖ ≤ (2 * ‖(D.symm : F →L[ℝ] P)‖ / (1 - θ₀)) * ‖r‖ := by
  let U : P →L[ℝ] P :=
    (D.symm : F →L[ℝ] P).comp (dynamicModulationOp Φ' Λ₀ Λ' ε - (D : P →L[ℝ] F))
  have hU_le : ‖U‖ ≤ (1 + θ₀) / 2 := norm_comp_dynamicModulationOp_sub_le D hstat hres
  have hq'_id : q' = D.symm r - U q' := by
    have hU_apply : U q' = D.symm (dynamicModulationOp Φ' Λ₀ Λ' ε q') - D.symm (D q') := by
      simp [U]
    rw [hU_apply, hqr, D.symm_apply_apply]
    abel
  have htri : ‖q'‖ ≤ ‖D.symm r‖ + ‖U q'‖ := by
    conv_lhs => rw [hq'_id]
    exact norm_sub_le _ _
  have hUq : ‖U q'‖ ≤ ‖U‖ * ‖q'‖ := le_opNorm U q'
  have hDr : ‖D.symm r‖ ≤ ‖(D.symm : F →L[ℝ] P)‖ * ‖r‖ := le_opNorm (D.symm : F →L[ℝ] P) r
  have h_scaled : (1 - ‖U‖) * ‖q'‖ ≤ ‖(D.symm : F →L[ℝ] P)‖ * ‖r‖ := by nlinarith
  have h_lower : ((1 - θ₀) / 2) * ‖q'‖ ≤ ‖(D.symm : F →L[ℝ] P)‖ * ‖r‖ :=
    (mul_le_mul_of_nonneg_right (by linarith : (1 - θ₀) / 2 ≤ 1 - ‖U‖) (norm_nonneg q')).trans
      h_scaled
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hθ)]
  linarith

/-- Quadratic modulation velocity bound under exact static coupling `(Λ (p t)).comp Φ' = D` and
differentiated Euler–Lagrange adjoint cancellation `Λ' s₀ (ε t) + Λ (p t) w_lin = 0`: when
`‖D.symm‖ * ‖Λ'‖ * ‖ε t‖ ≤ 1 / 2` and `‖n‖ ≤ C_nl * ‖ε t‖ ^ 2`, the parameter drift satisfies
`‖p' - s₀‖ ≤ 2 * ‖D.symm‖ * ‖Λ (p t)‖ * C_nl * ‖ε t‖ ^ 2`. -/
theorem norm_sub_le_of_adjoint_cancellation
    {p : ℝ → P} {p' : P} {ε : ℝ → E} {ε' : E} {t : ℝ}
    {Λ : P → E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F}
    {Φ' : P →L[ℝ] E} {s₀ : P} {w_lin n : E} {C_nl : ℝ}
    (D : P ≃L[ℝ] F)
    (hp : HasDerivAt p p' t) (hε : HasDerivAt ε ε' t)
    (hΛ : HasFDerivAt Λ Λ' (p t))
    (horth : HasDerivAt (fun s ↦ Λ (p s) (ε s)) 0 t)
    (hevol : ε' + Φ' (p' - s₀) = w_lin + n)
    (hD : (Λ (p t)).comp Φ' = (D : P →L[ℝ] F))
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε t‖ ≤ 1 / 2)
    (hcancel : Λ' s₀ (ε t) + Λ (p t) w_lin = 0)
    (hn : ‖n‖ ≤ C_nl * ‖ε t‖ ^ 2) :
    ‖p' - s₀‖ ≤ 2 * ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ (p t)‖ * C_nl * ‖ε t‖ ^ 2 := by
  have hsys := modulationForcing_eq_of_add_eq_zero hcancel n ▸
    dynamicModulationOp_sub_eq_modulationForcing hp hε hΛ horth hevol
  have hstat : ‖(D.symm : F →L[ℝ] P).comp ((Λ (p t)).comp Φ' - (D : P →L[ℝ] F))‖ ≤ 0 := by
    rw [hD, sub_self, comp_zero, norm_zero]
  have hdr := norm_le_of_dynamicModulationOp_eq D zero_lt_one hstat
    (by simpa only [sub_zero] using hres) hsys
  rw [sub_zero, div_one] at hdr
  have hΛn := (le_opNorm (Λ (p t)) n).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  exact hdr.trans ((mul_le_mul_of_nonneg_left hΛn (by positivity)).trans_eq (by ring))

/-- Eventual-orthogonality specialization of
`PaperLib.ContinuousLinearMap.norm_sub_le_of_adjoint_cancellation` under
`(fun s ↦ Λ (p s) (ε s)) =ᶠ[𝓝 t] 0`. -/
theorem norm_sub_le_of_eventuallyEq_of_adjoint_cancellation
    {p : ℝ → P} {p' : P} {ε : ℝ → E} {ε' : E} {t : ℝ}
    {Λ : P → E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F}
    {Φ' : P →L[ℝ] E} {s₀ : P} {w_lin n : E} {C_nl : ℝ}
    (D : P ≃L[ℝ] F)
    (hp : HasDerivAt p p' t) (hε : HasDerivAt ε ε' t)
    (hΛ : HasFDerivAt Λ Λ' (p t))
    (horth : (fun s ↦ Λ (p s) (ε s)) =ᶠ[𝓝 t] 0)
    (hevol : ε' + Φ' (p' - s₀) = w_lin + n)
    (hD : (Λ (p t)).comp Φ' = (D : P →L[ℝ] F))
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε t‖ ≤ 1 / 2)
    (hcancel : Λ' s₀ (ε t) + Λ (p t) w_lin = 0)
    (hn : ‖n‖ ≤ C_nl * ‖ε t‖ ^ 2) :
    ‖p' - s₀‖ ≤ 2 * ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ (p t)‖ * C_nl * ‖ε t‖ ^ 2 :=
  norm_sub_le_of_adjoint_cancellation D hp hε hΛ
    ((hasDerivAt_const t (0 : F)).congr_of_eventuallyEq horth) hevol hD hres hcancel hn

end DifferentiatedOrthogonality

section NeumannInvertibility

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Small-residual Neumann invertibility of `PaperLib.ContinuousLinearMap.dynamicModulationOp`: if
`P` is a Banach space, `D : P ≃L[ℝ] F` is a reference continuous linear equivalence with static
coupling defect `‖D.symm ∘L (Λ₀ ∘L Φ' - D)‖ ≤ θ₀` for `θ₀ < 1`, and the residual satisfies
`‖D.symm‖ * ‖Λ'‖ * ‖ε‖ ≤ (1 - θ₀) / 2`, then `dynamicModulationOp Φ' Λ₀ Λ' ε` is invertible. -/
theorem isInvertible_dynamicModulationOp_of_norm_le (D : P ≃L[ℝ] F)
    {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {ε : E} {θ₀ : ℝ}
    (hθ : θ₀ < 1)
    (hstat : ‖(D.symm : F →L[ℝ] P).comp (Λ₀.comp Φ' - (D : P →L[ℝ] F))‖ ≤ θ₀)
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε‖ ≤ (1 - θ₀) / 2) :
    (dynamicModulationOp Φ' Λ₀ Λ' ε).IsInvertible :=
  isInvertible_of_norm_comp_sub_lt_one D
    ((norm_comp_dynamicModulationOp_sub_le D hstat hres).trans_lt (by linarith))

/-- Explicit continuous linear equivalence `P ≃L[ℝ] F` representing
`PaperLib.ContinuousLinearMap.dynamicModulationOp Φ' Λ₀ Λ' ε` in the small-residual Neumann
regime. -/
noncomputable def dynamicModulationEquivOfNormLe (D : P ≃L[ℝ] F)
    {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {ε : E} {θ₀ : ℝ}
    (hθ : θ₀ < 1)
    (hstat : ‖(D.symm : F →L[ℝ] P).comp (Λ₀.comp Φ' - (D : P →L[ℝ] F))‖ ≤ θ₀)
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε‖ ≤ (1 - θ₀) / 2) : P ≃L[ℝ] F :=
  (isInvertible_dynamicModulationOp_of_norm_le D hθ hstat hres).choose

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.dynamicModulationEquivOfNormLe`. -/
@[simp]
lemma dynamicModulationEquivOfNormLe_apply (D : P ≃L[ℝ] F)
    {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {ε : E} {θ₀ : ℝ}
    (hθ : θ₀ < 1)
    (hstat : ‖(D.symm : F →L[ℝ] P).comp (Λ₀.comp Φ' - (D : P →L[ℝ] F))‖ ≤ θ₀)
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε‖ ≤ (1 - θ₀) / 2) (v : P) :
    dynamicModulationEquivOfNormLe D hθ hstat hres v =
      dynamicModulationOp Φ' Λ₀ Λ' ε v :=
  DFunLike.congr_fun
    (isInvertible_dynamicModulationOp_of_norm_le D hθ hstat hres).choose_spec v

/-- Operator-norm bound `‖(dynamicModulationEquivOfNormLe D hθ hstat hres).symm‖ ≤
2 * ‖D.symm‖ / (1 - θ₀)` on the inverse dynamic modulation equivalence. -/
theorem norm_inverse_dynamicModulationOp_le (D : P ≃L[ℝ] F)
    {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {ε : E} {θ₀ : ℝ}
    (hθ : θ₀ < 1)
    (hstat : ‖(D.symm : F →L[ℝ] P).comp (Λ₀.comp Φ' - (D : P →L[ℝ] F))‖ ≤ θ₀)
    (hres : ‖(D.symm : F →L[ℝ] P)‖ * ‖Λ'‖ * ‖ε‖ ≤ (1 - θ₀) / 2) :
    ‖((dynamicModulationEquivOfNormLe D hθ hstat hres).symm : F →L[ℝ] P)‖ ≤
      2 * ‖(D.symm : F →L[ℝ] P)‖ / (1 - θ₀) := by
  set e := dynamicModulationEquivOfNormLe D hθ hstat hres
  have hpos : 0 < 1 - θ₀ := sub_pos.mpr hθ
  refine opNorm_le_bound _ (div_nonneg (by positivity) hpos.le) fun r ↦ ?_
  refine norm_le_of_dynamicModulationOp_eq D hθ hstat hres ?_
  rw [← dynamicModulationEquivOfNormLe_apply D hθ hstat hres]
  exact e.apply_symm_apply r

end NeumannInvertibility

end ContinuousLinearMap

/-! ### Coupled Lyapunov–modulation bootstrap on compact intervals -/

namespace Metric

section CoupledBootstrap

private lemma intervalIntegrable_sub_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {t₀ T a b : ℝ} (hf : IntegrableOn f (Icc t₀ T) volume)
    (ha : a ∈ Icc t₀ T) (hb : b ∈ Icc t₀ T) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  refine (hf.mono_set ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  exact Icc_subset_Icc ha.1 hb.2

private lemma continuousOn_runningSup_Icc {f : ℝ → ℝ} {t₀ T : ℝ}
    (hcont : ContinuousOn f (Icc t₀ T)) :
    ContinuousOn (fun t ↦ sSup (f '' Icc t₀ t)) (Icc t₀ T) := by
  let R : ℝ → ℝ := fun t ↦ sSup (f '' Icc t₀ t)
  have hb (t) (ht : t ∈ Icc t₀ T) : BddAbove (f '' Icc t₀ t) :=
    (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_right ht.2))).bddAbove
  have hne (t) (ht : t ∈ Icc t₀ T) : (f '' Icc t₀ t).Nonempty := (nonempty_Icc.mpr ht.1).image f
  have hmono : MonotoneOn R (Icc t₀ T) := fun a ha b hb_m hab ↦
    csSup_le_csSup (hb b hb_m) (hne a ha) (image_mono (Icc_subset_Icc_right hab))
  have huc := _root_.Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont)
  rw [_root_.Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hbound {a b : ℝ} (ha : a ∈ Icc t₀ T) (hb_m : b ∈ Icc t₀ T) (hba : b - a < δ) :
      R b ≤ R a + ε / 2 := by
    refine csSup_le (hne b hb_m) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases hτa : τ ≤ a
    · exact (le_csSup (hb a ha) (mem_image_of_mem f ⟨hτ.1, hτa⟩)).trans
        (le_add_of_nonneg_right (half_pos hε).le)
    · push Not at hτa
      have hτ_dist : dist τ a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτa)]
        linarith [hτ.2]
      have hfτa := Real.dist_eq (f τ) (f a) ▸ hdist τ ⟨hτ.1, hτ.2.trans hb_m.2⟩ a ha hτ_dist
      linarith [(abs_lt.mp hfτa).2, le_csSup (hb a ha) (mem_image_of_mem f ⟨ha.1, le_rfl⟩)]
  rcases le_total s t with hle | hle <;> rw [Real.dist_eq] at hst ⊢
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hs ht hle))]
    linarith [hbound hs ht (by linarith [(abs_lt.mp hst).1])]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono ht hs hle))]
    linarith [hbound ht hs (by linarith [(abs_lt.mp hst).2])]

private lemma le_of_continuousOn_Icc_of_prefix_bootstrap {f : ℝ → ℝ} {t₀ T r₁ r₂ : ℝ}
    (ht : t₀ ≤ T) (hr : r₁ < r₂) (hcont : ContinuousOn f (Icc t₀ T)) (h0 : f t₀ ≤ r₁)
    (hboot : ∀ t ∈ Icc t₀ T, (∀ s ∈ Icc t₀ t, f s ≤ r₂) → ∀ s ∈ Icc t₀ t, f s ≤ r₁) :
    ∀ t ∈ Icc t₀ T, f t ≤ r₁ := by
  let R : ℝ → ℝ := fun t ↦ sSup (f '' Icc t₀ t)
  have hb : ∀ t ∈ Icc t₀ T, BddAbove (f '' Icc t₀ t) := fun t htI ↦
    (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_right htI.2))).bddAbove
  have hne : ∀ t ∈ Icc t₀ T, (f '' Icc t₀ t).Nonempty := fun t htI ↦
    (nonempty_Icc.mpr htI.1).image f
  have hR0 : R t₀ ≤ r₁ := by
    refine csSup_le (hne t₀ ⟨le_rfl, ht⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact le_antisymm hs.2 hs.1 ▸ h0
  have hR_trap : ∀ t ∈ Icc t₀ T, R t ≤ r₁ :=
    le_of_continuousOn_Icc_of_bootstrap ht hr (continuousOn_runningSup_Icc hcont) hR0
      fun t htI hRt ↦ by
        refine csSup_le (hne t htI) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact hboot t htI
          (fun τ hτ ↦ (le_csSup (hb t htI) (mem_image_of_mem f hτ)).trans hRt) s hs
  intro t htI
  exact (le_csSup (hb t htI) (mem_image_of_mem f ⟨htI.1, le_rfl⟩)).trans (hR_trap t htI)

private lemma tubular_lyapunov_step_Icc
    {P : Type*} [NormedAddCommGroup P]
    {r W W' η : ℝ → ℝ} {q' : ℝ → P} {t₀ T r₀ c C_nl C_drift K_W s B : ℝ}
    (ht : t₀ ≤ T) (hs : s ∈ Icc t₀ T) (hr_nonneg : ∀ t ∈ Icc t₀ T, 0 ≤ r t)
    (hW_deriv : ∀ t ∈ Icc t₀ T, HasDerivAt W (W' t) t)
    (hW'_int : IntegrableOn W' (Icc t₀ T) volume)
    (hη_int : IntegrableOn η (Icc t₀ T) volume)
    (hCnl : 0 < C_nl) (hCdrift : 0 ≤ C_drift) (hKW : 0 ≤ K_W)
    (hcoer : ∀ t ∈ Icc t₀ T, r t ≤ r₀ → (c / 2) * r t ^ 2 - C_nl * r t ^ 3 ≤ W t)
    (hdrift : ∀ t ∈ Icc t₀ T, r t ≤ r₀ → ‖q' t‖ ≤ C_drift * r t ^ 2)
    (hW'_le : ∀ t ∈ Icc t₀ T, r t ≤ r₀ → W' t ≤ K_W * ‖q' t‖ * r t ^ 2 + η t)
    (hB_bar : B ≤ barrierRadius r₀ c C_nl)
    (htube : ∀ τ ∈ Icc t₀ s, r τ ≤ B) :
    W s ≤ W t₀ + (∫ τ in t₀..s, η τ) + K_W * C_drift * (s - t₀) * B ^ 4 ∧
      (c / 4) * r s ^ 2 ≤ W s := by
  have hB_r₀ : B ≤ r₀ := hB_bar.trans (barrierRadius_le_left r₀ c C_nl)
  have hftc_W : ∫ τ in t₀..s, W' τ = W s - W t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ ?_)
      (intervalIntegrable_sub_Icc hW'_int ⟨le_rfl, ht⟩ hs hs.1)
    rw [uIcc_of_le hs.1] at hτ
    exact hW_deriv τ ⟨hτ.1, hτ.2.trans hs.2⟩
  have hη_s := intervalIntegrable_sub_Icc hη_int ⟨le_rfl, ht⟩ hs hs.1
  have hW'_s := intervalIntegrable_sub_Icc hW'_int ⟨le_rfl, ht⟩ hs hs.1
  have hpt : ∀ τ ∈ Icc t₀ s, W' τ ≤ K_W * C_drift * B ^ 4 + η τ := by
    intro τ hτ
    have hτI : τ ∈ Icc t₀ T := ⟨hτ.1, hτ.2.trans hs.2⟩
    have hrτ_B : r τ ≤ B := htube τ hτ
    have hrτ_r₀ : r τ ≤ r₀ := hrτ_B.trans hB_r₀
    have hr2_le : r τ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hr_nonneg τ hτI) hrτ_B 2
    have hprod : K_W * ‖q' τ‖ * r τ ^ 2 ≤ K_W * C_drift * B ^ 4 := by
      calc
        K_W * ‖q' τ‖ * r τ ^ 2
          ≤ K_W * (C_drift * r τ ^ 2) * r τ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hdrift τ hτI hrτ_r₀) hKW) (sq_nonneg _)
        _ = K_W * C_drift * (r τ ^ 2 * r τ ^ 2) := by ring
        _ ≤ K_W * C_drift * (B ^ 2 * B ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hr2_le hr2_le (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg hKW hCdrift)
        _ = K_W * C_drift * B ^ 4 := by ring
    linarith [hW'_le τ hτI hrτ_r₀]
  have hint_le := intervalIntegral.integral_mono_on hs.1 hW'_s
    (intervalIntegrable_const.add hη_s) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const hη_s,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hrs_B : r s ≤ B := htube s ⟨hs.1, le_rfl⟩
  have hrs_div : r s ≤ c / (4 * C_nl) :=
    (hrs_B.trans hB_bar).trans (barrierRadius_le_div r₀ c C_nl)
  have hcub : C_nl * r s ^ 3 ≤ (c / 4) * r s ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hrs_div hCnl.le
    have hrhs : C_nl * (c / (4 * C_nl)) = c / 4 := by field_simp [hCnl.ne']
    have hmul_sq := mul_le_mul_of_nonneg_right (hmul.trans_eq hrhs) (sq_nonneg (r s))
    linarith [show C_nl * r s * r s ^ 2 = C_nl * r s ^ 3 by ring]
  exact ⟨by linarith, by linarith [hcoer s hs (hrs_B.trans hB_r₀)]⟩

private lemma intervalIntegral_le_of_nonneg_Icc {η : ℝ → ℝ} {t₀ T s : ℝ}
    (ht : t₀ ≤ T) (hs : s ∈ Icc t₀ T) (hη_nonneg : ∀ t ∈ Icc t₀ T, 0 ≤ η t)
    (hη_int : IntegrableOn η (Icc t₀ T) volume) :
    (∫ τ in t₀..s, η τ) ≤ ∫ τ in t₀..T, η τ := by
  have hleft := intervalIntegrable_sub_Icc hη_int ⟨le_rfl, ht⟩ hs hs.1
  have hright := intervalIntegrable_sub_Icc hη_int hs ⟨ht, le_rfl⟩ hs.2
  have htail_nn : 0 ≤ ∫ τ in s..T, η τ :=
    intervalIntegral.integral_nonneg hs.2 fun τ hτ ↦ hη_nonneg τ ⟨hs.1.trans hτ.1, hτ.2⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals hleft hright]

/-- Finite-horizon coupled Lyapunov–modulation bootstrap on `[t₀, T]` (`t₀ ≤ T`) in a Banach space
`P`: under tubular quadratic–cubic coercivity `(c / 2) * r t ^ 2 - C_nl * r t ^ 3 ≤ W t`, quadratic
modulation drift `‖q' t‖ ≤ C_drift * r t ^ 2`, and differential Lyapunov inequality
`W' t ≤ K_W * ‖q' t‖ * r t ^ 2 + η t` for `r t ≤ r₀`, any sub-barrier scale
`0 ≤ ρ ≤ PaperLib.Metric.barrierRadius r₀ c C_nl / 2` satisfying `r t₀ ≤ ρ`,
`W t₀ + ∫ s in t₀..T, η s ≤ (c / 8) * ρ ^ 2`, and `K_W * C_drift * (T - t₀) * ρ ^ 2 ≤ c / 128`
traps `r t ≤ ρ` and bounds `W t` and `‖q t - q t₀‖` across `[t₀, T]`. -/
theorem modulated_lyapunov_drift_bootstrap_Icc
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {r W W' η : ℝ → ℝ} {q q' : ℝ → P} {t₀ T r₀ c C_nl C_drift K_W ρ : ℝ}
    (ht : t₀ ≤ T) (hr_cont : ContinuousOn r (Icc t₀ T)) (hr_nonneg : ∀ t ∈ Icc t₀ T, 0 ≤ r t)
    (hW_deriv : ∀ t ∈ Icc t₀ T, HasDerivAt W (W' t) t) (hW'_int : IntegrableOn W' (Icc t₀ T) volume)
    (hq_deriv : ∀ t ∈ Icc t₀ T, HasDerivAt q (q' t) t) (hq'_int : IntegrableOn q' (Icc t₀ T) volume)
    (hη_nonneg : ∀ t ∈ Icc t₀ T, 0 ≤ η t) (hη_int : IntegrableOn η (Icc t₀ T) volume)
    (hr₀ : 0 < r₀) (hc : 0 < c) (hCnl : 0 < C_nl) (hCdrift : 0 ≤ C_drift) (hKW : 0 ≤ K_W)
    (hcoer : ∀ t ∈ Icc t₀ T, r t ≤ r₀ → (c / 2) * r t ^ 2 - C_nl * r t ^ 3 ≤ W t)
    (hdrift : ∀ t ∈ Icc t₀ T, r t ≤ r₀ → ‖q' t‖ ≤ C_drift * r t ^ 2)
    (hW'_le : ∀ t ∈ Icc t₀ T, r t ≤ r₀ → W' t ≤ K_W * ‖q' t‖ * r t ^ 2 + η t)
    (hρ_nonneg : 0 ≤ ρ) (hρ_bar : ρ ≤ barrierRadius r₀ c C_nl / 2) (hr_init : r t₀ ≤ ρ)
    (hW_budget : W t₀ + (∫ s in t₀..T, η s) ≤ (c / 8) * ρ ^ 2)
    (hT_small : K_W * C_drift * (T - t₀) * ρ ^ 2 ≤ c / 128) :
    ∀ t ∈ Icc t₀ T, r t ≤ ρ ∧
      W t ≤ W t₀ + (∫ s in t₀..t, η s) + K_W * C_drift * (t - t₀) * ρ ^ 4 ∧
      ‖q t - q t₀‖ ≤ C_drift * (∫ s in t₀..t, r s ^ 2) ∧
      C_drift * (∫ s in t₀..t, r s ^ 2) ≤ C_drift * (t - t₀) * ρ ^ 2 := by
  have hr_bar_pos : 0 < barrierRadius r₀ c C_nl := barrierRadius_pos hr₀ hc hCnl
  -- Step 1: Close the connected-interval prefix bootstrap for `r t ≤ ρ` (`ρ = 0` vs `ρ > 0`).
  have hr_trap : ∀ t ∈ Icc t₀ T, r t ≤ ρ := by
    rcases eq_or_lt_of_le hρ_nonneg with rfl | hρ_pos
    · intro t htI
      by_contra! hrt_pos
      let K : ℝ := K_W * C_drift * (T - t₀) + 1
      have hK_pos : 0 < K := by
        have hnn : 0 ≤ K_W * C_drift * (T - t₀) :=
          mul_nonneg (mul_nonneg hKW hCdrift) (sub_nonneg.mpr ht)
        linarith
      let δ : ℝ := min (r t) (min (barrierRadius r₀ c C_nl) (Real.sqrt (c / (16 * K))))
      have hδ_pos : 0 < δ := lt_min hrt_pos
        (lt_min hr_bar_pos (Real.sqrt_pos.mpr (div_pos hc (by positivity))))
      have hδ_bar : δ ≤ barrierRadius r₀ c C_nl :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hδ_sq : δ ^ 2 ≤ c / (16 * K) :=
        (pow_le_pow_left₀ hδ_pos.le ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq
          (Real.sq_sqrt (div_nonneg hc.le (by positivity)))
      have htrap_δ : ∀ u ∈ Icc t₀ T, r u ≤ δ / 2 :=
        le_of_continuousOn_Icc_of_prefix_bootstrap ht (half_lt_self hδ_pos) hr_cont
          (hr_init.trans (half_pos hδ_pos).le) fun u hu htube s hs ↦ by
            have hsI : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans hu.2⟩
            obtain ⟨hWs, hcoer_s⟩ := tubular_lyapunov_step_Icc ht hsI hr_nonneg hW_deriv
              hW'_int hη_int hCnl hCdrift hKW hcoer hdrift hW'_le hδ_bar
              (fun τ hτ ↦ htube τ ⟨hτ.1, hτ.2.trans hs.2⟩)
            have hη_s_le := intervalIntegral_le_of_nonneg_Icc ht hsI hη_nonneg hη_int
            have hW0_le : W t₀ + (∫ τ in t₀..T, η τ) ≤ 0 := by linarith
            have hrem_le : K_W * C_drift * (s - t₀) * δ ^ 4 ≤ (c / 16) * δ ^ 2 := by
              have hsT : K_W * C_drift * (s - t₀) ≤ K := by
                have hs_le := mul_le_mul_of_nonneg_left (by linarith [hsI.2] : s - t₀ ≤ T - t₀)
                  (mul_nonneg hKW hCdrift)
                dsimp [K]
                linarith
              have hK_prod := (mul_le_mul_of_nonneg_right hsT (sq_nonneg δ)).trans
                (mul_le_mul_of_nonneg_left hδ_sq hK_pos.le)
              have hK_cancel : K * (c / (16 * K)) = c / 16 := by field_simp [hK_pos.ne']
              have hquartic := mul_le_mul_of_nonneg_right (hK_prod.trans_eq hK_cancel) (sq_nonneg δ)
              linarith [show K_W * C_drift * (s - t₀) * δ ^ 2 * δ ^ 2 =
                K_W * C_drift * (s - t₀) * δ ^ 4 by ring]
            have hc4 : (c / 4) * r s ^ 2 ≤ (c / 4) * (δ / 2) ^ 2 := by
              linarith [hcoer_s, hWs, hη_s_le, hW0_le, hrem_le]
            exact (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left hc4 (by positivity))
              (half_pos hδ_pos).le).2
      linarith [htrap_δ t htI, min_le_left (r t)
        (min (barrierRadius r₀ c C_nl) (Real.sqrt (c / (16 * K))))]
    · have h2ρ_bar : 2 * ρ ≤ barrierRadius r₀ c C_nl := by linarith
      have hr12 : ρ < 2 * ρ := by linarith
      exact le_of_continuousOn_Icc_of_prefix_bootstrap ht hr12 hr_cont hr_init
        fun u hu htube s hs ↦ by
          have hsI : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans hu.2⟩
          obtain ⟨hWs, hcoer_s⟩ := tubular_lyapunov_step_Icc ht hsI hr_nonneg hW_deriv
            hW'_int hη_int hCnl hCdrift hKW hcoer hdrift hW'_le h2ρ_bar
            (fun τ hτ ↦ htube τ ⟨hτ.1, hτ.2.trans hs.2⟩)
          have hη_s_le := intervalIntegral_le_of_nonneg_Icc ht hsI hη_nonneg hη_int
          have hrem_le : K_W * C_drift * (s - t₀) * (2 * ρ) ^ 4 ≤ (c / 8) * ρ ^ 2 := by
            have hsT := mul_le_mul_of_nonneg_left (by linarith [hsI.2] : s - t₀ ≤ T - t₀)
              (mul_nonneg hKW hCdrift)
            have hT_bound := (mul_le_mul_of_nonneg_right hsT (sq_nonneg ρ)).trans hT_small
            have hscaled :=
              mul_le_mul_of_nonneg_right hT_bound (by positivity : 0 ≤ 16 * ρ ^ 2)
            linarith [show K_W * C_drift * (s - t₀) * ρ ^ 2 * (16 * ρ ^ 2) =
              K_W * C_drift * (s - t₀) * (2 * ρ) ^ 4 by ring,
              show (c / 128) * (16 * ρ ^ 2) = (c / 8) * ρ ^ 2 by ring]
          have hc4 : (c / 4) * r s ^ 2 ≤ (c / 4) * ρ ^ 2 := by linarith
          exact (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left hc4 (by positivity)) hρ_pos.le).2
  -- Step 2: Re-apply the tubular Lyapunov step on `[t₀, t]` using the trapped bound `r ≤ ρ`.
  intro t htI
  have htube_t : ∀ τ ∈ Icc t₀ t, r τ ≤ ρ := fun τ hτ ↦ hr_trap τ ⟨hτ.1, hτ.2.trans htI.2⟩
  have hρ_bar_full : ρ ≤ barrierRadius r₀ c C_nl := hρ_bar.trans (by linarith)
  obtain ⟨hWt, _⟩ := tubular_lyapunov_step_Icc ht htI hr_nonneg hW_deriv hW'_int hη_int
    hCnl hCdrift hKW hcoer hdrift hW'_le hρ_bar_full htube_t
  -- Step 3: Integrate the quadratic parameter drift bound via the vector-valued FTC.
  have hftc_q : ∫ s in t₀..t, q' s = q t - q t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
      (intervalIntegrable_sub_Icc hq'_int ⟨le_rfl, ht⟩ htI htI.1)
    rw [uIcc_of_le htI.1] at hs
    exact hq_deriv s ⟨hs.1, hs.2.trans htI.2⟩
  have hr2_int : IntervalIntegrable (fun s ↦ r s ^ 2) volume t₀ t :=
    ((hr_cont.mono (Icc_subset_Icc_right htI.2)).pow 2).intervalIntegrable_of_Icc htI.1
  have hq_norm_le : ‖q t - q t₀‖ ≤ C_drift * (∫ s in t₀..t, r s ^ 2) := by
    rw [← hftc_q]
    have hnorm_int : ‖∫ s in t₀..t, q' s‖ ≤ ∫ s in t₀..t, C_drift * r s ^ 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le htI.1 ?_ (hr2_int.const_mul C_drift)
      exact Eventually.of_forall fun s hs ↦ by
        have hsI : s ∈ Icc t₀ T := ⟨le_of_lt hs.1, hs.2.trans htI.2⟩
        exact hdrift s hsI
          ((hr_trap s hsI).trans (hρ_bar_full.trans (barrierRadius_le_left r₀ c C_nl)))
    rwa [intervalIntegral.integral_const_mul] at hnorm_int
  have hr2_le_ρ2 : (∫ s in t₀..t, r s ^ 2) ≤ (t - t₀) * ρ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on htI.1 hr2_int intervalIntegrable_const
      fun s hs ↦ pow_le_pow_left₀ (hr_nonneg s ⟨hs.1, hs.2.trans htI.2⟩) (htube_t s hs) 2
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hC_hr2 : C_drift * (∫ s in t₀..t, r s ^ 2) ≤ C_drift * (t - t₀) * ρ ^ 2 :=
    (mul_le_mul_of_nonneg_left hr2_le_ρ2 hCdrift).trans_eq (by ring)
  exact ⟨hr_trap t htI, hWt, hq_norm_le, hC_hr2⟩

end CoupledBootstrap

end Metric

/-! ### Asymptotic modulation convergence and trajectory witnesses -/

namespace MeasureTheory

section LocalToGlobalIntegrability

/-- If `q' : ℝ → P` is locally Bochner integrable on `Set.Ici t₀` and satisfies the quadratic
pointwise bound `‖q' t‖ ≤ C_drift * r t ^ 2` with `s ↦ r s ^ 2` integrable on `Set.Ici t₀`, then
`q'` is Bochner integrable on `Set.Ici t₀`. -/
theorem integrableOn_of_locallyIntegrableOn_of_norm_le_sq
    {P : Type*} [NormedAddCommGroup P]
    {q' : ℝ → P} {r : ℝ → ℝ} {t₀ C_drift : ℝ}
    (hq_loc : LocallyIntegrableOn q' (Ici t₀) volume)
    (hr_int : IntegrableOn (fun s ↦ r s ^ 2) (Ici t₀) volume)
    (hdrift : ∀ t ≥ t₀, ‖q' t‖ ≤ C_drift * r t ^ 2) :
    IntegrableOn q' (Ici t₀) volume :=
  (hr_int.const_mul C_drift).mono' hq_loc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ hdrift s hs)

end LocalToGlobalIntegrability

section AsymptoticConvergence

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The asymptotic modulation parameter `q t₀ + ∫ s in Set.Ici t₀, q' s` approached by a
modulation trajectory `q : ℝ → P` with integrable drift velocity `q'` on `[t₀, ∞)`. -/
noncomputable def asymptoticModulationParam (q q' : ℝ → P) (t₀ : ℝ) : P :=
  q t₀ + ∫ s in Ici t₀, q' s

/-- Definitional unfolding of `PaperLib.MeasureTheory.asymptoticModulationParam`. -/
lemma asymptoticModulationParam_def (q q' : ℝ → P) (t₀ : ℝ) :
    asymptoticModulationParam q q' t₀ = q t₀ + ∫ s in Ici t₀, q' s := by rfl

/-- Asymptotic modulation convergence under `L²(t₀, ∞)` radiation decay: in a Banach space `P`, if
`q : ℝ → P` has derivative `q' t` at every `t ≥ t₀`, `q'` is locally Bochner integrable on
`Set.Ici t₀`, `s ↦ r s ^ 2` is integrable on `Set.Ici t₀`, and `‖q' t‖ ≤ C_drift * r t ^ 2` for all
`t ≥ t₀` (`0 ≤ C_drift`), then `q'` is integrable on `Set.Ici t₀`, `q t` converges as `t → +∞` to
`PaperLib.MeasureTheory.asymptoticModulationParam q q' t₀`, and for every `t ≥ t₀` the tail error
satisfies `‖q t - asymptoticModulationParam q q' t₀‖ ≤ C_drift * ∫ s in Set.Ici t, r s ^ 2`. -/
theorem tendsto_and_norm_sub_asymptoticModulationParam_le [CompleteSpace P]
    {q q' : ℝ → P} {r : ℝ → ℝ} {t₀ C_drift : ℝ}
    (hq : ∀ t ≥ t₀, HasDerivAt q (q' t) t)
    (hq_loc : LocallyIntegrableOn q' (Ici t₀) volume)
    (hr_int : IntegrableOn (fun s ↦ r s ^ 2) (Ici t₀) volume)
    (hC : 0 ≤ C_drift)
    (hdrift : ∀ t ≥ t₀, ‖q' t‖ ≤ C_drift * r t ^ 2) :
    IntegrableOn q' (Ici t₀) volume ∧
      Tendsto q atTop (𝓝 (asymptoticModulationParam q q' t₀)) ∧
      ∀ t ≥ t₀, IntegrableOn (fun s ↦ r s ^ 2) (Ici t) volume ∧
        ‖q t - asymptoticModulationParam q q' t₀‖ ≤ C_drift * ∫ s in Ici t, r s ^ 2 := by
  -- Step 1: Establish global Bochner integrability of `q'` and bound each tail `[t, ∞)`.
  have hq_int : IntegrableOn q' (Ici t₀) volume :=
    integrableOn_of_locallyIntegrableOn_of_norm_le_sq hq_loc hr_int hdrift
  have hIoi₀ : IntegrableOn q' (Ioi t₀) volume := hq_int.mono_set Ioi_subset_Ici_self
  have htail : ∀ t ≥ t₀, IntegrableOn (fun s ↦ r s ^ 2) (Ici t) volume ∧
      ‖q t - asymptoticModulationParam q q' t₀‖ ≤ C_drift * ∫ s in Ici t, r s ^ 2 := by
    intro t ht
    have hr_t : IntegrableOn (fun s ↦ r s ^ 2) (Ici t) volume :=
      hr_int.mono_set (Ici_subset_Ici.mpr ht)
    refine ⟨hr_t, ?_⟩
    have hftc : ∫ s in t₀..t, q' s = q t - q t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hq s ((uIcc_of_le ht ▸ hs).1))
        ((hq_int.mono_set (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable)
    have hsplit : (∫ s in Ici t₀, q' s) - (∫ s in t₀..t, q' s) = ∫ s in Ici t, q' s := by
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
        ← intervalIntegral.integral_interval_add_Ioi hIoi₀ (hIoi₀.mono_set (Ioi_subset_Ioi ht)),
        add_sub_cancel_left]
    have hdiff : q t - asymptoticModulationParam q q' t₀ = -(∫ s in Ici t, q' s) := by
      rw [asymptoticModulationParam_def, ← hsplit, hftc]
      abel
    rw [hdiff, norm_neg]
    calc
      ‖∫ s in Ici t, q' s‖ ≤ ∫ s in Ici t, ‖q' s‖ := norm_integral_le_integral_norm q'
      _ ≤ ∫ s in Ici t, C_drift * r s ^ 2 := by
        refine integral_mono_ae (hq_int.mono_set (Ici_subset_Ici.mpr ht)).norm
          (hr_t.const_mul C_drift) ?_
        exact (ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ hdrift s (ht.trans hs)
      _ = C_drift * ∫ s in Ici t, r s ^ 2 := integral_const_mul C_drift _
  -- Step 2: Deduce convergence `q t → asymptoticModulationParam q q' t₀` from tail vanishing.
  refine ⟨hq_int, ?_, htail⟩
  rw [_root_.Metric.tendsto_nhds]
  intro ε hε
  have htend0 : Tendsto (fun t : ℝ ↦ C_drift * ∫ s in Ici t, r s ^ 2) atTop (𝓝 0) := by
    have hz : Tendsto (fun t : ℝ ↦ ∫ s in Ici t, r s ^ 2) atTop (𝓝 0) :=
      tendsto_integral_Ici_zero (f := fun s ↦ r s ^ 2) (μ := volume) tendsto_id
    simpa only [mul_zero] using hz.const_mul C_drift
  filter_upwards [eventually_ge_atTop t₀, (_root_.Metric.tendsto_nhds.mp htend0) ε hε]
    with t ht hlt
  rw [dist_eq_norm]
  rw [Real.dist_eq, sub_zero] at hlt
  have hnn : 0 ≤ C_drift * ∫ s in Ici t, r s ^ 2 :=
    mul_nonneg hC (integral_nonneg fun s ↦ sq_nonneg (r s))
  rw [abs_of_nonneg hnn] at hlt
  exact (htail t ht).2.trans_lt hlt

end AsymptoticConvergence

section TrajectoryWitnesses

-- Sanity witness: convergent quadratically driven trajectory `q(t) = (1 / 2) * (1 - exp (-2 * t))`.
private theorem convergent_quadratic_modulation_witness :
    let r : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let q : ℝ → ℝ := fun t ↦ (1 / 2) * (1 - Real.exp (-2 * t))
    (∀ t : ℝ, HasDerivAt q (r t ^ 2) t) ∧
      IntegrableOn (fun s ↦ r s ^ 2) (Ici 0) volume ∧
      (∫ s in Ici (0 : ℝ), r s ^ 2) = 1 / 2 ∧
      asymptoticModulationParam q (fun s ↦ r s ^ 2) 0 = 1 / 2 ∧
      Tendsto q atTop (𝓝 (1 / 2)) ∧
      ∀ t ≥ (0 : ℝ), |q t - 1 / 2| = (1 / 2) * Real.exp (-2 * t) := by
  dsimp only
  have hsq (t : ℝ) : Real.exp (-t) ^ 2 = Real.exp ((-2 : ℝ) * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hderiv (t : ℝ) : HasDerivAt (fun s ↦ (1 / 2) * (1 - Real.exp (-2 * s)))
      (Real.exp (-t) ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    refine (((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [hsq t]
    ring
  have hint_eq : (fun s : ℝ ↦ Real.exp (-s) ^ 2) = fun s : ℝ ↦ Real.exp ((-2 : ℝ) * s) :=
    funext hsq
  have hint_ioi := integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) ^ 2) (Ici 0) volume := by
    rwa [hint_eq, integrableOn_Ici_iff_integrableOn_Ioi]
  have hval : (∫ s in Ici (0 : ℝ), Real.exp (-s) ^ 2) = 1 / 2 := by
    rw [hint_eq, integral_Ici_eq_integral_Ioi]
    have hprim : ∀ s ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp ((-2 : ℝ) * x))
          (Real.exp ((-2 : ℝ) * s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (-2 : ℝ) * x) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      exact (hlin.exp.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp ((-2 : ℝ) * x))
        (Ici 0) 0 :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp ((-2 : ℝ) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hprim hint_ioi
      (by simpa using hexp0.const_mul (-(1 / 2 : ℝ)))]
    norm_num
  have hasymp : asymptoticModulationParam (fun t ↦ (1 / 2) * (1 - Real.exp (-2 * t)))
      (fun s ↦ Real.exp (-s) ^ 2) 0 = 1 / 2 := by
    rw [asymptoticModulationParam_def, hval]
    norm_num
  have htend_q : Tendsto (fun t : ℝ ↦ (1 / 2) * (1 - Real.exp (-2 * t))) atTop (𝓝 (1 / 2)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    simpa using hsub.const_mul (1 / 2 : ℝ)
  have habs : ∀ t ≥ (0 : ℝ), |(1 / 2) * (1 - Real.exp (-2 * t)) - 1 / 2| =
      (1 / 2) * Real.exp (-2 * t) := fun t _ ↦ by
    have hexp_pos : 0 < (1 / 2) * Real.exp (-2 * t) :=
      mul_pos (by norm_num) (Real.exp_pos _)
    have hdiff :
        (1 / 2) * (1 - Real.exp (-2 * t)) - 1 / 2 = -((1 / 2) * Real.exp (-2 * t)) := by ring
    rw [hdiff, abs_neg, abs_of_pos hexp_pos]
  exact ⟨hderiv, hint, hval, hasymp, htend_q, habs⟩

-- Sharpness witness: non-`L²` decay `r_slow(t) = (1 + t)^(-1/2)` drives logarithmic divergence.
private theorem divergent_slow_modulation_drift_witness :
    let r_slow : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (1 + t)
    let q_slow : ℝ → ℝ := fun t ↦ if 0 < 1 + t then Real.log (1 + t) else 0
    (∀ t ≥ (0 : ℝ), 0 < 1 + t ∧ q_slow t = Real.log (1 + t)) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt q_slow (r_slow t ^ 2) t) ∧
      Tendsto r_slow atTop (𝓝 0) ∧
      Tendsto q_slow atTop atTop ∧
      (¬ ∃ L : ℝ, Tendsto q_slow atTop (𝓝 L)) ∧
      ¬ IntegrableOn (fun s ↦ r_slow s ^ 2) (Ici 0) volume := by
  dsimp only
  have hval_pos : ∀ t ≥ (0 : ℝ),
      0 < 1 + t ∧ (if 0 < 1 + t then Real.log (1 + t) else 0) = Real.log (1 + t) := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith
    exact ⟨hpos, by simp [hpos]⟩
  have hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ if 0 < 1 + s then Real.log (1 + s) else 0)
        ((1 / Real.sqrt (1 + t)) ^ 2) t := by
    intro t ht
    have hpos : 0 < 1 + t := (hval_pos t ht).1
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) (0 + 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((0 + 1) / (1 + t)) t :=
      hlin.log hpos.ne'
    have hev : (fun s : ℝ ↦ if 0 < 1 + s then Real.log (1 + s) else 0) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.log (1 + s) := by
      have hopen : IsOpen {s : ℝ | 0 < 1 + s} :=
        isOpen_lt continuous_const (continuous_const.add continuous_id)
      filter_upwards [hopen.mem_nhds hpos] with s (hs : 0 < 1 + s)
      simp [hs]
    refine (hlog.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [zero_add, div_pow, one_pow, Real.sq_sqrt hpos.le]
  have htend_add : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have htend_r : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt (1 + t)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htend_add)
    exact hinv.congr fun t ↦ (one_div _).symm
  have htend_q : Tendsto (fun t : ℝ ↦ if 0 < 1 + t then Real.log (1 + t) else 0) atTop atTop := by
    refine (Real.tendsto_log_atTop.comp htend_add).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((hval_pos t ht).2).symm
  have hno_lim : ¬ ∃ L : ℝ,
      Tendsto (fun t : ℝ ↦ if 0 < 1 + t then Real.log (1 + t) else 0) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atTop htend_q L hL
  have hnot_int : ¬ IntegrableOn (fun s : ℝ ↦ (1 / Real.sqrt (1 + s)) ^ 2) (Ici 0) volume := by
    intro hint
    have hcont_r2 : ContinuousOn (fun s : ℝ ↦ (1 / Real.sqrt (1 + s)) ^ 2) (Ici 0) := fun s hs ↦ by
      have hpos : 0 < 1 + s := by linarith [mem_Ici.mp hs]
      exact ((continuousAt_const.div
        (Real.continuous_sqrt.continuousAt.comp (continuous_const.add continuous_id).continuousAt)
        (Real.sqrt_pos.mpr hpos).ne').pow 2).continuousWithinAt
    have hloc : LocallyIntegrableOn (fun s : ℝ ↦ (1 / Real.sqrt (1 + s)) ^ 2) (Ici 0) volume :=
      hcont_r2.locallyIntegrableOn measurableSet_Ici
    have hconv := (tendsto_and_norm_sub_asymptoticModulationParam_le
      (q := fun t ↦ if 0 < 1 + t then Real.log (1 + t) else 0)
      (q' := fun s ↦ (1 / Real.sqrt (1 + s)) ^ 2)
      (r := fun s ↦ 1 / Real.sqrt (1 + s))
      (t₀ := 0) (C_drift := 1) hderiv hloc hint zero_le_one
      (fun _ _ ↦ by simp only [Real.norm_eq_abs, abs_sq, one_mul, le_rfl])).2.1
    exact hno_lim ⟨_, hconv⟩
  exact ⟨hval_pos, hderiv, htend_r, htend_q, hno_lim, hnot_int⟩

end TrajectoryWitnesses

end MeasureTheory

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section EuclideanExamples

/-- Continuous bilinear tilt derivative `v ↦ v • EuclideanSpace.proj 1` on
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanSecondAxisTilt :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (_root_.ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj (1 : Fin 2))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.euclideanSecondAxisTilt`. -/
lemma euclideanSecondAxisTilt_def :
    euclideanSecondAxisTilt =
      (_root_.ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj (1 : Fin 2)) := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.euclideanSecondAxisTilt`. -/
@[simp, grind =]
lemma euclideanSecondAxisTilt_apply (v : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanSecondAxisTilt v x = v * x 1 := by
  simp [euclideanSecondAxisTilt_def]

/-- On `EuclideanSpace ℝ (Fin 2)`, pairing `euclideanFirstAxisDeriv` with `EuclideanSpace.proj 0`
and tilting by `euclideanSecondAxisTilt` at residual `(0, c)` yields `(1 - c) • id`. -/
theorem dynamicModulationOp_euclidean_eq (c : ℝ) :
    dynamicModulationOp euclideanFirstAxisDeriv (EuclideanSpace.proj (0 : Fin 2))
      euclideanSecondAxisTilt (WithLp.toLp 2 ![0, c]) =
      (1 - c) • _root_.ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [dynamicModulationOp_apply, one_mul]

/-- Subcritical invertibility on `EuclideanSpace ℝ (Fin 2)`: at residual `(0, 1 / 2)` where
`‖Λ'‖ * ‖ε‖ = 1 / 2 < 1`, `PaperLib.ContinuousLinearMap.dynamicModulationOp` is invertible. -/
theorem isInvertible_dynamicModulationOp_euclidean_half :
    (dynamicModulationOp euclideanFirstAxisDeriv (EuclideanSpace.proj (0 : Fin 2))
      euclideanSecondAxisTilt (WithLp.toLp 2 ![0, (1 / 2 : ℝ)])).IsInvertible := by
  refine isInvertible_of_norm_comp_sub_lt_one (ContinuousLinearEquiv.refl ℝ ℝ) ?_
  have hsub :
      ((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ).comp
        (dynamicModulationOp euclideanFirstAxisDeriv (EuclideanSpace.proj (0 : Fin 2))
          euclideanSecondAxisTilt (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) -
          (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ)) =
        (-(1 / 2 : ℝ)) • _root_.ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [dynamicModulationOp_euclidean_eq]
  rw [hsub, norm_smul, norm_id, mul_one]
  norm_num

/-- Critical degeneracy on `EuclideanSpace ℝ (Fin 2)`: at residual `(0, 1)` outside the
small-residual Neumann regime, `PaperLib.ContinuousLinearMap.dynamicModulationOp` vanishes and
fails to be invertible. -/
theorem not_isInvertible_dynamicModulationOp_euclidean_one :
    ¬ (dynamicModulationOp euclideanFirstAxisDeriv (EuclideanSpace.proj (0 : Fin 2))
      euclideanSecondAxisTilt (WithLp.toLp 2 ![0, (1 : ℝ)])).IsInvertible := by
  rw [dynamicModulationOp_euclidean_eq, sub_self, zero_smul, isInvertible_zero_iff]
  rintro ⟨hsub, _⟩
  exact not_subsingleton ℝ hsub

end EuclideanExamples

end ContinuousLinearMap

end PaperLib
