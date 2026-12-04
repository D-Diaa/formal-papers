module

public import PaperLib.Analysis.PDE.Carleman
public import PaperLib.Analysis.PrimitiveEquations.StratifiedEnergy.Defs

import PaperLib.Analysis.PrimitiveEquations.VerticalSplitting
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Classical Solution and Non-Tautology Witnesses for Rotating Stratified Primitive Equations

This module constructs explicit smooth classical solution witnesses and a smooth non-tautology
witness for the rotating stratified primitive equations on $\mathbb{R}^2 \times [a, b]$, verified
under standard Lean axioms:

* a stationary, horizontally compactly supported radial cyclogeostrophic vortex $(v, p_s, 0)$ at
  $\nu_h = 0$ with strictly positive total energy;
* a global viscous inertial–baroclinic cosine oscillation $v_{\mathrm{ib}}$ solving the equations
  for all parameters $(\nu_h, \nu_z, \kappa_h, \kappa_z, N, f_0)$ with an exact exponential slab
  energy formula and strict energy decay whenever $\nu_z > 0$;
* a smooth velocity triple violating the rigid-lid condition and hence failing
  `IsClassicalRotatingStratifiedPEOn` for every parameter tuple.

## Main declarations

* `PDE.exists_cyclogeostrophic_vortex_classicalSolution`: stationary smooth compactly supported
  radial cyclogeostrophic vortex $(v, p_s, 0)$ on $\mathbb{R}^2 \times [a, b]$ solving the
  primitive equations at $\nu_h = 0$ with strictly positive total energy.
* `PDE.inertialBaroclinicVel`, `PDE.inertialBaroclinicVel_def`, `PDE.inertialBaroclinicVel_apply`,
  `PDE.isClassicalRotatingStratifiedPEOn_inertialBaroclinicVel`,
  `PDE.totalStratifiedEnergy_inertialBaroclinicVel`,
  `PDE.totalStratifiedEnergy_inertialBaroclinicVel_pos`,
  `PDE.strictAnti_totalStratifiedEnergy_inertialBaroclinicVel`: explicit viscous
  inertial–baroclinic cosine mode $v_{\mathrm{ib}}$ solving the primitive equations globally on
  $\mathbb{R} \times \mathbb{R}^2 \times [a, b]$ with exact exponential slab energy and strict decay
  for $\nu_z > 0$.
* `PDE.exists_not_isClassicalRotatingStratifiedPEOn`: smooth non-tautology witness on
  $\mathbb{R}^2 \times [a, b]$ violating the classical rotating stratified primitive equations.
-/

public section

noncomputable section

namespace PDE

open InnerProductSpace Laplacian _root_.MeasureTheory Set TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace

/-! ### Exact classical solution witnesses and non-tautology on $\mathbb{R}^2$ -/

section PlanarWitnessHelpers

private lemma norm_planarQuarterTurnOp (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarQuarterTurnOp x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarQuarterTurnOp_apply_zero,
    planarQuarterTurnOp_apply_one]
  ring

private lemma planarQuarterTurnOp_comp_self (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurnOp (planarQuarterTurnOp x) = -x := by
  ext i
  fin_cases i
  · simp [planarQuarterTurnOp_apply_zero, planarQuarterTurnOp_apply_one]
  · simp [planarQuarterTurnOp_apply_one, planarQuarterTurnOp_apply_zero]

private lemma gradient_half_comp_norm_sq {G g : ℝ → ℝ}
    (hG : ∀ r, HasDerivAt G (g r) r) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * G (‖y‖ ^ 2)) x = (g (‖x‖ ^ 2)) • x := by
  have hd_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasFDerivAt_id x).norm_sq
  have hd_G : HasFDerivAt (G ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (g (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x :=
    (hG (‖x‖ ^ 2)).comp_hasFDerivAt x hd_norm
  have hd_p : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * G (‖y‖ ^ 2))
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((g (‖x‖ ^ 2)) • x)) x := by
    refine (hd_G.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext1 w
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd_p).gradient

private lemma hasFDerivAt_radial_quarterTurn {η : ℝ → ℝ} (hη : Differentiable ℝ η)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ η (‖y‖ ^ 2) • planarQuarterTurnOp y)
      (η (‖x‖ ^ 2) • planarQuarterTurnOp.toContinuousLinearMap +
        ((2 * deriv η (‖x‖ ^ 2)) • innerSL ℝ x).smulRight (planarQuarterTurnOp x)) x := by
  let JCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planarQuarterTurnOp.toContinuousLinearMap
  have hd_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasFDerivAt_id x).norm_sq
  have hd_η : HasFDerivAt (η ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (deriv η (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x :=
    (hη (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x hd_norm
  refine (hd_η.smul JCLM.hasFDerivAt).congr_fderiv ?_
  ext1 w
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, JCLM, LinearMap.coe_toContinuousLinearMap']
  have hsc : deriv η (‖x‖ ^ 2) * (2 * ⟪x, w⟫_ℝ) = 2 * deriv η (‖x‖ ^ 2) * ⟪x, w⟫_ℝ := by ring
  rw [hsc, add_comm]

private lemma cyclogeostrophic_vortex_of_profile (f₀ : ℝ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_supp : ∀ r : ℝ, 2 ≤ r → η r = 0)
    (hη_one : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → η r = 1) :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ η (‖x‖ ^ 2) • planarQuarterTurnOp x
    let p : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖x‖ ^ 2, (η s ^ 2 + f₀ * η s)
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧
    (∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, u x = 0) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖u x‖ = ‖x‖) ∧
    (∀ x, pointwiseDiv u x = 0) ∧
    (∀ x, horizAdvection u u x + f₀ • planarQuarterTurnOp (u x) + ∇ p x = 0) := by
  intro u p
  have hnorm_sq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hu_cd : ContDiff ℝ ∞ u :=
    (hη.comp hnorm_sq).smul planarQuarterTurnOp.toContinuousLinearMap.contDiff
  let g : ℝ → ℝ := fun s ↦ η s ^ 2 + f₀ * η s
  have hg_cd : ContDiff ℝ ∞ g := (hη.pow 2).add (contDiff_const.mul hη)
  let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  have hG_deriv : ∀ r, HasDerivAt G (g r) r := fun r ↦
    (hg_cd.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun r ↦ (hG_deriv r).differentiableAt, ?_⟩
    rwa [show deriv G = g from funext fun r ↦ (hG_deriv r).deriv]
  have hp_cd : ContDiff ℝ ∞ p := contDiff_const.mul (hG_cd.comp hnorm_sq)
  have hη_diff : Differentiable ℝ η := hη.differentiable (by simp)
  refine ⟨hu_cd, hp_cd, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hgt : 2 < ‖x‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    simp [u, hη_supp (‖x‖ ^ 2) (by nlinarith)]
  · intro x hx
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    simp [u, hη_one (‖x‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg x]),
      norm_planarQuarterTurnOp]
  · intro x
    rw [pointwiseDiv_apply, (hasFDerivAt_radial_quarterTurn hη_diff x).fderiv,
      ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
      map_smul, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    have htrJ : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) planarQuarterTurnOp = 0 := by
      rw [LinearMap.trace_eq_sum_inner planarQuarterTurnOp (EuclideanSpace.basisFun (Fin 2) ℝ)]
      simp [isSkewSymmetric_planarQuarterTurnOp.inner_self_right_eq_zero]
    simp [htrJ, isSkewSymmetric_planarQuarterTurnOp.inner_self_right_eq_zero x]
  · intro x
    have hgrad_p : ∇ p x = (g (‖x‖ ^ 2)) • x := gradient_half_comp_norm_sq hG_deriv x
    have hadv : horizAdvection u u x = -(η (‖x‖ ^ 2) ^ 2) • x := by
      rw [horizAdvection_apply, (hasFDerivAt_radial_quarterTurn hη_diff x).fderiv]
      have horth : ⟪x, u x⟫_ℝ = 0 := by
        dsimp [u]
        rw [real_inner_smul_right, isSkewSymmetric_planarQuarterTurnOp.inner_self_right_eq_zero,
          mul_zero]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        LinearMap.coe_toContinuousLinearMap', horth, smul_eq_mul, mul_zero, zero_smul, add_zero]
      dsimp only [u]
      rw [map_smul, planarQuarterTurnOp_comp_self, smul_smul, smul_neg, ← neg_smul, ← sq]
    have hcor : f₀ • planarQuarterTurnOp (u x) = -(f₀ * η (‖x‖ ^ 2)) • x := by
      dsimp [u]
      rw [map_smul, planarQuarterTurnOp_comp_self, smul_smul, smul_neg, ← neg_smul]
    rw [hadv, hcor, hgrad_p, ← add_smul, ← add_smul]
    rw [show -(η (‖x‖ ^ 2) ^ 2) + -(f₀ * η (‖x‖ ^ 2)) + g (‖x‖ ^ 2) = 0 by dsimp [g]; ring,
      zero_smul]

private lemma deriv_deriv_baroclinicCosineMode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (e₀ : E) (z : ℝ) :
    deriv (deriv (baroclinicCosineMode a b e₀)) z =
      -(Real.pi / (b - a)) ^ 2 • baroclinicCosineMode a b e₀ z := by
  let c : ℝ := Real.pi / (b - a)
  have hlin : ∀ r, HasDerivAt (fun s : ℝ ↦ Real.pi * (s - a) / (b - a)) c r := fun r ↦ by
    simpa [c, mul_one, mul_div_assoc] using
      (((hasDerivAt_id r).sub_const a).const_mul Real.pi).div_const (b - a)
  have h1 : ∀ r, HasDerivAt (baroclinicCosineMode a b e₀)
      ((-Real.sin (Real.pi * (r - a) / (b - a)) * c) • e₀) r := fun r ↦ by
    simpa [baroclinicCosineMode_def] using ((Real.hasDerivAt_cos _).comp r (hlin r)).smul_const e₀
  have hd1_eq : deriv (baroclinicCosineMode a b e₀) =
      fun r ↦ (-Real.sin (Real.pi * (r - a) / (b - a)) * c) • e₀ :=
    funext fun r ↦ (h1 r).deriv
  have hsin : HasDerivAt (fun s ↦ -Real.sin (Real.pi * (s - a) / (b - a)) * c)
      (-(c ^ 2) * Real.cos (Real.pi * (z - a) / (b - a))) z :=
    (((Real.hasDerivAt_sin _).comp z (hlin z)).neg.mul_const c).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r ↦ (-Real.sin (Real.pi * (r - a) / (b - a)) * c) • e₀)
      (-(c ^ 2) • baroclinicCosineMode a b e₀ z) z :=
    (hsin.smul_const e₀).congr_deriv (by rw [baroclinicCosineMode_apply, smul_smul])
  rw [hd1_eq, h2.deriv]

end PlanarWitnessHelpers

section PlanarWitnesses

/-- Compactly supported cyclogeostrophic vortex witness on $\mathbb{R}^2 \times [a, b]$: for every
$a < b$, $t_0, t_1, \nu_z, \kappa_h, \kappa_z, f_0 \in \mathbb{R}$, and $N \ne 0$, there exist
smooth velocity and surface-pressure fields $v : \mathbb{R} \to \mathbb{R}^2 \to \mathbb{R} \to
\mathbb{R}^2$ and $p_s : \mathbb{R} \to \mathbb{R}^2 \to \mathbb{R}$ such that $(v, p_s, 0)$ is a
classical solution of the rotating stratified primitive equations on $[t_0, t_1] \times
\mathbb{R}^2 \times [a, b]$ at $\nu_h = 0$ and constant Coriolis parameter $f_0$, satisfies all
smoothness and horizontal compact-support hypotheses of `hasDerivAt_totalStratifiedEnergy`, and has
strictly positive total energy $\mathcal{E}_{N, \mathbb{R}^2}(v, 0)(t) > 0$ at every $t \in
\mathbb{R}$. -/
theorem exists_cyclogeostrophic_vortex_classicalSolution
    {a b t₀ t₁ N : ℝ} (hab : a < b) (hN : N ≠ 0) (νz κₕ κz f₀ : ℝ) :
    ∃ (v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (pₛ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsClassicalRotatingStratifiedPEOn 0 νz κₕ κz N (fun _ ↦ f₀) planarQuarterTurnOp
        (Icc t₀ t₁) univ a b v pₛ (fun _ _ _ ↦ 0) ∧
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ v q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ pₛ q.1 q.2) ∧
      (∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ K ⊆ univ ∧
        ∀ t, ∀ x ∉ K, ∀ z ∈ Icc a b, v t x z = 0 ∧ (0 : ℝ) = 0) ∧
      ∀ t, 0 < totalStratifiedEnergy volume univ a b N v (fun _ _ _ ↦ 0) t := by
  let b0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb0_supp : ∀ r : ℝ, 2 ≤ r → (b0 : ℝ → ℝ) r = 0 := fun r hr ↦ by
    refine Function.notMem_support.mp fun hmem ↦ ?_
    rw [b0.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (by linarith : 0 ≤ r)] at hmem
    linarith
  have hb0_one : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (b0 : ℝ → ℝ) r = 1 := fun r hr0 hr1 ↦
    b0.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hr0]; exact hr1)
  obtain ⟨hu_cd, hp_cd, hu_supp, hu_ball, hdiv_u, hbal⟩ :=
    cyclogeostrophic_vortex_of_profile f₀ b0.contDiff hb0_supp hb0_one
  set u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (b0 : ℝ → ℝ) (‖x‖ ^ 2) • planarQuarterTurnOp x
  set p : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖x‖ ^ 2, ((b0 : ℝ → ℝ) s ^ 2 + f₀ * (b0 : ℝ → ℝ) s)
  let v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ x _ ↦ u x
  let pₛ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ p x
  have hW0 : ∀ x z, diagnosticVertVel a (fun y _ ↦ u y) x z = 0 := fun x z ↦ by
    rw [diagnosticVertVel_def]; simp_rw [hdiv_u]; simp
  have hsol : IsClassicalRotatingStratifiedPEOn 0 νz κₕ κz N (fun _ ↦ f₀) planarQuarterTurnOp
      (Icc t₀ t₁) univ a b v pₛ (fun _ _ _ ↦ 0) := by
    rw [isClassicalRotatingStratifiedPEOn_iff]
    intro t _
    refine ⟨fun _ _ ↦ (hu_cd.of_le (by simp)).contDiffOn, fun _ _ ↦ contDiffOn_const (c := 0),
      fun x _ ↦ contDiff_const (c := u x), fun _ _ ↦ contDiff_const (c := 0),
      (hp_cd.of_le (by simp)).contDiffOn,
      fun x _ _ _ ↦ ⟨differentiableAt_const (u x), differentiableAt_const 0⟩,
      fun x _ ↦ hW0 x b,
      fun x _ ↦ ⟨deriv_const a (u x), deriv_const b (u x), deriv_const a 0, deriv_const b 0⟩,
      fun x _ z _ ↦ ?_, fun x _ z _ ↦ ?_⟩
    · have hp_eq : (fun y ↦ hydrostaticPressure b (pₛ t) (fun _ _ ↦ (0 : ℝ)) y z) = p :=
        funext fun y ↦ hydrostaticPressure_zero_buoyancy b p y z
      have hdz2 : deriv (deriv (fun _ : ℝ ↦ u x)) z = 0 := by simp [deriv_const']
      change deriv (fun _ : ℝ ↦ u x) t + horizAdvection u u x +
          diagnosticVertVel a (fun y _ ↦ u y) x z • deriv (fun _ : ℝ ↦ u x) z +
          f₀ • planarQuarterTurnOp (u x) +
          ∇ (fun y ↦ hydrostaticPressure b (pₛ t) (fun _ _ ↦ (0 : ℝ)) y z) x =
        (0 : ℝ) • Δ u x + νz • deriv (deriv (fun _ : ℝ ↦ u x)) z
      rw [hp_eq, deriv_const t (u x), hW0, deriv_const z (u x), hdz2, zero_smul, zero_smul,
        smul_zero, zero_add, add_zero, zero_add, hbal x]
    · change deriv (fun _ : ℝ ↦ (0 : ℝ)) t + horizAdvection u (fun _ ↦ (0 : ℝ)) x +
          diagnosticVertVel a (fun y _ ↦ u y) x z * deriv (fun _ : ℝ ↦ (0 : ℝ)) z -
          N ^ 2 * diagnosticVertVel a (fun y _ ↦ u y) x z =
        κₕ * Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x +
          κz * deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) z
      rw [hW0]; simp
  have hpos : ∀ t, 0 < totalStratifiedEnergy volume univ a b N v (fun _ _ _ ↦ 0) t := fun t ↦ by
    have hN2_pos : 0 < N ^ 2 := sq_pos_of_ne_zero hN
    rw [totalStratifiedEnergy_apply]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero,
      add_zero, setIntegral_univ]
    have hpt : ∀ x, (∫ _z in Icc a b, ‖v t x _z‖ ^ 2) = (b - a) * ‖u x‖ ^ 2 := fun x ↦ by
      change (∫ _z in Icc a b, ‖u x‖ ^ 2) = (b - a) * ‖u x‖ ^ 2
      rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
    simp_rw [hpt, integral_const_mul]
    have hu_sq_cont : Continuous (fun x ↦ ‖u x‖ ^ 2) := hu_cd.continuous.norm.pow 2
    have hu_sq_int : Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
      hu_sq_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ by
          by_contra hxB; exact hx (by simp [hu_supp x hxB]))
    have hu_int_pos : 0 < ∫ x, ‖u x‖ ^ 2 := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hu_sq_int]
      let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 0]
      have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖x₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [x₀]
        linarith [(sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq]
      have hx₀_ne : ‖u x₀‖ ^ 2 ≠ 0 := by
        rw [hu_ball x₀ hx₀_ball]
        have h0 : x₀ 0 = 1 / 2 := rfl
        exact pow_ne_zero 2 (norm_pos_iff.mpr fun h ↦ by simp [h] at h0).ne'
      exact hu_sq_cont.isOpen_support.measure_pos volume ⟨x₀, hx₀_ne⟩
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hprod_pos : 0 < (1 / 2 : ℝ) * ((b - a) * ∫ x, ‖u x‖ ^ 2) * (N ^ 2 / N ^ 2) := by
      positivity
    rwa [div_self hN2_pos.ne', mul_one] at hprod_pos
  exact ⟨v, pₛ, hsol, hu_cd.comp (contDiff_fst.comp contDiff_snd), hp_cd.comp contDiff_snd,
    ⟨Metric.closedBall 0 2, isCompact_closedBall 0 2, subset_univ _,
      fun _ x hx _ _ ↦ ⟨hu_supp x hx, rfl⟩⟩, hpos⟩

/-- Decaying viscous inertial–baroclinic cosine oscillation
$v_{\mathrm{ib}}(t, x, z) = \exp(-\nu_z \pi^2 t / (b - a)^2)\,\cos(\pi(z - a)/(b - a))\,
(\cos(f_0 t), -\sin(f_0 t))$ on $\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}$. -/
def inertialBaroclinicVel (νz f₀ a b : ℝ) (t : ℝ) (_x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) *
    Real.cos (Real.pi * (z - a) / (b - a))) •
    !₂[Real.cos (f₀ * t), -Real.sin (f₀ * t)]

/-- Definitional expansion of `inertialBaroclinicVel`. -/
theorem inertialBaroclinicVel_def (νz f₀ a b : ℝ) :
    inertialBaroclinicVel νz f₀ a b =
      fun t _x z ↦ (Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) *
        Real.cos (Real.pi * (z - a) / (b - a))) • !₂[Real.cos (f₀ * t), -Real.sin (f₀ * t)] := by
  rfl

/-- Pointwise evaluation of `inertialBaroclinicVel` at `(t, x, z)`. -/
@[simp, grind =]
theorem inertialBaroclinicVel_apply (νz f₀ a b t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    inertialBaroclinicVel νz f₀ a b t x z =
      (Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) *
        Real.cos (Real.pi * (z - a) / (b - a))) • !₂[Real.cos (f₀ * t), -Real.sin (f₀ * t)] := by
  rfl

private lemma inertialBaroclinicVel_eq_baroclinicCosineMode (νz f₀ a b t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    inertialBaroclinicVel νz f₀ a b t x =
      baroclinicCosineMode a b
        (Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) •
          !₂[Real.cos (f₀ * t), -Real.sin (f₀ * t)]) := by
  ext z i
  rw [inertialBaroclinicVel_apply, baroclinicCosineMode_apply, smul_smul, mul_comm]

private lemma hasDerivAt_inertialBaroclinicVel_time (νz f₀ a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ inertialBaroclinicVel νz f₀ a b s x z)
      ((-νz * (Real.pi / (b - a)) ^ 2) • inertialBaroclinicVel νz f₀ a b t x z -
        f₀ • planarQuarterTurnOp (inertialBaroclinicVel νz f₀ a b t x z)) t := by
  let α : ℝ := -νz * (Real.pi / (b - a)) ^ 2
  let cz : ℝ := Real.cos (Real.pi * (z - a) / (b - a))
  let rot : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[Real.cos (f₀ * s), -Real.sin (f₀ * s)]
  have hα_eq : -νz * Real.pi ^ 2 / (b - a) ^ 2 = α := by dsimp only [α]; rw [div_pow]; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ -νz * Real.pi ^ 2 * s / (b - a) ^ 2) α t := by
    have h1 := ((hasDerivAt_id t).const_mul (-νz * Real.pi ^ 2)).div_const ((b - a) ^ 2)
    have hfun : (fun s : ℝ ↦ (-νz * Real.pi ^ 2 * id s) / (b - a) ^ 2) =
        fun s : ℝ ↦ -νz * Real.pi ^ 2 * s / (b - a) ^ 2 := rfl
    rwa [hfun, mul_one, hα_eq] at h1
  have h_amp : HasDerivAt (fun s ↦ Real.exp (-νz * Real.pi ^ 2 * s / (b - a) ^ 2) * cz)
      (α * (Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) * cz)) t :=
    (((Real.hasDerivAt_exp _).comp t hlin).mul_const cz).congr_deriv (by ring)
  have h_rot : HasDerivAt rot (-f₀ • planarQuarterTurnOp (rot t)) t := by
    have hf0 : HasDerivAt (fun r : ℝ ↦ f₀ * r) f₀ t := by
      have h := (hasDerivAt_id t).const_mul f₀; rwa [mul_one] at h
    have hsum : HasDerivAt (fun s ↦
        Real.cos (f₀ * s) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
          (-Real.sin (f₀ * s)) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) _ t :=
      (((Real.hasDerivAt_cos (f₀ * t)).comp t hf0).smul_const _).add
        (((Real.hasDerivAt_sin (f₀ * t)).comp t hf0).neg.smul_const _)
    have hcurve : (fun s ↦
        Real.cos (f₀ * s) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
          (-Real.sin (f₀ * s)) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) = rot := by
      ext s i; fin_cases i <;> simp [rot]
    rw [hcurve] at hsum
    refine hsum.congr_deriv ?_
    ext i
    fin_cases i
    · simp [rot, planarQuarterTurnOp_apply_zero]; ring
    · simp [rot, planarQuarterTurnOp_apply_one]; ring
  refine (h_amp.smul h_rot).congr_deriv ?_
  have hmap : planarQuarterTurnOp (inertialBaroclinicVel νz f₀ a b t x z) =
      (Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) * cz) • planarQuarterTurnOp (rot t) := by
    rw [inertialBaroclinicVel_apply, map_smul]
  rw [hmap]
  ext i
  fin_cases i <;> (simp [inertialBaroclinicVel_apply, α, cz, rot]; ring)

/-- For all real parameters $\nu_h, \nu_z, \kappa_h, \kappa_z, N, f_0 \in \mathbb{R}$ and $a < b$,
the viscous inertial–baroclinic oscillation $(v_{\mathrm{ib}}, 0, 0)$ is a global classical solution
of the rotating stratified primitive equations on $\mathbb{R} \times \mathbb{R}^2 \times [a, b]$ at
constant Coriolis parameter $f_0$. -/
theorem isClassicalRotatingStratifiedPEOn_inertialBaroclinicVel
    {a b : ℝ} (hab : a < b) (νₕ νz κₕ κz N f₀ : ℝ) :
    IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N (fun _ ↦ f₀) planarQuarterTurnOp
      univ univ a b (inertialBaroclinicVel νz f₀ a b) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  rw [isClassicalRotatingStratifiedPEOn_iff]
  intro t _
  let e_t : EuclideanSpace ℝ (Fin 2) :=
    Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) • !₂[Real.cos (f₀ * t), -Real.sin (f₀ * t)]
  have hconst_x : ∀ z, (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z) =
      fun _ ↦ baroclinicCosineMode a b e_t z := fun z ↦
    funext fun _ ↦ by rw [inertialBaroclinicVel_eq_baroclinicCosineMode]
  have hW0 : ∀ x z, diagnosticVertVel a (inertialBaroclinicVel νz f₀ a b t) x z = 0 := fun x z ↦ by
    rw [diagnosticVertVel_def]; simp_rw [hconst_x, pointwiseDiv_const]; simp
  refine ⟨fun z _ ↦ by rw [hconst_x]; exact contDiffOn_const,
    fun _ _ ↦ contDiffOn_const (c := 0),
    fun x _ ↦ by
      rw [inertialBaroclinicVel_eq_baroclinicCosineMode]
      exact (contDiff_baroclinicCosineMode a b e_t).of_le (by simp),
    fun _ _ ↦ contDiff_const (c := 0), contDiffOn_const (c := 0),
    fun x _ z _ ↦ ⟨(hasDerivAt_inertialBaroclinicVel_time νz f₀ a b x z t).differentiableAt,
      differentiableAt_const 0⟩,
    fun x _ ↦ hW0 x b,
    fun x _ ↦ ⟨by
        rw [inertialBaroclinicVel_eq_baroclinicCosineMode]
        exact deriv_baroclinicCosineMode_left a b e_t,
      by
        rw [inertialBaroclinicVel_eq_baroclinicCosineMode]
        exact deriv_baroclinicCosineMode_right hab e_t,
      deriv_const a 0, deriv_const b 0⟩,
    fun x _ z _ ↦ ?_, fun x _ z _ ↦ ?_⟩
  · have hdt := (hasDerivAt_inertialBaroclinicVel_time νz f₀ a b x z t).deriv
    have hadv : horizAdvection (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z)
        (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z) x = 0 := by
      rw [hconst_x, horizAdvection_apply]; simp
    have hlap : Δ (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z) x = 0 := by
      rw [hconst_x]; simp
    have hp0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        hydrostaticPressure b (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
          (fun _ _ ↦ (0 : ℝ)) y z) = 0 :=
      funext fun y ↦ hydrostaticPressure_zero_buoyancy b 0 y z
    have hdz2 : deriv (deriv (inertialBaroclinicVel νz f₀ a b t x)) z =
        -(Real.pi / (b - a)) ^ 2 • inertialBaroclinicVel νz f₀ a b t x z := by
      rw [inertialBaroclinicVel_eq_baroclinicCosineMode,
        deriv_deriv_baroclinicCosineMode a b e_t z]
    change deriv (fun s ↦ inertialBaroclinicVel νz f₀ a b s x z) t +
        horizAdvection (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z)
          (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z) x +
        diagnosticVertVel a (inertialBaroclinicVel νz f₀ a b t) x z •
          deriv (inertialBaroclinicVel νz f₀ a b t x) z +
        f₀ • planarQuarterTurnOp (inertialBaroclinicVel νz f₀ a b t x z) +
        ∇ (fun y ↦ hydrostaticPressure b (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) y z) x =
      νₕ • Δ (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z) x +
        νz • deriv (deriv (inertialBaroclinicVel νz f₀ a b t x)) z
    have hg0 : ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by simp [gradient]
    rw [hdt, hadv, hW0, zero_smul, hp0, hg0, hlap, smul_zero, hdz2, smul_smul,
      add_zero, add_zero, add_zero, zero_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · change deriv (fun _ : ℝ ↦ (0 : ℝ)) t +
        horizAdvection (fun y ↦ inertialBaroclinicVel νz f₀ a b t y z) (fun _ ↦ (0 : ℝ)) x +
        diagnosticVertVel a (inertialBaroclinicVel νz f₀ a b t) x z *
          deriv (fun _ : ℝ ↦ (0 : ℝ)) z -
        N ^ 2 * diagnosticVertVel a (inertialBaroclinicVel νz f₀ a b t) x z =
      κₕ * Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x +
        κz * deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) z
    rw [hW0]; simp

/-- Exact slab energy formula for the viscous inertial–baroclinic mode $v_{\mathrm{ib}}$ over any
horizontal region $S \subseteq \mathbb{R}^2$ when $a < b$:
$\mathcal{E}_{N, S}(v_{\mathrm{ib}}, 0)(t) =
\frac{\mu_h(S)(b - a)}{4}\exp(-2\nu_z\pi^2 t / (b - a)^2)$. -/
theorem totalStratifiedEnergy_inertialBaroclinicVel
    {a b : ℝ} (hab : a < b) (S : Set (EuclideanSpace ℝ (Fin 2))) (νz f₀ N t : ℝ) :
    totalStratifiedEnergy volume S a b N (inertialBaroclinicVel νz f₀ a b) (fun _ _ _ ↦ 0) t =
      volume.real S * (b - a) / 4 * Real.exp (-2 * νz * Real.pi ^ 2 * t / (b - a) ^ 2) := by
  let e_t : EuclideanSpace ℝ (Fin 2) :=
    Real.exp (-νz * Real.pi ^ 2 * t / (b - a) ^ 2) • !₂[Real.cos (f₀ * t), -Real.sin (f₀ * t)]
  have hnorm_rot : ‖(!₂[Real.cos (f₀ * t), -Real.sin (f₀ * t)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc Real.cos (f₀ * t) * Real.cos (f₀ * t) + -Real.sin (f₀ * t) * -Real.sin (f₀ * t)
        = Real.cos (f₀ * t) ^ 2 + Real.sin (f₀ * t) ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq (f₀ * t)
  have hnorm_et : ‖e_t‖ ^ 2 = Real.exp (-2 * νz * Real.pi ^ 2 * t / (b - a) ^ 2) := by
    dsimp only [e_t]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_rot, mul_one, sq, ← Real.exp_add]
    congr 1; ring
  have hslice : ∀ x, ∫ z in Icc a b, ‖inertialBaroclinicVel νz f₀ a b t x z‖ ^ 2 =
      (b - a) / 2 * Real.exp (-2 * νz * Real.pi ^ 2 * t / (b - a) ^ 2) := fun x ↦ by
    rw [inertialBaroclinicVel_eq_baroclinicCosineMode,
      setIntegral_norm_baroclinicCosineMode_sq hab e_t, hnorm_et]
  rw [totalStratifiedEnergy_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero,
    add_zero]
  simp_rw [hslice]
  rw [setIntegral_const, smul_eq_mul]
  ring

/-- Whenever $a < b$ and $0 < \mathrm{volume}(S) < \infty$, the viscous inertial–baroclinic mode
has strictly positive total energy at every time $t \in \mathbb{R}$. -/
theorem totalStratifiedEnergy_inertialBaroclinicVel_pos
    {a b : ℝ} (hab : a < b) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS0 : volume S ≠ 0) (hS_top : volume S ≠ ⊤) (νz f₀ N t : ℝ) :
    0 < totalStratifiedEnergy volume S a b N
      (inertialBaroclinicVel νz f₀ a b) (fun _ _ _ ↦ 0) t := by
  rw [totalStratifiedEnergy_inertialBaroclinicVel hab S νz f₀ N t]
  have hvol_pos : 0 < volume.real S := ENNReal.toReal_pos hS0 hS_top
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hexp_pos : 0 < Real.exp (-2 * νz * Real.pi ^ 2 * t / (b - a) ^ 2) := Real.exp_pos _
  positivity

/-- Strict viscous exponential decay: whenever $\nu_z > 0$, $a < b$, and
$0 < \mathrm{volume}(S) < \infty$, the total energy
$t \mapsto \mathcal{E}_{N, S}(v_{\mathrm{ib}}, 0)(t)$ is strictly decreasing (`StrictAnti`) on
$\mathbb{R}$. -/
theorem strictAnti_totalStratifiedEnergy_inertialBaroclinicVel
    {a b νz : ℝ} (hab : a < b) (hνz : 0 < νz)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS0 : volume S ≠ 0) (hS_top : volume S ≠ ⊤)
    (f₀ N : ℝ) :
    StrictAnti
      (totalStratifiedEnergy volume S a b N
        (inertialBaroclinicVel νz f₀ a b) (fun _ _ _ ↦ 0)) := by
  intro t₁ t₂ ht
  rw [totalStratifiedEnergy_inertialBaroclinicVel hab S νz f₀ N t₁,
    totalStratifiedEnergy_inertialBaroclinicVel hab S νz f₀ N t₂]
  have hvol_pos : 0 < volume.real S := ENNReal.toReal_pos hS0 hS_top
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < volume.real S * (b - a) / 4 := by positivity
  have hrate_pos : 0 < 2 * νz * Real.pi ^ 2 / (b - a) ^ 2 := by positivity
  have hexp_lt : Real.exp (-2 * νz * Real.pi ^ 2 * t₂ / (b - a) ^ 2) <
      Real.exp (-2 * νz * Real.pi ^ 2 * t₁ / (b - a) ^ 2) := by
    refine Real.exp_lt_exp.mpr ?_
    have hmul := mul_lt_mul_of_pos_left ht hrate_pos
    rw [show -2 * νz * Real.pi ^ 2 * t₂ / (b - a) ^ 2 =
        -((2 * νz * Real.pi ^ 2 / (b - a) ^ 2) * t₂) by ring,
      show -2 * νz * Real.pi ^ 2 * t₁ / (b - a) ^ 2 =
        -((2 * νz * Real.pi ^ 2 / (b - a) ^ 2) * t₁) by ring]
    exact neg_lt_neg hmul
  exact mul_lt_mul_of_pos_left hexp_lt hc_pos

/-- Non-tautology witness on $\mathbb{R}^2 \times [a, b]$: for every $a < b$, $t_0 \le t_1$, and
every parameter tuple $(\nu_h, \nu_z, \kappa_h, \kappa_z, N, f_{\mathrm{cor}}, J)$, there exists a
smooth triple $(v, p_s, \rho)$ that does **not** satisfy `IsClassicalRotatingStratifiedPEOn` on
$[t_0, t_1] \times \mathbb{R}^2 \times [a, b]$. -/
theorem exists_not_isClassicalRotatingStratifiedPEOn
    {a b t₀ t₁ : ℝ} (hab : a < b) (ht₀₁ : t₀ ≤ t₁)
    (νₕ νz κₕ κz N : ℝ)
    (fCor : EuclideanSpace ℝ (Fin 2) → ℝ)
    (J : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ (v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (pₛ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ v q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ pₛ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ ρ q.1 q.2.1 q.2.2) ∧
      ¬ IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N fCor J
          (Icc t₀ t₁) univ a b v pₛ ρ := by
  let v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ x _ ↦ x
  refine ⟨v, 0, 0, contDiff_fst.comp contDiff_snd, contDiff_const (c := 0),
    contDiff_const (c := 0), fun hsol ↦ ?_⟩
  have hlid := (isClassicalRotatingStratifiedPEOn_iff.mp hsol t₀ ⟨le_rfl,
    ht₀₁⟩).2.2.2.2.2.2.1 0 (mem_univ 0)
  have hdiv : ∀ ζ, pointwiseDiv (fun y : EuclideanSpace ℝ (Fin 2) ↦ v t₀ y ζ) 0 = 2 :=
    fun _ ↦ pointwiseDiv_id_euclideanFinTwo 0
  rw [diagnosticVertVel_def] at hlid
  simp_rw [hdiv] at hlid
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlid
  linarith [sub_pos.mpr hab]

end PlanarWitnesses

end PDE
