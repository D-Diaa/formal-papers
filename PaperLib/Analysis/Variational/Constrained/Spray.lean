module

public import PaperLib.Analysis.Variational.Constrained.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Geodesic Spray Geometry, Exponential Map, and Second-Order Estimates

Domain-general spray geometry on Hilbert constraint manifolds
$S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by $\iota : E \to_L H$:

1. **Spray and bundles**: the geodesic spray
   $F(u, v) = (u, v, v, -(\|\iota v\|_H^2 / \|\iota u\|_H^2) u)$ (`geodesicSpray`), tangent
   bundle $T S_\mu$ (`tangentBundle`), double tangent bundle $TT S_\mu$ (`doubleTangentBundle`),
   bundle invariance (`geodesicSpray_mem_doubleTangentBundle`), and quadratic homogeneity
   (`geodesicSpray_homog`).
2. **Explicit geodesics and speed conservation**: $\sigma(t, u, v)$ (`geodesic`) and velocity
   $\sigma'(t, u, v)$ (`geodesicDeriv`), ODE verification (`hasDerivAt_geodesic`,
   `hasDerivAt_geodesicDeriv`), conservation of $H$-speed (`geodesicSpray_conserves_norm_image_sq`),
   invariance of $S_\mu$ and $T S_\mu$, homogeneity (`geodesic_homog`), and $C^\infty$ regularity
   in time (`contDiff_geodesic_time`).
3. **Exponential map and inverse**: $\exp_u(v)$ (`expMap`), $\exp_{u_0}^{-1}(u)$ (`expInv`),
   $H$-norm formula (`norm_image_expInv`), mutual inverse identities (`expMap_expInv`,
   `expInv_expMap`), continuity (`continuousOn_expInv`), and Fr\'echet differential
   (`expMapFDeriv`, `hasFDerivAt_expMap`).
4. **Second-order calculus along geodesics**: second derivative of $\phi \circ \sigma$
   (`deriv_deriv_comp_geodesicCurve`) and Taylor--Lagrange expansion (`taylor_lagrange_expMap`).
5. **Covariant-Hessian Hölder estimate and stability radius**: sharp constant
   `holderHessConst` ($M_2 + C_\iota^2 (M_1 R + \|\phi'(0)\| + M_1 R^\alpha) / \mu$), Hölder bound
   (`norm_covariantHessian_sub_le`), radius `covariantHessianRadius`, and local negative
   definiteness (`neg_def_covariantHessian_ball`).
6. **Maximal travel time and uniform geodesic bounds**: `maxTravelTime`, ball containment
   (`geodesic_mem_ball_of_le_maxTravelTime`, `geodesic_mem_ball_of_lt_maxTravelTime`), velocity
   deviation (`norm_geodesicDeriv_sub_le`), and displacement bounds (`norm_expMap_sub_le`,
   `norm_expMap_sub_le_mul`).

## Main declarations

- `PaperLib.ConstrainedVariational.geodesicSpray`, `PaperLib.ConstrainedVariational.tangentBundle`,
  `PaperLib.ConstrainedVariational.doubleTangentBundle`,
  `PaperLib.ConstrainedVariational.geodesicSpray_mem_doubleTangentBundle`,
  `PaperLib.ConstrainedVariational.geodesicSpray_homog`.
- `PaperLib.ConstrainedVariational.geodesic`, `PaperLib.ConstrainedVariational.geodesicDeriv`,
  `PaperLib.ConstrainedVariational.hasDerivAt_geodesic`,
  `PaperLib.ConstrainedVariational.hasDerivAt_geodesicDeriv`,
  `PaperLib.ConstrainedVariational.geodesicSpray_conserves_norm_image_sq`,
  `PaperLib.ConstrainedVariational.geodesic_zero`,
  `PaperLib.ConstrainedVariational.geodesic_mem_constraintManifold`,
  `PaperLib.ConstrainedVariational.geodesicDeriv_zero`,
  `PaperLib.ConstrainedVariational.geodesicDeriv_mem_tangentSubspace`,
  `PaperLib.ConstrainedVariational.geodesic_homog`,
  `PaperLib.ConstrainedVariational.contDiff_geodesic_time`.
- `PaperLib.ConstrainedVariational.expMap`, `PaperLib.ConstrainedVariational.expInv`,
  `PaperLib.ConstrainedVariational.expMapFDeriv`,
  `PaperLib.ConstrainedVariational.hasFDerivAt_expMap`,
  `PaperLib.ConstrainedVariational.expInv_mem_tangentSubspace`,
  `PaperLib.ConstrainedVariational.norm_image_expInv`,
  `PaperLib.ConstrainedVariational.expMap_expInv`,
  `PaperLib.ConstrainedVariational.expInv_expMap`,
  `PaperLib.ConstrainedVariational.continuousOn_expInv`.
- `PaperLib.ConstrainedVariational.deriv_deriv_comp_geodesicCurve`,
  `PaperLib.ConstrainedVariational.taylor_lagrange_expMap`.
- `PaperLib.ConstrainedVariational.holderHessConst`,
  `PaperLib.ConstrainedVariational.norm_covariantHessian_sub_le`,
  `PaperLib.ConstrainedVariational.covariantHessianRadius`,
  `PaperLib.ConstrainedVariational.covariantHessianRadius_pos`,
  `PaperLib.ConstrainedVariational.neg_def_covariantHessian_ball`.
- `PaperLib.ConstrainedVariational.maxTravelTime`,
  `PaperLib.ConstrainedVariational.maxTravelTime_pos`,
  `PaperLib.ConstrainedVariational.geodesic_mem_ball_of_le_maxTravelTime`,
  `PaperLib.ConstrainedVariational.geodesic_mem_ball_of_lt_maxTravelTime`,
  `PaperLib.ConstrainedVariational.norm_geodesicDeriv_sub_le`,
  `PaperLib.ConstrainedVariational.norm_expMap_sub_le`,
  `PaperLib.ConstrainedVariational.norm_expMap_sub_le_mul`.
-/

public section

open scoped InnerProductSpace Topology

open ConstrainedVariational

namespace PaperLib.ConstrainedVariational

/-! ### Geodesic spray and tangent bundles -/

section Spray

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- The geodesic spray $F(u, v) = (u, v, v, -\frac{\|\iota v\|_H^2}{\|\iota u\|_H^2} u)$
on $T E \cong E \times E$. -/
@[expose] noncomputable def geodesicSpray (ι : E →L[ℝ] H) (u v : E) : E × E × E × E :=
  (u, v, v, -(‖ι v‖ ^ 2 / ‖ι u‖ ^ 2) • u)

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.geodesicSpray`. -/
theorem geodesicSpray_def (ι : E →L[ℝ] H) (u v : E) :
    geodesicSpray ι u v = (u, v, v, -(‖ι v‖ ^ 2 / ‖ι u‖ ^ 2) • u) := rfl

/-- Quadratic homogeneity of the geodesic spray in the fiber variable:
$F(u, s v) = (u, s v, s v, s^2 f(u, v))$. -/
theorem geodesicSpray_homog (ι : E →L[ℝ] H) (s : ℝ) (u v : E) :
    geodesicSpray ι u (s • v) = (u, s • v, s • v, s ^ 2 • (geodesicSpray ι u v).2.2.2) := by
  simp only [geodesicSpray_def, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul, mul_div_assoc, mul_neg]

end Spray

section TangentBundles

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The tangent bundle $T S_\mu = \{(u, v) \in E \times E \mid u \in S_\mu,\; v \in T_u S_\mu\}$. -/
@[expose] def tangentBundle (ι : E →L[ℝ] H) (μ : ℝ) : Set (E × E) :=
  {p | p.1 ∈ constraintManifold ι μ ∧ p.2 ∈ tangentSubspace ι p.1}

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.tangentBundle`. -/
theorem tangentBundle_def (ι : E →L[ℝ] H) (μ : ℝ) :
    tangentBundle ι μ = {p | p.1 ∈ constraintManifold ι μ ∧ p.2 ∈ tangentSubspace ι p.1} := rfl

/-- Membership characterization for `PaperLib.ConstrainedVariational.tangentBundle`. -/
@[grind =]
theorem mem_tangentBundle_iff (ι : E →L[ℝ] H) (μ : ℝ) (p : E × E) :
    p ∈ tangentBundle ι μ ↔ p.1 ∈ constraintManifold ι μ ∧ p.2 ∈ tangentSubspace ι p.1 := Iff.rfl

/-- The double tangent bundle
$TT S_\mu = \{(u, v, v', w) \in E^4 \mid u \in S_\mu,\; v, v' \in T_u S_\mu,\;
\langle \iota u, \iota w \rangle_H + \langle \iota v', \iota v \rangle_H = 0\}$. -/
@[expose] def doubleTangentBundle (ι : E →L[ℝ] H) (μ : ℝ) : Set (E × E × E × E) :=
  {q | q.1 ∈ constraintManifold ι μ ∧ q.2.1 ∈ tangentSubspace ι q.1 ∧
    q.2.2.1 ∈ tangentSubspace ι q.1 ∧ ⟪ι q.1, ι q.2.2.2⟫_ℝ + ⟪ι q.2.2.1, ι q.2.1⟫_ℝ = 0}

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.doubleTangentBundle`. -/
theorem doubleTangentBundle_def (ι : E →L[ℝ] H) (μ : ℝ) :
    doubleTangentBundle ι μ =
      {q | q.1 ∈ constraintManifold ι μ ∧ q.2.1 ∈ tangentSubspace ι q.1 ∧
        q.2.2.1 ∈ tangentSubspace ι q.1 ∧
        ⟪ι q.1, ι q.2.2.2⟫_ℝ + ⟪ι q.2.2.1, ι q.2.1⟫_ℝ = 0} := rfl

/-- Membership characterization for `PaperLib.ConstrainedVariational.doubleTangentBundle`. -/
@[grind =]
theorem mem_doubleTangentBundle_iff (ι : E →L[ℝ] H) (μ : ℝ) (q : E × E × E × E) :
    q ∈ doubleTangentBundle ι μ ↔
      q.1 ∈ constraintManifold ι μ ∧ q.2.1 ∈ tangentSubspace ι q.1 ∧
        q.2.2.1 ∈ tangentSubspace ι q.1 ∧
        ⟪ι q.1, ι q.2.2.2⟫_ℝ + ⟪ι q.2.2.1, ι q.2.1⟫_ℝ = 0 := Iff.rfl

/-- For $\mu > 0$, the geodesic spray $F$ maps $T S_\mu$ into $TT S_\mu$. -/
theorem geodesicSpray_mem_doubleTangentBundle {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {p : E × E} (hp : p ∈ tangentBundle ι μ) :
    geodesicSpray ι p.1 p.2 ∈ doubleTangentBundle ι μ := by
  obtain ⟨hu, hv⟩ := (mem_tangentBundle_iff ι μ p).mp hp
  refine (mem_doubleTangentBundle_iff ι μ _).mpr ⟨hu, hv, hv, ?_⟩
  simp only [geodesicSpray_def, map_smul, inner_smul_right,
    real_inner_self_eq_norm_sq, (mem_constraintManifold_iff ι μ p.1).mp hu]
  rw [neg_mul, div_mul_cancel₀ _ hμ.ne', neg_add_cancel]

end TangentBundles

/-! ### Explicit geodesics and conservation of $H$-speed -/

section GeodesicCurves

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private lemma mul_sinc_mul_eq (ω t : ℝ) :
    t * Real.sinc (ω * t) = if ω = 0 then t else Real.sin (ω * t) / ω := by
  by_cases hω : ω = 0
  · simp [hω]
  · simp only [hω, ↓reduceIte]
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hω ht)]
      field_simp [hω, ht]

private lemma hasDerivAt_mul_sinc_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * Real.sinc (ω * s)) (Real.cos (ω * t)) t := by
  rw [funext (mul_sinc_mul_eq ω)]
  by_cases hω : ω = 0
  · simp only [hω, ↓reduceIte, zero_mul, Real.cos_zero]; exact hasDerivAt_id t
  · simp only [hω, ↓reduceIte]
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t h1
    simpa [mul_div_cancel_right₀ _ hω] using h2.div_const ω

private lemma mul_sq_mul_sinc_mul (ω t : ℝ) :
    ω ^ 2 * (t * Real.sinc (ω * t)) = ω * Real.sin (ω * t) := by
  rw [mul_sinc_mul_eq]; by_cases hω : ω = 0 <;> simp [hω]; field_simp [hω]

/-- Explicit geodesic curve $\sigma(t, u, v) = \cos(\omega t) u + t\,\mathrm{sinc}(\omega t) v$
with $\omega = \|\iota v\|_H / \sqrt{\mu}$ associated with the spray $F$. -/
@[expose] noncomputable def geodesic (ι : E →L[ℝ] H) (μ t : ℝ) (u v : E) : E :=
  Real.cos (‖ι v‖ / Real.sqrt μ * t) • u + (t * Real.sinc (‖ι v‖ / Real.sqrt μ * t)) • v

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.geodesic`. -/
theorem geodesic_def (ι : E →L[ℝ] H) (μ t : ℝ) (u v : E) :
    geodesic ι μ t u v =
      Real.cos (‖ι v‖ / Real.sqrt μ * t) • u +
        (t * Real.sinc (‖ι v‖ / Real.sqrt μ * t)) • v := rfl

/-- At $t = 0$, the geodesic starts at $u$. -/
@[simp, grind =]
theorem geodesic_zero (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) :
    geodesic ι μ 0 u v = u := by
  simp [geodesic_def]

/-- With zero initial velocity, the geodesic is constant at $u$. -/
@[simp, grind =]
theorem geodesic_zero_dir (ι : E →L[ℝ] H) (μ t : ℝ) (u : E) :
    geodesic ι μ t u 0 = u := by
  simp [geodesic_def]

/-- Geodesic homogeneity $\sigma(a t, u, v) = \sigma(t, u, a v)$ for all $a, t \in \mathbb{R}$. -/
theorem geodesic_homog (ι : E →L[ℝ] H) (μ a t : ℝ) (u v : E) :
    geodesic ι μ (a * t) u v = geodesic ι μ t u (a • v) := by
  simp only [geodesic_def, map_smul, norm_smul, Real.norm_eq_abs, smul_smul]
  have harg : |a| * ‖ι v‖ / Real.sqrt μ * t = |a| * (‖ι v‖ / Real.sqrt μ * t) := by ring
  have harg' : ‖ι v‖ / Real.sqrt μ * (a * t) = a * (‖ι v‖ / Real.sqrt μ * t) := by ring
  rw [harg, harg']
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]; congr 2; ring
  · rw [abs_of_neg ha, neg_mul, Real.cos_neg, Real.sinc_neg]; congr 2; ring

/-- Explicit velocity $\sigma'(t, u, v)$ of the geodesic $\sigma(t, u, v)$. -/
@[expose] noncomputable def geodesicDeriv (ι : E →L[ℝ] H) (μ t : ℝ) (u v : E) : E :=
  (-(‖ι v‖ / Real.sqrt μ * Real.sin (‖ι v‖ / Real.sqrt μ * t))) • u +
    Real.cos (‖ι v‖ / Real.sqrt μ * t) • v

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.geodesicDeriv`. -/
theorem geodesicDeriv_def (ι : E →L[ℝ] H) (μ t : ℝ) (u v : E) :
    geodesicDeriv ι μ t u v =
      (-(‖ι v‖ / Real.sqrt μ * Real.sin (‖ι v‖ / Real.sqrt μ * t))) • u +
        Real.cos (‖ι v‖ / Real.sqrt μ * t) • v := rfl

/-- At $t = 0$, the geodesic velocity equals $v$. -/
@[simp, grind =]
theorem geodesicDeriv_zero (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) :
    geodesicDeriv ι μ 0 u v = v := by
  simp [geodesicDeriv_def]

/-- With zero initial velocity, the geodesic velocity is identically $0$. -/
@[simp, grind =]
theorem geodesicDeriv_zero_dir (ι : E →L[ℝ] H) (μ t : ℝ) (u : E) :
    geodesicDeriv ι μ t u 0 = 0 := by
  simp [geodesicDeriv_def]

/-- Joint continuity of `(t, u, v) ↦ geodesic ι μ t u v`. -/
theorem continuous_geodesic (ι : E →L[ℝ] H) (μ : ℝ) :
    Continuous (fun p : ℝ × E × E ↦ geodesic ι μ p.1 p.2.1 p.2.2) := by
  have hω : Continuous (fun p : ℝ × E × E ↦ ‖ι p.2.2‖ / Real.sqrt μ * p.1) := by fun_prop
  exact ((Real.continuous_cos.comp hω).smul continuous_snd.fst).add
    ((continuous_fst.mul (Real.continuous_sinc.comp hω)).smul continuous_snd.snd)

/-- Joint continuity of `(t, u, v) ↦ geodesicDeriv ι μ t u v`. -/
theorem continuous_geodesicDeriv (ι : E →L[ℝ] H) (μ : ℝ) :
    Continuous (fun p : ℝ × E × E ↦ geodesicDeriv ι μ p.1 p.2.1 p.2.2) := by
  have hω : Continuous (fun p : ℝ × E × E ↦ ‖ι p.2.2‖ / Real.sqrt μ) := by fun_prop
  have harg : Continuous (fun p : ℝ × E × E ↦ ‖ι p.2.2‖ / Real.sqrt μ * p.1) :=
    hω.mul continuous_fst
  exact (((hω.mul (Real.continuous_sin.comp harg)).neg).smul continuous_snd.fst).add
    ((Real.continuous_cos.comp harg).smul continuous_snd.snd)

end GeodesicCurves

section GeodesicCalculus

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Differentiability of `t ↦ geodesic ι μ t u v` with derivative `geodesicDeriv ι μ t u v`. -/
theorem hasDerivAt_geodesic (ι : E →L[ℝ] H) (μ t : ℝ) (u v : E) :
    HasDerivAt (fun s : ℝ ↦ geodesic ι μ s u v) (geodesicDeriv ι μ t u v) t := by
  set ω : ℝ := ‖ι v‖ / Real.sqrt μ
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t h1).congr_deriv (by ring)
  have hsinc : HasDerivAt (fun s : ℝ ↦ s * Real.sinc (ω * s)) (Real.cos (ω * t)) t :=
    hasDerivAt_mul_sinc_mul ω t
  simpa only [geodesic_def, geodesicDeriv_def, ω] using
    (hcos.smul_const u).fun_add (hsinc.smul_const v)

/-- Second derivative of `t ↦ geodesic ι μ t u v` in constant-coefficient form
$-(\|\iota v\|_H^2 / \mu) \sigma(t, u, v)$ for $\mu > 0$. -/
theorem hasDerivAt_geodesicDeriv_eq_neg_div_mu {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    (t : ℝ) (u v : E) :
    HasDerivAt (fun s : ℝ ↦ geodesicDeriv ι μ s u v)
      (-(‖ι v‖ ^ 2 / μ) • geodesic ι μ t u v) t := by
  set ω : ℝ := ‖ι v‖ / Real.sqrt μ
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ -(ω * Real.sin (ω * s)))
      (-(ω ^ 2 * Real.cos (ω * t))) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t h1).const_mul ω).fun_neg.congr_deriv (by ring)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t h1).congr_deriv (by ring)
  have hsum : HasDerivAt (fun s : ℝ ↦ geodesicDeriv ι μ s u v)
      ((-(ω ^ 2 * Real.cos (ω * t))) • u + (-(ω * Real.sin (ω * t))) • v) t := by
    simpa only [geodesicDeriv_def, ω] using (hsin.smul_const u).fun_add (hcos.smul_const v)
  have hω_sq : ω ^ 2 = ‖ι v‖ ^ 2 / μ := by simp only [ω, div_pow, Real.sq_sqrt hμ.le]
  refine hsum.congr_deriv ?_
  rw [geodesic_def, smul_add, smul_smul, smul_smul, ← hω_sq]
  change (-(ω ^ 2 * Real.cos (ω * t))) • u + (-(ω * Real.sin (ω * t))) • v =
    (-(ω ^ 2) * Real.cos (ω * t)) • u + (-(ω ^ 2) * (t * Real.sinc (ω * t))) • v
  rw [neg_mul, neg_mul, mul_sq_mul_sinc_mul ω t]

/-- Smoothness ($C^\infty$) of `t ↦ geodesic ι μ t u v` in the time variable $t$. -/
theorem contDiff_geodesic_time (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ geodesic ι μ t u v) := by
  set ω : ℝ := ‖ι v‖ / Real.sqrt μ
  have hfun : (fun t : ℝ ↦ geodesic ι μ t u v) =
      fun t : ℝ ↦ Real.cos (ω * t) • u +
        (if ω = 0 then t else Real.sin (ω * t) / ω) • v := by
    ext t; rw [geodesic_def, mul_sinc_mul_eq]
  rw [hfun]
  have hcos : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (ω * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hcoeff : ContDiff ℝ ⊤ (fun t : ℝ ↦ if ω = 0 then t else Real.sin (ω * t) / ω) := by
    by_cases hω : ω = 0
    · simp only [hω, ↓reduceIte]; exact contDiff_id
    · simp only [hω, ↓reduceIte]
      exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const ω
  exact (hcos.smul contDiff_const).add (hcoeff.smul contDiff_const)

end GeodesicCalculus

section GeodesicInvariance

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_smul_add_smul_image_sq {ι : E →L[ℝ] H} {μ : ℝ} {u v : E}
    (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) (a b : ℝ) :
    ‖a • ι u + b • ι v‖ ^ 2 = a ^ 2 * μ + b ^ 2 * ‖ι v‖ ^ 2 := by
  have horth : ⟪a • ι u, b • ι v⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, (mem_tangentSubspace_iff ι u v).mp hv]; simp
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    (mem_constraintManifold_iff ι μ u).mp hu]

/-- Any geodesic of $F$ with initial data $(u, v) \in T S_\mu$ remains in $S_\mu$ for all
$t \in \mathbb{R}$. -/
theorem geodesic_mem_constraintManifold {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u v : E}
    (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) (t : ℝ) :
    geodesic ι μ t u v ∈ constraintManifold ι μ := by
  rw [mem_constraintManifold_iff, geodesic_def, map_add, map_smul, map_smul,
    norm_smul_add_smul_image_sq hu hv]
  set ω : ℝ := ‖ι v‖ / Real.sqrt μ
  by_cases hv0 : ‖ι v‖ = 0
  · simp [ω, hv0]
  · have hω_ne : ω ≠ 0 := div_ne_zero hv0 (Real.sqrt_pos.mpr hμ).ne'
    have hterm : (t * Real.sinc (ω * t)) ^ 2 * ‖ι v‖ ^ 2 = Real.sin (ω * t) ^ 2 * μ := by
      rw [mul_sinc_mul_eq]
      simp only [hω_ne, ↓reduceIte]
      have hω_sq : ω ^ 2 = ‖ι v‖ ^ 2 / μ := by simp only [ω, div_pow, Real.sq_sqrt hμ.le]
      rw [div_pow, hω_sq]; field_simp [hv0, hμ.ne']
    rw [hterm]; nlinarith [Real.sin_sq_add_cos_sq (ω * t)]

/-- Conservation of squared $H$-speed along explicit geodesics of $F$. -/
theorem norm_image_geodesicDeriv_sq {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u v : E}
    (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) (t : ℝ) :
    ‖ι (geodesicDeriv ι μ t u v)‖ ^ 2 = ‖ι v‖ ^ 2 := by
  rw [geodesicDeriv_def, map_add, map_smul, map_smul, norm_smul_add_smul_image_sq hu hv]
  set ω : ℝ := ‖ι v‖ / Real.sqrt μ
  have hω_sq : ω ^ 2 * μ = ‖ι v‖ ^ 2 := by
    simp only [ω, div_pow, Real.sq_sqrt hμ.le, div_mul_cancel₀ _ hμ.ne']
  calc (-(ω * Real.sin (ω * t))) ^ 2 * μ + Real.cos (ω * t) ^ 2 * ‖ι v‖ ^ 2
      = Real.sin (ω * t) ^ 2 * (ω ^ 2 * μ) + Real.cos (ω * t) ^ 2 * ‖ι v‖ ^ 2 := by ring
    _ = (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) * ‖ι v‖ ^ 2 := by rw [hω_sq]; ring
    _ = ‖ι v‖ ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Conservation of $H$-speed along explicit geodesics of $F$. -/
theorem norm_image_geodesicDeriv {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u v : E}
    (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) (t : ℝ) :
    ‖ι (geodesicDeriv ι μ t u v)‖ = ‖ι v‖ := by
  have hsq := norm_image_geodesicDeriv_sq hμ hu hv t
  rw [← Real.sqrt_sq (norm_nonneg (ι (geodesicDeriv ι μ t u v))), hsq,
    Real.sqrt_sq (norm_nonneg (ι v))]

end GeodesicInvariance

section GeodesicSecondDeriv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The explicit geodesic satisfies the spray second-order differential equation
$\sigma''(t) + (\|\iota(\sigma'(t))\|_H^2 / \|\iota(\sigma(t))\|_H^2) \sigma(t) = 0$. -/
theorem hasDerivAt_geodesicDeriv {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u v : E}
    (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ geodesicDeriv ι μ s u v)
      (-(‖ι (geodesicDeriv ι μ t u v)‖ ^ 2 / ‖ι (geodesic ι μ t u v)‖ ^ 2) •
        geodesic ι μ t u v) t := by
  rw [norm_image_geodesicDeriv_sq hμ hu hv t,
    (mem_constraintManifold_iff ι μ _).mp (geodesic_mem_constraintManifold hμ hu hv t)]
  exact hasDerivAt_geodesicDeriv_eq_neg_div_mu hμ t u v

end GeodesicSecondDeriv

section GeodesicConservation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The geodesic velocity $\sigma'(t, u, v)$ stays tangent to $S_\mu$ at $\sigma(t, u, v)$. -/
theorem geodesicDeriv_mem_tangentSubspace {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u v : E}
    (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) (t : ℝ) :
    geodesicDeriv ι μ t u v ∈ tangentSubspace ι (geodesic ι μ t u v) := by
  rw [mem_tangentSubspace_iff]
  have hconst : (fun s : ℝ ↦ ‖ι (geodesic ι μ s u v)‖ ^ 2) = fun _ ↦ μ :=
    funext fun s ↦ (mem_constraintManifold_iff ι μ _).mp
      (geodesic_mem_constraintManifold hμ hu hv s)
  have hderiv : HasDerivAt (fun s : ℝ ↦ ‖ι (geodesic ι μ s u v)‖ ^ 2)
      (2 * ⟪ι (geodesic ι μ t u v), ι (geodesicDeriv ι μ t u v)⟫_ℝ) t := by
    have hιg : HasDerivAt (fun s : ℝ ↦ ι (geodesic ι μ s u v))
        (ι (geodesicDeriv ι μ t u v)) t :=
      ι.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_geodesic ι μ t u v)
    simpa [real_inner_comm] using hιg.norm_sq
  have h0 : HasDerivAt (fun s : ℝ ↦ ‖ι (geodesic ι μ s u v)‖ ^ 2) 0 t := by
    rw [hconst]; exact hasDerivAt_const t μ
  linarith [hderiv.unique h0]

/-- Any $C^2$ curve $\sigma : I \to S_\mu$ on a convex set $I \subseteq \mathbb{R}$ containing $0$
solving the spray ODE
$\sigma''(t) + (\|\iota(\sigma'(t))\|_H^2 / \|\iota(\sigma(t))\|_H^2) \sigma(t) = 0$
has constant $H$-speed $\|\iota(\sigma'(t))\|_H^2 = \|\iota(\sigma'(0))\|_H^2$ for all $t \in I$. -/
theorem geodesicSpray_conserves_norm_image_sq {ι : E →L[ℝ] H} {μ : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) {σ σ' : ℝ → E}
    (hσ_mem : ∀ t ∈ I, σ t ∈ constraintManifold ι μ)
    (hσ' : ∀ t ∈ I, HasDerivAt σ (σ' t) t)
    (hσ'' : ∀ t ∈ I, HasDerivAt σ' (-(‖ι (σ' t)‖ ^ 2 / ‖ι (σ t)‖ ^ 2) • σ t) t) :
    ∀ t ∈ I, ‖ι (σ' t)‖ ^ 2 = ‖ι (σ' 0)‖ ^ 2 := by
  rcases I.subsingleton_or_nontrivial with hsub | hnt
  · intro t ht; rw [hsub ht h0]
  · have hud : UniqueDiffOn ℝ I :=
      uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    have hderiv_v : ∀ t ∈ I, HasDerivWithinAt (fun s : ℝ ↦ ‖ι (σ' s)‖ ^ 2) 0 I t := by
      intro t ht
      have horth : ⟪ι (σ t), ι (σ' t)⟫_ℝ = 0 := by
        have h1 : HasDerivWithinAt (fun s : ℝ ↦ ‖ι (σ s)‖ ^ 2)
            (2 * ⟪ι (σ t), ι (σ' t)⟫_ℝ) I t := by
          have hι : HasDerivAt (fun s ↦ ι (σ s)) (ι (σ' t)) t :=
            ι.hasFDerivAt.comp_hasDerivAt t (hσ' t ht)
          simpa [real_inner_comm] using hι.norm_sq.hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun s : ℝ ↦ ‖ι (σ s)‖ ^ 2) 0 I t :=
          (hasDerivWithinAt_const t I μ).congr
            (fun s hs ↦ (mem_constraintManifold_iff ι μ _).mp (hσ_mem s hs))
            ((mem_constraintManifold_iff ι μ _).mp (hσ_mem t ht))
        linarith [(h1.derivWithin (hud t ht)).symm.trans (h2.derivWithin (hud t ht))]
      have hι' : HasDerivAt (fun s ↦ ι (σ' s))
          (ι (-(‖ι (σ' t)‖ ^ 2 / ‖ι (σ t)‖ ^ 2) • σ t)) t :=
        ι.hasFDerivAt.comp_hasDerivAt t (hσ'' t ht)
      have h0d : HasDerivAt (fun s : ℝ ↦ ‖ι (σ' s)‖ ^ 2) 0 t := by
        refine hι'.norm_sq.congr_deriv ?_
        rw [map_smul, inner_smul_right, real_inner_comm, horth]; simp
      exact h0d.hasDerivWithinAt
    intro t ht
    have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hderiv_v
      (fun _ _ ↦ by simp) h0 ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle

end GeodesicConservation

/-! ### Exponential map, inverse, continuity, and Fr\'echet differential -/

section ExpMapBase

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- The exponential map $\exp_u(v) = \sigma(1, u, v)$ associated with the spray $F$. -/
@[expose] noncomputable def expMap (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) : E :=
  geodesic ι μ 1 u v

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.expMap`. -/
theorem expMap_def (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) :
    expMap ι μ u v = geodesic ι μ 1 u v := rfl

/-- At $v = 0$, $\exp_u(0) = u$. -/
@[simp, grind =]
theorem expMap_zero (ι : E →L[ℝ] H) (μ : ℝ) (u : E) :
    expMap ι μ u 0 = u :=
  geodesic_zero_dir ι μ 1 u

/-- Homogeneity of the exponential map: $\exp_u(t v) = \sigma(t, u, v)$ for all
$t \in \mathbb{R}$. -/
theorem expMap_homog (ι : E →L[ℝ] H) (μ t : ℝ) (u v : E) :
    expMap ι μ u (t • v) = geodesic ι μ t u v := by
  rw [expMap_def, ← geodesic_homog, mul_one]

end ExpMapBase

section ExpInvAndFDeriv

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For $(u, v) \in T S_\mu$ with $\mu > 0$, $\exp_u(v) \in S_\mu$. -/
theorem expMap_mem_constraintManifold {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u v : E}
    (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) :
    expMap ι μ u v ∈ constraintManifold ι μ :=
  geodesic_mem_constraintManifold hμ hu hv 1

/-- The inverse exponential map
$\exp_{u_0}^{-1}(u) =
\mathrm{sinc}\bigl(\arccos\frac{\langle \iota u, \iota u_0 \rangle_H}{\mu}\bigr)^{-1}
(u - \frac{\langle \iota u, \iota u_0 \rangle_H}{\mu} u_0)$, which agrees with the radical
inverse-exponential formula on $S_\mu \setminus \{u_0, -u_0\}$ and vanishes at $u = u_0$. -/
@[expose] noncomputable def expInv (ι : E →L[ℝ] H) (μ : ℝ) (u₀ u : E) : E :=
  (Real.sinc (Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ)))⁻¹ • (u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀)

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.expInv`. -/
theorem expInv_def (ι : E →L[ℝ] H) (μ : ℝ) (u₀ u : E) :
    expInv ι μ u₀ u =
      (Real.sinc (Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ)))⁻¹ •
        (u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀) := rfl

/-- At $u = u_0 \in S_\mu$ ($\mu > 0$), $\exp_{u_0}^{-1}(u_0) = 0$. -/
@[simp, grind =]
theorem expInv_self {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u₀ : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) :
    expInv ι μ u₀ u₀ = 0 := by
  rw [expInv_def, real_inner_self_eq_norm_sq, (mem_constraintManifold_iff ι μ u₀).mp hu₀,
    div_self hμ.ne', one_smul, sub_self, smul_zero]

/-- For $u_0 \in S_\mu$ ($\mu > 0$), $\exp_{u_0}^{-1}(u) \in T_{u_0} S_\mu$. -/
theorem expInv_mem_tangentSubspace {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u₀ : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (u : E) :
    expInv ι μ u₀ u ∈ tangentSubspace ι u₀ := by
  rw [mem_tangentSubspace_iff, expInv_def, map_smul, map_sub, map_smul, inner_smul_right,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    (mem_constraintManifold_iff ι μ u₀).mp hu₀, div_mul_cancel₀ _ hμ.ne', real_inner_comm,
    sub_self, mul_zero]

/-- Left inverse identity: $\exp_{u_0}^{-1}(\exp_{u_0}(v)) = v$ for $(u_0, v) \in T S_\mu$ with
$\|\iota v\|_H < \sqrt{\mu}\pi$. -/
theorem expInv_expMap {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u₀ v : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u₀)
    (hv_lt : ‖ι v‖ < Real.sqrt μ * Real.pi) :
    expInv ι μ u₀ (expMap ι μ u₀ v) = v := by
  set θ : ℝ := ‖ι v‖ / Real.sqrt μ
  have hθ_nn : 0 ≤ θ := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hθ_lt : θ < Real.pi := (div_lt_iff₀ (Real.sqrt_pos.mpr hμ)).mpr (by linarith)
  have hinner : ⟪ι (expMap ι μ u₀ v), ι u₀⟫_ℝ / μ = Real.cos θ := by
    rw [expMap_def, geodesic_def, mul_one, one_mul, map_add, map_smul, map_smul,
      inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      (mem_constraintManifold_iff ι μ u₀).mp hu₀, real_inner_comm,
      (mem_tangentSubspace_iff ι u₀ v).mp hv]
    simp [θ, mul_div_cancel_right₀ _ hμ.ne']
  have hsinc_ne : Real.sinc θ ≠ 0 :=
    (Real.sinc_pos (by rwa [abs_of_nonneg hθ_nn])).ne'
  rw [expInv_def, hinner, Real.arccos_cos hθ_nn hθ_lt.le, expMap_def, geodesic_def,
    mul_one, one_mul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsinc_ne, one_smul]

/-- Explicit Fr\'echet differential of $(u, v) \mapsto \exp_u(v)$ at $(u, v)$ with
$\iota v \neq 0$. -/
@[expose] noncomputable def expMapFDeriv (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) : (E × E) →L[ℝ] E :=
  let ω := ‖ι v‖ / Real.sqrt μ
  let Lwv : (E × E) →L[ℝ] ℝ := ((innerSL ℝ (ι v)).comp ι).comp (ContinuousLinearMap.snd ℝ E E)
  Real.cos ω • (ContinuousLinearMap.fst ℝ E E +
      (‖ι v‖ ^ 2)⁻¹ • Lwv.smulRight v) +
    (Real.sin ω * Real.sqrt μ) •
      ((‖ι v‖)⁻¹ • ContinuousLinearMap.snd ℝ E E -
        (‖ι v‖ ^ 3)⁻¹ • Lwv.smulRight v -
        (μ * ‖ι v‖)⁻¹ • Lwv.smulRight u)

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.expMapFDeriv`. -/
theorem expMapFDeriv_def (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) :
    expMapFDeriv ι μ u v =
      let ω := ‖ι v‖ / Real.sqrt μ
      let Lwv : (E × E) →L[ℝ] ℝ := ((innerSL ℝ (ι v)).comp ι).comp (ContinuousLinearMap.snd ℝ E E)
      Real.cos ω • (ContinuousLinearMap.fst ℝ E E +
          (‖ι v‖ ^ 2)⁻¹ • Lwv.smulRight v) +
        (Real.sin ω * Real.sqrt μ) •
          ((‖ι v‖)⁻¹ • ContinuousLinearMap.snd ℝ E E -
            (‖ι v‖ ^ 3)⁻¹ • Lwv.smulRight v -
            (μ * ‖ι v‖)⁻¹ • Lwv.smulRight u) := rfl

/-- Pointwise evaluation formula for `PaperLib.ConstrainedVariational.expMapFDeriv`. -/
@[simp, grind =]
theorem expMapFDeriv_apply (ι : E →L[ℝ] H) (μ : ℝ) (u v v' w : E) :
    expMapFDeriv ι μ u v (v', w) =
      Real.cos (‖ι v‖ / Real.sqrt μ) • (v' + (⟪ι w, ι v⟫_ℝ / ‖ι v‖ ^ 2) • v) +
        (Real.sin (‖ι v‖ / Real.sqrt μ) * Real.sqrt μ) •
          ((1 / ‖ι v‖) • w - (⟪ι w, ι v⟫_ℝ / ‖ι v‖ ^ 3) • v -
            (⟪ι w, ι v⟫_ℝ / (μ * ‖ι v‖)) • u) := by
  simp only [expMapFDeriv_def, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_smul, one_div, real_inner_comm (ι v) (ι w)]
  simp only [div_eq_inv_mul]

end ExpInvAndFDeriv

section ExpInvInj

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma neg_one_lt_inner_div_mu {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀) :
    -1 < ⟪ι u, ι u₀⟫_ℝ / μ := by
  have hle : -μ ≤ ⟪ι u, ι u₀⟫_ℝ := by
    have h1 : |⟪ι u, ι u₀⟫_ℝ| ≤ μ := by
      calc |⟪ι u, ι u₀⟫_ℝ| ≤ ‖ι u‖ * ‖ι u₀‖ := abs_real_inner_le_norm _ _
        _ = Real.sqrt μ * Real.sqrt μ := by
            rw [norm_image_eq_sqrt_of_mem hu, norm_image_eq_sqrt_of_mem hu₀]
        _ = μ := Real.mul_self_sqrt hμ.le
    exact (abs_le.mp h1).1
  have hne_neg : ⟪ι u, ι u₀⟫_ℝ ≠ -μ := by
    intro heq
    have hsq : ‖ι (u + u₀)‖ ^ 2 = 0 := by
      rw [map_add, norm_add_sq_real, (mem_constraintManifold_iff ι μ u).mp hu,
        (mem_constraintManifold_iff ι μ u₀).mp hu₀, heq]; ring
    have hu_eq : u + u₀ = 0 :=
      hι_inj ((norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).trans (map_zero ι).symm)
    exact hne (eq_neg_of_add_eq_zero_left hu_eq)
  rw [lt_div_iff₀ hμ]
  linarith [lt_of_le_of_ne hle hne_neg.symm]

private lemma inner_div_mu_le_one {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) :
    ⟪ι u, ι u₀⟫_ℝ / μ ≤ 1 := by
  rw [div_le_one hμ]
  calc ⟪ι u, ι u₀⟫_ℝ ≤ ‖ι u‖ * ‖ι u₀‖ := real_inner_le_norm _ _
    _ = Real.sqrt μ * Real.sqrt μ := by
        rw [norm_image_eq_sqrt_of_mem hu, norm_image_eq_sqrt_of_mem hu₀]
    _ = μ := Real.mul_self_sqrt hμ.le

private lemma sinc_arccos_ne_zero {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀) :
    Real.sinc (Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ)) ≠ 0 := by
  have hc_gt := neg_one_lt_inner_div_mu hι_inj hμ hu₀ hu hne
  have hθ_nn := Real.arccos_nonneg (⟪ι u, ι u₀⟫_ℝ / μ)
  exact (Real.sinc_pos (by rw [abs_of_nonneg hθ_nn]; exact Real.arccos_lt_pi.mpr hc_gt)).ne'

/-- Explicit radical formula for `PaperLib.ConstrainedVariational.expInv` when $u \neq u_0$ and
$u \neq -u_0$. -/
theorem expInv_eq_arccos_div_sqrt {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ)
    (hne_self : u ≠ u₀) (hne_neg : u ≠ -u₀) :
    expInv ι μ u₀ u =
      (Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ) / Real.sqrt (1 - (⟪ι u, ι u₀⟫_ℝ / μ) ^ 2)) •
        (u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀) := by
  set c : ℝ := ⟪ι u, ι u₀⟫_ℝ / μ
  have hc_lt : c < 1 := by
    refine lt_of_le_of_ne (inner_div_mu_le_one hμ hu₀ hu) fun heq ↦ hne_self ?_
    have hinner : ⟪ι u, ι u₀⟫_ℝ = μ := (div_eq_one_iff_eq hμ.ne').mp heq
    have hsq : ‖ι (u - u₀)‖ ^ 2 = 0 := by
      rw [map_sub, norm_sub_sq_real, (mem_constraintManifold_iff ι μ u).mp hu,
        (mem_constraintManifold_iff ι μ u₀).mp hu₀, hinner]; ring
    have hsub0 : ι (u - u₀) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact sub_eq_zero.mp (hι_inj (hsub0.trans (map_zero ι).symm))
  have _ := neg_one_lt_inner_div_mu hι_inj hμ hu₀ hu hne_neg
  have hθ_pos : 0 < Real.arccos c := Real.arccos_pos.mpr hc_lt
  rw [expInv_def, Real.sinc_of_ne_zero hθ_pos.ne', inv_div, Real.sin_arccos]

/-- $H$-norm identity for the inverse exponential map: for $u, u_0 \in S_\mu$ with $u \neq -u_0$,
$\|\iota(\exp_{u_0}^{-1}(u))\|_H = \sqrt{\mu}\,\arccos(\langle \iota u, \iota u_0 \rangle_H / \mu)$.
-/
theorem norm_image_expInv {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀) :
    ‖ι (expInv ι μ u₀ u)‖ = Real.sqrt μ * Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ) := by
  set c : ℝ := ⟪ι u, ι u₀⟫_ℝ / μ
  set θ : ℝ := Real.arccos c
  have hc_gt : -1 < c := neg_one_lt_inner_div_mu hι_inj hμ hu₀ hu hne
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg c
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hc_gt
  have hdiff_sq : ‖ι (u - c • u₀)‖ ^ 2 = μ * (1 - c ^ 2) := by
    rw [map_sub, map_smul, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, (mem_constraintManifold_iff ι μ u).mp hu,
      (mem_constraintManifold_iff ι μ u₀).mp hu₀]
    have hinner : ⟪ι u, ι u₀⟫_ℝ = c * μ := (div_eq_iff hμ.ne').mp rfl
    rw [hinner]; ring
  have hdiff_norm : ‖ι (u - c • u₀)‖ = Real.sqrt μ * Real.sin θ := by
    have hc_le : c ≤ 1 := inner_div_mu_le_one hμ hu₀ hu
    have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (ι (u - c • u₀))), hdiff_sq, Real.sqrt_mul hμ.le,
      ← Real.sin_arccos c]
  rw [expInv_def, map_smul, norm_smul, Real.norm_eq_abs, hdiff_norm]
  by_cases hθ0 : θ = 0
  · simp [hθ0]
  · have hsinc_pos : 0 < Real.sinc θ := Real.sinc_pos (by rwa [abs_of_nonneg hθ_nn])
    rw [abs_of_pos (inv_pos.mpr hsinc_pos), Real.sinc_of_ne_zero hθ0, inv_div]
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ_nn (Ne.symm hθ0)) hθ_lt
    field_simp [hsin_pos.ne']

/-- Right inverse identity: $\exp_{u_0}(\exp_{u_0}^{-1}(u)) = u$ for $u, u_0 \in S_\mu$,
$u \neq -u_0$. -/
theorem expMap_expInv {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀) :
    expMap ι μ u₀ (expInv ι μ u₀ u) = u := by
  set c : ℝ := ⟪ι u, ι u₀⟫_ℝ / μ
  have hc_gt : -1 < c := neg_one_lt_inner_div_mu hι_inj hμ hu₀ hu hne
  have hc_le : c ≤ 1 := inner_div_mu_le_one hμ hu₀ hu
  have hsinc_ne : Real.sinc (Real.arccos c) ≠ 0 :=
    sinc_arccos_ne_zero hι_inj hμ hu₀ hu hne
  rw [expMap_def, geodesic_def, mul_one, one_mul,
    norm_image_expInv hι_inj hμ hu₀ hu hne,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hμ).ne', expInv_def, smul_smul,
    mul_inv_cancel₀ hsinc_ne, one_smul, Real.cos_arccos hc_gt.le hc_le, add_sub_cancel]

/-- Joint continuity of $(u_0, u) \mapsto \exp_{u_0}^{-1}(u)$ on
$\{(u_0, u) \in S_\mu \times S_\mu \mid u \neq -u_0\}$. -/
theorem continuousOn_expInv_uncurry {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (fun p : E × E ↦ expInv ι μ p.1 p.2)
      {p : E × E | p.1 ∈ constraintManifold ι μ ∧ p.2 ∈ constraintManifold ι μ ∧ p.2 ≠ -p.1} := by
  have hc : Continuous (fun p : E × E ↦ ⟪ι p.2, ι p.1⟫_ℝ / μ) :=
    ((ι.continuous.comp continuous_snd).inner (ι.continuous.comp continuous_fst)).div_const μ
  have hinv : ContinuousOn
      (fun p : E × E ↦ (Real.sinc (Real.arccos (⟪ι p.2, ι p.1⟫_ℝ / μ)))⁻¹)
      {p : E × E | p.1 ∈ constraintManifold ι μ ∧ p.2 ∈ constraintManifold ι μ ∧ p.2 ≠ -p.1} :=
    (Real.continuous_sinc.comp (Real.continuous_arccos.comp hc)).continuousOn.inv₀ fun _ hp ↦
      sinc_arccos_ne_zero hι_inj hμ hp.1 hp.2.1 hp.2.2
  exact hinv.smul (continuous_snd.sub (hc.smul continuous_fst)).continuousOn

/-- Continuity of $u \mapsto \exp_{u_0}^{-1}(u)$ on $\{u \in S_\mu \mid u \neq -u_0\}$ for fixed
$u_0 \in S_\mu$. -/
theorem continuousOn_expInv {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ : E} (hu₀ : u₀ ∈ constraintManifold ι μ) :
    ContinuousOn (expInv ι μ u₀) {u | u ∈ constraintManifold ι μ ∧ u ≠ -u₀} := by
  have hc : Continuous (fun u : E ↦ ⟪ι u, ι u₀⟫_ℝ / μ) :=
    (ι.continuous.inner continuous_const).div_const μ
  have hinv : ContinuousOn
      (fun u : E ↦ (Real.sinc (Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ)))⁻¹)
      {u | u ∈ constraintManifold ι μ ∧ u ≠ -u₀} :=
    (Real.continuous_sinc.comp (Real.continuous_arccos.comp hc)).continuousOn.inv₀ fun _ hu ↦
      sinc_arccos_ne_zero hι_inj hμ hu₀ hu.1 hu.2
  have hvec : Continuous (fun u : E ↦ u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀) :=
    continuous_id.sub (hc.smul continuous_const)
  exact hinv.smul hvec.continuousOn

end ExpInvInj

section ExpMapFDerivThm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fr\'echet differentiability of $(u, v) \mapsto \exp_u(v)$ at any $(u, v)$ with $v \neq 0$
(when $\iota$ is injective and $\mu > 0$). -/
theorem hasFDerivAt_expMap_snd {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) (u : E) {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun p : E × E ↦ expMap ι μ p.1 p.2) (expMapFDeriv ι μ u v) (u, v) := by
  have hiv : ι v ≠ 0 := fun h0 ↦ hv (hι_inj (h0.trans (map_zero ι).symm))
  have hr_pos : 0 < ‖ι v‖ := norm_pos_iff.mpr hiv
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  set r : ℝ := ‖ι v‖
  set ω : ℝ := r / Real.sqrt μ
  have hω_ne : ω ≠ 0 := div_ne_zero hr_pos.ne' hsqrt_pos.ne'
  let Lwv : (E × E) →L[ℝ] ℝ := ((innerSL ℝ (ι v)).comp ι).comp (ContinuousLinearMap.snd ℝ E E)
  have hι_snd : HasFDerivAt (fun p : E × E ↦ ι p.2) (ι.comp (ContinuousLinearMap.snd ℝ E E))
      (u, v) :=
    ι.hasFDerivAt.comp (u, v) (hasFDerivAt_snd (𝕜 := ℝ))
  have hnorm_sq : HasFDerivAt (fun p : E × E ↦ ‖ι p.2‖ ^ 2) ((2 : ℝ) • Lwv) (u, v) :=
    hι_snd.norm_sq.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', w⟩ ↦ by simp [Lwv])
  have hnorm : HasFDerivAt (fun p : E × E ↦ ‖ι p.2‖) (r⁻¹ • Lwv) (u, v) := by
    have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr_pos.ne')).comp_hasFDerivAt
      (u, v) hnorm_sq
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', w⟩ ↦ ?_)
    simp only [smul_apply, Real.sqrt_sq hr_pos.le, smul_eq_mul, r]; field_simp [hr_pos.ne']
  have hω : HasFDerivAt (fun p : E × E ↦ ‖ι p.2‖ / Real.sqrt μ)
      ((Real.sqrt μ * r)⁻¹ • Lwv) (u, v) := by
    have h1 := ((hasDerivAt_id r).div_const (Real.sqrt μ)).comp_hasFDerivAt (u, v) hnorm
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', w⟩ ↦ ?_)
    simp only [smul_apply, smul_eq_mul, r]; field_simp [hr_pos.ne', hsqrt_pos.ne']
  have hcos : HasFDerivAt (fun p : E × E ↦ Real.cos (‖ι p.2‖ / Real.sqrt μ))
      ((-Real.sin ω * (Real.sqrt μ * r)⁻¹) • Lwv) (u, v) := by
    have h1 := (Real.hasDerivAt_cos ω).comp_hasFDerivAt (u, v) hω
    exact h1.congr_fderiv (smul_smul _ _ Lwv)
  have hterm1 : HasFDerivAt (fun p : E × E ↦ Real.cos (‖ι p.2‖ / Real.sqrt μ) • p.1)
      (Real.cos ω • ContinuousLinearMap.fst ℝ E E +
        (-Real.sin ω * (Real.sqrt μ * r)⁻¹) • Lwv.smulRight u) (u, v) := by
    refine (hcos.smul (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := (u, v)))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v', w⟩ ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', smul_smul]; abel
  have hquot : HasFDerivAt (fun p : E × E ↦ Real.sin (‖ι p.2‖ / Real.sqrt μ) /
      (‖ι p.2‖ / Real.sqrt μ))
      ((Real.cos ω * (r ^ 2)⁻¹ - Real.sin ω * Real.sqrt μ * (r ^ 3)⁻¹) • Lwv) (u, v) := by
    have hq : HasDerivAt (fun x : ℝ ↦ Real.sin x / x)
        ((Real.cos ω * ω - Real.sin ω * 1) / ω ^ 2) ω :=
      (Real.hasDerivAt_sin ω).div (hasDerivAt_id ω) hω_ne
    refine (hq.comp_hasFDerivAt (u, v) hω).congr_fderiv (ContinuousLinearMap.ext fun ⟨v', w⟩ ↦ ?_)
    simp only [smul_apply, smul_eq_mul, ω, r]; field_simp [hr_pos.ne', hsqrt_pos.ne']
  have hsinc : HasFDerivAt (fun p : E × E ↦ Real.sinc (‖ι p.2‖ / Real.sqrt μ))
      ((Real.cos ω * (r ^ 2)⁻¹ - Real.sin ω * Real.sqrt μ * (r ^ 3)⁻¹) • Lwv) (u, v) := by
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage (by fun_prop : Continuous fun p : E × E ↦
      ‖ι p.2‖ / Real.sqrt μ)).mem_nhds hω_ne] with p hp
    exact Real.sinc_of_ne_zero hp
  have hterm2 : HasFDerivAt (fun p : E × E ↦ Real.sinc (‖ι p.2‖ / Real.sqrt μ) • p.2)
      ((Real.sin ω * Real.sqrt μ * r⁻¹) • ContinuousLinearMap.snd ℝ E E +
        (Real.cos ω * (r ^ 2)⁻¹ - Real.sin ω * Real.sqrt μ * (r ^ 3)⁻¹) • Lwv.smulRight v)
      (u, v) := by
    have h1 := hsinc.smul (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := (u, v)))
    have hsinc_val : Real.sinc ω = Real.sin ω * Real.sqrt μ * r⁻¹ := by
      rw [Real.sinc_of_ne_zero hω_ne]; simp only [ω, r]; field_simp [hr_pos.ne', hsqrt_pos.ne']
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', w⟩ ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    change Real.sinc ω • w + _ = _; rw [hsinc_val, smul_smul]
  have hfun_eq : (fun p : E × E ↦ expMap ι μ p.1 p.2) =
      fun p : E × E ↦ Real.cos (‖ι p.2‖ / Real.sqrt μ) • p.1 +
        Real.sinc (‖ι p.2‖ / Real.sqrt μ) • p.2 :=
    funext fun p ↦ by simp [expMap_def, geodesic_def]
  rw [hfun_eq]
  refine (hterm1.add hterm2).congr_fderiv (ContinuousLinearMap.ext fun ⟨v', w⟩ ↦ ?_)
  have hμ_inv : Real.sqrt μ * (μ * r)⁻¹ = (Real.sqrt μ * r)⁻¹ := by
    rw [mul_inv, mul_inv, ← mul_assoc]; congr 1
    rw [mul_inv_eq_iff_eq_mul₀ hμ.ne', inv_mul_eq_div, eq_div_iff hsqrt_pos.ne',
      Real.mul_self_sqrt hμ.le]
  simp only [expMapFDeriv_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Lwv, smul_add, smul_sub, smul_smul, ω, r, real_inner_comm (ι v) (ι w), div_eq_inv_mul]
  have hcoeff1 : Real.sin ((Real.sqrt μ)⁻¹ * ‖ι v‖) * Real.sqrt μ *
      ((μ * ‖ι v‖)⁻¹ * ⟪ι v, ι w⟫_ℝ) =
      Real.sin ((Real.sqrt μ)⁻¹ * ‖ι v‖) * (Real.sqrt μ * ‖ι v‖)⁻¹ * ⟪ι v, ι w⟫_ℝ := by
    rw [mul_assoc _ (Real.sqrt μ), ← mul_assoc (Real.sqrt μ), hμ_inv, ← mul_assoc]
  rw [hcoeff1]; module

/-- Differential formula for the paired exponential map $(u, v) \mapsto (u, \exp_u(v))$ at
any $(u, v)$ with $v \neq 0$ (when $\iota$ is injective and $\mu > 0$). -/
theorem hasFDerivAt_expMap {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) (u : E) {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun p : E × E ↦ (p.1, expMap ι μ p.1 p.2))
      ((ContinuousLinearMap.fst ℝ E E).prod (expMapFDeriv ι μ u v)) (u, v) :=
  (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (hasFDerivAt_expMap_snd hι_inj hμ u hv)

end ExpMapFDerivThm

/-! ### Second derivative along geodesics and Taylor--Lagrange expansion -/

section SecondOrderTaylor

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First derivative of $\phi \circ \sigma$ along a differentiable curve $\sigma$. -/
theorem hasDerivAt_comp_geodesicCurve {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {σ σ' : ℝ → E} {t : ℝ}
    (hσ' : HasDerivAt σ (σ' t) t) :
    HasDerivAt (fun s : ℝ ↦ φ (σ s)) (fderiv ℝ φ (σ t) (σ' t)) t :=
  (hφ.differentiable two_ne_zero (σ t)).hasFDerivAt.comp_hasDerivAt t hσ'

/-- Derivative of $s \mapsto \phi'(\sigma(s))[\sigma'(s)]$ along a curve satisfying the spray
geodesic ODE equals $D^2\phi(\sigma(t))[\sigma'(t), \sigma'(t)]$. -/
theorem hasDerivAt_deriv_comp_geodesicCurve (ι : E →L[ℝ] H) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {σ σ' : ℝ → E} {t : ℝ}
    (hσ' : HasDerivAt σ (σ' t) t)
    (hσ'' : HasDerivAt σ' (-(‖ι (σ' t)‖ ^ 2 / ‖ι (σ t)‖ ^ 2) • σ t) t) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (σ s) (σ' s))
      (covariantHessian ι φ (σ t) (σ' t) (σ' t)) t := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) (σ t) :=
    (hφ.fderiv_right (by norm_num)).differentiable one_ne_zero (σ t)
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (σ s))
      ((fderiv ℝ (fderiv ℝ φ) (σ t)) (σ' t)) t :=
    hf'.hasFDerivAt.comp_hasDerivAt t hσ'
  have hprod := hcomp.clm_apply hσ''
  convert hprod using 1
  rw [covariantHessian_apply, map_smul, smul_eq_mul, real_inner_self_eq_norm_sq]
  ring

/-- For a $C^2$ functional $\phi$ and any curve $\sigma$ solving the spray geodesic ODE on an open
neighborhood of $t$,
$\frac{d^2}{dt^2} \phi(\sigma(t)) = D^2\phi(\sigma(t))[\sigma'(t), \sigma'(t)]$. -/
theorem deriv_deriv_comp_geodesicCurve (ι : E →L[ℝ] H) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {σ σ' : ℝ → E} {t : ℝ}
    (hσ'_ev : ∀ᶠ s in 𝓝 t, HasDerivAt σ (σ' s) s)
    (hσ'' : HasDerivAt σ' (-(‖ι (σ' t)‖ ^ 2 / ‖ι (σ t)‖ ^ 2) • σ t) t) :
    deriv (deriv (fun s : ℝ ↦ φ (σ s))) t = covariantHessian ι φ (σ t) (σ' t) (σ' t) := by
  have hderiv_ev : deriv (fun s : ℝ ↦ φ (σ s)) =ᶠ[𝓝 t] fun s : ℝ ↦ fderiv ℝ φ (σ s) (σ' s) := by
    filter_upwards [hσ'_ev] with s hs
    exact (hasDerivAt_comp_geodesicCurve hφ hs).deriv
  rw [hderiv_ev.deriv_eq]
  exact (hasDerivAt_deriv_comp_geodesicCurve ι hφ hσ'_ev.self_of_nhds hσ'').deriv

/-- Second-order Taylor--Lagrange formula along a geodesic $\exp_u(t w) = \sigma(t, u, w)$
for $t > 0$ and $(u, w) \in T S_\mu$. -/
theorem taylor_lagrange_expMap {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {u w : E}
    (hu : u ∈ constraintManifold ι μ) (hw : w ∈ tangentSubspace ι u) {t : ℝ} (ht : 0 < t) :
    ∃ τ ∈ Set.Ioo 0 t,
      φ (expMap ι μ u (t • w)) =
        φ u + t * fderiv ℝ φ u w +
          (t ^ 2 / 2) * covariantHessian ι φ (geodesic ι μ τ u w)
            (geodesicDeriv ι μ τ u w) (geodesicDeriv ι μ τ u w) := by
  let f : ℝ → ℝ := fun s ↦ φ (geodesic ι μ s u w)
  have hf_c2 : ContDiff ℝ 2 f :=
    hφ.comp ((contDiff_geodesic_time ι μ u w).of_le le_top)
  obtain ⟨τ, hτ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 1)
    ht.ne (hf_c2.contDiffOn)
  have hτ_Ioo : τ ∈ Set.Ioo 0 t := by simpa [Set.uIoo_of_le ht.le] using hτ_mem
  have hud : UniqueDiffOn ℝ (Set.uIcc 0 t) := uniqueDiffOn_uIcc ht.ne
  have hf'_at : ∀ s : ℝ, HasDerivAt f (fderiv ℝ φ (geodesic ι μ s u w)
      (geodesicDeriv ι μ s u w)) s := fun s ↦
    hasDerivAt_comp_geodesicCurve (σ := fun r ↦ geodesic ι μ r u w)
      (σ' := fun r ↦ geodesicDeriv ι μ r u w) hφ (hasDerivAt_geodesic ι μ s u w)
  have hderiv_within_0 : derivWithin f (Set.uIcc 0 t) 0 = fderiv ℝ φ u w := by
    rw [(hf'_at 0).hasDerivWithinAt.derivWithin (hud 0 Set.left_mem_uIcc),
      geodesic_zero, geodesicDeriv_zero]
  have htaylor1 : taylorWithinEval f 1 (Set.uIcc 0 t) 0 t = φ u + t * fderiv ℝ φ u w := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
      show f 0 = φ u by simp [f], hderiv_within_0]
    simp [smul_eq_mul, mul_comm]
  have hiter2 : iteratedDeriv 2 f τ =
      covariantHessian ι φ (geodesic ι μ τ u w)
        (geodesicDeriv ι μ τ u w) (geodesicDeriv ι μ τ u w) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_deriv_comp_geodesicCurve ι hφ
      (Filter.Eventually.of_forall fun s ↦ hasDerivAt_geodesic ι μ s u w)
      (hasDerivAt_geodesicDeriv hμ hu hw τ)
  refine ⟨τ, hτ_Ioo, ?_⟩
  rw [show f t = φ (expMap ι μ u (t • w)) by simp [f, expMap_homog], htaylor1, hiter2] at hrem
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [sub_zero, hfact] at hrem; linarith

end SecondOrderTaylor

/-! ### Covariant-Hessian Hölder estimate and stability radius -/

section HolderHessianRadii

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sharp Hölder constant for $D^2\phi$ on $S_\mu \cap B(0, R)$ with operator-norm bound
$\|\iota\| \le C_\iota$ and independent $\alpha$-Hölder constants $M_1, M_2$ for $\phi', \phi''$:
$M_2 + C_\iota^2 (M_1 R + \|\phi'(0)\| + M_1 R^\alpha) / \mu$. -/
@[expose] noncomputable def holderHessConst (φ : E → ℝ) (Cι μ R α M₁ M₂ : ℝ) : ℝ :=
  M₂ + Cι ^ 2 * (M₁ * R + ‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.holderHessConst`. -/
theorem holderHessConst_def (φ : E → ℝ) (Cι μ R α M₁ M₂ : ℝ) :
    holderHessConst φ Cι μ R α M₁ M₂ =
      M₂ + Cι ^ 2 * (M₁ * R + ‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ := rfl

/-- Positivity of `PaperLib.ConstrainedVariational.holderHessConst` when
$\mu > 0$, $R \ge 0$, $M_1 \ge 0$, and $M_2 > 0$. -/
theorem holderHessConst_pos (φ : E → ℝ) {Cι μ R α M₁ M₂ : ℝ}
    (hμ : 0 < μ) (hR : 0 ≤ R) (hM₁ : 0 ≤ M₁) (hM₂ : 0 < M₂) :
    0 < holderHessConst φ Cι μ R α M₁ M₂ := by
  rw [holderHessConst_def]
  have h2 : 0 ≤ Cι ^ 2 * (M₁ * R + ‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ :=
    div_nonneg (mul_nonneg (sq_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg hM₁ hR) (norm_nonneg _))
        (mul_nonneg hM₁ (Real.rpow_nonneg hR α)))) hμ.le
  linarith

/-- Perturbation stability radius $\min(r, (\varepsilon / C)^{1/\alpha})$ for $D^2\phi$, where
$C = \mathrm{holderHessConst}(\phi, C_\iota, \mu, R, \alpha, M_1, M_2)$ and $\varepsilon > 0$
is the target Hessian perturbation budget. -/
@[expose] noncomputable def covariantHessianRadius
    (φ : E → ℝ) (Cι μ R α M₁ M₂ ε r : ℝ) : ℝ :=
  min r ((ε / holderHessConst φ Cι μ R α M₁ M₂) ^ (1 / α))

/-- Definitional equality expanding
`PaperLib.ConstrainedVariational.covariantHessianRadius`. -/
theorem covariantHessianRadius_def (φ : E → ℝ) (Cι μ R α M₁ M₂ ε r : ℝ) :
    covariantHessianRadius φ Cι μ R α M₁ M₂ ε r =
      min r ((ε / holderHessConst φ Cι μ R α M₁ M₂) ^ (1 / α)) := rfl

/-- Positivity of `PaperLib.ConstrainedVariational.covariantHessianRadius`. -/
theorem covariantHessianRadius_pos (φ : E → ℝ) {Cι μ R α M₁ M₂ ε r : ℝ}
    (hμ : 0 < μ) (hR : 0 ≤ R) (hM₁ : 0 ≤ M₁) (hM₂ : 0 < M₂) (hε : 0 < ε) (hr : 0 < r) :
    0 < covariantHessianRadius φ Cι μ R α M₁ M₂ ε r := by
  rw [covariantHessianRadius_def]
  exact lt_min hr (Real.rpow_pos_of_pos
    (div_pos hε (holderHessConst_pos φ hμ hR hM₁ hM₂)) _)

/-- `PaperLib.ConstrainedVariational.covariantHessianRadius` is at most $r$. -/
theorem covariantHessianRadius_le (φ : E → ℝ) (Cι μ R α M₁ M₂ ε r : ℝ) :
    covariantHessianRadius φ Cι μ R α M₁ M₂ ε r ≤ r :=
  min_le_left _ _

end HolderHessianRadii

section HolderHessianBounds

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit Hölder estimate for $D^2\phi$ on $S_\mu \cap B(0, R)$ with constant
`holderHessConst φ Cι μ R α M₁ M₂`, parametrized by an operator-norm bound $\|\iota\| \le C_\iota$
and independent $\alpha$-Hölder constants $M_1, M_2$ for $\phi', \phi''$. -/
theorem norm_covariantHessian_sub_le {ι : E →L[ℝ] H} {Cι μ R α M₁ M₂ : ℝ}
    (hι_norm : ‖ι‖ ≤ Cι) (hμ : 0 < μ) (hR : 0 < R) (hα : α ∈ Set.Ioc 0 1)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {φ : E → ℝ}
    (hHol₁ : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M₁ * ‖u₁ - u₂‖ ^ α)
    (hHol₂ : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M₂ * ‖u₁ - u₂‖ ^ α)
    {u₁ u₂ : E} (hu₁ : u₁ ∈ constraintManifold ι μ ∩ Metric.ball 0 R)
    (hu₂ : u₂ ∈ constraintManifold ι μ ∩ Metric.ball 0 R) :
    (‖u₁ - u₂‖ ≤ 1 →
      ‖covariantHessian ι φ u₁ - covariantHessian ι φ u₂‖ ≤
        holderHessConst φ Cι μ R α M₁ M₂ * ‖u₁ - u₂‖ ^ α) ∧
    (1 < ‖u₁ - u₂‖ →
      ‖covariantHessian ι φ u₁ - covariantHessian ι φ u₂‖ ≤
        holderHessConst φ Cι μ R α M₁ M₂ * ‖u₁ - u₂‖) := by
  have hu₁_lt : ‖u₁‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu₁.2
  have hu₂_lt : ‖u₂‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu₂.2
  have hf'u₂ : ‖fderiv ℝ φ u₂‖ ≤ ‖fderiv ℝ φ 0‖ + M₁ * R ^ α := by
    have hdiff := hHol₁ u₂ hu₂.2 0 (Metric.mem_ball_self hR); rw [sub_zero] at hdiff
    have hrpow : ‖u₂‖ ^ α ≤ R ^ α := Real.rpow_le_rpow (norm_nonneg u₂) hu₂_lt.le hα.1.le
    calc ‖fderiv ℝ φ u₂‖
        ≤ ‖fderiv ℝ φ 0‖ + ‖fderiv ℝ φ u₂ - fderiv ℝ φ 0‖ :=
          (norm_add_le _ _).trans_eq' (by rw [add_sub_cancel])
      _ ≤ ‖fderiv ℝ φ 0‖ + M₁ * R ^ α :=
          add_le_add le_rfl (hdiff.trans (mul_le_mul_of_nonneg_left hrpow hM₁))
  have hlin : |fderiv ℝ φ u₁ u₁ - fderiv ℝ φ u₂ u₂| ≤
      M₁ * R * ‖u₁ - u₂‖ ^ α + (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) * ‖u₁ - u₂‖ := by
    rw [show fderiv ℝ φ u₁ u₁ - fderiv ℝ φ u₂ u₂ =
        (fderiv ℝ φ u₁ - fderiv ℝ φ u₂) u₁ + fderiv ℝ φ u₂ (u₁ - u₂) by simp [map_sub]]
    have h1 : |(fderiv ℝ φ u₁ - fderiv ℝ φ u₂) u₁| ≤ M₁ * R * ‖u₁ - u₂‖ ^ α :=
      ((fderiv ℝ φ u₁ - fderiv ℝ φ u₂).le_opNorm u₁).trans <|
        (mul_le_mul (hHol₁ u₁ hu₁.2 u₂ hu₂.2) hu₁_lt.le (norm_nonneg u₁)
          (mul_nonneg hM₁ (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by ring)
    have h2 : |fderiv ℝ φ u₂ (u₁ - u₂)| ≤ (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) * ‖u₁ - u₂‖ :=
      ((fderiv ℝ φ u₂).le_opNorm (u₁ - u₂)).trans (mul_le_mul_of_nonneg_right hf'u₂ (norm_nonneg _))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hmain : ‖covariantHessian ι φ u₁ - covariantHessian ι φ u₂‖ ≤
      (M₂ + Cι ^ 2 * M₁ * R / μ) * ‖u₁ - u₂‖ ^ α +
        (Cι ^ 2 * (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ) * ‖u₁ - u₂‖ := by
    have hsub : covariantHessian ι φ u₁ - covariantHessian ι φ u₂ =
        (fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂) -
          ((fderiv ℝ φ u₁ u₁ - fderiv ℝ φ u₂ u₂) / μ) • pulledBackInner ι := by
      rw [covariantHessian_def, covariantHessian_def,
        (mem_constraintManifold_iff ι μ u₁).mp hu₁.1,
        (mem_constraintManifold_iff ι μ u₂).mp hu₂.1, sub_div, sub_smul]; abel
    have hpb : ‖pulledBackInner ι‖ ≤ Cι ^ 2 :=
      (norm_pulledBackInner_le ι).trans (pow_le_pow_left₀ (norm_nonneg ι) hι_norm 2)
    rw [hsub]
    calc ‖(fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂) -
            ((fderiv ℝ φ u₁ u₁ - fderiv ℝ φ u₂ u₂) / μ) • pulledBackInner ι‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ +
            (|fderiv ℝ φ u₁ u₁ - fderiv ℝ φ u₂ u₂| / μ) * ‖pulledBackInner ι‖ := by
          refine (norm_sub_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hμ]
      _ ≤ M₂ * ‖u₁ - u₂‖ ^ α +
            ((M₁ * R * ‖u₁ - u₂‖ ^ α + (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) * ‖u₁ - u₂‖) / μ) *
              Cι ^ 2 :=
          add_le_add (hHol₂ u₁ hu₁.2 u₂ hu₂.2)
            (mul_le_mul (div_le_div_of_nonneg_right hlin hμ.le) hpb (norm_nonneg _)
              (div_nonneg (add_nonneg (by positivity) (mul_nonneg (add_nonneg (norm_nonneg _)
                (mul_nonneg hM₁ (Real.rpow_nonneg hR.le _))) (norm_nonneg _))) hμ.le))
      _ = (M₂ + Cι ^ 2 * M₁ * R / μ) * ‖u₁ - u₂‖ ^ α +
            (Cι ^ 2 * (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ) * ‖u₁ - u₂‖ := by ring
  constructor
  · intro hle1
    have hpow : ‖u₁ - u₂‖ ≤ ‖u₁ - u₂‖ ^ α := by
      by_cases h0 : ‖u₁ - u₂‖ = 0
      · rw [h0, Real.zero_rpow hα.1.ne']
      · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hle1 hα.2)
    have hnn : 0 ≤ Cι ^ 2 * (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ :=
      div_nonneg (mul_nonneg (sq_nonneg _)
        (add_nonneg (norm_nonneg _) (mul_nonneg hM₁ (Real.rpow_nonneg hR.le _)))) hμ.le
    calc ‖covariantHessian ι φ u₁ - covariantHessian ι φ u₂‖
        ≤ (M₂ + Cι ^ 2 * M₁ * R / μ) * ‖u₁ - u₂‖ ^ α +
            (Cι ^ 2 * (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ) * ‖u₁ - u₂‖ ^ α :=
          hmain.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hnn))
      _ = holderHessConst φ Cι μ R α M₁ M₂ * ‖u₁ - u₂‖ ^ α := by
          rw [holderHessConst_def]; ring
  · intro hgt1
    have hpow : ‖u₁ - u₂‖ ^ α ≤ ‖u₁ - u₂‖ :=
      (Real.rpow_le_rpow_of_exponent_le hgt1.le hα.2).trans_eq (Real.rpow_one _)
    have hnn : 0 ≤ M₂ + Cι ^ 2 * M₁ * R / μ :=
      add_nonneg hM₂ (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hM₁) hR.le) hμ.le)
    calc ‖covariantHessian ι φ u₁ - covariantHessian ι φ u₂‖
        ≤ (M₂ + Cι ^ 2 * M₁ * R / μ) * ‖u₁ - u₂‖ +
            (Cι ^ 2 * (‖fderiv ℝ φ 0‖ + M₁ * R ^ α) / μ) * ‖u₁ - u₂‖ :=
          hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hpow hnn) le_rfl)
      _ = holderHessConst φ Cι μ R α M₁ M₂ * ‖u₁ - u₂‖ := by
          rw [holderHessConst_def]; ring

/-- Existential Hölder estimate for $D^2\phi$ on $S_\mu \cap B(0, R)$ under bounded-ball
$\alpha$-Hölder regularity of $\phi'$ and $\phi''$ ($\alpha \in (0, 1]$). -/
theorem exists_holder_bound_covariantHessian (ι : E →L[ℝ] H)
    {μ R α : ℝ} (hμ : 0 < μ) (hR : 0 ≤ R) (hα : α ∈ Set.Ioc 0 1)
    {φ : E → ℝ} (hHol : IsHolderGradHessBounded φ α) :
    ∃ C > 0, ∀ u₁ ∈ constraintManifold ι μ ∩ Metric.ball 0 R,
      ∀ u₂ ∈ constraintManifold ι μ ∩ Metric.ball 0 R,
        (‖u₁ - u₂‖ ≤ 1 → ‖covariantHessian ι φ u₁ - covariantHessian ι φ u₂‖ ≤
          C * ‖u₁ - u₂‖ ^ α) ∧
        (1 < ‖u₁ - u₂‖ → ‖covariantHessian ι φ u₁ - covariantHessian ι φ u₂‖ ≤
          C * ‖u₁ - u₂‖) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · refine ⟨1, zero_lt_one, fun u₁ hu₁ ↦ ?_⟩; simp [Metric.ball_zero] at hu₁
  · rw [isHolderGradHessBounded_def] at hHol
    have hOn := hHol R hR_pos
    rw [isHolderGradHessOn_def] at hOn
    obtain ⟨M, hM, hbound⟩ := hOn
    exact ⟨holderHessConst φ ‖ι‖ μ R α M M, holderHessConst_pos φ hμ hR_pos.le hM.le hM,
      fun u₁ hu₁ u₂ hu₂ ↦ norm_covariantHessian_sub_le le_rfl hμ hR_pos hα hM.le hM.le
        (fun x hx y hy ↦ (hbound x hx y hy).1) (fun x hx y hy ↦ (hbound x hx y hy).2) hu₁ hu₂⟩

/-- Perturbation-radius stability of negative definiteness for $D^2\phi$: if
$D^2\phi(u_0)[w, w] < -\beta \|w\|^2$ for all nonzero $w \in W$ at
$u_0 \in S_\mu \cap B(0, R - r)$ ($0 < r \le 1$), then
$D^2\phi(u)[w, w] < -(\beta - \varepsilon) \|w\|^2$ for all
$u \in B(u_0, \rho) \cap S_\mu$ and nonzero $w \in W$, with
$\rho = \mathrm{covariantHessianRadius}(\phi, C_\iota, \mu, R, \alpha, M_1, M_2, \varepsilon, r)$.
-/
theorem neg_def_covariantHessian_ball {ι : E →L[ℝ] H} {Cι μ R α M₁ M₂ β ε r : ℝ}
    (hι_norm : ‖ι‖ ≤ Cι) (hμ : 0 < μ) (hr_pos : 0 < r) (hr_le : r ≤ 1)
    (hα : α ∈ Set.Ioc 0 1) (hM₁ : 0 ≤ M₁) (hM₂ : 0 < M₂) (hε : 0 < ε)
    {φ : E → ℝ}
    (hHol₁ : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M₁ * ‖u₁ - u₂‖ ^ α)
    (hHol₂ : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M₂ * ‖u₁ - u₂‖ ^ α)
    {u₀ : E} (hu₀ : u₀ ∈ constraintManifold ι μ ∩ Metric.ball 0 (R - r))
    {W : Submodule ℝ E}
    (hW : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u₀ w w < -β * ‖w‖ ^ 2) :
    ∀ u ∈ Metric.ball u₀ (covariantHessianRadius φ Cι μ R α M₁ M₂ ε r) ∩
        constraintManifold ι μ,
      ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u w w < -(β - ε) * ‖w‖ ^ 2 := by
  intro u ⟨hu_ball, hu_mem⟩ w hw hw0
  have hdist : ‖u - u₀‖ < covariantHessianRadius φ Cι μ R α M₁ M₂ ε r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
  have hle_r : ‖u - u₀‖ ≤ r :=
    (hdist.trans_le (covariantHessianRadius_le φ Cι μ R α M₁ M₂ ε r)).le
  have hle1 : ‖u - u₀‖ ≤ 1 := hle_r.trans hr_le
  have hu₀_lt : ‖u₀‖ < R - r := by simpa [Metric.mem_ball, dist_zero_right] using hu₀.2
  have hR_pos : 0 < R := by linarith [norm_nonneg u₀]
  have hu₀_R : u₀ ∈ Metric.ball (0 : E) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hu_R : u ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [(norm_add_le (u - u₀) u₀).trans_eq' (by rw [sub_add_cancel])]
  have hC_pos : 0 < holderHessConst φ Cι μ R α M₁ M₂ :=
    holderHessConst_pos φ hμ hR_pos.le hM₁ hM₂
  have hhess : ‖covariantHessian ι φ u - covariantHessian ι φ u₀‖ ≤
      holderHessConst φ Cι μ R α M₁ M₂ * ‖u - u₀‖ ^ α :=
    (norm_covariantHessian_sub_le hι_norm hμ hR_pos hα hM₁ hM₂.le hHol₁ hHol₂
      ⟨hu_mem, hu_R⟩ ⟨hu₀.1, hu₀_R⟩).1 hle1
  have hpow_le : holderHessConst φ Cι μ R α M₁ M₂ * ‖u - u₀‖ ^ α ≤ ε := by
    have hlt_rpow :
        ‖u - u₀‖ < (ε / holderHessConst φ Cι μ R α M₁ M₂) ^ (1 / α) := by
      rw [covariantHessianRadius_def] at hdist; exact hdist.trans_le (min_le_right _ _)
    have hpow : ‖u - u₀‖ ^ α ≤ ε / holderHessConst φ Cι μ R α M₁ M₂ := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hlt_rpow.le hα.1.le
      rwa [← Real.rpow_mul (div_nonneg hε.le hC_pos.le),
        one_div_mul_cancel hα.1.ne', Real.rpow_one] at h1
    calc holderHessConst φ Cι μ R α M₁ M₂ * ‖u - u₀‖ ^ α
        ≤ holderHessConst φ Cι μ R α M₁ M₂ * (ε / holderHessConst φ Cι μ R α M₁ M₂) :=
          mul_le_mul_of_nonneg_left hpow hC_pos.le
      _ = ε := by field_simp [hC_pos.ne']
  have hdiff_val : covariantHessian ι φ u w w - covariantHessian ι φ u₀ w w ≤
      ε * ‖w‖ ^ 2 := by
    rw [show covariantHessian ι φ u w w - covariantHessian ι φ u₀ w w =
        (covariantHessian ι φ u - covariantHessian ι φ u₀) w w by simp]
    calc (covariantHessian ι φ u - covariantHessian ι φ u₀) w w
        ≤ ‖(covariantHessian ι φ u - covariantHessian ι φ u₀) w w‖ := le_abs_self _
      _ ≤ ‖covariantHessian ι φ u - covariantHessian ι φ u₀‖ * ‖w‖ ^ 2 := by
          have h1 := ((covariantHessian ι φ u - covariantHessian ι φ u₀) w).le_opNorm w
          have h2 := (covariantHessian ι φ u - covariantHessian ι φ u₀).le_opNorm w
          nlinarith [norm_nonneg w]
      _ ≤ ε * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (hhess.trans hpow_le) (sq_nonneg _)
  linarith [hW w hw hw0]

end HolderHessianBounds

/-! ### Maximal travel time and velocity/displacement bounds -/

section TravelTimeScalar

/-- Maximal geodesic travel time
$T_{\max}(C_\iota, V, \theta, R, \mu, \delta_0, \delta) =
\min\bigl(\frac{2 \theta \mu}{C_\iota^2 V^2 R},\; \frac{\delta - \delta_0}{\theta + V}\bigr)$
guaranteeing that geodesics starting in $B(u_0, \delta_0)$ with $u_0 \in B(0, R)$ and $\|v\| \le V$
remain in $B(u_0, \delta)$. -/
@[expose] noncomputable def maxTravelTime (Cι V θ R μ δ₀ δ : ℝ) : ℝ :=
  min (2 * θ * μ / (Cι ^ 2 * V ^ 2 * R)) ((δ - δ₀) / (θ + V))

/-- Definitional equality expanding `PaperLib.ConstrainedVariational.maxTravelTime`. -/
theorem maxTravelTime_def (Cι V θ R μ δ₀ δ : ℝ) :
    maxTravelTime Cι V θ R μ δ₀ δ =
      min (2 * θ * μ / (Cι ^ 2 * V ^ 2 * R)) ((δ - δ₀) / (θ + V)) := rfl

/-- Positivity of `PaperLib.ConstrainedVariational.maxTravelTime`. -/
theorem maxTravelTime_pos {Cι V θ R μ δ₀ δ : ℝ}
    (hCι : 0 < Cι) (hV : 0 < V) (hθ : 0 < θ) (hR : 0 < R) (hμ : 0 < μ) (hδ : δ₀ < δ) :
    0 < maxTravelTime Cι V θ R μ δ₀ δ :=
  lt_min (div_pos (by positivity) (by positivity)) (div_pos (by linarith) (by linarith))

/-- Upper bound `maxTravelTime Cι V θ R μ δ₀ δ ≤ 2 * θ * μ / (Cι ^ 2 * V ^ 2 * R)`. -/
theorem maxTravelTime_le_mul_div (Cι V θ R μ δ₀ δ : ℝ) :
    maxTravelTime Cι V θ R μ δ₀ δ ≤ 2 * θ * μ / (Cι ^ 2 * V ^ 2 * R) :=
  min_le_left _ _

/-- Upper bound `maxTravelTime Cι V θ R μ δ₀ δ ≤ (δ - δ₀) / (θ + V)`. -/
theorem maxTravelTime_le_sub_div (Cι V θ R μ δ₀ δ : ℝ) :
    maxTravelTime Cι V θ R μ δ₀ δ ≤ (δ - δ₀) / (θ + V) :=
  min_le_right _ _

end TravelTimeScalar

section TravelTimeBounds

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private lemma one_sub_cos_le_sq_div_two (x : ℝ) :
    |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  have h1 : Real.cos x - 1 = -(2 * Real.sin (x / 2) ^ 2) := by
    have := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    have hx : 2 * (x / 2) = x := by ring
    rw [hx] at this
    linarith
  rw [h1, abs_neg, abs_of_nonneg (by positivity)]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

private lemma norm_cos_sub_one_smul_le_of_sq (ι : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    (t : ℝ) (u v : E) :
    ‖(Real.cos (‖ι v‖ / Real.sqrt μ * t) - 1) • u‖ ≤ (‖ι v‖ ^ 2 * ‖u‖ / (2 * μ)) * t ^ 2 := by
  set ω : ℝ := ‖ι v‖ / Real.sqrt μ
  have hω_sq : ω ^ 2 = ‖ι v‖ ^ 2 / μ := by simp only [ω, div_pow, Real.sq_sqrt hμ.le]
  rw [norm_smul, Real.norm_eq_abs]
  calc |Real.cos (ω * t) - 1| * ‖u‖
      ≤ ((ω * t) ^ 2 / 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (one_sub_cos_le_sq_div_two _) (norm_nonneg _)
    _ = (ω ^ 2 * ‖u‖ / 2) * t ^ 2 := by ring
    _ = (‖ι v‖ ^ 2 * ‖u‖ / (2 * μ)) * t ^ 2 := by rw [hω_sq]; ring

private lemma norm_cos_sub_one_smul_le {ι : E →L[ℝ] H}
    {Cι V θ μ R t : ℝ} (hι_norm : ‖ι‖ ≤ Cι) (hμ : 0 < μ)
    {u v : E} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ V) (ht₀ : 0 ≤ t)
    (ht : Cι ^ 2 * V ^ 2 * R * t ≤ 2 * θ * μ) :
    ‖(Real.cos (‖ι v‖ / Real.sqrt μ * t) - 1) • u‖ ≤ θ * t := by
  have hCι : 0 ≤ Cι := (norm_nonneg ι).trans hι_norm
  have hιv : ‖ι v‖ ≤ Cι * V :=
    (ι.le_opNorm v).trans (mul_le_mul hι_norm hv (norm_nonneg v) hCι)
  have hιv_sq : ‖ι v‖ ^ 2 ≤ Cι ^ 2 * V ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg (ι v)) hιv 2
  have hbound := norm_cos_sub_one_smul_le_of_sq ι hμ t u v
  calc ‖(Real.cos (‖ι v‖ / Real.sqrt μ * t) - 1) • u‖
      ≤ (‖ι v‖ ^ 2 * ‖u‖ / (2 * μ)) * t ^ 2 := hbound
    _ ≤ (Cι ^ 2 * V ^ 2 * R / (2 * μ)) * t ^ 2 := by
        gcongr
    _ = (Cι ^ 2 * V ^ 2 * R * t) / (2 * μ) * t := by ring
    _ ≤ (2 * θ * μ) / (2 * μ) * t := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht (by positivity)) ht₀
    _ = θ * t := by field_simp [hμ.ne']

private lemma norm_mul_sinc_smul_le (ω : ℝ) {V t : ℝ} (ht₀ : 0 ≤ t) {v : E} (hv : ‖v‖ ≤ V) :
    ‖(t * Real.sinc (ω * t)) • v‖ ≤ V * t := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht₀]
  calc t * |Real.sinc (ω * t)| * ‖v‖
      ≤ t * 1 * V := by gcongr; exact Real.abs_sinc_le_one _
    _ = V * t := by ring

/-- Strong maximal travel-time ball containment: for $\|\iota\| \le C_\iota$,
$u_0 \in B(0, R)$, $u \in B(u_0, \delta_0)$, $\|v\| \le V$, and
$0 \le t \le T_{\max}(C_\iota, V, \theta, R, \mu, \delta_0, \delta)$, we have
$\sigma(t, u, v) \in B(u_0, \delta)$. -/
theorem geodesic_mem_ball_of_le_maxTravelTime {ι : E →L[ℝ] H}
    {Cι V θ μ R δ₀ δ t : ℝ} (hι_norm : ‖ι‖ ≤ Cι) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hθV : 0 < θ + V)
    {u₀ u v : E} (hu₀ : u₀ ∈ Metric.ball 0 R) (hu : u ∈ Metric.ball u₀ δ₀)
    (hv_norm : ‖v‖ ≤ V) (ht₀ : 0 ≤ t) (ht : t ≤ maxTravelTime Cι V θ R μ δ₀ δ) :
    geodesic ι μ t u v ∈ Metric.ball u₀ δ := by
  have hu₀_lt : ‖u₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu₀
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg u₀) hu₀_lt
  have hu_lt : ‖u - u₀‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  set ω : ℝ := ‖ι v‖ / Real.sqrt μ
  have ht_mu : t ≤ 2 * θ * μ / (Cι ^ 2 * V ^ 2 * R) :=
    ht.trans (maxTravelTime_le_mul_div Cι V θ R μ δ₀ δ)
  have hden_nn : 0 ≤ Cι ^ 2 * V ^ 2 * R :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR.le
  have hmul_le : Cι ^ 2 * V ^ 2 * R * t ≤ 2 * θ * μ := by
    rcases hden_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact mul_nonneg (mul_nonneg (by norm_num) hθ) hμ.le
    · exact (le_div_iff₀' hpos).mp ht_mu
  have ht_δ : t ≤ (δ - δ₀) / (θ + V) :=
    ht.trans (maxTravelTime_le_sub_div Cι V θ R μ δ₀ δ)
  have hδ_le : (θ + V) * t ≤ δ - δ₀ := (le_div_iff₀' hθV).mp ht_δ
  have hsplit : geodesic ι μ t u v - u₀ =
      Real.cos (ω * t) • (u - u₀) + (Real.cos (ω * t) - 1) • u₀ +
        (t * Real.sinc (ω * t)) • v := by
    rw [geodesic_def, smul_sub, sub_smul, one_smul]; abel
  have hterm1 : ‖Real.cos (ω * t) • (u - u₀)‖ < δ₀ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Real.cos (ω * t)| * ‖u - u₀‖ ≤ 1 * ‖u - u₀‖ :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
      _ < δ₀ := by simpa only [one_mul] using hu_lt
  have hterm2 : ‖(Real.cos (ω * t) - 1) • u₀‖ ≤ θ * t :=
    norm_cos_sub_one_smul_le hι_norm hμ hu₀_lt.le hv_norm ht₀ hmul_le
  have hterm3 : ‖(t * Real.sinc (ω * t)) • v‖ ≤ V * t :=
    norm_mul_sinc_smul_le ω ht₀ hv_norm
  rw [Metric.mem_ball, dist_eq_norm, hsplit]
  have htri : ‖Real.cos (ω * t) • (u - u₀) + (Real.cos (ω * t) - 1) • u₀ +
      (t * Real.sinc (ω * t)) • v‖ ≤ ‖Real.cos (ω * t) • (u - u₀)‖ +
      ‖(Real.cos (ω * t) - 1) • u₀‖ + ‖(t * Real.sinc (ω * t)) • v‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Strict maximal travel-time ball containment: for $\|\iota\| \le C_\iota$,
$u_0 \in B(0, R)$, $u \in B(u_0, \delta_0)$, $\|v\| \le V$, and
$0 \le t < T_{\max}(C_\iota, V, \theta, R, \mu, \delta_0, \delta)$, we have
$\sigma(t, u, v) \in B(u_0, \delta)$. -/
theorem geodesic_mem_ball_of_lt_maxTravelTime {ι : E →L[ℝ] H}
    {Cι V θ μ R δ₀ δ t : ℝ} (hι_norm : ‖ι‖ ≤ Cι) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hθV : 0 < θ + V)
    {u₀ u v : E} (hu₀ : u₀ ∈ Metric.ball 0 R) (hu : u ∈ Metric.ball u₀ δ₀)
    (hv_norm : ‖v‖ ≤ V) (ht₀ : 0 ≤ t) (ht : t < maxTravelTime Cι V θ R μ δ₀ δ) :
    geodesic ι μ t u v ∈ Metric.ball u₀ δ :=
  geodesic_mem_ball_of_le_maxTravelTime hι_norm hμ hθ hθV hu₀ hu hv_norm ht₀ ht.le

/-- Unconditional quadratic-plus-linear geodesic displacement bound: for $\mu > 0$ and $t \ge 0$,
$\|\exp_u(t v) - u\| \le \frac{\|\iota v\|_H^2 \|u\|}{2\mu} t^2 + \|v\| t$. -/
theorem norm_expMap_sub_le {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {t : ℝ} (ht₀ : 0 ≤ t) (u v : E) :
    ‖expMap ι μ u (t • v) - u‖ ≤ (‖ι v‖ ^ 2 * ‖u‖ / (2 * μ)) * t ^ 2 + ‖v‖ * t := by
  rw [expMap_homog, geodesic_def, show Real.cos (‖ι v‖ / Real.sqrt μ * t) • u +
      (t * Real.sinc (‖ι v‖ / Real.sqrt μ * t)) • v - u =
      (Real.cos (‖ι v‖ / Real.sqrt μ * t) - 1) • u +
      (t * Real.sinc (‖ι v‖ / Real.sqrt μ * t)) • v by rw [sub_smul, one_smul]; abel]
  have hterm1 := norm_cos_sub_one_smul_le_of_sq ι hμ t u v
  have hterm2 := norm_mul_sinc_smul_le (‖ι v‖ / Real.sqrt μ) ht₀ (le_rfl : ‖v‖ ≤ ‖v‖)
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Linearized geodesic displacement bound: for $\|\iota\| \le C_\iota$, $\|u\| \le R$,
$\|v\| \le V$, and $C_\iota^2 V^2 R t \le 2 \theta \mu$ ($t \ge 0$), we have
$\|\exp_u(t v) - u\| \le (\theta + V) t$. -/
theorem norm_expMap_sub_le_mul {ι : E →L[ℝ] H} {Cι V θ μ R t : ℝ}
    (hι_norm : ‖ι‖ ≤ Cι) (hμ : 0 < μ)
    {u v : E} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ V)
    (ht₀ : 0 ≤ t) (ht : Cι ^ 2 * V ^ 2 * R * t ≤ 2 * θ * μ) :
    ‖expMap ι μ u (t • v) - u‖ ≤ (θ + V) * t := by
  rw [expMap_homog, geodesic_def, show Real.cos (‖ι v‖ / Real.sqrt μ * t) • u +
      (t * Real.sinc (‖ι v‖ / Real.sqrt μ * t)) • v - u =
      (Real.cos (‖ι v‖ / Real.sqrt μ * t) - 1) • u +
      (t * Real.sinc (‖ι v‖ / Real.sqrt μ * t)) • v by rw [sub_smul, one_smul]; abel]
  have hterm1 := norm_cos_sub_one_smul_le hι_norm hμ hu hv ht₀ ht
  have hterm2 := norm_mul_sinc_smul_le (‖ι v‖ / Real.sqrt μ) ht₀ hv
  exact (norm_add_le _ _).trans (by linarith)

end TravelTimeBounds

section GeodesicDerivDeviation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Velocity deviation bound along geodesics: if $\|\sigma(s, u, w)\| \le R$ for all
$s \in [0, \tau]$ ($\tau \ge 0$), then
$\|\sigma'(\tau, u, w) - w\| \le \frac{\|\iota w\|_H^2 R}{\mu} \tau$. -/
theorem norm_geodesicDeriv_sub_le {ι : E →L[ℝ] H}
    {μ R τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) {u w : E}
    (hbound : ∀ s ∈ Set.Icc 0 τ, ‖geodesic ι μ s u w‖ ≤ R) :
    ‖geodesicDeriv ι μ τ u w - w‖ ≤ (‖ι w‖ ^ 2 * R / μ) * τ := by
  have hderiv : ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun t : ℝ ↦ geodesicDeriv ι μ t u w)
        (-(‖ι w‖ ^ 2 / μ) • geodesic ι μ s u w) (Set.Icc 0 τ) s :=
    fun s _ ↦ (hasDerivAt_geodesicDeriv_eq_neg_div_mu hμ s u w).hasDerivWithinAt
  have hnorm_bound : ∀ s ∈ Set.Icc 0 τ,
      ‖-(‖ι w‖ ^ 2 / μ) • geodesic ι μ s u w‖ ≤ ‖ι w‖ ^ 2 * R / μ := fun s hs ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc (‖ι w‖ ^ 2 / μ) * ‖geodesic ι μ s u w‖ ≤ (‖ι w‖ ^ 2 / μ) * R := by
          gcongr; exact hbound s hs
      _ = ‖ι w‖ ^ 2 * R / μ := by ring
  have hmvt := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hnorm_bound (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
  rw [geodesicDeriv_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at hmvt
  exact hmvt

end GeodesicDerivDeviation

end PaperLib.ConstrainedVariational
