/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SubLaplacian.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Generalized Picone Identity and Horizontal Constancy

This module develops the generalized $p$-Picone identity, horizontal constancy criteria, and the
flagship Euclidean, Grushin, and Heisenberg horizontal vector field models for $p$-sub-Laplacians
($1 < p < \infty$):

* `SubLaplacian.pLaplaceSignedPow`: the signed power nonlinearity
  $t \mapsto \lvert t \rvert^{p-2} t$ and its calculus rules (`hasDerivAt_rpow_abs`,
  `hasDerivAt_pLaplaceSignedPow`).
* `SubLaplacian.gradPiconeL`: pointwise Euclidean-gradient Picone form
  $L_p(u, \nabla_X u; v, \nabla_X v) \ge 0$, derived algebraically from the strict convexity of
  $\xi \mapsto \frac{1}{p}\lvert\xi\rvert^p$ (`TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le`),
  with exact equality characterization $\nabla_X u = \frac{u}{v} \nabla_X v$.
* `SubLaplacian.piconeL`, `SubLaplacian.piconeR`: manifold Picone forms
  $L_p(u, v) = R_p(u, v) \ge 0$ (`piconeL_eq_piconeR`, `piconeL_nonneg`,
  `piconeL_eq_zero_iff_horizGradAt_div`, `piconeL_neg_self`).
* `SubLaplacian.SupportsHorizConstancy`,
  `SubLaplacian.SupportsC2HorizConstancy`, and
  `SubLaplacian.piconeL_ae_eq_zero_iff_exists_smul`: global proportionality
  $u = c v$ on connected open domains from $L_p(u, v) = 0$ almost everywhere.
* `SubLaplacian.euclideanFields`, `SubLaplacian.grushinFields`,
  `SubLaplacian.heisenbergLeftFields`, `SubLaplacian.heisenbergRightFields`:
  smoothness, zero Riemannian divergence, formal adjoint identity $X_k^* = -X_k$, Heisenberg
  commutator relations, and unconditional horizontal constancy on connected open sets.

## Main declarations

* `SubLaplacian.pLaplaceSignedPow`, `SubLaplacian.hasDerivAt_rpow_abs`,
  `SubLaplacian.hasDerivAt_pLaplaceSignedPow`.
* `SubLaplacian.gradPiconeL`, `SubLaplacian.gradPiconeL_nonneg`,
  `SubLaplacian.gradPiconeL_eq_zero_iff`, `SubLaplacian.gradPiconeL_neg_self`,
  `SubLaplacian.gradPiconeL_two`.
* `SubLaplacian.piconeL`, `SubLaplacian.piconeR`,
  `SubLaplacian.piconeL_eq_piconeR`, `SubLaplacian.piconeL_nonneg`,
  `SubLaplacian.piconeL_eq_zero_iff`,
  `SubLaplacian.piconeL_eq_zero_iff_horizGradAt_div`,
  `SubLaplacian.piconeL_neg_self`, `SubLaplacian.piconeL_two`.
* `SubLaplacian.SupportsHorizConstancy`, `SubLaplacian.SupportsC2HorizConstancy`,
  `SubLaplacian.piconeL_ae_eq_zero_iff_exists_smul`,
  `SubLaplacian.exists_pos_smul_of_piconeL_ae_eq_zero`.
* `SubLaplacian.euclideanFields`, `SubLaplacian.grushinFields`,
  `SubLaplacian.heisenbergLeftFields`, `SubLaplacian.heisenbergRightFields` and
  their smoothness, divergence, adjoint, commutator, and horizontal constancy theorems.
-/

noncomputable section
public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace SubLaplacian

/-! ### 1. Signed Power Nonlinearity and Derivatives -/

section SignedPower

/-- The scalar signed $p$-Laplace power nonlinearity $t \mapsto \lvert t \rvert^{p - 2} t$. -/
def pLaplaceSignedPow (p t : ℝ) : ℝ := |t| ^ (p - 2) * t

/-- Definitional unfolding of `SubLaplacian.pLaplaceSignedPow`. -/
theorem pLaplaceSignedPow_def (p t : ℝ) : pLaplaceSignedPow p t = |t| ^ (p - 2) * t := by
  rw [pLaplaceSignedPow]

/-- At `0`, the signed power vanishes for every exponent. -/
@[simp, grind =] theorem pLaplaceSignedPow_zero (p : ℝ) : pLaplaceSignedPow p 0 = 0 := by
  simp [pLaplaceSignedPow_def]

/-- The signed power is odd in its scalar argument. -/
@[simp, grind =] theorem pLaplaceSignedPow_neg (p t : ℝ) :
    pLaplaceSignedPow p (-t) = -pLaplaceSignedPow p t := by simp [pLaplaceSignedPow_def]

/-- For `p = 2`, the signed power is the identity. -/
@[simp, grind =] theorem pLaplaceSignedPow_two (t : ℝ) : pLaplaceSignedPow 2 t = t := by
  simp [pLaplaceSignedPow_def]

/-- On positive arguments, `pLaplaceSignedPow p t = t ^ (p - 1)`. -/
theorem pLaplaceSignedPow_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) :
    pLaplaceSignedPow p t = t ^ (p - 1) := by
  rw [pLaplaceSignedPow_def, abs_of_pos ht, ← Real.rpow_add_one ht.ne']; congr 1; ring

/-- On negative arguments, `pLaplaceSignedPow p t = -((-t) ^ (p - 1))`. -/
theorem pLaplaceSignedPow_of_neg (p : ℝ) {t : ℝ} (ht : t < 0) :
    pLaplaceSignedPow p t = -((-t) ^ (p - 1)) := by
  have hpos : 0 < -t := neg_pos.mpr ht
  rw [pLaplaceSignedPow_def, abs_of_neg ht]
  calc (-t) ^ (p - 2) * t = -((-t) ^ (p - 2) * (-t)) := by ring
  _ = -((-t) ^ (p - 1)) := by rw [← Real.rpow_add_one hpos.ne']; congr 2; ring

/-- The signed power vanishes if and only if its argument vanishes. -/
@[simp, grind =] theorem pLaplaceSignedPow_eq_zero_iff (p t : ℝ) :
    pLaplaceSignedPow p t = 0 ↔ t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    rw [pLaplaceSignedPow_def, mul_eq_zero] at h
    exact h.resolve_left (Real.rpow_pos_of_pos (abs_pos.mpr ht) (p - 2)).ne'

/-- Pairing the signed power with `t` yields `|t| ^ p` when `0 < p`. -/
theorem pLaplaceSignedPow_mul_self {p : ℝ} (hp : 0 < p) (t : ℝ) :
    pLaplaceSignedPow p t * t = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hp.ne']
  · rw [pLaplaceSignedPow_def, mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast |t| 2,
      ← Real.rpow_add (abs_pos.mpr ht)]; congr 1; norm_num

/-- The signed power is multiplicative. -/
theorem pLaplaceSignedPow_mul (p a b : ℝ) :
    pLaplaceSignedPow p (a * b) = pLaplaceSignedPow p a * pLaplaceSignedPow p b := by
  rw [pLaplaceSignedPow_def, pLaplaceSignedPow_def, pLaplaceSignedPow_def, abs_mul,
    Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]; ring

/-- The signed power respects division, including the zero-denominator convention. -/
theorem pLaplaceSignedPow_div (p u v : ℝ) :
    pLaplaceSignedPow p (u / v) = pLaplaceSignedPow p u / pLaplaceSignedPow p v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [pLaplaceSignedPow_def, pLaplaceSignedPow_def, pLaplaceSignedPow_def, abs_div,
      Real.div_rpow (abs_nonneg u) (abs_nonneg v)]; ring

/-- `TauCeti.PDE.pLaplaceVec` is homogeneous with scalar factor `pLaplaceSignedPow`. -/
theorem pLaplaceVec_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p t : ℝ) (w : F) :
    TauCeti.PDE.pLaplaceVec p (t • w) =
      pLaplaceSignedPow p t • TauCeti.PDE.pLaplaceVec p w := by
  rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.pLaplaceVec_def, pLaplaceSignedPow_def,
    norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg t) (norm_nonneg w), smul_smul,
    smul_smul]
  congr 1; ring

/-- For `1 < p`, the signed power `pLaplaceSignedPow p` is continuous on `ℝ`. -/
theorem continuous_pLaplaceSignedPow {p : ℝ} (hp : 1 < p) : Continuous (pLaplaceSignedPow p) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases eq_or_ne t 0 with rfl | ht
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hnorm : (fun s : ℝ ↦ ‖pLaplaceSignedPow p s - pLaplaceSignedPow p 0‖) =
        fun s : ℝ ↦ |s| ^ (p - 1) := by
      ext s; rw [pLaplaceSignedPow_zero, sub_zero, Real.norm_eq_abs]
      rcases eq_or_ne s 0 with rfl | hs
      · simp [(sub_pos.mpr hp).ne']
      · rw [pLaplaceSignedPow_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
          ← Real.rpow_add_one (abs_pos.mpr hs).ne']; congr 1; ring
    rw [hnorm]
    have htend : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    simpa [(sub_pos.mpr hp).ne'] using htend.tendsto
  · exact (continuousAt_id.abs.rpow_const (Or.inl (abs_pos.mpr ht).ne')).mul continuousAt_id

/-- For `1 < p`, $s \mapsto \lvert s \rvert^p$ is differentiable everywhere on `ℝ` with derivative
$p \lvert t \rvert^{p - 2} t$. -/
theorem hasDerivAt_rpow_abs {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * pLaplaceSignedPow p t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun r : ℝ ↦ |r| ^ p) =ᶠ[𝓝 t] fun r : ℝ ↦ (-r) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun r hr ↦ by dsimp only; rw [abs_of_neg hr]
    have hd := (Real.hasDerivAt_rpow_const (x := -t) (p := p)
      (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_; rw [pLaplaceSignedPow_of_neg p ht]; ring
  · rw [pLaplaceSignedPow_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun s : ℝ ↦ ‖s⁻¹ • (|0 + s| ^ p - |0| ^ p)‖) =ᶠ[𝓝[≠] 0]
        fun s : ℝ ↦ |s| ^ (p - 1) := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≠ 0) ↦ ?_
      dsimp only
      rw [zero_add, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
        ← Real.rpow_neg_one |s|, ← Real.rpow_add (abs_pos.mpr hs), neg_add_eq_sub]
    have htend : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    simpa [(sub_pos.mpr hp).ne'] using
      (htend.tendsto.mono_left nhdsWithin_le_nhds).congr' hnorm.symm
  · have hev : (fun r : ℝ ↦ |r| ^ p) =ᶠ[𝓝 t] fun r : ℝ ↦ r ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr ↦ by dsimp only; rw [abs_of_pos hr]
    have hd := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_; rw [pLaplaceSignedPow_of_pos p ht]

/-- Away from `0`, `pLaplaceSignedPow p` is differentiable with derivative
`(p - 1) * |t| ^ (p - 2)`. -/
theorem hasDerivAt_pLaplaceSignedPow {p t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (pLaplaceSignedPow p) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases ht.lt_or_gt with ht | ht
  · have hev : pLaplaceSignedPow p =ᶠ[𝓝 t] fun s : ℝ ↦ -((-s) ^ (p - 1)) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ pLaplaceSignedPow_of_neg p hs
    have hd := ((Real.hasDerivAt_rpow_const (x := -t) (p := p - 1)
      (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_; rw [abs_of_neg ht]; ring_nf
  · have hev : pLaplaceSignedPow p =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (p - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ pLaplaceSignedPow_of_pos p hs
    have hd := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl ht.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_; rw [abs_of_pos ht]; ring_nf

end SignedPower

/-! ### 2. Pointwise Euclidean-Gradient Picone Form -/

section GradPicone

/-- The pointwise Euclidean-gradient $p$-Picone expression
$\lVert du \rVert^p - p\,\frac{\lvert u \rvert^{p-2} u}{\lvert v \rvert^{p-2} v}
\langle J_p(dv), du \rangle + (p - 1)\frac{\lvert u \rvert^p}{\lvert v \rvert^p}
\lVert dv \rVert^p$. -/
def gradPiconeL {N : ℕ} (p u : ℝ) (du : EuclideanSpace ℝ (Fin N)) (v : ℝ)
    (dv : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖du‖ ^ p - p * (pLaplaceSignedPow p u / pLaplaceSignedPow p v) *
    ⟪TauCeti.PDE.pLaplaceVec p dv, du⟫_ℝ + (p - 1) * (|u| ^ p / |v| ^ p) * ‖dv‖ ^ p

/-- Definitional unfolding of `SubLaplacian.gradPiconeL`. -/
theorem gradPiconeL_def {N : ℕ} (p u : ℝ) (du : EuclideanSpace ℝ (Fin N)) (v : ℝ)
    (dv : EuclideanSpace ℝ (Fin N)) :
    gradPiconeL p u du v dv = ‖du‖ ^ p - p * (pLaplaceSignedPow p u / pLaplaceSignedPow p v) *
      ⟪TauCeti.PDE.pLaplaceVec p dv, du⟫_ℝ + (p - 1) * (|u| ^ p / |v| ^ p) * ‖dv‖ ^ p := by
  rw [gradPiconeL]

/-- When `u = 0`, `du = 0`, and `0 < p`, `gradPiconeL` vanishes. -/
@[simp, grind =] theorem gradPiconeL_zero_left {N : ℕ} {p : ℝ} (hp : 0 < p) (v : ℝ)
    (dv : EuclideanSpace ℝ (Fin N)) : gradPiconeL p 0 0 v dv = 0 := by
  simp [gradPiconeL_def, Real.zero_rpow hp.ne']

/-- Subgradient identity expressing `gradPiconeL` in terms of the convexity gap of
$\xi \mapsto \frac{1}{p}\lVert \xi \rVert^p$ at $\xi = \frac{u}{v} dv$ and $\eta = du$. -/
theorem gradPiconeL_eq_subgrad {N : ℕ} {p : ℝ} (hp : 1 < p) (u : ℝ)
    (du : EuclideanSpace ℝ (Fin N)) {v : ℝ} (_hv : v ≠ 0) (dv : EuclideanSpace ℝ (Fin N)) :
    gradPiconeL p u du v dv = p * (‖du‖ ^ p / p - ‖(u / v) • dv‖ ^ p / p -
      ⟪TauCeti.PDE.pLaplaceVec p ((u / v) • dv), du - (u / v) • dv⟫_ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnorm : ‖(u / v) • dv‖ ^ p = (|u| ^ p / |v| ^ p) * ‖dv‖ ^ p := by
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg (u / v)) (norm_nonneg dv),
      abs_div, Real.div_rpow (abs_nonneg u) (abs_nonneg v)]
  have hinner :
      ⟪TauCeti.PDE.pLaplaceVec p ((u / v) • dv), du - (u / v) • dv⟫_ℝ =
        (pLaplaceSignedPow p u / pLaplaceSignedPow p v) * ⟪TauCeti.PDE.pLaplaceVec p dv, du⟫_ℝ -
          (|u| ^ p / |v| ^ p) * ‖dv‖ ^ p := by
    rw [inner_sub_right, TauCeti.PDE.inner_pLaplaceVec_self hp, hnorm, pLaplaceVec_smul,
      real_inner_smul_left, pLaplaceSignedPow_div]
  rw [gradPiconeL_def, hnorm, hinner]; have hpne : p ≠ 0 := hp0.ne'; field_simp [hpne]; ring

/-- Nonnegativity of `gradPiconeL` when `1 < p` and `v ≠ 0`. -/
theorem gradPiconeL_nonneg {N : ℕ} {p : ℝ} (hp : 1 < p) (u : ℝ)
    (du : EuclideanSpace ℝ (Fin N)) {v : ℝ} (hv : v ≠ 0) (dv : EuclideanSpace ℝ (Fin N)) :
    0 ≤ gradPiconeL p u du v dv := by
  rw [gradPiconeL_eq_subgrad hp u du hv dv]
  have hsub := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le hp ((u / v) • dv) du
  exact mul_nonneg (zero_lt_one.trans hp).le (by linarith)

/-- Pointwise equality characterization for `gradPiconeL` when `1 < p` and `v ≠ 0`. -/
theorem gradPiconeL_eq_zero_iff {N : ℕ} {p : ℝ} (hp : 1 < p) {u : ℝ}
    {du : EuclideanSpace ℝ (Fin N)} {v : ℝ} (hv : v ≠ 0) {dv : EuclideanSpace ℝ (Fin N)} :
    gradPiconeL p u du v dv = 0 ↔ du = (u / v) • dv := by
  rw [gradPiconeL_eq_subgrad hp u du hv dv, mul_eq_zero, or_iff_right (zero_lt_one.trans hp).ne']
  have heq := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_eq_iff hp (ξ := (u / v) • dv) (η := du)
  constructor
  · intro h
    have h1 : ‖(u / v) • dv‖ ^ p / p +
        ⟪TauCeti.PDE.pLaplaceVec p ((u / v) • dv), du - (u / v) • dv⟫_ℝ = ‖du‖ ^ p / p := by
      linarith
    exact (heq.mp h1).symm
  · intro h; have h1 := heq.mpr h.symm; linarith

/-- `gradPiconeL` vanishes identically when `(u, du) = (c * v, c • dv)`. -/
theorem gradPiconeL_eq_zero_of_smul {N : ℕ} {p : ℝ} (hp : 1 < p) (c : ℝ)
    {v : ℝ} (hv : v ≠ 0) (dv : EuclideanSpace ℝ (Fin N)) :
    gradPiconeL p (c * v) (c • dv) v dv = 0 := by
  rw [gradPiconeL_eq_zero_iff hp hv, mul_div_cancel_right₀ c hv]

/-- Negative proportionality witness: `gradPiconeL` vanishes for `(-v, -dv)`. -/
theorem gradPiconeL_neg_self {N : ℕ} {p : ℝ} (hp : 1 < p) {v : ℝ} (hv : v ≠ 0)
    (dv : EuclideanSpace ℝ (Fin N)) : gradPiconeL p (-v) (-dv) v dv = 0 := by
  simpa using gradPiconeL_eq_zero_of_smul hp (-1) hv dv

/-- For `p = 2` and `v ≠ 0`, `gradPiconeL` is the squared norm `‖du - (u / v) • dv‖ ^ 2`. -/
theorem gradPiconeL_two {N : ℕ} (u : ℝ) (du : EuclideanSpace ℝ (Fin N))
    {v : ℝ} (hv : v ≠ 0) (dv : EuclideanSpace ℝ (Fin N)) :
    gradPiconeL 2 u du v dv = ‖du - (u / v) • dv‖ ^ 2 := by
  rw [gradPiconeL_def]
  simp only [pLaplaceSignedPow_two, TauCeti.PDE.pLaplaceVec_two, Real.rpow_two, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    real_inner_comm dv du]
  field_simp [hv]; ring

end GradPicone

/-! ### 3. Manifold Picone Identity and Pointwise Characterization -/

section ManifoldPicone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Left-hand $p$-Picone form $L_p(u, v)(x)$ on a manifold $M$ for a family of vector fields $X$. -/
def piconeL {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ) (u v : M → ℝ) (x : M) : ℝ :=
  gradPiconeL p (u x) (horizGradAt I X u x) (v x) (horizGradAt I X v x)

/-- Definitional unfolding of `SubLaplacian.piconeL`. -/
theorem piconeL_def {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x)
    (p : ℝ) (u v : M → ℝ) (x : M) :
    piconeL I X p u v x =
      gradPiconeL p (u x) (horizGradAt I X u x) (v x) (horizGradAt I X v x) := by
  rw [piconeL]

variable (I) in
/-- Right-hand divergence-form $p$-Picone expression
$R_p(u, v)(x) = \lvert\nabla_X u(x)\rvert^p - \langle J_p(\nabla_X v(x)),
\nabla_X(\lvert u \rvert^p / (\lvert v \rvert^{p-2} v))(x)\rangle$. -/
def piconeR {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ) (u v : M → ℝ) (x : M) : ℝ :=
  ‖horizGradAt I X u x‖ ^ p - ⟪TauCeti.PDE.pLaplaceVec p (horizGradAt I X v x),
    horizGradAt I X (fun y ↦ |u y| ^ p / pLaplaceSignedPow p (v y)) x⟫_ℝ

/-- Definitional unfolding of `SubLaplacian.piconeR`. -/
theorem piconeR_def {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x)
    (p : ℝ) (u v : M → ℝ) (x : M) :
    piconeR I X p u v x = ‖horizGradAt I X u x‖ ^ p -
      ⟪TauCeti.PDE.pLaplaceVec p (horizGradAt I X v x),
        horizGradAt I X (fun y ↦ |u y| ^ p / pLaplaceSignedPow p (v y)) x⟫_ℝ := by rw [piconeR]

/-- **Generalized Picone identity**: $L_p(u, v)(x) = R_p(u, v)(x)$ whenever $1 < p$, $u$ and $v$
are differentiable at $x$, and $v(x) \neq 0$. -/
theorem piconeL_eq_piconeR {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {p : ℝ} (hp : 1 < p) {u v : M → ℝ} {x : M}
    (hu : MDiffAt u x) (hv : MDiffAt v x) (hv0 : v x ≠ 0) :
    piconeL I X p u v x = piconeR I X p u v x := by
  let num : M → ℝ := fun y ↦ |u y| ^ p
  let den : M → ℝ := fun y ↦ pLaplaceSignedPow p (v y)
  have hd_num := hasDerivAt_rpow_abs hp (u x)
  have hd_den := hasDerivAt_pLaplaceSignedPow (p := p) hv0
  have hnum_diff : MDiffAt num x := hd_num.differentiableAt.mdifferentiableAt.comp x hu
  have hden_diff : MDiffAt den x := hd_den.differentiableAt.mdifferentiableAt.comp x hv
  have hden0 : den x ≠ 0 := by simpa [den] using hv0
  have hgrad_num :
      horizGradAt I X num x = (p * pLaplaceSignedPow p (u x)) • horizGradAt I X u x := by
    ext k; rw [horizGradAt_apply, PiLp.smul_apply, smul_eq_mul, horizGradAt_apply]
    change horizDeriv I (X k) ((fun s : ℝ ↦ |s| ^ p) ∘ u) x = _
    rw [horizDeriv_comp hd_num.differentiableAt hu, hd_num.deriv]
  have hgrad_den : horizGradAt I X den x = ((p - 1) * |v x| ^ (p - 2)) • horizGradAt I X v x := by
    ext k; rw [horizGradAt_apply, PiLp.smul_apply, smul_eq_mul, horizGradAt_apply]
    change horizDeriv I (X k) ((pLaplaceSignedPow p) ∘ v) x = _
    rw [horizDeriv_comp hd_den.differentiableAt hv, hd_den.deriv]
  have hgrad_quot : horizGradAt I X (fun y ↦ |u y| ^ p / pLaplaceSignedPow p (v y)) x =
      (p * (pLaplaceSignedPow p (u x) / pLaplaceSignedPow p (v x))) • horizGradAt I X u x -
        ((p - 1) * (|u x| ^ p / |v x| ^ p)) • horizGradAt I X v x := by
    change horizGradAt I X (num / den) x = _
    rw [horizGradAt_div hnum_diff hden_diff hden0, hgrad_num, hgrad_den]
    have hden_sq : den x ^ 2 = |v x| ^ (p - 2) * |v x| ^ p := by
      have hsq : den x ^ 2 = (|v x| ^ (p - 2) * v x) * (|v x| ^ (p - 2) * v x) := by
        simp [den, sq, pLaplaceSignedPow_def]
      calc den x ^ 2 = (|v x| ^ (p - 2) * v x) * (|v x| ^ (p - 2) * v x) := hsq
      _ = |v x| ^ (p - 2) * (|v x| ^ (p - 2) * (v x * v x)) := by ring
      _ = |v x| ^ (p - 2) * |v x| ^ p := by
        congr 1; rw [← sq, ← sq_abs, ← Real.rpow_natCast |v x| 2,
          ← Real.rpow_add (abs_pos.mpr hv0)]; congr 1; norm_num
    have hpow_ne : |v x| ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hv0) (p - 2)).ne'
    have hpow_p_ne : |v x| ^ p ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hv0) p).ne'
    ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, num]
    change ((den x) ^ 2)⁻¹ * (den x * (p * pLaplaceSignedPow p (u x) * horizGradAt I X u x k) -
      |u x| ^ p * ((p - 1) * |v x| ^ (p - 2) * horizGradAt I X v x k)) = _
    have h1 : (den x ^ 2)⁻¹ * (den x * (p * pLaplaceSignedPow p (u x) * horizGradAt I X u x k)) =
        p * (pLaplaceSignedPow p (u x) / den x) * horizGradAt I X u x k := by field_simp [hden0]
    have h2 : (den x ^ 2)⁻¹ * (|u x| ^ p * ((p - 1) * |v x| ^ (p - 2) * horizGradAt I X v x k)) =
        (p - 1) * (|u x| ^ p / |v x| ^ p) * horizGradAt I X v x k := by
      rw [hden_sq]; field_simp [hpow_ne, hpow_p_ne]
    rw [mul_sub, h1, h2]
  rw [piconeR_def, hgrad_quot, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    TauCeti.PDE.inner_pLaplaceVec_self hp, piconeL_def, gradPiconeL_def]; ring

/-- Nonnegativity of `piconeL` whenever `1 < p` and `v x ≠ 0`. -/
theorem piconeL_nonneg {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {p : ℝ} (hp : 1 < p) (u : M → ℝ) {v : M → ℝ} {x : M} (hv0 : v x ≠ 0) :
    0 ≤ piconeL I X p u v x := by
  rw [piconeL_def]; exact gradPiconeL_nonneg hp (u x) (horizGradAt I X u x) hv0 _

/-- Pointwise equality characterization for `piconeL`: `piconeL = 0` iff
`horizGradAt I X u x = (u x / v x) • horizGradAt I X v x`. -/
theorem piconeL_eq_zero_iff {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {p : ℝ} (hp : 1 < p) {u v : M → ℝ} {x : M} (hv0 : v x ≠ 0) :
    piconeL I X p u v x = 0 ↔ horizGradAt I X u x = (u x / v x) • horizGradAt I X v x := by
  rw [piconeL_def]; exact gradPiconeL_eq_zero_iff hp hv0

/-- Quotient gradient characterization: for differentiable `u` and `v` with `v x ≠ 0`,
`piconeL I X p u v x = 0` iff `horizGradAt I X (u / v) x = 0`. -/
theorem piconeL_eq_zero_iff_horizGradAt_div {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {p : ℝ} (hp : 1 < p) {u v : M → ℝ} {x : M}
    (hu : MDiffAt u x) (hv : MDiffAt v x) (hv0 : v x ≠ 0) :
    piconeL I X p u v x = 0 ↔ horizGradAt I X (u / v) x = 0 := by
  rw [piconeL_eq_zero_iff hp hv0, horizGradAt_div hu hv hv0, smul_eq_zero,
    inv_eq_zero, sq_eq_zero_iff, or_iff_right hv0, sub_eq_zero]
  constructor
  · intro h; rw [h, smul_smul, mul_div_cancel₀ _ hv0]
  · intro h; simpa [smul_smul, inv_mul_cancel₀ hv0, div_eq_inv_mul] using congrArg ((v x)⁻¹ • ·) h

/-- Negative proportionality witness: `piconeL I X p (-v) v x = 0` whenever `1 < p` and
`v x ≠ 0`. -/
theorem piconeL_neg_self {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {p : ℝ} (hp : 1 < p) {v : M → ℝ} {x : M} (hv0 : v x ≠ 0) :
    piconeL I X p (-v) v x = 0 := by
  rw [piconeL_def, Pi.neg_apply, horizGradAt_neg]
  exact gradPiconeL_neg_self hp hv0 (horizGradAt I X v x)

/-- For `p = 2` and `v x ≠ 0`, `piconeL` is
`‖horizGradAt I X u x - (u x / v x) • horizGradAt I X v x‖ ^ 2`. -/
theorem piconeL_two {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    (u : M → ℝ) {v : M → ℝ} {x : M} (hv0 : v x ≠ 0) :
    piconeL I X 2 u v x = ‖horizGradAt I X u x - (u x / v x) • horizGradAt I X v x‖ ^ 2 := by
  rw [piconeL_def]; exact gradPiconeL_two (u x) (horizGradAt I X u x) hv0 _

end ManifoldPicone

/-! ### 4. Horizontal Constancy and Global Proportionality -/

section HorizontalConstancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A domain `Ω ⊆ M` supports $C^1$ **horizontal constancy** for `X` if every `C^1` function on `Ω`
with vanishing horizontal gradient on `Ω` is constant on `Ω`. -/
def SupportsHorizConstancy {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x) (Ω : Set M) : Prop :=
  ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 f Ω → (∀ x ∈ Ω, horizGradAt I X f x = 0) →
    ∃ c : ℝ, Set.EqOn f (fun _ ↦ c) Ω

/-- Definitional unfolding of `SubLaplacian.SupportsHorizConstancy`. -/
theorem supportsHorizConstancy_def {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x) (Ω : Set M) :
    SupportsHorizConstancy I X Ω ↔
      ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 f Ω → (∀ x ∈ Ω, horizGradAt I X f x = 0) →
        ∃ c : ℝ, Set.EqOn f (fun _ ↦ c) Ω := Iff.rfl

variable (I) in
/-- A domain `Ω ⊆ M` supports $C^2$ **horizontal constancy** for `X` if every `C^2` function on `Ω`
with vanishing horizontal gradient on `Ω` is constant on `Ω`. -/
def SupportsC2HorizConstancy {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x) (Ω : Set M) : Prop :=
  ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) 2 f Ω → (∀ x ∈ Ω, horizGradAt I X f x = 0) →
    ∃ c : ℝ, Set.EqOn f (fun _ ↦ c) Ω

/-- Definitional unfolding of `SubLaplacian.SupportsC2HorizConstancy`. -/
theorem supportsC2HorizConstancy_def {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x)
    (Ω : Set M) :
    SupportsC2HorizConstancy I X Ω ↔
      ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) 2 f Ω → (∀ x ∈ Ω, horizGradAt I X f x = 0) →
        ∃ c : ℝ, Set.EqOn f (fun _ ↦ c) Ω := Iff.rfl

/-- $C^1$ horizontal constancy implies $C^2$ horizontal constancy. -/
theorem SupportsHorizConstancy.supportsC2 {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x} {Ω : Set M}
    (h : SupportsHorizConstancy I X Ω) : SupportsC2HorizConstancy I X Ω :=
  fun f hf hgrad ↦ h f (hf.of_le (by norm_num)) hgrad

/-- On an open set `Ω`, `piconeL I X p u v` is continuous on `Ω` whenever `u, v ∈ C¹(Ω)`,
`v` is nowhere zero on `Ω`, `X` is continuous on `Ω`, and `1 < p`. -/
theorem continuousOn_piconeL [IsManifold I 1 M] {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x} {Ω : Set M}
    (hΩ : IsOpen Ω) (hX : ∀ k, ContinuousOn (T% (X k)) Ω)
    {p : ℝ} (hp : 1 < p) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hv : ContMDiffOn I 𝓘(ℝ) 1 v Ω)
    (hv0 : ∀ x ∈ Ω, v x ≠ 0) : ContinuousOn (piconeL I X p u v) Ω := by
  have hgu : ContinuousOn (horizGradAt I X u) Ω := continuousOn_horizGradAt hΩ hX hu
  have hgv : ContinuousOn (horizGradAt I X v) Ω := continuousOn_horizGradAt hΩ hX hv
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have h1 : ContinuousOn (fun x ↦ ‖horizGradAt I X u x‖ ^ p) Ω :=
    hgu.norm.rpow_const fun _ _ ↦ Or.inr hp0
  have h2 : ContinuousOn
      (fun x ↦ p * (pLaplaceSignedPow p (u x) / pLaplaceSignedPow p (v x)) *
        ⟪TauCeti.PDE.pLaplaceVec p (horizGradAt I X v x), horizGradAt I X u x⟫_ℝ) Ω := by
    refine (continuousOn_const.mul
      (((continuous_pLaplaceSignedPow hp).comp_continuousOn hu.continuousOn).div
      ((continuous_pLaplaceSignedPow hp).comp_continuousOn hv.continuousOn) fun x hx ↦ ?_)).mul ?_
    · simpa using hv0 x hx
    · exact ((TauCeti.PDE.continuous_pLaplaceVec hp).comp_continuousOn hgv).inner hgu
  have h3 : ContinuousOn
      (fun x ↦ (p - 1) * (|u x| ^ p / |v x| ^ p) * ‖horizGradAt I X v x‖ ^ p) Ω := by
    refine (continuousOn_const.mul ((hu.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hp0).div
      (hv.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hp0) fun x hx ↦ ?_)).mul
      (hgv.norm.rpow_const fun _ _ ↦ Or.inr hp0)
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (hv0 x hx)) p).ne'
  have hEq : piconeL I X p u v = fun x ↦
      ‖horizGradAt I X u x‖ ^ p -
        p * (pLaplaceSignedPow p (u x) / pLaplaceSignedPow p (v x)) *
          ⟪TauCeti.PDE.pLaplaceVec p (horizGradAt I X v x), horizGradAt I X u x⟫_ℝ +
        (p - 1) * (|u x| ^ p / |v x| ^ p) * ‖horizGradAt I X v x‖ ^ p := by
    ext x; rw [piconeL_def, gradPiconeL_def]
  rw [hEq]; exact (h1.sub h2).add h3

/-- **Global proportionality via Picone**: on an open set `Ω` supporting horizontal constancy with
respect to a measure positive on nonempty open sets, `piconeL I X p u v = 0` almost everywhere on
`Ω` iff `u = c * v` on `Ω` for some scalar `c : ℝ`. -/
theorem piconeL_ae_eq_zero_iff_exists_smul [IsManifold I 1 M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [μ.IsOpenPosMeasure]
    {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x} {Ω : Set M}
    (hΩ : IsOpen Ω) (hX : ∀ k, ContinuousOn (T% (X k)) Ω)
    {p : ℝ} (hp : 1 < p) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hv : ContMDiffOn I 𝓘(ℝ) 1 v Ω)
    (hv0 : ∀ x ∈ Ω, v x ≠ 0) (hconst : SupportsHorizConstancy I X Ω) :
    (∀ᵐ x ∂μ.restrict Ω, piconeL I X p u v x = 0) ↔
      ∃ c : ℝ, Set.EqOn u (fun y ↦ c * v y) Ω := by
  constructor
  · intro hae
    have hzero : Set.EqOn (piconeL I X p u v) (fun _ ↦ 0) Ω :=
      Measure.eqOn_open_of_ae_eq hae hΩ (continuousOn_piconeL hΩ hX hp hu hv hv0) continuousOn_const
    have hgrad_div : ∀ x ∈ Ω, horizGradAt I X (u / v) x = 0 := fun x hx ↦
      (piconeL_eq_zero_iff_horizGradAt_div hp
        ((hu.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
        ((hv.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
        (hv0 x hx)).mp (hzero hx)
    obtain ⟨c, hc⟩ := hconst (u / v) (hu.div₀ hv hv0) hgrad_div
    exact ⟨c, fun x hx ↦ (div_eq_iff (hv0 x hx)).mp (hc hx)⟩
  · rintro ⟨c, hc⟩
    refine ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ↦ ?_
    have hev : u =ᶠ[𝓝 x] fun y ↦ c * v y := Filter.eventually_of_mem (hΩ.mem_nhds hx) hc
    have hgrad_eq : horizGradAt I X u x = c • horizGradAt I X v x := by
      rw [horizGradAt_congr hev (fun _ ↦ rfl)]; exact horizGradAt_smul X c v x
    rw [piconeL_def, hc hx, hgrad_eq]
    exact gradPiconeL_eq_zero_of_smul hp c (hv0 x hx) (horizGradAt I X v x)

/-- If `piconeL I X p u v = 0` almost everywhere on `Ω`, `u ≥ 0` and `v > 0` on `Ω`, and `u` is
nonzero at some point of `Ω`, then the proportionality constant `c` is strictly positive. -/
theorem exists_pos_smul_of_piconeL_ae_eq_zero [IsManifold I 1 M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [μ.IsOpenPosMeasure]
    {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x} {Ω : Set M}
    (hΩ : IsOpen Ω) (hX : ∀ k, ContinuousOn (T% (X k)) Ω)
    {p : ℝ} (hp : 1 < p) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hv : ContMDiffOn I 𝓘(ℝ) 1 v Ω)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) (hvpos : ∀ x ∈ Ω, 0 < v x)
    (hune : ∃ x₀ ∈ Ω, u x₀ ≠ 0) (hconst : SupportsHorizConstancy I X Ω)
    (hae : ∀ᵐ x ∂μ.restrict Ω, piconeL I X p u v x = 0) :
    ∃ c : ℝ, 0 < c ∧ Set.EqOn u (fun y ↦ c * v y) Ω := by
  have hv0 : ∀ x ∈ Ω, v x ≠ 0 := fun x hx ↦ (hvpos x hx).ne'
  obtain ⟨c, hc⟩ := (piconeL_ae_eq_zero_iff_exists_smul hΩ hX hp hu hv hv0 hconst).mp hae
  obtain ⟨x₀, hx₀, hux₀⟩ := hune
  have hux₀_pos : 0 < u x₀ := lt_of_le_of_ne (hu0 x₀ hx₀) hux₀.symm
  rw [hc hx₀] at hux₀_pos
  exact ⟨c, pos_of_mul_pos_left hux₀_pos (hvpos x₀ hx₀).le, hc⟩

end HorizontalConstancy

/-! ### 5. Flagship Model Vector Field Families -/

section ModelFamilies

private lemma fderiv_tangentSpaceCastModel_symm_const {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v x : F) :
    fderiv ℝ (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v) x = 0 :=
  fderiv_const_apply (x := x) v

private lemma horizDeriv_castModel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : F → F) (f : F → ℝ) (x : F) :
    horizDeriv 𝓘(ℝ, F) (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (V y)) f x =
      fderiv ℝ f x (V x) := by
  rw [horizDeriv_def, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  change fderiv ℝ f x ((tangentSpaceCastModel 𝓘(ℝ, F) x)
    ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm (V x))) = _
  rw [(tangentSpaceCastModel 𝓘(ℝ, F) x).apply_symm_apply]

private lemma cast_fderiv_eq_zero {m N : ℕ}
    {v : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hgrad : horizGradAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (fun k z ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) z).symm (v k z))
      f y = 0) (k : Fin N) :
    fderiv ℝ f y (v k y) = 0 := by
  have h0 := congrArg (fun g ↦ g k) hgrad
  rwa [horizGradAt_apply, PiLp.zero_apply, horizDeriv_castModel] at h0

private lemma eq_of_segment_fderiv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {Ω : Set F} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω)
    (p v : F) (u : ℝ) (hu : 0 ≤ u) (hmem : ∀ s ∈ Set.Icc 0 u, p + s • v ∈ Ω)
    (hderiv : ∀ s ∈ Set.Icc 0 u, fderiv ℝ f (p + s • v) v = 0) : f (p + u • v) = f p := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hdiff_line : ∀ s ∈ Set.Icc 0 u,
        HasFDerivWithinAt (fun t : ℝ ↦ f (p + t • v)) (0 : ℝ →L[ℝ] ℝ) (Set.Icc 0 u) s := by
      intro s hs
      have hfs := hf.differentiableAt (hΩ.mem_nhds (hmem s hs))
      have hline : HasFDerivAt (fun t : ℝ ↦ p + t • v)
          (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight v) s :=
        (hasFDerivAt_const p s).add ((hasFDerivAt_id s).smul_const v)
      have hzero : (fderiv ℝ f (p + s • v)).comp
          (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight v) = (0 : ℝ →L[ℝ] ℝ) :=
        ContinuousLinearMap.ext fun _ ↦ by simp [hderiv s hs]
      have hcomp := (hfs.hasFDerivAt.comp s hline).hasFDerivWithinAt (s := Set.Icc 0 u)
      rwa [hzero] at hcomp
    have hconst := (convex_Icc (0 : ℝ) u).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hdiff_line s hs).differentiableWithinAt)
      (fun s hs ↦ by rw [(hdiff_line s hs).fderivWithin (uniqueDiffOn_Icc hu_pos s hs)])
      (Set.right_mem_Icc.mpr hu) (Set.left_mem_Icc.mpr hu)
    simpa using hconst

private lemma norm_smul_le_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F} {s u B : ℝ} (hs0 : 0 ≤ s) (hsu : s ≤ u) (hv : ‖v‖ ≤ B) : ‖s • v‖ ≤ B * u := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, mul_comm B u]
  exact mul_le_mul hsu hv (norm_nonneg v) (hs0.trans hsu)

private lemma eq_of_four_segments {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {Ω : Set F} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω)
    {ξ : F} {r : ℝ} (hball : Metric.ball ξ r ⊆ Ω)
    (v1 v2 v3 v4 : F) {B u : ℝ} (hu0 : 0 ≤ u) (hBu : 4 * B * u < r)
    (hn1 : ‖v1‖ ≤ B) (hn2 : ‖v2‖ ≤ B) (hn3 : ‖v3‖ ≤ B) (hn4 : ‖v4‖ ≤ B)
    (hd1 : ∀ s ∈ Set.Icc 0 u, ξ + s • v1 ∈ Ω → fderiv ℝ f (ξ + s • v1) v1 = 0)
    (hd2 : ∀ s ∈ Set.Icc 0 u, ξ + u • v1 + s • v2 ∈ Ω →
      fderiv ℝ f (ξ + u • v1 + s • v2) v2 = 0)
    (hd3 : ∀ s ∈ Set.Icc 0 u, ξ + u • v1 + u • v2 + s • v3 ∈ Ω →
      fderiv ℝ f (ξ + u • v1 + u • v2 + s • v3) v3 = 0)
    (hd4 : ∀ s ∈ Set.Icc 0 u, ξ + u • v1 + u • v2 + u • v3 + s • v4 ∈ Ω →
      fderiv ℝ f (ξ + u • v1 + u • v2 + u • v3 + s • v4) v4 = 0) :
    f (ξ + u • v1 + u • v2 + u • v3 + u • v4) = f ξ := by
  have hB0 : 0 ≤ B * u := mul_nonneg ((norm_nonneg v1).trans hn1) hu0
  have hn1u := norm_smul_le_of_le hu0 le_rfl hn1
  have hn2u := norm_smul_le_of_le hu0 le_rfl hn2
  have hn3u := norm_smul_le_of_le hu0 le_rfl hn3
  have hm1 : ∀ s ∈ Set.Icc 0 u, ξ + s • v1 ∈ Ω := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (norm_smul_le_of_le hs.1 hs.2 hn1).trans_lt (by linarith)
  have hm2 : ∀ s ∈ Set.Icc 0 u, (ξ + u • v1) + s • v2 ∈ Ω := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm, show ξ + u • v1 + s • v2 - ξ = u • v1 + s • v2 by abel]
    have h := (norm_add_le (u • v1) (s • v2)).trans
      (add_le_add hn1u (norm_smul_le_of_le hs.1 hs.2 hn2))
    linarith
  have hm3 : ∀ s ∈ Set.Icc 0 u, (ξ + u • v1 + u • v2) + s • v3 ∈ Ω := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm,
      show ξ + u • v1 + u • v2 + s • v3 - ξ = (u • v1 + u • v2) + s • v3 by abel]
    have h := (norm_add_le _ (s • v3)).trans (add_le_add
      ((norm_add_le (u • v1) (u • v2)).trans (add_le_add hn1u hn2u))
      (norm_smul_le_of_le hs.1 hs.2 hn3))
    linarith
  have hm4 : ∀ s ∈ Set.Icc 0 u, (ξ + u • v1 + u • v2 + u • v3) + s • v4 ∈ Ω := fun s hs ↦
    hball <| by
      rw [Metric.mem_ball, dist_eq_norm,
        show ξ + u • v1 + u • v2 + u • v3 + s • v4 - ξ =
          ((u • v1 + u • v2) + u • v3) + s • v4 by abel]
      have h := (norm_add_le _ (s • v4)).trans (add_le_add
        ((norm_add_le _ (u • v3)).trans (add_le_add
          ((norm_add_le (u • v1) (u • v2)).trans (add_le_add hn1u hn2u)) hn3u))
        (norm_smul_le_of_le hs.1 hs.2 hn4))
      linarith
  have e1 := eq_of_segment_fderiv_zero hΩ hf ξ v1 u hu0 hm1 fun s hs ↦ hd1 s hs (hm1 s hs)
  have e2 := eq_of_segment_fderiv_zero hΩ hf _ v2 u hu0 hm2 fun s hs ↦ hd2 s hs (hm2 s hs)
  have e3 := eq_of_segment_fderiv_zero hΩ hf _ v3 u hu0 hm3 fun s hs ↦ hd3 s hs (hm3 s hs)
  have e4 := eq_of_segment_fderiv_zero hΩ hf _ v4 u hu0 hm4 fun s hs ↦ hd4 s hs (hm4 s hs)
  rw [e4, e3, e2, e1]

/-! #### 5.1 Euclidean Vector Fields -/

section EuclideanModel

/-- The standard Euclidean coordinate vector fields $\partial_{x_k}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def euclideanFields (d : ℕ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm (EuclideanSpace.single k 1)

/-- Definitional unfolding of `SubLaplacian.euclideanFields`. -/
theorem euclideanFields_def (d : ℕ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanFields d k x =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm
        (EuclideanSpace.single k 1) := by rw [euclideanFields]

/-- Horizontal directional derivative along `euclideanFields d k` is the Fréchet derivative in
direction `EuclideanSpace.single k 1`. -/
theorem horizDeriv_euclideanFields (d : ℕ) (k : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (euclideanFields d k) f x =
      fderiv ℝ f x (EuclideanSpace.single k 1) :=
  horizDeriv_castModel (fun _ ↦ EuclideanSpace.single k 1) f x

/-- Each Euclidean coordinate vector field is real-analytic (`ContMDiff _ _ ⊤`). -/
theorem contMDiff_euclideanFields (d : ℕ) (k : Fin d) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ⊤
      (T% (euclideanFields d k)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

/-- Each Euclidean coordinate vector field has zero Riemannian divergence. -/
theorem divergence_euclideanFields (d : ℕ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (euclideanFields d k) x = 0 := by
  have hdiv := TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
    (V := euclideanFields d k) (x := x) (differentiableAt_const _)
  have h0 : fderiv ℝ (euclideanFields d k) x = 0 :=
    fderiv_tangentSpaceCastModel_symm_const (EuclideanSpace.single k (1 : ℝ)) x
  rw [h0] at hdiv; simpa using hdiv

/-- The formal $L^2$-adjoint of `euclideanFields d k` is `-horizDeriv`. -/
theorem fieldAdjoint_euclideanFields (d : ℕ) (k : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fieldAdjoint 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (euclideanFields d k) g x =
      -horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (euclideanFields d k) g x :=
  fieldAdjoint_eq_neg_of_divergence_eq_zero (divergence_euclideanFields d k x)

/-- Every open preconnected domain in $\mathbb{R}^d$ supports $C^1$ horizontal constancy for
`euclideanFields d`. -/
theorem supportsHorizConstancy_euclideanFields {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    SupportsHorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (euclideanFields d) Ω := by
  intro f hf hgrad
  have hf_diff : DifferentiableOn ℝ f Ω :=
    (contMDiffOn_iff_contDiffOn.mp hf).differentiableOn one_ne_zero
  have hfd_zero : Ω.EqOn (fderiv ℝ f) 0 := by
    intro x hx; change fderiv ℝ f x = 0; ext v
    have hv : ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) = v := by
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    rw [← hv, map_sum]; simp only [map_smul, smul_eq_mul, zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : fderiv ℝ f x (EuclideanSpace.single k 1) = 0 := by
      rw [← horizDeriv_euclideanFields d k f x, ← horizGradAt_apply]; simp [hgrad x hx]
    rw [hk, mul_zero]
  exact hΩ.exists_is_const_of_fderiv_eq_zero hconn hf_diff hfd_zero

end EuclideanModel

/-! #### 5.2 Grushin Vector Fields -/

section GrushinModel

/-- The Grushin plane horizontal vector fields $G_0 = \partial_{x_1}$ and
$G_1 = x_1 \partial_{x_2}$ on `EuclideanSpace ℝ (Fin 2)`. -/
def grushinFields (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm <|
    Fin.cases (EuclideanSpace.single 0 1) (fun _ ↦ x 0 • EuclideanSpace.single 1 1) k

/-- Definitional unfolding of `SubLaplacian.grushinFields`. -/
theorem grushinFields_def (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    grushinFields k x = (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
      (Fin.cases (EuclideanSpace.single 0 1) (fun _ ↦ x 0 • EuclideanSpace.single 1 1) k) := by
  rw [grushinFields]

/-- The first Grushin field is $\partial_{x_1}$. -/
@[simp, grind =] theorem grushinFields_zero (x : EuclideanSpace ℝ (Fin 2)) :
    grushinFields 0 x = (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
      (EuclideanSpace.single 0 1) := by change (tangentSpaceCastModel _ x).symm _ = _; rfl

/-- The second Grushin field is $x_1 \partial_{x_2}$. -/
@[simp, grind =] theorem grushinFields_one (x : EuclideanSpace ℝ (Fin 2)) :
    grushinFields 1 x = (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
      (x 0 • EuclideanSpace.single 1 1) := by change (tangentSpaceCastModel _ x).symm _ = _; rfl

/-- Directional derivative along the first Grushin field $G_0 = \partial_{x_1}$. -/
theorem horizDeriv_grushinFields_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (grushinFields 0) f x =
      fderiv ℝ f x (EuclideanSpace.single 0 1) := by
  change horizDeriv 𝓘(ℝ, _) (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, _) y).symm
    (EuclideanSpace.single 0 1)) f x = _
  exact horizDeriv_castModel (fun _ ↦ EuclideanSpace.single 0 1) f x

/-- Directional derivative along the second Grushin field $G_1 = x_1 \partial_{x_2}$. -/
theorem horizDeriv_grushinFields_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (grushinFields 1) f x =
      x 0 * fderiv ℝ f x (EuclideanSpace.single 1 1) := by
  change horizDeriv 𝓘(ℝ, _) (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, _) y).symm
    (y 0 • EuclideanSpace.single 1 1)) f x = _
  rw [horizDeriv_castModel (fun y ↦ y 0 • EuclideanSpace.single 1 1) f x, map_smul, smul_eq_mul]

/-- Each Grushin vector field is real-analytic (`ContMDiff _ _ ⊤`). -/
theorem contMDiff_grushinFields (k : Fin 2) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ⊤
      (T% (grushinFields k)) := by
  fin_cases k
  · exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  · exact contMDiff_vectorSpace_iff_contDiff.mpr
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.smul contDiff_const)

/-- Both Grushin vector fields are divergence-free for the flat metric on `ℝ²`. -/
theorem divergence_grushinFields (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (grushinFields k) x = 0 := by
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
  · have hdiv := TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
      (V := grushinFields 0) (x := x) (differentiableAt_const _)
    have h0 : fderiv ℝ (grushinFields 0) x = 0 := by
      have hg : grushinFields 0 = fun y ↦
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y).symm
            (EuclideanSpace.single 0 1) := funext grushinFields_zero
      rw [hg]; exact fderiv_tangentSpaceCastModel_symm_const (EuclideanSpace.single 0 (1 : ℝ)) x
    rw [h0] at hdiv; simpa using hdiv
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1)
    have hV : grushinFields 1 = L := by ext y; simp [grushinFields_one, L]; rfl
    have hdiv := TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
      (V := grushinFields 1) (x := x) (by rw [hV]; exact L.differentiableAt)
    have hf : fderiv ℝ (grushinFields 1) x = L := by rw [hV, L.fderiv]
    rw [hf] at hdiv; rw [hdiv]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = 0
    rw [LinearMap.trace_smulRight]; simp

/-- The formal $L^2$-adjoint of `grushinFields k` is `-horizDeriv`. -/
theorem fieldAdjoint_grushinFields (k : Fin 2)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fieldAdjoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (grushinFields k) g x =
      -horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (grushinFields k) g x :=
  fieldAdjoint_eq_neg_of_divergence_eq_zero (divergence_grushinFields k x)

/-- Every open preconnected domain in $\mathbb{R}^2$ supports $C^1$ horizontal constancy for
`grushinFields`. -/
theorem supportsHorizConstancy_grushinFields {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    SupportsHorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) grushinFields Ω := by
  intro f hf hgrad
  have hf_cont : ContDiffOn ℝ 1 f Ω := contMDiffOn_iff_contDiffOn.mp hf
  have hf_diff : DifferentiableOn ℝ f Ω := hf_cont.differentiableOn one_ne_zero
  have hdx1 : ∀ y ∈ Ω, fderiv ℝ f y (EuclideanSpace.single 0 1) = 0 := by
    intro y hy; rw [← horizDeriv_grushinFields_zero f y, ← horizGradAt_apply]; simp [hgrad y hy]
  have hdx2_ne : ∀ y ∈ Ω, y 0 ≠ 0 → fderiv ℝ f y (EuclideanSpace.single 1 1) = 0 := by
    intro y hy hy0
    have hprod : y 0 * fderiv ℝ f y (EuclideanSpace.single 1 1) = 0 := by
      rw [← horizDeriv_grushinFields_one f y, ← horizGradAt_apply]; simp [hgrad y hy]
    exact (mul_eq_zero.mp hprod).resolve_left hy0
  have hdx2 : ∀ x ∈ Ω, fderiv ℝ f x (EuclideanSpace.single 1 1) = 0 := by
    intro x hx
    rcases ne_or_eq (x 0) 0 with hx0 | hx0
    · exact hdx2_ne x hx hx0
    · let seq : ℕ → EuclideanSpace ℝ (Fin 2) :=
        fun n ↦ x + ((1 : ℝ) / ((n : ℝ) + 1)) • EuclideanSpace.single 0 1
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hseq_tend : Tendsto seq atTop (𝓝 x) := by
        have ht : Tendsto seq atTop (𝓝 (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1)) :=
          tendsto_const_nhds.add (hinv.smul tendsto_const_nhds)
        simpa using ht
      have hseq_val : ∀ᶠ n in atTop, fderiv ℝ f (seq n) (EuclideanSpace.single 1 1) = 0 := by
        filter_upwards [hseq_tend (hΩ.mem_nhds hx)] with n hn
        exact hdx2_ne (seq n) hn (by simp [seq, hx0, Nat.cast_add_one_ne_zero])
      have hfderiv_cont : ContinuousOn (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) Ω :=
        (hf_cont.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
      have hlim : Tendsto (fun n ↦ fderiv ℝ f (seq n) (EuclideanSpace.single 1 1)) atTop
            (𝓝 (fderiv ℝ f x (EuclideanSpace.single 1 1))) :=
        (hfderiv_cont.continuousAt (hΩ.mem_nhds hx)).tendsto.comp hseq_tend
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hseq_val.mono fun _ h ↦ h.symm))
  have hfd_zero : Ω.EqOn (fderiv ℝ f) 0 := by
    intro x hx; change fderiv ℝ f x = 0; ext v
    have hv : ∑ k : Fin 2, v k • EuclideanSpace.single k (1 : ℝ) = v := by
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
    rw [← hv, map_sum]; simp only [map_smul, smul_eq_mul, zero_apply]
    rw [Fin.sum_univ_two, hdx1 x hx, hdx2 x hx, mul_zero, mul_zero, add_zero]
  exact hΩ.exists_is_const_of_fderiv_eq_zero hconn hf_diff hfd_zero

end GrushinModel

/-! #### 5.3 Heisenberg Vector Fields (Left- and Right-Invariant) -/

section HeisenbergModel

private def heisenbergSignedVec (n : ℕ) (α : ℝ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  if hk : (k : ℕ) < n then
    EuclideanSpace.single ⟨k, by omega⟩ 1 +
      (α * ξ ⟨n + k, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1
  else
    EuclideanSpace.single ⟨k, by omega⟩ 1 -
      (α * ξ ⟨k - n, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1

private lemma heisenbergSignedVec_fst (n : ℕ) (α : ℝ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergSignedVec n α ⟨j, by omega⟩ ξ =
      EuclideanSpace.single ⟨j, by omega⟩ 1 +
        (α * ξ ⟨n + j, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1 := by
  simp [heisenbergSignedVec, j.isLt]

private lemma heisenbergSignedVec_snd (n : ℕ) (α : ℝ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergSignedVec n α ⟨n + j, by omega⟩ ξ =
      EuclideanSpace.single ⟨n + j, by omega⟩ 1 -
        (α * ξ ⟨j, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1 := by
  have hnot : ¬ (n + (j : ℕ) < n) := by omega
  simp [heisenbergSignedVec, hnot]

private def heisenbergSignedLinear (n : ℕ) (α : ℝ) (k : Fin (2 * n)) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  if hk : (k : ℕ) < n then
    (α • EuclideanSpace.proj (𝕜 := ℝ) ⟨n + k, by omega⟩).smulRight
      (EuclideanSpace.single (Fin.last (2 * n)) 1)
  else
    ((-α) • EuclideanSpace.proj (𝕜 := ℝ) ⟨k - n, by omega⟩).smulRight
      (EuclideanSpace.single (Fin.last (2 * n)) 1)

private lemma heisenbergSignedVec_eq_add_linear (n : ℕ) (α : ℝ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergSignedVec n α k ξ =
      EuclideanSpace.single ⟨k, by omega⟩ 1 + heisenbergSignedLinear n α k ξ := by
  by_cases hk : (k : ℕ) < n
  · simp [heisenbergSignedVec, heisenbergSignedLinear, hk]
  · ext i; simp [heisenbergSignedVec, heisenbergSignedLinear, hk, smul_apply, sub_eq_add_neg]

private lemma contDiff_heisenbergSignedVec (n : ℕ) (α : ℝ) (k : Fin (2 * n)) :
    ContDiff ℝ ⊤ (heisenbergSignedVec n α k) := by
  rw [show heisenbergSignedVec n α k =
      fun ξ ↦ EuclideanSpace.single ⟨k, by omega⟩ 1 + heisenbergSignedLinear n α k ξ from
    funext (heisenbergSignedVec_eq_add_linear n α k)]
  exact contDiff_const.add (heisenbergSignedLinear n α k).contDiff

private lemma fderiv_heisenbergSignedVec (n : ℕ) (α : ℝ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (heisenbergSignedVec n α k) ξ = heisenbergSignedLinear n α k := by
  rw [show heisenbergSignedVec n α k =
      fun y ↦ EuclideanSpace.single ⟨k, by omega⟩ 1 + heisenbergSignedLinear n α k y from
    funext (heisenbergSignedVec_eq_add_linear n α k)]
  have hd : HasFDerivAt
      (fun y ↦ EuclideanSpace.single (⟨k, by omega⟩ : Fin (2 * n + 1)) (1 : ℝ) +
        heisenbergSignedLinear n α k y) (heisenbergSignedLinear n α k) ξ := by
    convert (hasFDerivAt_const (EuclideanSpace.single (⟨k, by omega⟩ : Fin (2 * n + 1)) (1 : ℝ))
      ξ).add (heisenbergSignedLinear n α k).hasFDerivAt using 1
    simp
  exact hd.fderiv

private lemma divergence_heisenbergSignedVec (n : ℕ) (α : ℝ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) y).symm
        (heisenbergSignedVec n α k y)) ξ = 0 := by
  change TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
    (heisenbergSignedVec n α k) ξ = 0
  have hdiv := TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
    (V := heisenbergSignedVec n α k) (x := ξ)
    ((contDiff_heisenbergSignedVec n α k).differentiable (by simp) ξ)
  rw [hdiv, fderiv_heisenbergSignedVec]; dsimp only [heisenbergSignedLinear]
  split_ifs with hk
  · change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * n + 1)))
      ((α • EuclideanSpace.proj (𝕜 := ℝ) ⟨n + k, by omega⟩).toLinearMap.smulRight
        (EuclideanSpace.single (Fin.last (2 * n)) 1)) = 0
    rw [LinearMap.trace_smulRight]
    have hne : (⟨n + k, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := by
      simp [Fin.ext_iff]; omega
    simp [hne]
  · change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * n + 1)))
      (((-α) • EuclideanSpace.proj (𝕜 := ℝ) ⟨k - n, by omega⟩).toLinearMap.smulRight
        (EuclideanSpace.single (Fin.last (2 * n)) 1)) = 0
    rw [LinearMap.trace_smulRight]
    have hne : (⟨k - n, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := by
      simp [Fin.ext_iff]; omega
    simp [hne]

private lemma mlieBracket_heisenbergSignedVec_fst_snd (n : ℕ) (α : ℝ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
        (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) y).symm
          (heisenbergSignedVec n α ⟨j, by omega⟩ y))
        (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) y).symm
          (heisenbergSignedVec n α ⟨n + j, by omega⟩ y)) ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        ((-2 * α) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  let V : ∀ y : EuclideanSpace ℝ (Fin (2 * n + 1)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) y :=
    heisenbergSignedVec n α ⟨j, by omega⟩
  let W : ∀ y : EuclideanSpace ℝ (Fin (2 * n + 1)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) y :=
    heisenbergSignedVec n α ⟨n + j, by omega⟩
  have hbr : VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) V W ξ =
      fderiv ℝ (heisenbergSignedVec n α ⟨n + j, by omega⟩) ξ
        (heisenbergSignedVec n α ⟨j, by omega⟩ ξ) -
      fderiv ℝ (heisenbergSignedVec n α ⟨j, by omega⟩) ξ
        (heisenbergSignedVec n α ⟨n + j, by omega⟩ ξ) := by
    rw [VectorField.mlieBracket_eq_lieBracket]; rfl
  change VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) V W ξ =
    (-2 * α) • EuclideanSpace.single (Fin.last (2 * n)) 1
  rw [hbr, fderiv_heisenbergSignedVec, fderiv_heisenbergSignedVec]
  have hk1 : ((⟨j, by omega⟩ : Fin (2 * n)) : ℕ) < n := j.isLt
  have hk2 : ¬ (((⟨n + j, by omega⟩ : Fin (2 * n)) : ℕ) < n) := by simp
  have hlast_ne1 : (⟨j, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := by
    simp [Fin.ext_iff]; omega
  have hlast_ne2 : (⟨n + j, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := by
    simp [Fin.ext_iff]; omega
  have hcoord1 : (⟨n + (j : ℕ) - n, by omega⟩ : Fin (2 * n + 1)) = ⟨j, by omega⟩ := by
    simp
  simp only [heisenbergSignedLinear, hk1, hk2, ↓reduceDIte,
    ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    heisenbergSignedVec_fst, heisenbergSignedVec_snd, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.single_apply, hlast_ne1, hlast_ne2, ↓reduceIte, hcoord1, ← sub_smul]
  congr 1; ring

private lemma norm_unit_add_smul_le {m : ℕ} {e et : EuclideanSpace ℝ (Fin m)}
    (he : ‖e‖ = 1) (het : ‖et‖ = 1) {α c M : ℝ} (hc : |c| ≤ M) :
    ‖e + (α * c) • et‖ ≤ 1 + |α| * M := by
  calc ‖e + (α * c) • et‖ ≤ ‖e‖ + ‖(α * c) • et‖ := norm_add_le _ _
  _ = 1 + |α| * |c| := by rw [norm_smul, Real.norm_eq_abs, abs_mul, he, het, mul_one]
  _ ≤ 1 + |α| * M := by gcongr

private lemma norm_unit_sub_smul_le {m : ℕ} {e et : EuclideanSpace ℝ (Fin m)}
    (he : ‖e‖ = 1) (het : ‖et‖ = 1) {α c M : ℝ} (hc : |c| ≤ M) :
    ‖e - (α * c) • et‖ ≤ 1 + |α| * M := by
  calc ‖e - (α * c) • et‖ ≤ ‖e‖ + ‖(α * c) • et‖ := norm_sub_le _ _
  _ = 1 + |α| * |c| := by rw [norm_smul, Real.norm_eq_abs, abs_mul, he, het, mul_one]
  _ ≤ 1 + |α| * M := by gcongr

private lemma heisenberg_vec_fst_eq {n : ℕ} (hn : 0 < n) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n + 1))) (c : ℝ) (hc : y ⟨n, by omega⟩ = c) :
    heisenbergSignedVec n α ⟨0, by omega⟩ y =
      EuclideanSpace.single ⟨0, by omega⟩ 1 +
        (α * c) • EuclideanSpace.single (Fin.last (2 * n)) 1 := by
  rw [show (⟨0, by omega⟩ : Fin (2 * n)) = ⟨(⟨0, hn⟩ : Fin n), by omega⟩ from rfl,
    heisenbergSignedVec_fst]
  simp only [Fin.val_mk, add_zero, hc]

private lemma heisenberg_vec_snd_eq {n : ℕ} (hn : 0 < n) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n + 1))) (c : ℝ) (hc : y ⟨0, by omega⟩ = c) :
    heisenbergSignedVec n α ⟨n, by omega⟩ y =
      EuclideanSpace.single ⟨n, by omega⟩ 1 -
        (α * c) • EuclideanSpace.single (Fin.last (2 * n)) 1 := by
  rw [show (⟨n, by omega⟩ : Fin (2 * n)) = ⟨n + (⟨0, hn⟩ : Fin n), by omega⟩ from rfl,
    heisenbergSignedVec_snd]
  simp only [Fin.val_mk, add_zero, hc]

private lemma heisenberg_square_neg {n : ℕ} (hn : 0 < n) (α : ℝ)
    {f : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω)
    (hX : ∀ y ∈ Ω, fderiv ℝ f y (heisenbergSignedVec n α ⟨0, by omega⟩ y) = 0)
    (hY : ∀ y ∈ Ω, fderiv ℝ f y (heisenbergSignedVec n α ⟨n, by omega⟩ y) = 0)
    {ξ : EuclideanSpace ℝ (Fin (2 * n + 1))} {r u : ℝ} (hball : Metric.ball ξ r ⊆ Ω)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hCu : 4 * (1 + |α| * (|ξ ⟨0, by omega⟩| + |ξ ⟨n, by omega⟩| + 1)) * u < r) :
    f (ξ + (-2 * α * u ^ 2) • EuclideanSpace.single (Fin.last (2 * n)) 1) = f ξ := by
  have hnt : (⟨n, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := by simp [Fin.ext_iff]; omega
  let ex : EuclideanSpace ℝ (Fin (2 * n + 1)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let ey : EuclideanSpace ℝ (Fin (2 * n + 1)) := EuclideanSpace.single ⟨n, by omega⟩ 1
  let et : EuclideanSpace ℝ (Fin (2 * n + 1)) := EuclideanSpace.single (Fin.last (2 * n)) 1
  have hex : ‖ex‖ = 1 := by simp [ex, PiLp.norm_single]
  have hey : ‖ey‖ = 1 := by simp [ey, PiLp.norm_single]
  have het : ‖et‖ = 1 := by simp [et, PiLp.norm_single]
  let v1 := ex + (α * ξ ⟨n, by omega⟩) • et
  let v2 := ey - (α * (ξ ⟨0, by omega⟩ + u)) • et
  let v3 := -(ex + (α * (ξ ⟨n, by omega⟩ + u)) • et)
  let v4 := -(ey - (α * ξ ⟨0, by omega⟩) • et)
  have h4 := eq_of_four_segments hΩ hf hball v1 v2 v3 v4 hu0 hCu
    (norm_unit_add_smul_le hex het (by linarith [abs_nonneg (ξ ⟨0, by omega⟩)]))
    (norm_unit_sub_smul_le hey het ((abs_add_le _ _).trans
      (by linarith [abs_of_nonneg hu0, abs_nonneg (ξ ⟨n, by omega⟩)])))
    (by rw [norm_neg]; exact norm_unit_add_smul_le hex het ((abs_add_le _ _).trans
      (by linarith [abs_of_nonneg hu0, abs_nonneg (ξ ⟨0, by omega⟩)])))
    (by
      rw [norm_neg]
      exact norm_unit_sub_smul_le hey het (by linarith [abs_nonneg (ξ ⟨n, by omega⟩)]))
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_fst_eq hn α (ξ + s • v1) (ξ ⟨n, by omega⟩)
        (by simp [v1, ex, et, hn.ne', hnt])
      have h0 := hX _ hm; rwa [hv] at h0)
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_snd_eq hn α (ξ + u • v1 + s • v2) (ξ ⟨0, by omega⟩ + u)
        (by simp [v1, v2, ex, ey, et, hn.ne'])
      have h0 := hY _ hm; rwa [hv] at h0)
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_fst_eq hn α (ξ + u • v1 + u • v2 + s • v3) (ξ ⟨n, by omega⟩ + u)
        (by simp [v1, v2, v3, ex, ey, et, hn.ne', hnt])
      have hv3 : -v3 = heisenbergSignedVec n α ⟨0, by omega⟩ (ξ + u • v1 + u • v2 + s • v3) := by
        rw [hv]; dsimp only [v3]; rw [neg_neg]
      have h0 := hX _ hm; rw [← hv3, map_neg, neg_eq_zero] at h0; exact h0)
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_snd_eq hn α (ξ + u • v1 + u • v2 + u • v3 + s • v4)
        (ξ ⟨0, by omega⟩) (by simp [v1, v2, v3, v4, ex, ey, et, hn.ne'])
      have hv4 : -v4 = heisenbergSignedVec n α ⟨n, by omega⟩
          (ξ + u • v1 + u • v2 + u • v3 + s • v4) := by
        rw [hv]; dsimp only [v4]; rw [neg_neg]
      have h0 := hY _ hm; rw [← hv4, map_neg, neg_eq_zero] at h0; exact h0)
  have hp4 : ξ + u • v1 + u • v2 + u • v3 + u • v4 = ξ + (-2 * α * u ^ 2) • et := by
    ext i; simp only [v1, v2, v3, v4, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  rwa [hp4] at h4

private lemma heisenberg_square_pos {n : ℕ} (hn : 0 < n) (α : ℝ)
    {f : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω)
    (hX : ∀ y ∈ Ω, fderiv ℝ f y (heisenbergSignedVec n α ⟨0, by omega⟩ y) = 0)
    (hY : ∀ y ∈ Ω, fderiv ℝ f y (heisenbergSignedVec n α ⟨n, by omega⟩ y) = 0)
    {ξ : EuclideanSpace ℝ (Fin (2 * n + 1))} {r u : ℝ} (hball : Metric.ball ξ r ⊆ Ω)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hCu : 4 * (1 + |α| * (|ξ ⟨0, by omega⟩| + |ξ ⟨n, by omega⟩| + 1)) * u < r) :
    f (ξ + (2 * α * u ^ 2) • EuclideanSpace.single (Fin.last (2 * n)) 1) = f ξ := by
  have hnt : (⟨n, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := by simp [Fin.ext_iff]; omega
  let ex : EuclideanSpace ℝ (Fin (2 * n + 1)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let ey : EuclideanSpace ℝ (Fin (2 * n + 1)) := EuclideanSpace.single ⟨n, by omega⟩ 1
  let et : EuclideanSpace ℝ (Fin (2 * n + 1)) := EuclideanSpace.single (Fin.last (2 * n)) 1
  have hex : ‖ex‖ = 1 := by simp [ex, PiLp.norm_single]
  have hey : ‖ey‖ = 1 := by simp [ey, PiLp.norm_single]
  have het : ‖et‖ = 1 := by simp [et, PiLp.norm_single]
  let v1 := ey - (α * ξ ⟨0, by omega⟩) • et
  let v2 := ex + (α * (ξ ⟨n, by omega⟩ + u)) • et
  let v3 := -(ey - (α * (ξ ⟨0, by omega⟩ + u)) • et)
  let v4 := -(ex + (α * ξ ⟨n, by omega⟩) • et)
  have h4 := eq_of_four_segments hΩ hf hball v1 v2 v3 v4 hu0 hCu
    (norm_unit_sub_smul_le hey het (by linarith [abs_nonneg (ξ ⟨n, by omega⟩)]))
    (norm_unit_add_smul_le hex het ((abs_add_le _ _).trans
      (by linarith [abs_of_nonneg hu0, abs_nonneg (ξ ⟨0, by omega⟩)])))
    (by rw [norm_neg]; exact norm_unit_sub_smul_le hey het ((abs_add_le _ _).trans
      (by linarith [abs_of_nonneg hu0, abs_nonneg (ξ ⟨n, by omega⟩)])))
    (by
      rw [norm_neg]
      exact norm_unit_add_smul_le hex het (by linarith [abs_nonneg (ξ ⟨0, by omega⟩)]))
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_snd_eq hn α (ξ + s • v1) (ξ ⟨0, by omega⟩)
        (by simp [v1, ey, et, hn.ne'])
      have h0 := hY _ hm; rwa [hv] at h0)
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_fst_eq hn α (ξ + u • v1 + s • v2) (ξ ⟨n, by omega⟩ + u)
        (by simp [v1, v2, ex, ey, et, hn.ne', hnt])
      have h0 := hX _ hm; rwa [hv] at h0)
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_snd_eq hn α (ξ + u • v1 + u • v2 + s • v3) (ξ ⟨0, by omega⟩ + u)
        (by simp [v1, v2, v3, ex, ey, et, hn.ne'])
      have hv3 : -v3 = heisenbergSignedVec n α ⟨n, by omega⟩ (ξ + u • v1 + u • v2 + s • v3) := by
        rw [hv]; dsimp only [v3]; rw [neg_neg]
      have h0 := hY _ hm; rw [← hv3, map_neg, neg_eq_zero] at h0; exact h0)
    (fun s _ hm ↦ by
      have hv := heisenberg_vec_fst_eq hn α (ξ + u • v1 + u • v2 + u • v3 + s • v4)
        (ξ ⟨n, by omega⟩) (by simp [v1, v2, v3, v4, ex, ey, et, hn.ne', hnt])
      have hv4 : -v4 = heisenbergSignedVec n α ⟨0, by omega⟩
          (ξ + u • v1 + u • v2 + u • v3 + s • v4) := by
        rw [hv]; dsimp only [v4]; rw [neg_neg]
      have h0 := hX _ hm; rw [← hv4, map_neg, neg_eq_zero] at h0; exact h0)
  have hp4 : ξ + u • v1 + u • v2 + u • v3 + u • v4 = ξ + (2 * α * u ^ 2) • et := by
    ext i; simp only [v1, v2, v3, v4, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  rwa [hp4] at h4

private lemma supportsHorizConstancy_heisenbergSignedVec {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα : α ≠ 0) {Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    SupportsHorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (fun k y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) y).symm
        (heisenbergSignedVec n α k y)) Ω := by
  intro f hf hgrad
  have hf_diff : DifferentiableOn ℝ f Ω :=
    (contMDiffOn_iff_contDiffOn.mp hf).differentiableOn one_ne_zero
  have hX_zero : ∀ y ∈ Ω, ∀ j : Fin n,
      fderiv ℝ f y (heisenbergSignedVec n α ⟨j, by omega⟩ y) = 0 :=
    fun y hy j ↦ cast_fderiv_eq_zero (hgrad y hy) ⟨j, by omega⟩
  have hY_zero : ∀ y ∈ Ω, ∀ j : Fin n,
      fderiv ℝ f y (heisenbergSignedVec n α ⟨n + j, by omega⟩ y) = 0 :=
    fun y hy j ↦ cast_fderiv_eq_zero (hgrad y hy) ⟨n + j, by omega⟩
  let et : EuclideanSpace ℝ (Fin (2 * n + 1)) := EuclideanSpace.single (Fin.last (2 * n)) 1
  have hdt_zero : ∀ ξ ∈ Ω, fderiv ℝ f ξ et = 0 := by
    intro ξ hξ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ ξ hξ
    let C : ℝ := 4 * (1 + |α| * (|ξ ⟨0, by omega⟩| + |ξ ⟨n, by omega⟩| + 1))
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min (2 * |α|) (2 * |α| * (r / C) ^ 2)
    have hδ_pos : 0 < δ := lt_min (mul_pos two_pos (abs_pos.mpr hα)) (by positivity)
    have hconst_ball : ∀ h ∈ Metric.ball (0 : ℝ) δ, f (ξ + h • et) = f ξ := by
      intro h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      let u : ℝ := Real.sqrt (|h| / (2 * |α|))
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hu_sq : u ^ 2 = |h| / (2 * |α|) := Real.sq_sqrt (by positivity)
      have hu1 : u ≤ 1 := ((Real.sqrt_lt' one_pos).mpr (by
        simpa using (div_lt_one (by positivity)).mpr (hh.trans_le (min_le_left _ _)))).le
      have hCu : C * u < r := by
        have hlt : |h| / (2 * |α|) < (r / C) ^ 2 :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith [hh.trans_le (min_le_right _ _)])
        have hsqrt : u < r / C := by
          rw [show r / C = Real.sqrt ((r / C) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
          exact Real.sqrt_lt_sqrt (by positivity) hlt
        exact (lt_div_iff₀' hC_pos).mp hsqrt
      have hX0 : ∀ y ∈ Ω, fderiv ℝ f y (heisenbergSignedVec n α ⟨0, by omega⟩ y) = 0 :=
        fun y hy ↦ hX_zero y hy ⟨0, hn⟩
      have hY0 : ∀ y ∈ Ω, fderiv ℝ f y (heisenbergSignedVec n α ⟨n, by omega⟩ y) = 0 :=
        fun y hy ↦ hY_zero y hy ⟨0, hn⟩
      rcases le_or_gt 0 h with hh0 | hh0 <;> rcases lt_or_gt_of_ne hα with hαn | hαp
      · rw [show h = -2 * α * u ^ 2 by
          rw [hu_sq, abs_of_nonneg hh0, abs_of_neg hαn]; field_simp [hα]]
        exact heisenberg_square_neg hn α hΩ hf_diff hX0 hY0 hball hu0 hu1 hCu
      · rw [show h = 2 * α * u ^ 2 by
          rw [hu_sq, abs_of_nonneg hh0, abs_of_pos hαp]; field_simp [hα]]
        exact heisenberg_square_pos hn α hΩ hf_diff hX0 hY0 hball hu0 hu1 hCu
      · rw [show h = 2 * α * u ^ 2 by
          rw [hu_sq, abs_of_neg hh0, abs_of_neg hαn]; field_simp [hα]]
        exact heisenberg_square_pos hn α hΩ hf_diff hX0 hY0 hball hu0 hu1 hCu
      · rw [show h = -2 * α * u ^ 2 by
          rw [hu_sq, abs_of_neg hh0, abs_of_pos hαp]; field_simp [hα]]
        exact heisenberg_square_neg hn α hΩ hf_diff hX0 hY0 hball hu0 hu1 hCu
    have hev : (fun h : ℝ ↦ f (ξ + h • et)) =ᶠ[𝓝 0] fun _ ↦ f ξ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) hconst_ball
    have hlin : HasDerivAt (fun h : ℝ ↦ ξ + h • et) et 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const et).const_add ξ
    have hfξ : HasFDerivAt f (fderiv ℝ f ξ) (ξ + (0 : ℝ) • et) := by
      simpa using (hf_diff.differentiableAt (hΩ.mem_nhds hξ)).hasFDerivAt
    exact (hfξ.comp_hasDerivAt 0 hlin).unique ((hasDerivAt_const 0 (f ξ)).congr_of_eventuallyEq hev)
  have hfd_zero : Ω.EqOn (fderiv ℝ f) 0 := by
    intro ξ hξ; change fderiv ℝ f ξ = 0
    have hdt := hdt_zero ξ hξ
    have hdx : ∀ j : Fin n, fderiv ℝ f ξ (EuclideanSpace.single ⟨j, by omega⟩ 1) = 0 := by
      intro j; have hx := hX_zero ξ hξ j
      rwa [heisenbergSignedVec_fst, map_add, map_smul, smul_eq_mul,
        show EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ) = et from rfl, hdt, mul_zero,
        add_zero] at hx
    have hdy : ∀ j : Fin n, fderiv ℝ f ξ (EuclideanSpace.single ⟨n + j, by omega⟩ 1) = 0 := by
      intro j; have hy := hY_zero ξ hξ j
      rwa [heisenbergSignedVec_snd, map_sub, map_smul, smul_eq_mul,
        show EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ) = et from rfl, hdt, mul_zero,
        sub_zero] at hy
    ext v
    have hv : ∑ k : Fin (2 * n + 1), v k • EuclideanSpace.single k (1 : ℝ) = v := by
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin (2 * n + 1)) ℝ).sum_repr v
    rw [← hv, map_sum]; simp only [map_smul, smul_eq_mul, zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk1 : (k : ℕ) < n
    · rw [show k = ⟨(⟨k, hk1⟩ : Fin n), by omega⟩ from rfl, hdx ⟨k, hk1⟩, mul_zero]
    · by_cases hk2 : (k : ℕ) < 2 * n
      · rw [show k = ⟨n + (⟨k - n, by omega⟩ : Fin n), by omega⟩ from by ext; simp; omega,
          hdy ⟨k - n, by omega⟩, mul_zero]
      · rw [show k = Fin.last (2 * n) from by ext; simp; omega,
          show EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ) = et from rfl, hdt, mul_zero]
  exact hΩ.exists_is_const_of_fderiv_eq_zero hconn hf_diff hfd_zero

/-- The **left-invariant** horizontal vector fields on $\mathbb{H}_n = \mathbb{R}^{2n+1}$:
$X_j^L = \partial_{x_j} - 2 y_j \partial_t$ ($k = j < n$) and
$Y_j^L = \partial_{y_j} + 2 x_j \partial_t$ ($k = n + j$). -/
def heisenbergLeftFields (n : ℕ) (k : Fin (2 * n)) (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
    (heisenbergSignedVec n (-2) k ξ)

/-- Definitional unfolding of `SubLaplacian.heisenbergLeftFields`. -/
theorem heisenbergLeftFields_def (n : ℕ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergLeftFields n k ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        (if hk : (k : ℕ) < n then
          EuclideanSpace.single ⟨k, by omega⟩ 1 -
            (2 * ξ ⟨n + k, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1
        else
          EuclideanSpace.single ⟨k, by omega⟩ 1 +
            (2 * ξ ⟨k - n, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  rw [heisenbergLeftFields, heisenbergSignedVec]; split_ifs <;> simp [sub_eq_add_neg, neg_mul]

/-- First-half evaluation of `heisenbergLeftFields`: $X_j^L = \partial_{x_j} - 2 y_j \partial_t$. -/
@[simp, grind =] theorem heisenbergLeftFields_fst (n : ℕ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergLeftFields n ⟨j, by omega⟩ ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        (EuclideanSpace.single ⟨j, by omega⟩ 1 -
          (2 * ξ ⟨n + j, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  rw [heisenbergLeftFields, heisenbergSignedVec_fst]; simp [sub_eq_add_neg, neg_mul]

/-- Second-half evaluation of `heisenbergLeftFields`:
$Y_j^L = \partial_{y_j} + 2 x_j \partial_t$. -/
@[simp, grind =] theorem heisenbergLeftFields_snd (n : ℕ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergLeftFields n ⟨n + j, by omega⟩ ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        (EuclideanSpace.single ⟨n + j, by omega⟩ 1 +
          (2 * ξ ⟨j, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  rw [heisenbergLeftFields, heisenbergSignedVec_snd]; simp [neg_mul, sub_neg_eq_add]

/-- The **right-invariant** horizontal vector fields on $\mathbb{H}_n = \mathbb{R}^{2n+1}$:
$X_j^R = \partial_{x_j} + 2 y_j \partial_t$
($k = j < n$) and $Y_j^R = \partial_{y_j} - 2 x_j \partial_t$ ($k = n + j$). -/
def heisenbergRightFields (n : ℕ) (k : Fin (2 * n)) (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
    (heisenbergSignedVec n 2 k ξ)

/-- Definitional unfolding of `SubLaplacian.heisenbergRightFields`. -/
theorem heisenbergRightFields_def (n : ℕ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergRightFields n k ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        (if hk : (k : ℕ) < n then
          EuclideanSpace.single ⟨k, by omega⟩ 1 +
            (2 * ξ ⟨n + k, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1
        else
          EuclideanSpace.single ⟨k, by omega⟩ 1 -
            (2 * ξ ⟨k - n, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  rw [heisenbergRightFields, heisenbergSignedVec]

/-- First-half evaluation of `heisenbergRightFields`:
$X_j^R = \partial_{x_j} + 2 y_j \partial_t$. -/
@[simp, grind =] theorem heisenbergRightFields_fst (n : ℕ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergRightFields n ⟨j, by omega⟩ ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        (EuclideanSpace.single ⟨j, by omega⟩ 1 +
          (2 * ξ ⟨n + j, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  rw [heisenbergRightFields, heisenbergSignedVec_fst]

/-- Second-half evaluation of `heisenbergRightFields`:
$Y_j^R = \partial_{y_j} - 2 x_j \partial_t$. -/
@[simp, grind =] theorem heisenbergRightFields_snd (n : ℕ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    heisenbergRightFields n ⟨n + j, by omega⟩ ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        (EuclideanSpace.single ⟨n + j, by omega⟩ 1 -
          (2 * ξ ⟨j, by omega⟩) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  rw [heisenbergRightFields, heisenbergSignedVec_snd]

/-- Each left-invariant Heisenberg field is real-analytic (`ContMDiff _ _ ⊤`). -/
theorem contMDiff_heisenbergLeftFields (n : ℕ) (k : Fin (2 * n)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))).tangent ⊤ (T% (heisenbergLeftFields n k)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_heisenbergSignedVec n (-2) k)

/-- Each right-invariant Heisenberg field is real-analytic (`ContMDiff _ _ ⊤`). -/
theorem contMDiff_heisenbergRightFields (n : ℕ) (k : Fin (2 * n)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))).tangent ⊤ (T% (heisenbergRightFields n k)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_heisenbergSignedVec n 2 k)

/-- Each left-invariant Heisenberg horizontal vector field is divergence-free. -/
theorem divergence_heisenbergLeftFields (n : ℕ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (heisenbergLeftFields n k) ξ = 0 := divergence_heisenbergSignedVec n (-2) k ξ

/-- Each right-invariant Heisenberg horizontal vector field is divergence-free. -/
theorem divergence_heisenbergRightFields (n : ℕ) (k : Fin (2 * n))
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (heisenbergRightFields n k) ξ = 0 := divergence_heisenbergSignedVec n 2 k ξ

/-- The formal $L^2$-adjoint of `heisenbergLeftFields n k` is `-horizDeriv`. -/
theorem fieldAdjoint_heisenbergLeftFields (n : ℕ) (k : Fin (2 * n))
    (g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fieldAdjoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) (heisenbergLeftFields n k) g ξ =
      -horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) (heisenbergLeftFields n k) g ξ :=
  fieldAdjoint_eq_neg_of_divergence_eq_zero (divergence_heisenbergLeftFields n k ξ)

/-- The formal $L^2$-adjoint of `heisenbergRightFields n k` is `-horizDeriv`. -/
theorem fieldAdjoint_heisenbergRightFields (n : ℕ) (k : Fin (2 * n))
    (g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fieldAdjoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) (heisenbergRightFields n k) g ξ =
      -horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) (heisenbergRightFields n k) g ξ :=
  fieldAdjoint_eq_neg_of_divergence_eq_zero (divergence_heisenbergRightFields n k ξ)

/-- Commutation relation for the left-invariant Heisenberg frame:
$[X_j^L, Y_j^L] = 4\,\partial_t$. -/
theorem mlieBracket_heisenbergLeftFields_fst_snd (n : ℕ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
        (heisenbergLeftFields n ⟨j, by omega⟩)
        (heisenbergLeftFields n ⟨n + j, by omega⟩) ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        ((4 : ℝ) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  unfold heisenbergLeftFields
  simpa [show (-2 : ℝ) * (-2) = 4 by norm_num] using
    mlieBracket_heisenbergSignedVec_fst_snd n (-2) j ξ

/-- Commutation relation for the right-invariant Heisenberg frame:
$[X_j^R, Y_j^R] = -4\,\partial_t$. -/
theorem mlieBracket_heisenbergRightFields_fst_snd (n : ℕ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
        (heisenbergRightFields n ⟨j, by omega⟩)
        (heisenbergRightFields n ⟨n + j, by omega⟩) ξ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ξ).symm
        ((-4 : ℝ) • EuclideanSpace.single (Fin.last (2 * n)) 1) := by
  unfold heisenbergRightFields
  simpa [show (-2 : ℝ) * 2 = -4 by norm_num] using
    mlieBracket_heisenbergSignedVec_fst_snd n 2 j ξ

/-- Every open preconnected domain in $\mathbb{H}_n$ ($n \ge 1$) supports $C^1$ horizontal
constancy for `heisenbergLeftFields n`. -/
theorem supportsHorizConstancy_heisenbergLeftFields {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    SupportsHorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (heisenbergLeftFields n) Ω :=
  supportsHorizConstancy_heisenbergSignedVec hn (by norm_num) hΩ hconn

/-- Every open preconnected domain in $\mathbb{H}_n$ ($n \ge 1$) supports $C^2$ horizontal
constancy for `heisenbergLeftFields n`. -/
theorem supportsC2HorizConstancy_heisenbergLeftFields {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    SupportsC2HorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (heisenbergLeftFields n) Ω :=
  (supportsHorizConstancy_heisenbergLeftFields hn hΩ hconn).supportsC2

/-- Every open preconnected domain in $\mathbb{H}_n$ ($n \ge 1$) supports $C^1$ horizontal
constancy for `heisenbergRightFields n`. -/
theorem supportsHorizConstancy_heisenbergRightFields {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    SupportsHorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (heisenbergRightFields n) Ω :=
  supportsHorizConstancy_heisenbergSignedVec hn (by norm_num) hΩ hconn

/-- Every open preconnected domain in $\mathbb{H}_n$ ($n \ge 1$) supports $C^2$ horizontal
constancy for `heisenbergRightFields n`. -/
theorem supportsC2HorizConstancy_heisenbergRightFields {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    SupportsC2HorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1)))
      (heisenbergRightFields n) Ω :=
  (supportsHorizConstancy_heisenbergRightFields hn hΩ hconn).supportsC2

end HeisenbergModel

end ModelFamilies

/-! ### 6. Witnesses and Sharpness -/

section Witnesses

/-- Non-proportional gradients produce strictly positive Picone density: at $p = 2$,
`gradPiconeL 2 1 e₀ 1 0 = 1`. -/
theorem gradPiconeL_pos_witness :
    gradPiconeL 2 1 (EuclideanSpace.single (0 : Fin 2) 1) 1 0 = 1 := by
  rw [gradPiconeL_two _ _ one_ne_zero]; simp [PiLp.norm_single]

/-- Sharpness witness for `0 < n` on Heisenberg: for `n = 0`, `heisenbergLeftFields 0` is empty,
so `ξ ↦ ξ 0` has zero horizontal gradient everywhere on `ℝ¹` without being constant. -/
theorem not_supportsHorizConstancy_heisenbergLeftFields_zero :
    ¬ SupportsHorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * 0 + 1)))
      (heisenbergLeftFields 0) Set.univ := by
  intro hconst
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ξ 0
  have hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) 1 f Set.univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.contMDiffOn
  have hgrad : ∀ ξ ∈ Set.univ,
      horizGradAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (heisenbergLeftFields 0) f ξ = 0 := by
    intro ξ _; ext k; exact Fin.elim0 k
  obtain ⟨c, hc⟩ := hconst f hf hgrad
  have h0 := hc (Set.mem_univ 0)
  have h1 := hc (Set.mem_univ (EuclideanSpace.single (0 : Fin 1) 1))
  simp only [f, PiLp.zero_apply, PiLp.single_eq_same] at h0 h1; linarith

/-- Sharpness witness for `IsPreconnected`: on the disconnected open set
`Ω = {x : EuclideanSpace ℝ (Fin 1) | x 0 ≠ 0}`, `euclideanFields 1` fails horizontal constancy. -/
theorem not_supportsHorizConstancy_euclideanFields_disconnected :
    ¬ SupportsHorizConstancy 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (euclideanFields 1)
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ≠ 0} := by
  intro hconst
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ≠ 0}
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if 0 < x 0 then 1 else 0
  have hev_fn : ∀ x ∈ Ω, ∃ c : ℝ, f =ᶠ[𝓝 x] fun _ ↦ c := by
    intro x hx
    rcases (hx : x 0 ≠ 0).lt_or_gt with hneg | hpos
    · refine ⟨0, Filter.eventually_of_mem
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).mem_nhds hneg)
        fun y hy ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, EuclideanSpace.coe_proj] at hy
      simp [f, not_lt.mpr hy.le]
    · refine ⟨1, Filter.eventually_of_mem
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mem_nhds hpos)
        fun y hy ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, EuclideanSpace.coe_proj] at hy
      simp [f, hy]
  have hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) 1 f Ω :=
    contMDiffOn_iff_contDiffOn.mpr fun x hx ↦ by
      obtain ⟨c, hc⟩ := hev_fn x hx
      exact (contDiffAt_const.congr_of_eventuallyEq hc).contDiffWithinAt
  have hgrad : ∀ x ∈ Ω,
      horizGradAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (euclideanFields 1) f x = 0 := by
    intro x hx; ext k; obtain ⟨c, hc⟩ := hev_fn x hx
    rw [horizGradAt_apply, horizDeriv_euclideanFields, hc.fderiv_eq, fderiv_const_apply]; simp
  obtain ⟨c, hc⟩ := hconst f hf hgrad
  have h1 := hc (show EuclideanSpace.single (0 : Fin 1) 1 ∈ Ω by simp [Ω])
  have h2 := hc (show EuclideanSpace.single (0 : Fin 1) (-1) ∈ Ω by simp [Ω])
  simp only [f, PiLp.single_eq_same] at h1 h2; norm_num at h1 h2; linarith

end Witnesses

end SubLaplacian

end
