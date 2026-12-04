/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.BrjunoMultiplier.Witnesses
public import PaperLib.Dynamics.LocalHolomorphicDynamics.SiegelDisk

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou
import PaperLib.Dynamics.LocalHolomorphicDynamics.SiegelLinearization
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Quadratic Siegel Disks, Parabolic Obstructions, and the Brjuno–Yoccoz Property

This module develops local holomorphic dynamics for the quadratic family
$P_\mu(z) = \mu z + z^2$ around the origin $0 \in \mathbb{C}$, combining univalent distortion
theory, parabolic Julia-set obstructions, Siegel–Brjuno linearization, Cremer periodic-point
accumulation, and hyperbolic Koenigs linearization. All results are proved under standard Lean
axioms.

- **Critical-point exclusion and Koebe conformal-radius bound**: every local analytic rotation
  disk $\psi \colon B(0, r_0) \to \mathbb{C}$ around an indifferent fixed point $z_0$ has
  nowhere-vanishing derivative $\psi'(w) \ne 0$ and avoids critical points of $f$; for
  $P_\mu(z) = \mu z + z^2$ with $\lVert \mu \rVert = 1$, the unique critical point $-\mu / 2$
  lies outside $\psi(B(0, r_0))$, and Koebe's $1/4$ theorem forces $r_0 \le 2$ (contrasted with
  the linear rotation $z \mapsto \mu z$, which admits rotation disks of every radius $r_0 > 0$).
- **Parabolic root-of-unity non-linearizability**: whenever $\mu^q = 1$ ($q \ge 1$), the origin
  lies in $\mathcal{J}(P_\mu)$ and admits neither a normalized Koenigs linearizer nor a local
  analytic rotation disk around $0$.
- **Quadratic Brjuno characterization predicate**: the pointwise predicate
  `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt` (linearizability of $P_\mu$ at $0$ iff $\mu$ is
  Brjuno), its necessity reduction via Siegel–Brjuno sufficiency, Fatou/Julia/rotation-disk
  equivalences, unconditional partial regimes (Brjuno, Diophantine, degree-$2$ Cremer, roots of
  unity, and superattracting $\mu = 0$), and hyperbolic sharpness refuting the equivalence whenever
  $\mu \ne 0$ and $\lVert \mu \rVert \ne 1$.

## Main definitions

- `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`: the pointwise quadratic Brjuno linearization
  equivalence predicate at $\mu \in \mathbb{C}$.

## Main results

- `PaperLib.Dynamics.IsLocalRotationDisk.deriv_ne_zero`,
  `PaperLib.Dynamics.IsLocalRotationDisk.deriv_apply_ne_zero`: nonvanishing of $\psi'(w)$ and
  $f'(\psi(w))$ on a local analytic rotation disk.
- `PaperLib.Dynamics.neg_div_two_notMem_image_of_isLocalRotationDisk_quadratic`,
  `PaperLib.Dynamics.radius_le_two_of_isLocalRotationDisk_quadratic`,
  `PaperLib.Dynamics.isLocalRotationDisk_mul_id_zero`: critical-point exclusion $-\mu / 2 \notin
  \psi(B(0, r_0))$, Koebe conformal-radius bound $r_0 \le 2$ for quadratic Siegel disks, and
  unbounded-radius contrast for linear rotations $z \mapsto \mu z$.
- `PaperLib.Dynamics.zero_mem_juliaSet_quadratic_of_pow_eq_one`,
  `PaperLib.Dynamics.not_exists_isKoenigsLinearizer_quadratic_of_pow_eq_one`,
  `PaperLib.Dynamics.not_exists_isLocalRotationDisk_quadratic_of_pow_eq_one`: parabolic
  root-of-unity Julia membership and non-linearizability for $P_\mu(z) = \mu z + z^2$.
- `PaperLib.Dynamics.hasQuadraticBrjunoEquivAt_iff_imp`,
  `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt.exists_isKoenigsLinearizer_iff`,
  `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt.isBrjunoMultiplier_of_isKoenigsLinearizer`,
  `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt.exists_isLocalRotationDisk_iff`,
  `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt.zero_mem_fatouSet_iff_isBrjunoMultiplier`,
  `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt.zero_mem_juliaSet_iff_not_isBrjunoMultiplier`:
  necessity reduction and dynamical equivalences for `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`.
- `PaperLib.Dynamics.IsBrjunoMultiplier.hasQuadraticBrjunoEquivAt`,
  `PaperLib.Dynamics.IsDiophantineMultiplier.hasQuadraticBrjunoEquivAt`,
  `PaperLib.Dynamics.IsCremerMultiplier.hasQuadraticBrjunoEquivAt`,
  `PaperLib.Dynamics.hasQuadraticBrjunoEquivAt_of_pow_eq_one`,
  `PaperLib.Dynamics.hasQuadraticBrjunoEquivAt_zero`,
  `PaperLib.Dynamics.not_hasQuadraticBrjunoEquivAt_of_norm_ne_one`: unconditional partial regimes,
  explicit positive/negative witnesses, and hyperbolic sharpness of $\lVert \mu \rVert = 1$.

## References

- C. L. Siegel, *Iteration of Analytic Functions*, Annals of Mathematics **43** (1942), no. 4,
  607–612, doi:10.2307/1968952.
- L. Carleson and T. W. Gamelin, *Complex Dynamics*, Springer, 1993,
  doi:10.1007/978-1-4612-4364-9.
- J.-C. Yoccoz, *Théorème de Siegel, nombres de Bruno et polynômes quadratiques*,
  Astérisque **231** (1995), 3–88.
- S. Marmi, P. Moussa, and J.-C. Yoccoz, *The Brjuno Functions and Their Regularity Properties*,
  Communications in Mathematical Physics **186** (1997), no. 2, 265–293,
  doi:10.1007/s002200050110.
- J. Milnor, *Dynamics in One Complex Variable*, Vieweg+Teubner Verlag, 2000,
  doi:10.1007/978-3-663-08092-3.
- X. Buff and A. Chéritat, *The Brjuno function continuously estimates the size of quadratic
  Siegel disks*, Annals of Mathematics **164** (2006), no. 1, 265–312,
  doi:10.4007/annals.2006.164.265.

## Tags

holomorphic dynamics, Siegel disk, Brjuno multiplier, Cremer point, Koebe theorem, quadratic map
-/

public section

open Dynamics Filter Function Metric Polynomial Set Topology

namespace PaperLib.Dynamics

/-! ### Quadratic polynomial helper lemmas -/

section QuadraticHelpers

private lemma quadratic_eq_eval (μ : ℂ) :
    (fun z : ℂ ↦ μ * z + z ^ 2) = (X ^ 2 + C μ * X : ℂ[X]).eval := by
  ext z
  simp [add_comm]

private lemma monic_quadraticPoly (μ : ℂ) : (X ^ 2 + C μ * X : ℂ[X]).Monic :=
  (monic_X_pow 2).add_of_left <| (degree_mul_le _ _).trans_lt <|
    (add_le_add degree_C_le degree_X.le).trans_lt (by rw [degree_X_pow]; norm_num)

private lemma natDegree_quadraticPoly (μ : ℂ) : (X ^ 2 + C μ * X : ℂ[X]).natDegree = 2 :=
  (natDegree_add_eq_left_of_natDegree_lt <| (natDegree_C_mul_le _ _).trans_lt <| by
    rw [natDegree_X, natDegree_X_pow]; norm_num).trans (natDegree_X_pow 2)

private lemma eval_zero_quadraticPoly (μ : ℂ) : (X ^ 2 + C μ * X : ℂ[X]).eval 0 = 0 := by
  simp

private lemma derivative_eval_zero_quadraticPoly (μ : ℂ) :
    (X ^ 2 + C μ * X : ℂ[X]).derivative.eval 0 = μ := by
  simp [derivative_pow]

private lemma differentiable_quadratic (μ : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ μ * z + z ^ 2) :=
  (differentiable_id.const_mul μ).add (differentiable_id.pow 2)

private lemma analyticAt_quadratic_zero (μ : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ μ * z + z ^ 2) 0 :=
  (analyticAt_const.fun_mul analyticAt_id).fun_add (analyticAt_id.fun_pow 2)

private lemma isFixedPt_quadratic_zero (μ : ℂ) :
    IsFixedPt (fun z : ℂ ↦ μ * z + z ^ 2) 0 := by
  simp [IsFixedPt]

private lemma hasDerivAt_quadratic (μ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ μ * w + w ^ 2) (μ + 2 * z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ μ * w) (μ * 1) z := (hasDerivAt_id z).const_mul μ
  have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) ((2 : ℂ) * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
  simpa using h1.fun_add h2

private lemma deriv_quadratic (μ z : ℂ) :
    deriv (fun w : ℂ ↦ μ * w + w ^ 2) z = μ + 2 * z :=
  (hasDerivAt_quadratic μ z).deriv

private lemma deriv_quadratic_zero (μ : ℂ) :
    deriv (fun w : ℂ ↦ μ * w + w ^ 2) 0 = μ := by
  simpa using deriv_quadratic μ 0

private lemma isIndifferentFixedPt_quadratic_zero {μ : ℂ} (hμ : ‖μ‖ = 1) :
    IsIndifferentFixedPt (fun z : ℂ ↦ μ * z + z ^ 2) 0 := by
  rw [isIndifferentFixedPt_iff]
  exact ⟨isFixedPt_quadratic_zero μ, (differentiable_quadratic μ) 0, by
    rw [deriv_quadratic_zero, hμ]⟩

end QuadraticHelpers

/-! ### Critical-point exclusion and Koebe conformal-radius bound -/

section SiegelKoebeBound

/-- The univalent parametrization $\psi$ of a local analytic rotation disk has nonvanishing complex
derivative at every point $w \in B(0, r_0)$. -/
theorem IsLocalRotationDisk.deriv_ne_zero {f ψ : ℂ → ℂ} {z₀ w : ℂ} {r₀ : ℝ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) (hw : w ∈ Metric.ball 0 r₀) :
    deriv ψ w ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn h.differentiableOn isOpen_ball h.injOn hw

/-- At every point $\psi(w)$ ($w \in B(0, r_0)$) inside a local analytic rotation disk around a
point $z_0$ with unimodular multiplier $\lVert f'(z_0) \rVert = 1$, if $f$ is
complex-differentiable at $\psi(w)$ then $f'(\psi(w)) \ne 0$. -/
theorem IsLocalRotationDisk.deriv_apply_ne_zero {f ψ : ℂ → ℂ} {z₀ w : ℂ} {r₀ : ℝ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) (hf : DifferentiableAt ℂ f (ψ w))
    (hnorm : ‖deriv f z₀‖ = 1) (hw : w ∈ Metric.ball 0 r₀) :
    deriv f (ψ w) ≠ 0 := by
  have hd_ne : deriv f z₀ ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)
  have hdw : deriv f z₀ * w ∈ Metric.ball (0 : ℂ) r₀ := by
    simpa [Metric.mem_ball, dist_zero_right, hnorm] using hw
  have hψw : HasDerivAt ψ (deriv ψ w) w := (h.analyticOnNhd w hw).differentiableAt.hasDerivAt
  have hψdw : HasDerivAt ψ (deriv ψ (deriv f z₀ * w)) (deriv f z₀ * w) :=
    (h.analyticOnNhd _ hdw).differentiableAt.hasDerivAt
  have hlhs : HasDerivAt (f ∘ ψ) (deriv f (ψ w) * deriv ψ w) w := hf.hasDerivAt.comp w hψw
  have hrhs : HasDerivAt (fun u : ℂ ↦ ψ (deriv f z₀ * u))
      (deriv ψ (deriv f z₀ * w) * deriv f z₀) w := by
    have hmul : HasDerivAt (fun u : ℂ ↦ deriv f z₀ * u) (deriv f z₀) w := by
      simpa using (hasDerivAt_id w).const_mul (deriv f z₀)
    exact hψdw.comp w hmul
  have hev : (f ∘ ψ) =ᶠ[𝓝 w] fun u : ℂ ↦ ψ (deriv f z₀ * u) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    exact h.apply_eq hu
  have hdeq : deriv f (ψ w) * deriv ψ w = deriv ψ (deriv f z₀ * w) * deriv f z₀ :=
    hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  have hprod_ne : deriv f (ψ w) * deriv ψ w ≠ 0 :=
    hdeq ▸ mul_ne_zero (IsLocalRotationDisk.deriv_ne_zero h hdw) hd_ne
  exact left_ne_zero_of_mul hprod_ne

/-- **Critical-point exclusion for quadratic Siegel disks**: if $\lVert \mu \rVert = 1$ and $\psi$
parametrizes a local analytic rotation disk of radius $r_0$ for $P_\mu(z) = \mu z + z^2$ around
$0$, then the critical point $-\mu / 2$ lies outside $\psi(B(0, r_0))$. -/
theorem neg_div_two_notMem_image_of_isLocalRotationDisk_quadratic {μ : ℂ} {ψ : ℂ → ℂ} {r₀ : ℝ}
    (hμ : ‖μ‖ = 1) (h : IsLocalRotationDisk (fun z : ℂ ↦ μ * z + z ^ 2) ψ 0 r₀) :
    -μ / 2 ∉ ψ '' Metric.ball 0 r₀ := by
  rintro ⟨w, hw, hψw⟩
  have hnorm : ‖deriv (fun z : ℂ ↦ μ * z + z ^ 2) 0‖ = 1 := by
    rw [deriv_quadratic_zero, hμ]
  have hd_ne : deriv (fun z : ℂ ↦ μ * z + z ^ 2) (ψ w) ≠ 0 :=
    IsLocalRotationDisk.deriv_apply_ne_zero h ((differentiable_quadratic μ) (ψ w)) hnorm hw
  apply hd_ne
  rw [hψw, deriv_quadratic]
  ring

/-- **Koebe conformal-radius bound for quadratic Siegel disks**: for any unimodular $\mu \in
\mathbb{C}$ ($\lVert \mu \rVert = 1$), every normalized local analytic rotation disk of radius
$r_0$ for $P_\mu(z) = \mu z + z^2$ around $0$ satisfies $r_0 \le 2$. -/
theorem radius_le_two_of_isLocalRotationDisk_quadratic {μ : ℂ} {ψ : ℂ → ℂ} {r₀ : ℝ}
    (hμ : ‖μ‖ = 1) (h : IsLocalRotationDisk (fun z : ℂ ↦ μ * z + z ^ 2) ψ 0 r₀) :
    r₀ ≤ 2 := by
  -- Step 1: Rescale `ψ` from `B(0, r₀)` to a normalized schlicht map `g` on the unit disk.
  have hr₀_pos : 0 < r₀ := h.radius_pos
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  let g : ℂ → ℂ := fun u ↦ (r₀ : ℂ)⁻¹ * ψ ((r₀ : ℂ) * u)
  have hmaps : MapsTo (fun u : ℂ ↦ (r₀ : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 r₀) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hcomp : DifferentiableOn ℂ (fun u : ℂ ↦ ψ ((r₀ : ℂ) * u)) (Metric.ball 0 1) :=
      h.differentiableOn.comp (differentiableOn_id.const_mul (r₀ : ℂ)) hmaps
    exact hcomp.const_mul (r₀ : ℂ)⁻¹
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hψ_eq : ψ ((r₀ : ℂ) * u₁) = ψ ((r₀ : ℂ) * u₂) :=
      mul_left_cancel₀ (inv_ne_zero hr₀_ne) heq
    exact mul_left_cancel₀ hr₀_ne (h.injOn (hmaps hu₁) (hmaps hu₂) hψ_eq)
  have hg0 : g 0 = 0 := by
    simp [g, h.map_zero]
  have hg_deriv0 : deriv g 0 = 1 := by
    have hψ0 : HasDerivAt ψ 1 ((r₀ : ℂ) * 0) := by
      simpa [mul_zero] using (h.deriv_zero ▸ h.analyticAt_zero.differentiableAt.hasDerivAt)
    have hmul : HasDerivAt (fun u : ℂ ↦ (r₀ : ℂ) * u) (r₀ : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r₀ : ℂ)
    have hcomp : HasDerivAt (fun u : ℂ ↦ ψ ((r₀ : ℂ) * u)) (1 * (r₀ : ℂ)) 0 :=
      hψ0.comp (0 : ℂ) hmul
    have hdg : HasDerivAt g ((r₀ : ℂ)⁻¹ * (1 * (r₀ : ℂ))) 0 := hcomp.const_mul (r₀ : ℂ)⁻¹
    rw [hdg.deriv, one_mul, inv_mul_cancel₀ hr₀_ne]
  have hg_sch : Complex.IsSchlicht g :=
    Complex.isSchlicht_iff.mpr ⟨hg_diff, hg_inj, hg0, hg_deriv0⟩
  -- Step 2: Transfer critical-point exclusion to `-μ / (2 r₀) ∉ g(B(0, 1))`.
  have hnot_mem : -μ / (2 * (r₀ : ℂ)) ∉ g '' Metric.ball 0 1 := by
    rintro ⟨u, hu, hgu⟩
    apply neg_div_two_notMem_image_of_isLocalRotationDisk_quadratic hμ h
    refine ⟨(r₀ : ℂ) * u, hmaps hu, ?_⟩
    have h1 : (r₀ : ℂ) * g u = ψ ((r₀ : ℂ) * u) := by
      dsimp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ hr₀_ne, one_mul]
    rw [← h1, hgu]
    field_simp [hr₀_ne]
  -- Step 3: Apply Koebe's 1/4 theorem to deduce `1 / 4 ≤ 1 / (2 r₀)`, i.e. `r₀ ≤ 2`.
  have hkoebe := Complex.one_fourth_le_norm_of_notMem_image_of_isSchlicht hg_sch hnot_mem
  have hnorm_val : ‖-μ / (2 * (r₀ : ℂ))‖ = 1 / (2 * r₀) := by
    rw [norm_div, norm_neg, hμ, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hr₀_pos.le]
  rw [hnorm_val] at hkoebe
  have h2r_pos : 0 < 2 * r₀ := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) h2r_pos] at hkoebe
  linarith

/-- Linear contrast witness: for any multiplier $\mu \in \mathbb{C}$ and every radius $r_0 > 0$,
the identity map parametrizes a local analytic rotation disk of radius $r_0$ for $z \mapsto \mu z$
around $0$ (in particular, even for $\lVert \mu \rVert = 1$, $r_0$ is unbounded above and can
exceed $2$). -/
theorem isLocalRotationDisk_mul_id_zero (μ : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsLocalRotationDisk (fun z : ℂ ↦ μ * z) id 0 r₀ := by
  have hd : deriv (fun z : ℂ ↦ μ * z) 0 = μ := by simp
  rw [isLocalRotationDisk_iff]
  refine ⟨hr₀, analyticOnNhd_id, Set.injOn_id _, rfl, deriv_id (0 : ℂ), fun w _ ↦ ?_⟩
  simp [hd]

end SiegelKoebeBound

/-! ### Parabolic root-of-unity obstruction for quadratic polynomials -/

section ParabolicObstruction

private lemma norm_eq_one_of_pow_eq_one {μ : ℂ} {q : ℕ} (hq : 1 ≤ q) (hμq : μ ^ q = 1) :
    ‖μ‖ = 1 := by
  have hpow : ‖μ‖ ^ q = 1 := by rw [← norm_pow, hμq, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) (by omega)).mp hpow

/-- **Parabolic Julia-set membership for quadratic polynomials**: if $\mu^q = 1$ for some integer
$q \ge 1$, then the origin lies in the Julia set of $P_\mu(z) = \mu z + z^2$. -/
theorem zero_mem_juliaSet_quadratic_of_pow_eq_one {μ : ℂ} {q : ℕ} (hq : 1 ≤ q) (hμq : μ ^ q = 1) :
    (0 : ℂ) ∈ juliaSet (fun z : ℂ ↦ μ * z + z ^ 2) := by
  rw [quadratic_eq_eval μ]
  have hpar : IsParabolicPeriodicPt (X ^ 2 + C μ * X : ℂ[X]).eval 1 0 := by
    rw [isParabolicPeriodicPt_one_iff, isParabolicFixedPt_iff, ← quadratic_eq_eval μ]
    exact ⟨isFixedPt_quadratic_zero μ, (differentiable_quadratic μ) 0,
      q, by omega, by rw [deriv_quadratic_zero, hμq]⟩
  exact Polynomial.mem_juliaSet_of_isParabolicPeriodicPt
    (by rw [natDegree_quadraticPoly]) hpar

/-- **Parabolic Koenigs non-linearizability for quadratic polynomials**: if $\mu^q = 1$ for some
integer $q \ge 1$, then $P_\mu(z) = \mu z + z^2$ admits no normalized Koenigs linearizer at
$0$. -/
theorem not_exists_isKoenigsLinearizer_quadratic_of_pow_eq_one {μ : ℂ} {q : ℕ}
    (hq : 1 ≤ q) (hμq : μ ^ q = 1) :
    ¬ ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0 := by
  have hind := isIndifferentFixedPt_quadratic_zero (norm_eq_one_of_pow_eq_one hq hμq)
  exact (hind.not_exists_isKoenigsLinearizer_iff_mem_juliaSet (differentiable_quadratic μ)).mpr
    (zero_mem_juliaSet_quadratic_of_pow_eq_one hq hμq)

/-- **Parabolic rotation-disk exclusion for quadratic polynomials**: if $\mu^q = 1$ for some
integer $q \ge 1$, then $P_\mu(z) = \mu z + z^2$ admits no local analytic rotation disk around
$0$. -/
theorem not_exists_isLocalRotationDisk_quadratic_of_pow_eq_one {μ : ℂ} {q : ℕ}
    (hq : 1 ≤ q) (hμq : μ ^ q = 1) :
    ¬ ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk (fun z : ℂ ↦ μ * z + z ^ 2) ψ 0 r₀ := by
  have hind := isIndifferentFixedPt_quadratic_zero (norm_eq_one_of_pow_eq_one hq hμq)
  rw [← hind.exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk
    (analyticAt_quadratic_zero μ)]
  exact not_exists_isKoenigsLinearizer_quadratic_of_pow_eq_one hq hμq

end ParabolicObstruction

/-! ### Quadratic Brjuno–Yoccoz characterization predicates -/

section QuadraticBrjunoPredicates

/-- A complex parameter $\mu \in \mathbb{C}$ satisfies the quadratic Brjuno linearization
equivalence if $P_\mu(z) = \mu z + z^2$ admits a normalized Koenigs linearizer at $0$ if and only
if $\mu$ is a Brjuno multiplier. -/
@[expose] def HasQuadraticBrjunoEquivAt (μ : ℂ) : Prop :=
  (∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0) ↔ IsBrjunoMultiplier μ

/-- Definitional equality expanding `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ`. -/
theorem hasQuadraticBrjunoEquivAt_def (μ : ℂ) :
    HasQuadraticBrjunoEquivAt μ =
      ((∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0) ↔
        IsBrjunoMultiplier μ) := rfl

/-- Characterization of `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ`. -/
theorem hasQuadraticBrjunoEquivAt_iff {μ : ℂ} :
    HasQuadraticBrjunoEquivAt μ ↔
      ((∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0) ↔
        IsBrjunoMultiplier μ) := Iff.rfl

/-- **Necessity reduction for `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`**: by the Siegel–Brjuno
linearization theorem, the quadratic Brjuno linearization equivalence holds at $\mu \in \mathbb{C}$
if and only if existence of a normalized Koenigs linearizer of $P_\mu(z) = \mu z + z^2$ at $0$
implies that $\mu$ is a Brjuno multiplier. -/
theorem hasQuadraticBrjunoEquivAt_iff_imp {μ : ℂ} :
    HasQuadraticBrjunoEquivAt μ ↔
      ((∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0) →
        IsBrjunoMultiplier μ) := by
  rw [hasQuadraticBrjunoEquivAt_iff]
  refine ⟨fun h ↦ h.mp, fun hmp ↦ ⟨hmp, fun hb ↦ ?_⟩⟩
  have hbd : IsBrjunoMultiplier (deriv (fun z : ℂ ↦ μ * z + z ^ 2) 0) := by
    rwa [deriv_quadratic_zero]
  exact hbd.exists_isKoenigsLinearizer (analyticAt_quadratic_zero μ) (isFixedPt_quadratic_zero μ)

namespace HasQuadraticBrjunoEquivAt

/-- Under `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ`, $P_\mu(z) = \mu z + z^2$ admits a
normalized Koenigs linearizer at $0$ if and only if $\mu$ is a Brjuno multiplier. -/
theorem exists_isKoenigsLinearizer_iff {μ : ℂ} (h : HasQuadraticBrjunoEquivAt μ) :
    (∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0) ↔ IsBrjunoMultiplier μ :=
  hasQuadraticBrjunoEquivAt_iff.mp h

/-- Under `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ`, any normalized Koenigs linearizer of
$P_\mu(z) = \mu z + z^2$ at $0$ forces $\mu$ to be a Brjuno multiplier. -/
theorem isBrjunoMultiplier_of_isKoenigsLinearizer {μ : ℂ} {φ : ℂ → ℂ}
    (h : HasQuadraticBrjunoEquivAt μ)
    (hφ : IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0) :
    IsBrjunoMultiplier μ :=
  h.exists_isKoenigsLinearizer_iff.mp ⟨φ, hφ⟩

/-- Under `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ` with $\lVert \mu \rVert = 1$,
$P_\mu(z) = \mu z + z^2$ admits a local analytic rotation disk around $0$ if and only if $\mu$ is a
Brjuno multiplier. -/
theorem exists_isLocalRotationDisk_iff {μ : ℂ} (h : HasQuadraticBrjunoEquivAt μ) (hμ : ‖μ‖ = 1) :
    (∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk (fun z : ℂ ↦ μ * z + z ^ 2) ψ 0 r₀) ↔
      IsBrjunoMultiplier μ := by
  have hind := isIndifferentFixedPt_quadratic_zero hμ
  rw [← hind.exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk
    (analyticAt_quadratic_zero μ)]
  exact h.exists_isKoenigsLinearizer_iff

/-- Under `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ` with $\lVert \mu \rVert = 1$, the origin
belongs to the Fatou set $\mathcal{F}(P_\mu)$ if and only if $\mu$ is a Brjuno multiplier. -/
theorem zero_mem_fatouSet_iff_isBrjunoMultiplier {μ : ℂ} (h : HasQuadraticBrjunoEquivAt μ)
    (hμ : ‖μ‖ = 1) :
    (0 : ℂ) ∈ fatouSet (fun z : ℂ ↦ μ * z + z ^ 2) ↔ IsBrjunoMultiplier μ := by
  have hind := isIndifferentFixedPt_quadratic_zero hμ
  rw [← hind.exists_isKoenigsLinearizer_iff_mem_fatouSet (differentiable_quadratic μ)]
  exact h.exists_isKoenigsLinearizer_iff

/-- Under `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ` with $\lVert \mu \rVert = 1$, the origin
belongs to the Julia set $\mathcal{J}(P_\mu)$ if and only if $\mu$ is not a Brjuno multiplier. -/
theorem zero_mem_juliaSet_iff_not_isBrjunoMultiplier {μ : ℂ} (h : HasQuadraticBrjunoEquivAt μ)
    (hμ : ‖μ‖ = 1) :
    (0 : ℂ) ∈ juliaSet (fun z : ℂ ↦ μ * z + z ^ 2) ↔ ¬ IsBrjunoMultiplier μ := by
  rw [mem_juliaSet_iff, h.zero_mem_fatouSet_iff_isBrjunoMultiplier hμ]

end HasQuadraticBrjunoEquivAt

end QuadraticBrjunoPredicates

/-! ### Unconditional partial regimes and hyperbolic sharpness -/

section PartialRegimesAndSharpness

/-- Unconditional Brjuno regime: every Brjuno multiplier satisfies
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`. -/
theorem IsBrjunoMultiplier.hasQuadraticBrjunoEquivAt {μ : ℂ} (h : IsBrjunoMultiplier μ) :
    HasQuadraticBrjunoEquivAt μ :=
  hasQuadraticBrjunoEquivAt_iff_imp.mpr fun _ ↦ h

/-- Unconditional Diophantine regime: every Diophantine multiplier satisfies
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`. -/
theorem IsDiophantineMultiplier.hasQuadraticBrjunoEquivAt {μ : ℂ}
    (h : IsDiophantineMultiplier μ) : HasQuadraticBrjunoEquivAt μ :=
  IsBrjunoMultiplier.hasQuadraticBrjunoEquivAt h.isBrjunoMultiplier

private lemma monic_polyIterate {P : ℂ[X]} (hmon : P.Monic) (hd : 1 ≤ P.natDegree) (q : ℕ) :
    (P.polyIterate q).Monic := by
  induction q with
  | zero =>
    rw [polyIterate_zero]
    exact monic_X
  | succ q ih =>
    rw [polyIterate_succ, Monic.def, leadingCoeff_comp]
    · rw [hmon.leadingCoeff, ih.leadingCoeff, one_pow, one_mul]
    · rw [natDegree_polyIterate]
      exact (pow_pos (by omega : 0 < P.natDegree) q).ne'

private lemma eval_zero_polyIterate {P : ℂ[X]} (hP0 : P.eval 0 = 0) (q : ℕ) :
    (P.polyIterate q).eval 0 = 0 := by
  rw [eval_polyIterate]
  exact ((show IsFixedPt (fun w : ℂ ↦ P.eval w) 0 from hP0).iterate q).eq

private lemma eval_derivative_polyIterate_zero {P : ℂ[X]} (hP0 : P.eval 0 = 0) (q : ℕ) :
    (P.polyIterate q).derivative.eval 0 = (P.derivative.eval 0) ^ q := by
  have hfix : IsFixedPt (fun w : ℂ ↦ P.eval w) 0 := hP0
  rw [eval_derivative_polyIterate]
  have hconst : ∀ i ∈ Finset.range q,
      P.derivative.eval ((fun y : ℂ ↦ P.eval y)^[i] 0) = P.derivative.eval 0 := by
    intro i _
    rw [(hfix.iterate i).eq]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]

private lemma exists_monic_cofactor_sub_X {Q : ℂ[X]} {D : ℕ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = D) (hD : 2 ≤ D) (hQ0 : Q.eval 0 = 0) :
    ∃ R : ℂ[X], Q - X = X * R ∧ R.Monic ∧ R.natDegree = D - 1 ∧
      R.eval 0 = Q.derivative.eval 0 - 1 := by
  have hsub_eval : (Q - X).eval 0 = 0 := by simp [hQ0]
  have hdvd : (X : ℂ[X]) ∣ Q - X := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  obtain ⟨R, hR⟩ := hdvd
  have hlt : (X : ℂ[X]).degree < Q.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, degree_X, hdeg]
    exact_mod_cast (by omega : 1 < D)
  have hmon_sub : (Q - X).Monic := hmon.sub_of_left hlt
  have hmon_mul : (X * R).Monic := hR ▸ hmon_sub
  have hR_mon : R.Monic := monic_X.of_mul_monic_left hmon_mul
  have hdeg_sub : (Q - X).natDegree = D := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hdeg
    · rw [natDegree_X, hdeg]; omega
  have hdeg_mul : (X * R).natDegree = 1 + R.natDegree := by
    rw [monic_X.natDegree_mul hR_mon, natDegree_X]
  have hR_deg : R.natDegree = D - 1 := by
    have : D = 1 + R.natDegree := by rw [← hdeg_sub, hR, hdeg_mul]
    omega
  have hderiv : (Q - X).derivative.eval 0 = (X * R).derivative.eval 0 :=
    congr_arg (fun S : ℂ[X] ↦ S.derivative.eval 0) hR
  have hR0 : R.eval 0 = Q.derivative.eval 0 - 1 := by
    simp only [derivative_sub, derivative_X, derivative_mul, one_mul, eval_sub, eval_one,
      eval_add, eval_mul, eval_X, zero_mul, add_zero] at hderiv
    exact hderiv.symm
  exact ⟨R, hR, hR_mon, hR_deg, hR0⟩

private lemma exists_root_norm_lt_of_monic {R : ℂ[X]} {N : ℕ} {ε : ℝ}
    (hmon : R.Monic) (hdeg : R.natDegree = N) (hR0 : R.eval 0 ≠ 0)
    (hε : 0 < ε) (hn : ‖R.eval 0‖ < ε ^ N) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < ε ∧ R.eval z = 0 := by
  have hsp : R.Splits := IsAlgClosed.splits R
  have hcard : R.roots.card = N := by rw [← hsp.natDegree_eq_card_roots, hdeg]
  have heval : R.eval 0 = (R.roots.map (fun r : ℂ ↦ (0 : ℂ) - r)).prod :=
    hsp.eval_eq_prod_roots_of_monic hmon 0
  have hprod_norm : (R.roots.map norm).prod = ‖R.eval 0‖ := by
    rw [heval, Multiset.norm_prod_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ ↦ by simp
  by_contra! hall
  have hle_root : ∀ r ∈ R.roots, ε ≤ ‖r‖ := by
    intro r hr
    have hr_root : R.eval r = 0 := isRoot_of_mem_roots hr
    have hr_ne : r ≠ 0 := fun hr0 ↦ hR0 (hr0 ▸ hr_root)
    by_contra hlt
    exact hall r hr_ne (lt_of_not_ge hlt) hr_root
  have hpow_le : ε ^ N ≤ (R.roots.map norm).prod := by
    have hrep : ε ^ N = (R.roots.map (Function.const ℂ ε)).prod := by
      rw [Multiset.map_const, Multiset.prod_replicate, hcard]
    rw [hrep]
    exact Multiset.prod_map_le_prod_map₀ (Function.const ℂ ε) norm (fun _ _ ↦ hε.le) hle_root
  linarith [hpow_le, hprod_norm]

private lemma not_exists_isKoenigsLinearizer_eval_zero_of_isCremerMultiplier
    {d : ℕ} {μ : ℂ} {P : ℂ[X]}
    (hcr : IsCremerMultiplier d μ) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hP0 : P.eval 0 = 0) (hP'0 : P.derivative.eval 0 = μ) :
    ¬ ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z ↦ P.eval z) φ 0 := by
  -- Step 1: Convert a hypothetical linearizer into an open rotation disk containing `B(0, ε)`.
  obtain ⟨hd, hnorm, hpow_ne, hexists⟩ := isCremerMultiplier_iff.mp hcr
  have hirr : IsIrrationallyIndifferentFixedPt (fun z ↦ P.eval z) 0 := by
    rw [isIrrationallyIndifferentFixedPt_iff_explicit]
    have hderiv : deriv (fun z : ℂ ↦ P.eval z) 0 = μ := by
      rw [Polynomial.deriv, hP'0]
    refine ⟨hP0, P.differentiableAt, ?_, ?_⟩
    · rw [hderiv, hnorm]
    · intro m hm
      rw [hderiv]
      exact hpow_ne m hm
  have hf_an : AnalyticAt ℂ (fun z : ℂ ↦ P.eval z) 0 :=
    (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
  rw [hirr.isIndifferentFixedPt.exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk hf_an]
  rintro ⟨r₀, ψ, hψ⟩
  have hopen : IsOpen (ψ '' Metric.ball 0 r₀) := hψ.isOpen_image_ball le_rfl
  have hmem0 : (0 : ℂ) ∈ ψ '' Metric.ball 0 r₀ := hψ.center_mem_image hψ.radius_pos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  -- Step 2: Choose a Cremer small-divisor period `q` yielding a nonzero `q`-periodic point.
  obtain ⟨q, hq1, hq_lt⟩ := hexists ε hε
  have hd1 : 1 ≤ P.natDegree := by omega
  have hdq : 2 ≤ d ^ q := by
    calc
      2 ≤ d ^ 1 := by simpa using hd
      _ ≤ d ^ q := Nat.pow_le_pow_right (by omega) hq1
  let Q : ℂ[X] := P.polyIterate q
  have hQ_mon : Q.Monic := monic_polyIterate hmon hd1 q
  have hQ_deg : Q.natDegree = d ^ q := by rw [natDegree_polyIterate, hdeg]
  have hQ0 : Q.eval 0 = 0 := eval_zero_polyIterate hP0 q
  have hQ'0 : Q.derivative.eval 0 = μ ^ q := by
    rw [eval_derivative_polyIterate_zero hP0 q, hP'0]
  obtain ⟨R, hR, hR_mon, hR_deg, hR0⟩ := exists_monic_cofactor_sub_X hQ_mon hQ_deg hdq hQ0
  have hR0_eq : R.eval 0 = μ ^ q - 1 := by rw [hR0, hQ'0]
  have hR0_ne : R.eval 0 ≠ 0 := by
    rw [hR0_eq]
    exact sub_ne_zero.mpr (hpow_ne q hq1)
  have hR0_lt : ‖R.eval 0‖ < ε ^ (d ^ q - 1) := by rwa [hR0_eq]
  obtain ⟨z, hz_ne, hz_lt, hz_root⟩ :=
    exists_root_norm_lt_of_monic hR_mon hR_deg hR0_ne hε hR0_lt
  have hsub_z : (Q - X).eval z = 0 := by
    rw [hR, eval_mul, eval_X, hz_root, mul_zero]
  have hQz : Q.eval z = z := by
    rw [eval_sub, eval_X] at hsub_z
    exact sub_eq_zero.mp hsub_z
  have hper : Function.IsPeriodicPt (fun w : ℂ ↦ P.eval w) q z := by
    change (fun w : ℂ ↦ P.eval w)^[q] z = z
    rw [← eval_polyIterate]
    exact hQz
  -- Step 3: Contradict the uniqueness of fixed points inside an irrational rotation disk.
  have hz_mem : z ∈ ψ '' Metric.ball 0 r₀ := hball (by simpa [Metric.mem_ball] using hz_lt)
  exact hz_ne (hψ.eq_of_isPeriodicPt_mem_image hirr.norm_deriv_eq_one
    (hirr.deriv_pow_ne_one hq1) hz_mem hper)

/-- Unconditional Cremer regime: every degree-$2$ Cremer multiplier satisfies
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`. -/
theorem IsCremerMultiplier.hasQuadraticBrjunoEquivAt {μ : ℂ} (h : IsCremerMultiplier 2 μ) :
    HasQuadraticBrjunoEquivAt μ := by
  rw [hasQuadraticBrjunoEquivAt_iff_imp]
  intro hlin
  exfalso
  rw [quadratic_eq_eval μ] at hlin
  exact not_exists_isKoenigsLinearizer_eval_zero_of_isCremerMultiplier h (monic_quadraticPoly μ)
    (natDegree_quadraticPoly μ) (eval_zero_quadraticPoly μ)
    (derivative_eval_zero_quadraticPoly μ) hlin

/-- Unconditional parabolic regime: every root of unity $\mu^q = 1$ ($q \ge 1$) satisfies
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`. -/
theorem hasQuadraticBrjunoEquivAt_of_pow_eq_one {μ : ℂ} {q : ℕ} (hq : 1 ≤ q) (hμq : μ ^ q = 1) :
    HasQuadraticBrjunoEquivAt μ :=
  hasQuadraticBrjunoEquivAt_iff_imp.mpr fun hlin ↦
    False.elim (not_exists_isKoenigsLinearizer_quadratic_of_pow_eq_one hq hμq hlin)

/-- Unconditional superattracting regime: the parameter $\mu = 0$ satisfies
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt 0`. -/
theorem hasQuadraticBrjunoEquivAt_zero : HasQuadraticBrjunoEquivAt 0 := by
  rw [hasQuadraticBrjunoEquivAt_iff_imp]
  rintro ⟨φ, hφ⟩
  exfalso
  have hsq : IsKoenigsLinearizer (fun z : ℂ ↦ z ^ 2) φ 0 := by
    simpa only [zero_mul, zero_add] using hφ
  exact not_exists_isKoenigsLinearizer_sq ⟨φ, hsq⟩

/-- Concrete Diophantine/Brjuno positive witness:
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt Dynamics.sqrtTwoMultiplier`. -/
theorem hasQuadraticBrjunoEquivAt_sqrtTwoMultiplier :
    HasQuadraticBrjunoEquivAt sqrtTwoMultiplier :=
  IsBrjunoMultiplier.hasQuadraticBrjunoEquivAt isBrjunoMultiplier_sqrtTwoMultiplier

/-- Concrete Cremer positive witness:
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt (Dynamics.cremerMultiplier 2)`. -/
theorem hasQuadraticBrjunoEquivAt_cremerMultiplier_two :
    HasQuadraticBrjunoEquivAt (cremerMultiplier 2) :=
  IsCremerMultiplier.hasQuadraticBrjunoEquivAt (isCremerMultiplier_cremerMultiplier (le_refl 2))

/-- Non-vacuity witness for `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`. -/
theorem exists_hasQuadraticBrjunoEquivAt : ∃ μ : ℂ, HasQuadraticBrjunoEquivAt μ :=
  ⟨sqrtTwoMultiplier, hasQuadraticBrjunoEquivAt_sqrtTwoMultiplier⟩

/-- **Hyperbolic sharpness of the unit-circle hypothesis**: for every $\mu \in \mathbb{C}$ with
$\mu \ne 0$ and $\lVert \mu \rVert \ne 1$, $P_\mu(z) = \mu z + z^2$ admits a normalized Koenigs
linearizer at $0$ while $\mu$ is not a Brjuno multiplier, so
`PaperLib.Dynamics.HasQuadraticBrjunoEquivAt μ` fails. -/
theorem not_hasQuadraticBrjunoEquivAt_of_norm_ne_one {μ : ℂ} (hμ0 : μ ≠ 0) (hμ1 : ‖μ‖ ≠ 1) :
    ¬ HasQuadraticBrjunoEquivAt μ := by
  intro h
  have hlin : ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ μ * z + z ^ 2) φ 0 :=
    exists_isKoenigsLinearizer_of_norm_deriv_ne_one (analyticAt_quadratic_zero μ)
      (isFixedPt_quadratic_zero μ) (by rw [deriv_quadratic_zero]; exact norm_pos_iff.mpr hμ0)
      (by rw [deriv_quadratic_zero]; exact hμ1)
  have hb : IsBrjunoMultiplier μ := (hasQuadraticBrjunoEquivAt_iff.mp h).mp hlin
  exact hμ1 (isBrjunoMultiplier_iff.mp hb).1

/-- Concrete hyperbolic negative witness:
`¬ PaperLib.Dynamics.HasQuadraticBrjunoEquivAt (1 / 2)`. -/
theorem not_hasQuadraticBrjunoEquivAt_half : ¬ HasQuadraticBrjunoEquivAt (1 / 2) :=
  not_hasQuadraticBrjunoEquivAt_of_norm_ne_one (by norm_num) (by norm_num)

/-- Non-tautology witness for `PaperLib.Dynamics.HasQuadraticBrjunoEquivAt`. -/
theorem exists_not_hasQuadraticBrjunoEquivAt : ∃ μ : ℂ, ¬ HasQuadraticBrjunoEquivAt μ :=
  ⟨1 / 2, not_hasQuadraticBrjunoEquivAt_half⟩

end PartialRegimesAndSharpness

end PaperLib.Dynamics
