module

public import PaperLib.Analysis.ODE.Sturm

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Perturbative Fundamental Solutions for Radial Sturm–Liouville Equations

This module develops the general theory of radial Sturm–Liouville second-order linear differential
equations on $(0, \infty)$ for arbitrary real dimension $d \in \mathbb{R}$ and continuous potential
$W \colon (0, \infty) \to \mathbb{R}$,
$$u''(r) + \frac{d - 1}{r} u'(r) - W(r) u(r) = 0, \qquad r > 0,$$
together with global initial-value well-posedness, weighted Wronskian invariance, and four-regime
Banach-contraction perturbative fundamental solution theorems around a nonvanishing comparison
solution $U$ solving $U'' + \frac{d - 1}{r} U' - Q(r) U = 0$ on $I = (0, a]$ or $I = [a, \infty)$.

Writing $u = U(1 + h)$ reduces the radial equation to the divergence-form perturbation equation
$(r^{d - 1} U(r)^2 h'(r))' = \rho(r)(1 + h(r))$, where
$\rho(\tau) = \tau^{d - 1}(W(\tau) - Q(\tau)) U(\tau)^2$. Integrating twice with appropriate
endpoint choices at $0$ or $\infty$ yields affine contraction operators on spaces of bounded
continuous functions, producing local $C^2$ corrections $h$ with explicit pointwise bounds on both
$|h(r)|$ and $|h'(r)|$, which extend uniquely to global $C^2$ solutions on $(0, \infty)$ via the
logarithmic reparametrization $r = \mathrm{e}^t$ and `TauCeti.existsUnique_hasDerivAt_clm_add`.

## Main declarations

- `ODE.IsRadialSturmSolOn`, `ODE.IsRadialSturmSol`, `ODE.isRadialSturmSol_iff_on`,
  `ODE.IsRadialSturmSol.contDiffOn_two`, `ODE.IsRadialSturmSolOn.isSturmLiouvilleSolOn`:
  local and global solution predicates, linear closure, $C^2$ regularity, and Sturm–Liouville
  quasi-derivative correspondence.
- `ODE.hasDerivAt_radialWronskian`, `ODE.IsRadialSturmSolOn.radialWronskian_eq`,
  `ODE.IsRadialSturmSol.radialWronskian_eq`: weighted Wronskian invariance
  $\frac{d}{dr}\bigl(r^{d - 1}(u_1' u_2 - u_1 u_2')\bigr) = 0$ on $(0, \infty)$.
- `ODE.eqOn_of_isRadialSturmSolOn`, `ODE.eqOn_of_isRadialSturmSol`,
  `ODE.exists_isRadialSturmSol`, `ODE.exists_isRadialSturmSol_agree_on`: global IVP existence,
  uniqueness, and local-to-global extension on $(0, \infty)$.
- `ODE.radialSturmPerturbDensity`, `ODE.isRadialSturmSolOn_mul_one_add_of_divergence`:
  perturbation density $\rho$ and divergence-form reduction for $u = U(1 + h)$.
- `ODE.exists_radialSturm_perturb_zero_of_integrable`,
  `ODE.exists_radialSturm_perturb_zero_of_tail_integrable`,
  `ODE.exists_radialSturm_perturb_atTop_of_prefix_integrable`,
  `ODE.exists_radialSturm_perturb_atTop_of_integrable`: all four perturbative fundamental solution
  theorems near $0$ and $\infty$ with quantitative $h$ and $h'$ bounds.
- `ODE.exists_radialSturm_witnesses`, `ODE.exists_radialSturm_perturb_witness`: nontrivial
  positive, negative, and perturbation non-vacuity witnesses.
-/

public section

open Set Filter MeasureTheory BoundedContinuousFunction
open scoped Topology NNReal

namespace ODE

/-! ### Radial Sturm–Liouville Solution Predicates and Wronskian Invariance -/

section RadialSturmDefs

/-- A pair `(u, u')` solves the radial Sturm–Liouville equation
`u'' + ((d - 1) / r) u' - W(r) u = 0` on a subset `I ⊆ ℝ` if at every `r ∈ I`, `u` has derivative
`u' r` within `I` and `u'` has derivative `W r * u r - ((d - 1) / r) * u' r` within `I`. -/
def IsRadialSturmSolOn (d : ℝ) (W : ℝ → ℝ) (I : Set ℝ) (u u' : ℝ → ℝ) : Prop :=
  ∀ r ∈ I, HasDerivWithinAt u (u' r) I r ∧
    HasDerivWithinAt u' (W r * u r - (d - 1) / r * u' r) I r

/-- Definitional unfolding of `ODE.IsRadialSturmSolOn`. -/
theorem isRadialSturmSolOn_def (d : ℝ) (W : ℝ → ℝ) (I : Set ℝ) (u u' : ℝ → ℝ) :
    IsRadialSturmSolOn d W I u u' =
      (∀ r ∈ I, HasDerivWithinAt u (u' r) I r ∧
        HasDerivWithinAt u' (W r * u r - (d - 1) / r * u' r) I r) := by rfl

/-- Characterization of `ODE.IsRadialSturmSolOn` by pointwise derivatives within `I`. -/
@[simp, grind =]
theorem isRadialSturmSolOn_iff {d : ℝ} {W : ℝ → ℝ} {I : Set ℝ} {u u' : ℝ → ℝ} :
    IsRadialSturmSolOn d W I u u' ↔
      ∀ r ∈ I, HasDerivWithinAt u (u' r) I r ∧
        HasDerivWithinAt u' (W r * u r - (d - 1) / r * u' r) I r := by rfl

/-- A pair `(u, u')` is a global solution of the radial Sturm–Liouville equation
`u'' + ((d - 1) / r) u' - W(r) u = 0` on `(0, ∞)` if at every `r > 0`, `u` has derivative `u' r`
and `u'` has derivative `W r * u r - ((d - 1) / r) * u' r`. -/
def IsRadialSturmSol (d : ℝ) (W u u' : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (u' r) r ∧
    HasDerivAt u' (W r * u r - (d - 1) / r * u' r) r

/-- Definitional unfolding of `ODE.IsRadialSturmSol`. -/
theorem isRadialSturmSol_def (d : ℝ) (W u u' : ℝ → ℝ) :
    IsRadialSturmSol d W u u' =
      (∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (u' r) r ∧
        HasDerivAt u' (W r * u r - (d - 1) / r * u' r) r) := by rfl

/-- Characterization of `ODE.IsRadialSturmSol` by pointwise derivatives on `Ioi 0`. -/
@[simp, grind =]
theorem isRadialSturmSol_iff {d : ℝ} {W u u' : ℝ → ℝ} :
    IsRadialSturmSol d W u u' ↔
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (u' r) r ∧
        HasDerivAt u' (W r * u r - (d - 1) / r * u' r) r := by rfl

variable {d : ℝ} {W u u' v v' : ℝ → ℝ} {I J : Set ℝ}

/-- Global solutions on `(0, ∞)` coincide with `ODE.IsRadialSturmSolOn` on `Ioi 0`. -/
theorem isRadialSturmSol_iff_on :
    IsRadialSturmSol d W u u' ↔ IsRadialSturmSolOn d W (Ioi 0) u u' := by
  refine ⟨fun h r hr ↦ ⟨(h r hr).1.hasDerivWithinAt, (h r hr).2.hasDerivWithinAt⟩,
    fun h r hr ↦ ?_⟩
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr
  exact ⟨(h r hr).1.hasDerivAt hmem, (h r hr).2.hasDerivAt hmem⟩

theorem IsRadialSturmSolOn.mono (h : IsRadialSturmSolOn d W I u u') (hJI : J ⊆ I) :
    IsRadialSturmSolOn d W J u u' :=
  fun r hr ↦ ⟨(h r (hJI hr)).1.mono hJI, (h r (hJI hr)).2.mono hJI⟩

theorem IsRadialSturmSol.isRadialSturmSolOn (h : IsRadialSturmSol d W u u') (hI : I ⊆ Ioi 0) :
    IsRadialSturmSolOn d W I u u' :=
  (isRadialSturmSol_iff_on.1 h).mono hI

theorem IsRadialSturmSolOn.hasDerivWithinAt_left (h : IsRadialSturmSolOn d W I u u') {r : ℝ}
    (hr : r ∈ I) : HasDerivWithinAt u (u' r) I r :=
  (h r hr).1

theorem IsRadialSturmSolOn.hasDerivWithinAt_right (h : IsRadialSturmSolOn d W I u u') {r : ℝ}
    (hr : r ∈ I) : HasDerivWithinAt u' (W r * u r - (d - 1) / r * u' r) I r :=
  (h r hr).2

theorem IsRadialSturmSolOn.continuousOn_left (h : IsRadialSturmSolOn d W I u u') :
    ContinuousOn u I :=
  fun _ hr ↦ (h.hasDerivWithinAt_left hr).continuousWithinAt

theorem IsRadialSturmSolOn.continuousOn_right (h : IsRadialSturmSolOn d W I u u') :
    ContinuousOn u' I :=
  fun _ hr ↦ (h.hasDerivWithinAt_right hr).continuousWithinAt

theorem IsRadialSturmSol.hasDerivAt_left (h : IsRadialSturmSol d W u u') {r : ℝ}
    (hr : r ∈ Ioi 0) : HasDerivAt u (u' r) r :=
  (h r hr).1

theorem IsRadialSturmSol.hasDerivAt_right (h : IsRadialSturmSol d W u u') {r : ℝ}
    (hr : r ∈ Ioi 0) : HasDerivAt u' (W r * u r - (d - 1) / r * u' r) r :=
  (h r hr).2

/-- The zero pair `(0, 0)` solves the homogeneous radial Sturm–Liouville equation on any set `I`. -/
theorem isRadialSturmSolOn_zero (d : ℝ) (W : ℝ → ℝ) (I : Set ℝ) :
    IsRadialSturmSolOn d W I (fun _ ↦ 0) (fun _ ↦ 0) := fun r _ ↦
  ⟨hasDerivWithinAt_const r I 0, by simpa using hasDerivWithinAt_const r I (0 : ℝ)⟩

/-- Scalar multiples preserve `ODE.IsRadialSturmSolOn`. -/
theorem IsRadialSturmSolOn.const_mul (h : IsRadialSturmSolOn d W I u u') (c : ℝ) :
    IsRadialSturmSolOn d W I (fun r ↦ c * u r) (fun r ↦ c * u' r) := fun r hr ↦
  ⟨(h.hasDerivWithinAt_left hr).const_mul c,
    ((h.hasDerivWithinAt_right hr).const_mul c).congr_deriv (by ring)⟩

/-- Sums preserve `ODE.IsRadialSturmSolOn`. -/
theorem IsRadialSturmSolOn.add (hu : IsRadialSturmSolOn d W I u u')
    (hv : IsRadialSturmSolOn d W I v v') :
    IsRadialSturmSolOn d W I (fun r ↦ u r + v r) (fun r ↦ u' r + v' r) := fun r hr ↦
  ⟨(hu.hasDerivWithinAt_left hr).add (hv.hasDerivWithinAt_left hr),
    ((hu.hasDerivWithinAt_right hr).add (hv.hasDerivWithinAt_right hr)).congr_deriv (by ring)⟩

/-- Negation preserves `ODE.IsRadialSturmSolOn`. -/
theorem IsRadialSturmSolOn.neg (h : IsRadialSturmSolOn d W I u u') :
    IsRadialSturmSolOn d W I (fun r ↦ -u r) (fun r ↦ -u' r) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Differences preserve `ODE.IsRadialSturmSolOn`. -/
theorem IsRadialSturmSolOn.sub (hu : IsRadialSturmSolOn d W I u u')
    (hv : IsRadialSturmSolOn d W I v v') :
    IsRadialSturmSolOn d W I (fun r ↦ u r - v r) (fun r ↦ u' r - v' r) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- The zero pair `(0, 0)` is a global solution of the radial Sturm–Liouville equation. -/
theorem isRadialSturmSol_zero (d : ℝ) (W : ℝ → ℝ) :
    IsRadialSturmSol d W (fun _ ↦ 0) (fun _ ↦ 0) :=
  isRadialSturmSol_iff_on.2 (isRadialSturmSolOn_zero d W (Ioi 0))

/-- Scalar multiples preserve `ODE.IsRadialSturmSol`. -/
theorem IsRadialSturmSol.const_mul (h : IsRadialSturmSol d W u u') (c : ℝ) :
    IsRadialSturmSol d W (fun r ↦ c * u r) (fun r ↦ c * u' r) :=
  isRadialSturmSol_iff_on.2 ((isRadialSturmSol_iff_on.1 h).const_mul c)

/-- Sums preserve `ODE.IsRadialSturmSol`. -/
theorem IsRadialSturmSol.add (hu : IsRadialSturmSol d W u u')
    (hv : IsRadialSturmSol d W v v') :
    IsRadialSturmSol d W (fun r ↦ u r + v r) (fun r ↦ u' r + v' r) :=
  isRadialSturmSol_iff_on.2 ((isRadialSturmSol_iff_on.1 hu).add (isRadialSturmSol_iff_on.1 hv))

/-- Negation preserves `ODE.IsRadialSturmSol`. -/
theorem IsRadialSturmSol.neg (h : IsRadialSturmSol d W u u') :
    IsRadialSturmSol d W (fun r ↦ -u r) (fun r ↦ -u' r) :=
  isRadialSturmSol_iff_on.2 (isRadialSturmSol_iff_on.1 h).neg

/-- Differences preserve `ODE.IsRadialSturmSol`. -/
theorem IsRadialSturmSol.sub (hu : IsRadialSturmSol d W u u')
    (hv : IsRadialSturmSol d W v v') :
    IsRadialSturmSol d W (fun r ↦ u r - v r) (fun r ↦ u' r - v' r) :=
  isRadialSturmSol_iff_on.2 ((isRadialSturmSol_iff_on.1 hu).sub (isRadialSturmSol_iff_on.1 hv))

/-- Linear combinations preserve `ODE.IsRadialSturmSol`. -/
theorem IsRadialSturmSol.linear_comb (hu : IsRadialSturmSol d W u u')
    (hv : IsRadialSturmSol d W v v') (a b : ℝ) :
    IsRadialSturmSol d W (fun r ↦ a * u r + b * v r) (fun r ↦ a * u' r + b * v' r) :=
  (hu.const_mul a).add (hv.const_mul b)

/-- Every global solution `(u, u')` of the radial Sturm–Liouville equation with continuous
potential `W` on `(0, ∞)` is of class `C²` on `(0, ∞)`. -/
theorem IsRadialSturmSol.contDiffOn_two (h : IsRadialSturmSol d W u u')
    (hW : ContinuousOn W (Ioi 0)) : ContDiffOn ℝ 2 u (Ioi 0) := by
  have hu_cont : ContinuousOn u (Ioi 0) :=
    fun _ hr ↦ (h.hasDerivAt_left hr).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Ioi 0) :=
    fun _ hr ↦ (h.hasDerivAt_right hr).continuousAt.continuousWithinAt
  have hu''_cont : ContinuousOn (fun r ↦ W r * u r - (d - 1) / r * u' r) (Ioi 0) :=
    (hW.mul hu_cont).sub
      ((continuousOn_const.div continuousOn_id fun _ hr ↦ (mem_Ioi.1 hr).ne').mul hu'_cont)
  have hderiv_u : EqOn (deriv u) u' (Ioi 0) := fun _ hr ↦ (h.hasDerivAt_left hr).deriv
  have hderiv_u' : EqOn (deriv u') (fun r ↦ W r * u r - (d - 1) / r * u' r) (Ioi 0) :=
    fun _ hr ↦ (h.hasDerivAt_right hr).deriv
  have hc1_u' : ContDiffOn ℝ 1 u' (Ioi 0) := by
    have h1 : (1 : WithTop ℕ∞) = (0 : ℕ) + 1 := by norm_num
    rw [h1, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun _ hr ↦ (h.hasDerivAt_right hr).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hu''_cont.congr hderiv_u')⟩
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ hr ↦ (h.hasDerivAt_left hr).differentiableAt.differentiableWithinAt, by simp,
    hc1_u'.congr hderiv_u⟩

/-- Self-adjoint Sturm–Liouville quasi-derivative reformulation on `I ⊆ Ioi 0`: if `(u, u')`
satisfies `ODE.IsRadialSturmSolOn d W I`, then `(u, r ↦ r^(d - 1) * u' r)` solves
`ODE.IsSturmLiouvilleSolOn` with weight `p(r) = r^(d - 1)` and potential
`q(r) = -(r^(d - 1) * W r)`. -/
theorem IsRadialSturmSolOn.isSturmLiouvilleSolOn (h : IsRadialSturmSolOn d W I u u')
    (hI : I ⊆ Ioi 0) :
    IsSturmLiouvilleSolOn (fun r ↦ r ^ (d - 1)) (fun r ↦ -(r ^ (d - 1) * W r))
      u (fun r ↦ r ^ (d - 1) * u' r) I := by
  rw [isSturmLiouvilleSolOn_iff]
  intro r hr
  have hrpos : 0 < r := hI hr
  have hp : 0 < r ^ (d - 1) := Real.rpow_pos_of_pos hrpos _
  refine ⟨hp, ?_, ?_⟩
  · simpa [mul_div_cancel_left₀ _ hp.ne'] using h.hasDerivWithinAt_left hr
  · have hrpow : HasDerivWithinAt (fun s : ℝ ↦ s ^ (d - 1)) ((d - 1) * r ^ (d - 1 - 1)) I r :=
      (Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')).hasDerivWithinAt
    refine (hrpow.mul (h.hasDerivWithinAt_right hr)).congr_deriv ?_
    have hsub : r ^ (d - 1 - 1) = r ^ (d - 1) / r := Real.rpow_sub_one hrpos.ne' (d - 1)
    rw [hsub]
    field_simp [hrpos.ne']
    ring

/-- **Pointwise radial Wronskian invariance.** For any two global solutions `(u₁, u₁')` and
`(u₂, u₂')` of the radial Sturm–Liouville equation on `(0, ∞)`, the weighted Wronskian
`r ↦ r^(d - 1) * (u₁' r * u₂ r - u₁ r * u₂' r)` has derivative `0` at every `r > 0`. -/
theorem hasDerivAt_radialWronskian {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (h₁ : IsRadialSturmSol d W u₁ u₁') (h₂ : IsRadialSturmSol d W u₂ u₂')
    {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ s ^ (d - 1) * (u₁' s * u₂ s - u₁ s * u₂' s)) 0 r := by
  have hrpos : 0 < r := hr
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (d - 1)) ((d - 1) * r ^ (d - 1 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
  have hdet : HasDerivAt (fun s ↦ u₁' s * u₂ s - u₁ s * u₂' s)
      ((W r * u₁ r - (d - 1) / r * u₁' r) * u₂ r + u₁' r * u₂' r -
        (u₁' r * u₂' r + u₁ r * (W r * u₂ r - (d - 1) / r * u₂' r))) r :=
    ((h₁.hasDerivAt_right hr).mul (h₂.hasDerivAt_left hr)).sub
      ((h₁.hasDerivAt_left hr).mul (h₂.hasDerivAt_right hr))
  refine (hrpow.mul hdet).congr_deriv ?_
  have hsub : r ^ (d - 1 - 1) = r ^ (d - 1) / r := Real.rpow_sub_one hrpos.ne' (d - 1)
  rw [hsub]
  field_simp [hrpos.ne']
  ring

/-- Constancy of the weighted radial Wronskian on any order-connected interval `J ⊆ (0, ∞)`. -/
theorem IsRadialSturmSolOn.radialWronskian_eq {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (h₁ : IsRadialSturmSolOn d W J u₁ u₁') (h₂ : IsRadialSturmSolOn d W J u₂ u₂')
    (hJ : J.OrdConnected) (hJpos : J ⊆ Ioi 0) {r₀ r : ℝ} (hr₀ : r₀ ∈ J) (hr : r ∈ J) :
    r ^ (d - 1) * (u₁' r * u₂ r - u₁ r * u₂' r) =
      r₀ ^ (d - 1) * (u₁' r₀ * u₂ r₀ - u₁ r₀ * u₂' r₀) := by
  have hW := (h₁.isSturmLiouvilleSolOn hJpos).scalarWronskian_eq
    (h₂.isSturmLiouvilleSolOn hJpos) hJ hr₀ hr
  simp only [TauCeti.scalarWronskian_apply] at hW
  linarith

/-- Constancy of the weighted radial Wronskian on `(0, ∞)` for global solutions. -/
theorem IsRadialSturmSol.radialWronskian_eq {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (h₁ : IsRadialSturmSol d W u₁ u₁') (h₂ : IsRadialSturmSol d W u₂ u₂')
    {r₀ r : ℝ} (hr₀ : r₀ ∈ Ioi (0 : ℝ)) (hr : r ∈ Ioi (0 : ℝ)) :
    r ^ (d - 1) * (u₁' r * u₂ r - u₁ r * u₂' r) =
      r₀ ^ (d - 1) * (u₁' r₀ * u₂ r₀ - u₁ r₀ * u₂' r₀) :=
  (isRadialSturmSol_iff_on.1 h₁).radialWronskian_eq (isRadialSturmSol_iff_on.1 h₂)
    ordConnected_Ioi Subset.rfl hr₀ hr

end RadialSturmDefs

/-! ### Global IVP Existence, Uniqueness, and Local-to-Global Extension -/

section WellPosedness

variable {d : ℝ} {W : ℝ → ℝ}

/-- **Cauchy uniqueness on order-connected subintervals of `(0, ∞)`.** If `W` is continuous on an
order-connected interval `J ⊆ (0, ∞)` and two radial Sturm–Liouville solutions agree in value and
first derivative at a single point `r₀ ∈ J`, then they agree everywhere on `J`. -/
theorem eqOn_of_isRadialSturmSolOn {J : Set ℝ} (hJ : J.OrdConnected) (hJpos : J ⊆ Ioi 0)
    (hW : ContinuousOn W J) {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (h₁ : IsRadialSturmSolOn d W J u₁ u₁') (h₂ : IsRadialSturmSolOn d W J u₂ u₂')
    {r₀ : ℝ} (hr₀ : r₀ ∈ J) (hu : u₁ r₀ = u₂ r₀) (hu' : u₁' r₀ = u₂' r₀) :
    ∀ r ∈ J, u₁ r = u₂ r ∧ u₁' r = u₂' r := by
  intro r hr
  have hsub := h₁.sub h₂
  set a := min r₀ r
  set b := max r₀ r
  have hab : Icc a b ⊆ J := hJ.out (min_rec' (· ∈ J) hr₀ hr) (max_rec' (· ∈ J) hr₀ hr)
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun _ hs ↦ hJpos (hab hs)
  have hp_cont : ContinuousOn (fun s : ℝ ↦ s ^ (d - 1)) (Icc a b) :=
    fun s hs ↦ (Real.continuousAt_rpow_const s (d - 1) (Or.inl (hpos s hs).ne')).continuousWithinAt
  have hq_cont : ContinuousOn (fun s : ℝ ↦ -(s ^ (d - 1) * W s)) (Icc a b) :=
    (hp_cont.mul (hW.mono hab)).neg
  have hsl := (hsub.mono hab).isSturmLiouvilleSolOn (hab.trans hJpos)
  have hr₀_mem : r₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hr_mem : r ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hzero := eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp_cont hq_cont hsl hr₀_mem
    (sub_eq_zero.2 hu) (by simp [hu']) r hr_mem
  have hrpow_ne : r ^ (d - 1) ≠ 0 := (Real.rpow_pos_of_pos (hJpos hr) _).ne'
  exact ⟨sub_eq_zero.1 hzero.1, sub_eq_zero.1 ((mul_eq_zero.1 hzero.2).resolve_left hrpow_ne)⟩

/-- **Global Cauchy uniqueness on `(0, ∞)`.** If `W` is continuous on `(0, ∞)`, two global
solutions of `u'' + ((d - 1) / r) u' - W(r) u = 0` agreeing in value and derivative at any
`r₀ > 0` coincide everywhere on `(0, ∞)`. -/
theorem eqOn_of_isRadialSturmSol (hW : ContinuousOn W (Ioi 0)) {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (h₁ : IsRadialSturmSol d W u₁ u₁') (h₂ : IsRadialSturmSol d W u₂ u₂')
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioi (0 : ℝ)) (hu : u₁ r₀ = u₂ r₀) (hu' : u₁' r₀ = u₂' r₀) :
    ∀ r ∈ Ioi (0 : ℝ), u₁ r = u₂ r ∧ u₁' r = u₂' r :=
  eqOn_of_isRadialSturmSolOn ordConnected_Ioi Subset.rfl hW
    (isRadialSturmSol_iff_on.1 h₁) (isRadialSturmSol_iff_on.1 h₂) hr₀ hu hu'

/-- Continuous linear operator path `t ↦ ((y, v) ↦ (v, e^(2t) W(e^t) y + (2 - d) v))` governing
the logarithmically reparametrized radial Sturm–Liouville system `r = e^t`. -/
private noncomputable def radialLogOp (d : ℝ) (W : ℝ → ℝ) (t : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((2 - d) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (Real.exp (2 * t) * W (Real.exp t)) •
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

private lemma continuous_radialLogOp (d : ℝ) (hW : ContinuousOn W (Ioi 0)) :
    Continuous (radialLogOp d W) := by
  have hcoeff : Continuous (fun t : ℝ ↦ Real.exp (2 * t) * W (Real.exp t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hW.comp_continuous Real.continuous_exp Real.exp_pos)
  exact continuous_const.add (hcoeff.smul continuous_const)

/-- **Global initial-value existence on `(0, ∞)`.** For any continuous potential `W` on `(0, ∞)`,
any `r₀ > 0`, and any prescribed Cauchy data `(c₀, c₁)`, there exists a global solution `(u, u')`
of `u'' + ((d - 1) / r) u' - W(r) u = 0` on `(0, ∞)` with `u r₀ = c₀` and `u' r₀ = c₁`. -/
theorem exists_isRadialSturmSol (hW : ContinuousOn W (Ioi 0)) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioi (0 : ℝ))
    (c₀ c₁ : ℝ) :
    ∃ u u' : ℝ → ℝ, IsRadialSturmSol d W u u' ∧ u r₀ = c₀ ∧ u' r₀ = c₁ := by
  have hr₀_pos : 0 < r₀ := hr₀
  have hM : Continuous (radialLogOp d W) := continuous_radialLogOp d hW
  obtain ⟨z, ⟨hz₀, hz⟩, _⟩ := TauCeti.existsUnique_hasDerivAt_clm_add hM
    (f := fun _ : ℝ ↦ (0 : ℝ × ℝ)) continuous_const (Real.log r₀) (c₀, r₀ * c₁)
  refine ⟨fun r ↦ (z (Real.log r)).1, fun r ↦ (z (Real.log r)).2 / r, ?_, ?_, ?_⟩
  · intro r hr
    have hrpos : 0 < r := hr
    have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hrpos.ne'
    have hz1 : HasDerivAt (fun t ↦ (z t).1) (z (Real.log r)).2 (Real.log r) := by
      simpa [radialLogOp, Function.comp_def] using
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (Real.log r)
          (hz (Real.log r)))
    have hz2 : HasDerivAt (fun t ↦ (z t).2)
        ((2 - d) * (z (Real.log r)).2 +
          Real.exp (2 * Real.log r) * W (Real.exp (Real.log r)) * (z (Real.log r)).1)
        (Real.log r) := by
      simpa [radialLogOp, Function.comp_def] using
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (Real.log r)
          (hz (Real.log r)))
    have hu : HasDerivAt (fun s ↦ (z (Real.log s)).1) ((z (Real.log r)).2 / r) r := by
      simpa [Function.comp_def, div_eq_mul_inv] using hz1.comp r hlog
    have hnum : HasDerivAt (fun s ↦ (z (Real.log s)).2)
        (((2 - d) * (z (Real.log r)).2 +
          Real.exp (2 * Real.log r) * W (Real.exp (Real.log r)) * (z (Real.log r)).1) * r⁻¹) r :=
      hz2.comp r hlog
    have hu' : HasDerivAt (fun s ↦ (z (Real.log s)).2 / s)
        (W r * (z (Real.log r)).1 - (d - 1) / r * ((z (Real.log r)).2 / r)) r := by
      refine (hnum.div (hasDerivAt_id r) hrpos.ne').congr_deriv ?_
      have hexp : Real.exp (Real.log r) = r := Real.exp_log hrpos
      have hexp2 : Real.exp (2 * Real.log r) = r ^ 2 := by
        rw [two_mul, Real.exp_add, hexp, sq]
      simp only [id_eq, hexp, hexp2]
      field_simp [hrpos.ne']
      ring
    exact ⟨hu, hu'⟩
  · simp [hz₀]
  · simp [hz₀, mul_div_cancel_left₀ _ hr₀_pos.ne']

/-- **Local-to-global extension on `(0, ∞)`.** Every radial Sturm–Liouville solution `(u₀, u₀')`
on a nonempty order-connected subinterval `J ⊆ (0, ∞)` extends uniquely to a global solution
`(u, u')` on `(0, ∞)` agreeing with `(u₀, u₀')` on `J`. -/
theorem exists_isRadialSturmSol_agree_on (hW : ContinuousOn W (Ioi 0)) {J : Set ℝ}
    (hJ : J.OrdConnected) (hJpos : J ⊆ Ioi 0) (hJne : J.Nonempty) {u₀ u₀' : ℝ → ℝ}
    (hu₀ : IsRadialSturmSolOn d W J u₀ u₀') :
    ∃ u u' : ℝ → ℝ, IsRadialSturmSol d W u u' ∧ ∀ r ∈ J, u r = u₀ r ∧ u' r = u₀' r := by
  obtain ⟨r₀, hr₀⟩ := hJne
  obtain ⟨u, u', hu, hur₀, hu'r₀⟩ := exists_isRadialSturmSol hW (hJpos hr₀) (u₀ r₀) (u₀' r₀)
  refine ⟨u, u', hu, eqOn_of_isRadialSturmSolOn hJ hJpos (hW.mono hJpos)
    (hu.isRadialSturmSolOn hJpos) hu₀ hr₀ hur₀ hu'r₀⟩

end WellPosedness

/-! ### Perturbation Density and Divergence-Form Reduction -/

section PerturbationReduction

/-- The weighted radial perturbation density
`radialSturmPerturbDensity d W Q U τ = τ^(d - 1) * (W τ - Q τ) * U τ ^ 2`. -/
noncomputable def radialSturmPerturbDensity (d : ℝ) (W Q U : ℝ → ℝ) (τ : ℝ) : ℝ :=
  τ ^ (d - 1) * (W τ - Q τ) * U τ ^ 2

/-- Function-level unfolding of `ODE.radialSturmPerturbDensity`. -/
theorem radialSturmPerturbDensity_def (d : ℝ) (W Q U : ℝ → ℝ) :
    radialSturmPerturbDensity d W Q U = fun τ ↦ τ ^ (d - 1) * (W τ - Q τ) * U τ ^ 2 := by rfl

/-- Pointwise evaluation of `ODE.radialSturmPerturbDensity`. -/
@[simp, grind =]
theorem radialSturmPerturbDensity_apply (d : ℝ) (W Q U : ℝ → ℝ) (τ : ℝ) :
    radialSturmPerturbDensity d W Q U τ = τ ^ (d - 1) * (W τ - Q τ) * U τ ^ 2 := by rfl

/-- **Divergence-form perturbation reduction.** If `U` is a nonvanishing solution of
`U'' + ((d - 1) / r) U' - Q(r) U = 0` on `I ⊆ (0, ∞)` and `(h, h')` solves the divergence-form
equation `(r^(d - 1) U(r)^2 h'(r))' = ρ(r) (1 + h(r))` on `I`, then `u = U * (1 + h)` with
derivative `u' = U' * (1 + h) + U * h'` solves `u'' + ((d - 1) / r) u' - W(r) u = 0` on `I`. -/
theorem isRadialSturmSolOn_mul_one_add_of_divergence {d : ℝ} {W Q U U' h h' : ℝ → ℝ}
    {I : Set ℝ} (hI : I ⊆ Ioi 0) (hU : IsRadialSturmSolOn d Q I U U')
    (hU_ne : ∀ r ∈ I, U r ≠ 0) (hh : ∀ r ∈ I, HasDerivWithinAt h (h' r) I r)
    (hdiv : ∀ r ∈ I, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
      (radialSturmPerturbDensity d W Q U r * (1 + h r)) I r) :
    IsRadialSturmSolOn d W I (fun r ↦ U r * (1 + h r))
      (fun r ↦ U' r * (1 + h r) + U r * h' r) := by
  intro r hr
  have hrpos : 0 < r := hI hr
  have hUr : U r ≠ 0 := hU_ne r hr
  have h1h : HasDerivWithinAt (fun s ↦ 1 + h s) (h' r) I r := (hh r hr).const_add 1
  have hu : HasDerivWithinAt (fun s ↦ U s * (1 + h s))
      (U' r * (1 + h r) + U r * h' r) I r := (hU.hasDerivWithinAt_left hr).mul h1h
  refine ⟨hu, ?_⟩
  let p : ℝ → ℝ := fun s ↦ s ^ (d - 1) * U s ^ 2
  have hp_ne : ∀ s ∈ I, p s ≠ 0 :=
    fun s hs ↦ mul_ne_zero (Real.rpow_pos_of_pos (hI hs) _).ne' (pow_ne_zero 2 (hU_ne s hs))
  have hrpow : HasDerivWithinAt (fun s : ℝ ↦ s ^ (d - 1)) ((d - 1) * r ^ (d - 1 - 1)) I r :=
    (Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')).hasDerivWithinAt
  have hUsq : HasDerivWithinAt (fun s ↦ U s ^ 2) (2 * U r * U' r) I r := by
    have hpow := (hU.hasDerivWithinAt_left hr).pow 2
    exact (hpow.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
  have hp_deriv : HasDerivWithinAt p
      ((d - 1) * r ^ (d - 1 - 1) * U r ^ 2 + r ^ (d - 1) * (2 * U r * U' r)) I r :=
    hrpow.mul hUsq
  have hquot : HasDerivWithinAt (fun s ↦ (p s * h' s) / p s)
      ((radialSturmPerturbDensity d W Q U r * (1 + h r) * p r -
        p r * h' r * ((d - 1) * r ^ (d - 1 - 1) * U r ^ 2 + r ^ (d - 1) * (2 * U r * U' r))) /
        p r ^ 2) I r :=
    (hdiv r hr).div hp_deriv (hp_ne r hr)
  have hh' : HasDerivWithinAt h'
      ((radialSturmPerturbDensity d W Q U r * (1 + h r) * p r -
        p r * h' r * ((d - 1) * r ^ (d - 1 - 1) * U r ^ 2 + r ^ (d - 1) * (2 * U r * U' r))) /
        p r ^ 2) I r :=
    hquot.congr (fun s hs ↦ (mul_div_cancel_left₀ (h' s) (hp_ne s hs)).symm)
      (mul_div_cancel_left₀ (h' r) (hp_ne r hr)).symm
  have hu' : HasDerivWithinAt (fun s ↦ U' s * (1 + h s) + U s * h' s)
      (((Q r * U r - (d - 1) / r * U' r) * (1 + h r) + U' r * h' r) +
        (U' r * h' r + U r * ((radialSturmPerturbDensity d W Q U r * (1 + h r) * p r -
          p r * h' r * ((d - 1) * r ^ (d - 1 - 1) * U r ^ 2 +
            r ^ (d - 1) * (2 * U r * U' r))) / p r ^ 2))) I r :=
    ((hU.hasDerivWithinAt_right hr).mul h1h).add ((hU.hasDerivWithinAt_left hr).mul hh')
  refine hu'.congr_deriv ?_
  have hsub : r ^ (d - 1 - 1) = r ^ (d - 1) / r := Real.rpow_sub_one hrpos.ne' (d - 1)
  have hrp : r ^ (d - 1) ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
  simp only [p, radialSturmPerturbDensity_apply, hsub]
  field_simp [hrpos.ne', hUr, hrp]
  ring

end PerturbationReduction

/-! ### Measure-Theoretic, FTC, and Banach Fixed-Point Helpers -/

section PerturbationHelpers

private lemma tendsto_setIntegral_Ioc_zero {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : IntegrableOn f (Ioc 0 a)) :
    Tendsto (fun δ ↦ ∫ s in Ioc 0 δ, f s) (𝓝[>] 0) (𝓝 0) := by
  have hdom : Tendsto (fun δ : ℝ ↦ ∫ s in Ioc 0 a, (Ioc 0 δ).indicator f s) (𝓝[>] 0)
      (𝓝 (∫ _ in Ioc (0 : ℝ) a, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖) ?_ ?_
      hf.norm ?_
    · exact Eventually.of_forall fun δ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun δ ↦ ae_of_all _ fun s ↦ by
        by_cases hs : s ∈ Ioc 0 δ <;> simp [hs]
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs.1] with δ hδ
      have hnot : s ∉ Ioc 0 δ := fun h ↦ not_lt.2 h.2 hδ.2
      simp [hnot]
  rw [MeasureTheory.integral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hδ.2.le)]

private lemma tendsto_setIntegral_Ici_atTop {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Ici a)) :
    Tendsto (fun R ↦ ∫ s in Ici R, f s) atTop (𝓝 0) := by
  have hdom : Tendsto (fun R : ℝ ↦ ∫ s in Ici a, (Ici R).indicator f s) atTop
      (𝓝 (∫ _ in Ici a, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖) ?_ ?_
      hf.norm ?_
    · exact Eventually.of_forall fun R ↦ hf.aestronglyMeasurable.indicator measurableSet_Ici
    · exact Eventually.of_forall fun R ↦ ae_of_all _ fun s ↦ by
        by_cases hs : s ∈ Ici R <;> simp [hs]
    · refine (ae_restrict_mem measurableSet_Ici).mono fun s _ ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop s] with R hR
      have hnot : s ∉ Ici R := not_le.2 hR
      simp [hnot]
  rw [MeasureTheory.integral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ici,
    inter_eq_self_of_subset_right (Ici_subset_Ici.2 hR)]

private lemma continuousOn_setIntegral_Ioc_zero {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : IntegrableOn g (Ioc 0 δ)) :
    ContinuousOn (fun r ↦ ∫ s in Ioc 0 r, g s) (Icc 0 δ) := by
  have hint : IntegrableOn g (uIcc 0 δ) volume := by
    rw [uIcc_of_le hδ, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg
  have hcont : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (Icc 0 δ) := by
    simpa [uIcc_of_le hδ] using intervalIntegral.continuousOn_primitive_interval hint
  exact hcont.congr fun r hr ↦ (intervalIntegral.integral_of_le hr.1).symm

private lemma hasDerivWithinAt_setIntegral_Ioc_zero {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg_int : IntegrableOn g (Ioc 0 δ)) (hg_cont : ContinuousOn g (Ioc 0 δ))
    {r : ℝ} (hr : r ∈ Ioc 0 δ) :
    HasDerivWithinAt (fun x ↦ ∫ s in Ioc 0 x, g s) (g r) (Ioc 0 δ) r := by
  have hint : IntervalIntegrable g volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
      (hg_int.mono_set (Ioc_subset_Ioc_right hr.2))
  have hd : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g r) (Ioc 0 δ) r := by
    rcases lt_or_eq_of_le hr.2 with hlt | hEq
    · have hmem : Ioc 0 δ ∈ 𝓝 r := Ioc_mem_nhds hr.1 hlt
      have hmeas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
        ⟨Ioc 0 δ, hmem, hg_cont.aestronglyMeasurable measurableSet_Ioc⟩
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hg_cont.continuousAt hmem)).hasDerivWithinAt
    · subst hEq
      have hnhds : 𝓝[Ioc 0 r] r = 𝓝[≤] r := nhdsWithin_Ioc_eq_nhdsLE hδ
      have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] r) volume := by
        rw [← hnhds]
        exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc r
      have hcw : ContinuousWithinAt g (Iic r) r := by
        rw [ContinuousWithinAt, ← hnhds]
        exact hg_cont r hr
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcw).mono
        Ioc_subset_Iic_self
  exact hd.congr (fun x hx ↦ (intervalIntegral.integral_of_le hx.1.le).symm)
    (intervalIntegral.integral_of_le hr.1.le).symm

private lemma hasDerivWithinAt_setIntegral_Ioc_right {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg_cont : ContinuousOn g (Ioc 0 δ)) {r : ℝ} (hr : r ∈ Ioc 0 δ) :
    HasDerivWithinAt (fun x ↦ ∫ s in Ioc x δ, g s) (-g r) (Ioc 0 δ) r := by
  have hint : IntervalIntegrable g volume r δ :=
    (hg_cont.mono (Icc_subset_Ioc hr.1 le_rfl)).intervalIntegrable_of_Icc hr.2
  have hd : HasDerivWithinAt (fun x ↦ ∫ s in x..δ, g s) (-g r) (Ioc 0 δ) r := by
    rcases lt_or_eq_of_le hr.2 with hlt | hEq
    · have hmem : Ioc 0 δ ∈ 𝓝 r := Ioc_mem_nhds hr.1 hlt
      have hmeas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
        ⟨Ioc 0 δ, hmem, hg_cont.aestronglyMeasurable measurableSet_Ioc⟩
      exact (intervalIntegral.integral_hasDerivAt_left hint hmeas
        (hg_cont.continuousAt hmem)).hasDerivWithinAt
    · subst hEq
      have hnhds : 𝓝[Ioc 0 r] r = 𝓝[≤] r := nhdsWithin_Ioc_eq_nhdsLE hδ
      have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] r) volume := by
        rw [← hnhds]
        exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc r
      have hcw : ContinuousWithinAt g (Iic r) r := by
        rw [ContinuousWithinAt, ← hnhds]
        exact hg_cont r hr
      exact (intervalIntegral.integral_hasDerivWithinAt_left hint hmeas hcw).mono
        Ioc_subset_Iic_self
  exact hd.congr (fun x hx ↦ (intervalIntegral.integral_of_le hx.2).symm)
    (intervalIntegral.integral_of_le hr.2).symm

private lemma setIntegral_Ici_eq_sub_intervalIntegral {g : ℝ → ℝ} {R r : ℝ}
    (hg : IntegrableOn g (Ici R)) (hr : R ≤ r) :
    ∫ s in Ici r, g s = (∫ s in Ici R, g s) - ∫ s in R..r, g s := by
  have hunion : Ico R r ∪ Ici r = Ici R := Ico_union_Ici_eq_Ici hr
  have hdisj : Disjoint (Ico R r) (Ici r) :=
    disjoint_left.2 fun _ hx1 hx2 ↦ not_le.2 hx1.2 hx2
  have hsplit : ∫ s in Ici R, g s = (∫ s in Ico R r, g s) + ∫ s in Ici r, g s := by
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici
      (hg.mono_set Ico_subset_Ici_self) (hg.mono_set (Ici_subset_Ici.2 hr))]
  have hico : ∫ s in Ico R r, g s = ∫ s in R..r, g s := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hr]
  linarith

private lemma continuousOn_setIntegral_Ici {g : ℝ → ℝ} {R : ℝ}
    (hg : IntegrableOn g (Ici R)) :
    ContinuousOn (fun r ↦ ∫ s in Ici r, g s) (Ici R) := by
  have hcont : ContinuousOn (fun r ↦ (∫ s in Ici R, g s) - ∫ s in R..r, g s) (Ici R) := by
    refine continuousOn_const.sub ?_
    intro r hr
    have hRr : R ≤ r := hr
    have hint : IntegrableOn g (uIcc R (r + 1)) volume := by
      rw [uIcc_of_le (by linarith)]
      exact hg.mono_set Icc_subset_Ici_self
    have hprim : ContinuousWithinAt (fun x ↦ ∫ s in R..x, g s) (Icc R (r + 1)) r := by
      have h := intervalIntegral.continuousOn_primitive_interval hint
      rw [uIcc_of_le (by linarith)] at h
      exact h r ⟨hRr, by linarith⟩
    refine hprim.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (r + 1), isOpen_Iio, show r < r + 1 by linarith,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact hcont.congr fun r hr ↦ setIntegral_Ici_eq_sub_intervalIntegral hg hr

private lemma hasDerivWithinAt_intervalIntegral_Ici {g : ℝ → ℝ} {R : ℝ}
    (hg_int : ∀ r ∈ Ici R, IntervalIntegrable g volume R r)
    (hg_cont : ContinuousOn g (Ici R)) {r : ℝ} (hr : r ∈ Ici R) :
    HasDerivWithinAt (fun x ↦ ∫ s in R..x, g s) (g r) (Ici R) r := by
  rcases lt_or_eq_of_le hr with hlt | hEq
  · have hmem : Ici R ∈ 𝓝 r := Ici_mem_nhds hlt
    have hmeas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
      ⟨Ici R, hmem, hg_cont.aestronglyMeasurable measurableSet_Ici⟩
    exact (intervalIntegral.integral_hasDerivAt_right (hg_int r hr) hmeas
      (hg_cont.continuousAt hmem)).hasDerivWithinAt
  · subst hEq
    have hmeas : StronglyMeasurableAtFilter g (𝓝[>] R) volume :=
      (hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi R
    have hcw : ContinuousWithinAt g (Ioi R) R :=
      (hg_cont R hr).mono Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right (hg_int R hr) hmeas hcw

private lemma hasDerivWithinAt_setIntegral_Ici {g : ℝ → ℝ} {R : ℝ}
    (hg_int : IntegrableOn g (Ici R)) (hg_cont : ContinuousOn g (Ici R))
    {r : ℝ} (hr : r ∈ Ici R) :
    HasDerivWithinAt (fun x ↦ ∫ s in Ici x, g s) (-g r) (Ici R) r := by
  have hint : ∀ x ∈ Ici R, IntervalIntegrable g volume R x := fun x hx ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
      (hg_int.mono_set fun _ hy ↦ hy.1.le)
  have h1 := hasDerivWithinAt_intervalIntegral_Ici hint hg_cont hr
  have hd : HasDerivWithinAt (fun x ↦ (∫ s in Ici R, g s) - ∫ s in R..x, g s) (-g r)
      (Ici R) r := by
    have hsub := (hasDerivWithinAt_const r (Ici R) (∫ s in Ici R, g s)).sub h1
    exact (hsub.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
  exact hd.congr (fun x hx ↦ setIntegral_Ici_eq_sub_intervalIntegral hg_int hx)
    (setIntegral_Ici_eq_sub_intervalIntegral hg_int hr)

private lemma hasDerivWithinAt_setIntegral_Icc_left {g : ℝ → ℝ} {R : ℝ}
    (hg_cont : ContinuousOn g (Ici R)) {r : ℝ} (hr : r ∈ Ici R) :
    HasDerivWithinAt (fun x ↦ ∫ s in Icc R x, g s) (g r) (Ici R) r := by
  have hint : ∀ x ∈ Ici R, IntervalIntegrable g volume R x := fun x hx ↦
    (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
  exact (hasDerivWithinAt_intervalIntegral_Ici hint hg_cont hr).congr
    (fun x hx ↦ by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hx])
    (by rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr])

private lemma abs_setIntegral_le_integral_norm {S : Set ℝ} (f : ℝ → ℝ) :
    |∫ s in S, f s| ≤ ∫ s in S, ‖f s‖ := by
  simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
    (μ := volume.restrict S) f

private lemma abs_setIntegral_le_mul_of_norm_le {S : Set ℝ} (hS : MeasurableSet S)
    {g M : ℝ → ℝ} {C : ℝ} (hg : IntegrableOn g S) (hM : IntegrableOn M S)
    (hbound : ∀ s ∈ S, ‖g s‖ ≤ C * M s) :
    |∫ s in S, g s| ≤ C * ∫ s in S, M s := by
  calc |∫ s in S, g s| ≤ ∫ s in S, ‖g s‖ := abs_setIntegral_le_integral_norm _
    _ ≤ ∫ s in S, C * M s := MeasureTheory.setIntegral_mono_on hg.norm (hM.const_mul C) hS hbound
    _ = C * ∫ s in S, M s := MeasureTheory.integral_const_mul _ _

/-- Product-integrability and `L¹`-`L∞` bound on a measurable set `S`. -/
private lemma integrableOn_and_abs_setIntegral_mul_le {S : Set ℝ} (hS : MeasurableSet S)
    {ρ f : ℝ → ℝ} {C : ℝ} (hρ_int : IntegrableOn ρ S)
    (hρ_cont : ContinuousOn ρ S) (hf_cont : ContinuousOn f S) (hf_le : ∀ τ ∈ S, |f τ| ≤ C) :
    IntegrableOn (fun τ ↦ ρ τ * f τ) S ∧ |∫ τ in S, ρ τ * f τ| ≤ C * ∫ τ in S, |ρ τ| := by
  have hpt : ∀ τ ∈ S, ‖ρ τ * f τ‖ ≤ C * |ρ τ| := fun τ hτ ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_le τ hτ) (abs_nonneg _)
  have hint : IntegrableOn (fun τ ↦ ρ τ * f τ) S :=
    (hρ_int.norm.const_mul C).mono' ((hρ_cont.mul hf_cont).aestronglyMeasurable hS)
      ((ae_restrict_mem hS).mono hpt)
  exact ⟨hint, abs_setIntegral_le_mul_of_norm_le hS hint hρ_int.norm hpt⟩

/-- Unified Banach contraction engine on `BoundedContinuousFunction α ℝ`. -/
private lemma exists_fixedPoint_of_half_contraction {α : Type*} [TopologicalSpace α]
    (Φ : (α →ᵇ ℝ) → (α →ᵇ ℝ)) (B : α → ℝ) (hB_nonneg : ∀ x, 0 ≤ B x)
    (hB_le : ∀ x, B x ≤ 1 / 2)
    (hbound : ∀ h x, |Φ h x| ≤ (1 + ‖h‖) * B x)
    (hlip : ∀ h₁ h₂ x, |Φ h₁ x - Φ h₂ x| ≤ ‖h₁ - h₂‖ * (1 / 2)) :
    ∃ h : α →ᵇ ℝ, Φ h = h ∧ ‖h‖ ≤ 1 ∧ ∀ x, |h x| ≤ 2 * B x := by
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (norm_le (by positivity)).2 fun x ↦ ?_
    simpa [Real.norm_eq_abs, mul_comm] using hlip h₁ h₂ x
  set h := hcontr.fixedPoint Φ
  have hfix : Φ h = h := hcontr.fixedPoint_isFixedPt
  have hΦ0 : ‖Φ 0‖ ≤ 1 / 2 := (norm_le (by norm_num)).2 fun x ↦ by
    have := hbound 0 x
    rw [norm_zero, add_zero, one_mul] at this
    simpa [Real.norm_eq_abs] using this.trans (hB_le x)
  have hnorm : ‖h‖ ≤ 1 := by
    have hd := hcontr.dist_le_of_fixedPoint (0 : α →ᵇ ℝ) hfix
    rw [dist_zero_left, dist_zero_left] at hd
    have hK : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hK] at hd
    have hdiv : ‖Φ 0‖ / (1 - 1 / 2) = 2 * ‖Φ 0‖ := by ring
    linarith
  refine ⟨h, hfix, hnorm, fun x ↦ ?_⟩
  have hx := hbound h x
  rw [hfix] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (hB_nonneg x))

private noncomputable def extendIcc {δ : ℝ} (hδ : 0 ≤ δ) (h : Icc (0 : ℝ) δ →ᵇ ℝ) (r : ℝ) : ℝ :=
  h (Set.projIcc 0 δ hδ r)

private lemma continuous_extendIcc {δ : ℝ} (hδ : 0 ≤ δ) (h : Icc (0 : ℝ) δ →ᵇ ℝ) :
    Continuous (extendIcc hδ h) := h.continuous.comp continuous_projIcc

private lemma abs_extendIcc_le {δ : ℝ} (hδ : 0 ≤ δ) (h : Icc (0 : ℝ) δ →ᵇ ℝ) (r : ℝ) :
    |extendIcc hδ h r| ≤ ‖h‖ := by
  simpa [extendIcc, Real.norm_eq_abs] using h.norm_coe_le_norm (Set.projIcc 0 δ hδ r)

private lemma extendIcc_of_mem {δ : ℝ} (hδ : 0 ≤ δ) (h : Icc (0 : ℝ) δ →ᵇ ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 δ) : extendIcc hδ h r = h ⟨r, hr⟩ := by
  simp [extendIcc, Set.projIcc_of_mem hδ hr]

private noncomputable def extendIci (R : ℝ) (h : Ici R →ᵇ ℝ) (r : ℝ) : ℝ :=
  h ⟨max R r, le_max_left R r⟩

private lemma continuous_extendIci (R : ℝ) (h : Ici R →ᵇ ℝ) : Continuous (extendIci R h) :=
  h.continuous.comp ((continuous_const.max continuous_id).subtype_mk fun r ↦ le_max_left R r)

private lemma abs_extendIci_le (R : ℝ) (h : Ici R →ᵇ ℝ) (r : ℝ) : |extendIci R h r| ≤ ‖h‖ := by
  simpa [extendIci, Real.norm_eq_abs] using h.norm_coe_le_norm ⟨max R r, le_max_left R r⟩

private lemma extendIci_of_mem (R : ℝ) (h : Ici R →ᵇ ℝ) {r : ℝ} (hr : r ∈ Ici R) :
    extendIci R h r = h ⟨r, hr⟩ :=
  congrArg h (Subtype.ext (max_eq_right hr))

/-- Contraction solver for Volterra integral equations `h(r) = ∫ s in Ioc 0 r, g(h)(s)` on
`Icc 0 δ`. -/
private lemma exists_fixedPoint_Ioc_integral {δ : ℝ} (hδ : 0 < δ) {M : ℝ → ℝ}
    (hM_nonneg : ∀ s ∈ Ioc 0 δ, 0 ≤ M s) (hM_int : IntegrableOn M (Ioc 0 δ))
    (hM_le : ∫ s in Ioc 0 δ, M s ≤ 1 / 2)
    (g : (Icc (0 : ℝ) δ →ᵇ ℝ) → ℝ → ℝ)
    (hg_cont : ∀ f, ContinuousOn (g f) (Ioc 0 δ))
    (hg_bound : ∀ f, ∀ s ∈ Ioc 0 δ, ‖g f s‖ ≤ (1 + ‖f‖) * M s)
    (hg_lip : ∀ f₁ f₂, ∀ s ∈ Ioc 0 δ, ‖g f₁ s - g f₂ s‖ ≤ ‖f₁ - f₂‖ * M s) :
    ∃ hf_pt : Icc (0 : ℝ) δ →ᵇ ℝ,
      ‖hf_pt‖ ≤ 1 ∧
      (∀ r ∈ Ioc 0 δ, HasDerivWithinAt (extendIcc hδ.le hf_pt) (g hf_pt r) (Ioc 0 δ) r) ∧
      Tendsto (extendIcc hδ.le hf_pt) (𝓝[>] 0) (𝓝 0) ∧
      (∀ r ∈ Ioc 0 δ, |extendIcc hδ.le hf_pt r| ≤ 2 * ∫ s in Ioc 0 r, M s) := by
  have hg_int : ∀ f, IntegrableOn (g f) (Ioc 0 δ) := fun f ↦
    (hM_int.const_mul (1 + ‖f‖)).mono' ((hg_cont f).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hg_bound f s hs)
  let B : Icc (0 : ℝ) δ → ℝ := fun x ↦ ∫ s in Ioc 0 x.1, M s
  have hB_nonneg : ∀ x, 0 ≤ B x := fun x ↦
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      hM_nonneg s ⟨hs.1, hs.2.trans x.2.2⟩
  have hB_le : ∀ x, B x ≤ 1 / 2 := fun x ↦
    (MeasureTheory.setIntegral_mono_set hM_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hM_nonneg s hs)
      (Eventually.of_forall (Ioc_subset_Ioc_right x.2.2))).trans hM_le
  have hbound_int : ∀ f (x : Icc (0 : ℝ) δ), |∫ s in Ioc 0 x.1, g f s| ≤ (1 + ‖f‖) * B x :=
    fun f x ↦ abs_setIntegral_le_mul_of_norm_le measurableSet_Ioc
      ((hg_int f).mono_set (Ioc_subset_Ioc_right x.2.2))
      (hM_int.mono_set (Ioc_subset_Ioc_right x.2.2))
      fun s hs ↦ hg_bound f s ⟨hs.1, hs.2.trans x.2.2⟩
  let Φ : (Icc (0 : ℝ) δ →ᵇ ℝ) → (Icc (0 : ℝ) δ →ᵇ ℝ) := fun f ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ ∫ s in Ioc 0 x.1, g f s,
        (continuousOn_setIntegral_Ioc_zero hδ.le (hg_int f)).comp_continuous
          continuous_subtype_val fun x ↦ x.2⟩
      (1 + ‖f‖) fun x y ↦ by
        rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
        have hbx : ∀ z : Icc (0 : ℝ) δ, |∫ s in Ioc 0 z.1, g f s| ≤ (1 + ‖f‖) * (1 / 2) :=
          fun z ↦ (hbound_int f z).trans (mul_le_mul_of_nonneg_left (hB_le z) (by positivity))
        linarith [abs_sub (∫ s in Ioc 0 x.1, g f s) (∫ s in Ioc 0 y.1, g f s), hbx x, hbx y]
  have hΦ_lip : ∀ f₁ f₂ x, |Φ f₁ x - Φ f₂ x| ≤ ‖f₁ - f₂‖ * (1 / 2) := by
    intro f₁ f₂ x
    rw [show Φ f₁ x - Φ f₂ x = ∫ s in Ioc 0 x.1, (g f₁ s - g f₂ s) from
      (MeasureTheory.integral_sub ((hg_int f₁).mono_set (Ioc_subset_Ioc_right x.2.2))
        ((hg_int f₂).mono_set (Ioc_subset_Ioc_right x.2.2))).symm]
    exact (abs_setIntegral_le_mul_of_norm_le measurableSet_Ioc
      (((hg_int f₁).sub (hg_int f₂)).mono_set (Ioc_subset_Ioc_right x.2.2))
      (hM_int.mono_set (Ioc_subset_Ioc_right x.2.2))
      fun s hs ↦ hg_lip f₁ f₂ s ⟨hs.1, hs.2.trans x.2.2⟩).trans
      (mul_le_mul_of_nonneg_left (hB_le x) (norm_nonneg _))
  obtain ⟨hf_pt, hfix, hnorm, hpt_bound⟩ :=
    exists_fixedPoint_of_half_contraction Φ B hB_nonneg hB_le hbound_int hΦ_lip
  have hh_eq : ∀ r ∈ Icc 0 δ, extendIcc hδ.le hf_pt r = ∫ s in Ioc 0 r, g hf_pt s := fun r hr ↦ by
    have := congr_arg (fun f : Icc (0 : ℝ) δ →ᵇ ℝ ↦ f ⟨r, hr⟩) hfix
    simpa [extendIcc_of_mem hδ.le hf_pt hr, Φ] using this.symm
  refine ⟨hf_pt, hnorm, fun r hr ↦
      (hasDerivWithinAt_setIntegral_Ioc_zero hδ (hg_int hf_pt) (hg_cont hf_pt) hr).congr
        (fun x hx ↦ hh_eq x (Ioc_subset_Icc_self hx)) (hh_eq r (Ioc_subset_Icc_self hr)), ?_,
    fun r hr ↦ by
      simpa [extendIcc_of_mem hδ.le hf_pt (Ioc_subset_Icc_self hr), B] using
        hpt_bound ⟨r, Ioc_subset_Icc_self hr⟩⟩
  have h0 : extendIcc hδ.le hf_pt 0 = 0 := by simpa using hh_eq 0 ⟨le_rfl, hδ.le⟩
  have hc : Tendsto (extendIcc hδ.le hf_pt) (𝓝 0) (𝓝 (extendIcc hδ.le hf_pt 0)) :=
    (continuous_extendIcc hδ.le hf_pt).continuousAt.tendsto
  rw [h0] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-- Contraction solver for tail integral equations `h(r) = -∫ s in Ici r, g(h)(s)` on `Ici R`. -/
private lemma exists_fixedPoint_Ici_integral {R : ℝ} {M : ℝ → ℝ}
    (hM_nonneg : ∀ s ∈ Ici R, 0 ≤ M s) (hM_int : IntegrableOn M (Ici R))
    (hM_le : ∫ s in Ici R, M s ≤ 1 / 2)
    (g : (Ici R →ᵇ ℝ) → ℝ → ℝ)
    (hg_cont : ∀ f, ContinuousOn (g f) (Ici R))
    (hg_bound : ∀ f, ∀ s ∈ Ici R, ‖g f s‖ ≤ (1 + ‖f‖) * M s)
    (hg_lip : ∀ f₁ f₂, ∀ s ∈ Ici R, ‖g f₁ s - g f₂ s‖ ≤ ‖f₁ - f₂‖ * M s) :
    ∃ hf_pt : Ici R →ᵇ ℝ,
      ‖hf_pt‖ ≤ 1 ∧
      (∀ r ∈ Ici R, HasDerivWithinAt (extendIci R hf_pt) (g hf_pt r) (Ici R) r) ∧
      Tendsto (extendIci R hf_pt) atTop (𝓝 0) ∧
      (∀ r ∈ Ici R, |extendIci R hf_pt r| ≤ 2 * ∫ s in Ici r, M s) := by
  have hg_int : ∀ f, IntegrableOn (g f) (Ici R) := fun f ↦
    (hM_int.const_mul (1 + ‖f‖)).mono' ((hg_cont f).aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ hg_bound f s hs)
  let B : Ici R → ℝ := fun x ↦ ∫ s in Ici x.1, M s
  have hB_nonneg : ∀ x, 0 ≤ B x := fun x ↦
    MeasureTheory.setIntegral_nonneg measurableSet_Ici fun s hs ↦ hM_nonneg s (x.2.trans hs)
  have hB_le : ∀ x, B x ≤ 1 / 2 := fun x ↦
    (MeasureTheory.setIntegral_mono_set hM_int
      ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ hM_nonneg s hs)
      (Eventually.of_forall (Ici_subset_Ici.2 x.2))).trans hM_le
  have hbound_int : ∀ f (x : Ici R), |-(∫ s in Ici x.1, g f s)| ≤ (1 + ‖f‖) * B x :=
    fun f x ↦ by
      rw [abs_neg]
      exact abs_setIntegral_le_mul_of_norm_le measurableSet_Ici
        ((hg_int f).mono_set (Ici_subset_Ici.2 x.2)) (hM_int.mono_set (Ici_subset_Ici.2 x.2))
        fun s hs ↦ hg_bound f s (x.2.trans hs)
  let Φ : (Ici R →ᵇ ℝ) → (Ici R →ᵇ ℝ) := fun f ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ -(∫ s in Ici x.1, g f s),
        ((continuousOn_setIntegral_Ici (hg_int f)).neg).comp_continuous
          continuous_subtype_val fun x ↦ x.2⟩
      (1 + ‖f‖) fun x y ↦ by
        rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
        have hbx : ∀ z : Ici R, |-(∫ s in Ici z.1, g f s)| ≤ (1 + ‖f‖) * (1 / 2) :=
          fun z ↦ (hbound_int f z).trans (mul_le_mul_of_nonneg_left (hB_le z) (by positivity))
        linarith [abs_sub (-(∫ s in Ici x.1, g f s)) (-(∫ s in Ici y.1, g f s)), hbx x, hbx y]
  have hΦ_lip : ∀ f₁ f₂ x, |Φ f₁ x - Φ f₂ x| ≤ ‖f₁ - f₂‖ * (1 / 2) := by
    intro f₁ f₂ x
    have hdiff : Φ f₁ x - Φ f₂ x = -(∫ s in Ici x.1, (g f₁ s - g f₂ s)) := by
      change -(∫ s in Ici x.1, g f₁ s) - -(∫ s in Ici x.1, g f₂ s) = _
      rw [MeasureTheory.integral_sub ((hg_int f₁).mono_set (Ici_subset_Ici.2 x.2))
        ((hg_int f₂).mono_set (Ici_subset_Ici.2 x.2))]
      ring
    rw [hdiff, abs_neg]
    exact (abs_setIntegral_le_mul_of_norm_le measurableSet_Ici
      (((hg_int f₁).sub (hg_int f₂)).mono_set (Ici_subset_Ici.2 x.2))
      (hM_int.mono_set (Ici_subset_Ici.2 x.2))
      fun s hs ↦ hg_lip f₁ f₂ s (x.2.trans hs)).trans
      (mul_le_mul_of_nonneg_left (hB_le x) (norm_nonneg _))
  obtain ⟨hf_pt, hfix, hnorm, hpt_bound⟩ :=
    exists_fixedPoint_of_half_contraction Φ B hB_nonneg hB_le hbound_int hΦ_lip
  have hh_eq : ∀ r ∈ Ici R, extendIci R hf_pt r = -(∫ s in Ici r, g hf_pt s) := fun r hr ↦ by
    have := congr_arg (fun f : Ici R →ᵇ ℝ ↦ f ⟨r, hr⟩) hfix
    simpa [extendIci_of_mem R hf_pt hr, Φ] using this.symm
  have hh_bound : ∀ r ∈ Ici R, |extendIci R hf_pt r| ≤ 2 * ∫ s in Ici r, M s := fun r hr ↦ by
    simpa [extendIci_of_mem R hf_pt hr, B] using hpt_bound ⟨r, hr⟩
  refine ⟨hf_pt, hnorm, fun r hr ↦ ?_, ?_, hh_bound⟩
  · have hneg := (hasDerivWithinAt_setIntegral_Ici (hg_int hf_pt) (hg_cont hf_pt) hr).neg
    rw [neg_neg] at hneg
    exact hneg.congr (fun x hx ↦ hh_eq x hx) (hh_eq r hr)
  · refine squeeze_zero_norm' (a := fun r ↦ 2 * ∫ s in Ici r, M s) ?_ ?_
    · filter_upwards [eventually_ge_atTop R] with r hr
      simpa [Real.norm_eq_abs] using hh_bound r hr
    · simpa using (tendsto_setIntegral_Ici_atTop hM_int).const_mul 2

private lemma weight_mul_cancel {d s : ℝ} {U : ℝ → ℝ} (hs : 0 < s) (hU : U s ≠ 0) :
    s ^ (d - 1) * U s ^ 2 * (s ^ (1 - d) * (U s ^ 2)⁻¹) = 1 := by
  have hr : s ^ (d - 1) * s ^ (1 - d) = 1 := by
    rw [← Real.rpow_add hs]
    have : d - 1 + (1 - d) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hu : U s ^ 2 * (U s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hU)
  calc s ^ (d - 1) * U s ^ 2 * (s ^ (1 - d) * (U s ^ 2)⁻¹)
      = (s ^ (d - 1) * s ^ (1 - d)) * (U s ^ 2 * (U s ^ 2)⁻¹) := by ring
    _ = 1 := by rw [hr, hu, mul_one]

private lemma continuousOn_density_and_weight {d : ℝ} {W Q U U' : ℝ → ℝ} {I : Set ℝ}
    (hI : I ⊆ Ioi 0) (hW : ContinuousOn W (Ioi 0)) (hQ : ContinuousOn Q I)
    (hU : IsRadialSturmSolOn d Q I U U') (hU_ne : ∀ r ∈ I, U r ≠ 0) :
    ContinuousOn (radialSturmPerturbDensity d W Q U) I ∧
      ContinuousOn (fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹) I := by
  have hU_cont : ContinuousOn U I := hU.continuousOn_left
  have hr1 : ContinuousOn (fun s : ℝ ↦ s ^ (d - 1)) I :=
    fun s hs ↦ (Real.continuousAt_rpow_const s (d - 1) (Or.inl (hI hs).ne')).continuousWithinAt
  have hr2 : ContinuousOn (fun s : ℝ ↦ s ^ (1 - d)) I :=
    fun s hs ↦ (Real.continuousAt_rpow_const s (1 - d) (Or.inl (hI hs).ne')).continuousWithinAt
  refine ⟨(hr1.mul ((hW.mono hI).sub hQ)).mul (hU_cont.pow 2),
    hr2.mul ((hU_cont.pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hU_ne s hs))⟩

private lemma abs_one_add_le_of_abs_le {x C : ℝ} (hx : |x| ≤ C) : |1 + x| ≤ 1 + C := by
  calc |1 + x| ≤ |1| + |x| := abs_add_le 1 x
    _ = 1 + |x| := by rw [abs_one]
    _ ≤ 1 + C := by linarith

/-- Uniform weighted integral bound and Lipschitz estimate for inner kernel
`s ↦ ± w s * ∫ τ in S, ρ τ * (1 + F τ)`. -/
private lemma kernel_bound_and_lip {S : Set ℝ} (hS : MeasurableSet S) {ρ : ℝ → ℝ}
    (hρ_int : IntegrableOn ρ S) (hρ_cont : ContinuousOn ρ S) {w_val : ℝ} (hw : 0 ≤ w_val) :
    (∀ {F : ℝ → ℝ} {C : ℝ}, ContinuousOn F S → (∀ τ ∈ S, |F τ| ≤ C) →
      IntegrableOn (fun τ ↦ ρ τ * (1 + F τ)) S ∧
      w_val * |∫ τ in S, ρ τ * (1 + F τ)| ≤ (1 + C) * (w_val * ∫ τ in S, |ρ τ|)) ∧
    (∀ {F₁ F₂ : ℝ → ℝ} {L : ℝ}, ContinuousOn F₁ S → ContinuousOn F₂ S →
      (∀ τ ∈ S, |F₁ τ - F₂ τ| ≤ L) →
      IntegrableOn (fun τ ↦ ρ τ * (1 + F₁ τ)) S → IntegrableOn (fun τ ↦ ρ τ * (1 + F₂ τ)) S →
      w_val * |(∫ τ in S, ρ τ * (1 + F₁ τ)) - ∫ τ in S, ρ τ * (1 + F₂ τ)| ≤
        L * (w_val * ∫ τ in S, |ρ τ|)) := by
  refine ⟨fun {F C} hF hFle ↦ ?_, fun {F₁ F₂ L} hF₁ hF₂ hdiff h1 h2 ↦ ?_⟩
  · have h := integrableOn_and_abs_setIntegral_mul_le (f := fun τ ↦ 1 + F τ) hS hρ_int hρ_cont
      (continuousOn_const.add hF) (fun τ hτ ↦ abs_one_add_le_of_abs_le (hFle τ hτ))
    exact ⟨h.1, by have := mul_le_mul_of_nonneg_left h.2 hw; linarith⟩
  · have heq : (∫ τ in S, ρ τ * (1 + F₁ τ)) - ∫ τ in S, ρ τ * (1 + F₂ τ) =
        ∫ τ in S, ρ τ * (F₁ τ - F₂ τ) := by
      rw [← MeasureTheory.integral_sub h1 h2]
      congr 1; ext τ; ring
    rw [heq]
    have h := (integrableOn_and_abs_setIntegral_mul_le (f := fun τ ↦ F₁ τ - F₂ τ) hS hρ_int hρ_cont
      (hF₁.sub hF₂) hdiff).2
    have := mul_le_mul_of_nonneg_left h hw
    linarith

private lemma abs_h'_le_two_mul {x C y : ℝ} (hC : C ≤ 1) (hy : 0 ≤ y)
    (hx : ‖x‖ ≤ (1 + C) * y) : |x| ≤ 2 * y := by
  rw [Real.norm_eq_abs] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) hy)

private lemma continuousOn_mul_one_add {ρ h : ℝ → ℝ} {S : Set ℝ}
    (hρ : ContinuousOn ρ S) (hh : Continuous h) :
    ContinuousOn (fun τ ↦ ρ τ * (1 + h τ)) S :=
  hρ.mul (continuousOn_const.add hh.continuousOn)

end PerturbationHelpers

/-! ### Perturbative Fundamental Solutions Near `0` and `∞` (Cases (i)–(iv)) -/

section PerturbationTheorems

variable {d a : ℝ} {W Q U U' : ℝ → ℝ}

/-- **Perturbative fundamental solution near `0` (Case (i), integrable `ρ`).**
Suppose `a > 0`, `W` is continuous on `(0, ∞)`, `Q` is continuous on `(0, a]`, `(U, U')` solves
`U'' + ((d - 1) / r) U' - Q(r) U = 0` on `(0, a]` with `U(r) ≠ 0`, and both
`ρ(τ) = τ^(d - 1) (W(τ) - Q(τ)) U(τ)^2` and
`s ↦ s^(1 - d) (U(s)^2)⁻¹ ∫ τ in Ioc 0 s, |ρ(τ)|` are integrable on `(0, a]`.
Then there exist `δ ∈ (0, a)`, a global `C²` solution `(u, u')` of
`u'' + ((d - 1) / r) u' - W(r) u = 0` on `(0, ∞)`, and a correction `(h, h')` on `(0, δ]` with
`u = U(1 + h)`, `u' = U'(1 + h) + U h'`, `(r^(d - 1) U(r)^2 h'(r))' = ρ(r) (1 + h(r))`,
`h(r) → 0` as `r → 0⁺`, and sharp factor-`2` integral bounds on `|h|` and `|h'|`. -/
theorem exists_radialSturm_perturb_zero_of_integrable (ha : 0 < a)
    (hW : ContinuousOn W (Ioi 0)) (hQ : ContinuousOn Q (Ioc 0 a))
    (hU : IsRadialSturmSolOn d Q (Ioc 0 a) U U') (hU_ne : ∀ r ∈ Ioc 0 a, U r ≠ 0)
    (hρ_int : IntegrableOn (radialSturmPerturbDensity d W Q U) (Ioc 0 a))
    (hM_int : IntegrableOn (fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹ *
      ∫ τ in Ioc 0 s, |radialSturmPerturbDensity d W Q U τ|) (Ioc 0 a)) :
    ∃ δ ∈ Ioo 0 a, ∃ u u' h h' : ℝ → ℝ,
      IsRadialSturmSol d W u u' ∧
      ContDiffOn ℝ 2 u (Ioi 0) ∧
      (∀ r ∈ Ioc 0 δ, u r = U r * (1 + h r)) ∧
      (∀ r ∈ Ioc 0 δ, u' r = U' r * (1 + h r) + U r * h' r) ∧
      (∀ r ∈ Ioc 0 δ, HasDerivWithinAt h (h' r) (Ioc 0 δ) r) ∧
      (∀ r ∈ Ioc 0 δ, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
        (radialSturmPerturbDensity d W Q U r * (1 + h r)) (Ioc 0 δ) r) ∧
      Tendsto h (𝓝[>] 0) (𝓝 0) ∧
      (∀ r ∈ Ioc 0 δ, |h r| ≤ 2 * ∫ s in Ioc 0 r,
        s ^ (1 - d) * (U s ^ 2)⁻¹ * ∫ τ in Ioc 0 s, |radialSturmPerturbDensity d W Q U τ|) ∧
      (∀ r ∈ Ioc 0 δ, |h' r| ≤ 2 * r ^ (1 - d) * (U r ^ 2)⁻¹ *
        ∫ τ in Ioc 0 r, |radialSturmPerturbDensity d W Q U τ|) := by
  let ρ := radialSturmPerturbDensity d W Q U
  let w : ℝ → ℝ := fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹
  let M : ℝ → ℝ := fun s ↦ w s * ∫ τ in Ioc 0 s, |ρ τ|
  have hw_nonneg : ∀ s ∈ Ioc 0 a, 0 ≤ w s :=
    fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.1.le _) (inv_nonneg.2 (sq_nonneg _))
  have hM_nonneg : ∀ s ∈ Ioc 0 a, 0 ≤ M s := fun s hs ↦
    mul_nonneg (hw_nonneg s hs)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
  have ⟨hρ_cont, hw_cont⟩ := continuousOn_density_and_weight Ioc_subset_Ioi_self hW hQ hU hU_ne
  obtain ⟨δ, hδ_le, hδ_mem⟩ := (((tendsto_setIntegral_Ioc_zero ha hM_int).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (Ioo_mem_nhdsGT ha)).exists
  have hδ : 0 < δ := hδ_mem.1
  have hIsub : Ioc 0 δ ⊆ Ioc 0 a := Ioc_subset_Ioc_right hδ_mem.2.le
  have hρ_δ : IntegrableOn ρ (Ioc 0 δ) := hρ_int.mono_set hIsub
  let g : (Icc (0 : ℝ) δ →ᵇ ℝ) → ℝ → ℝ :=
    fun f s ↦ w s * ∫ τ in Ioc 0 s, ρ τ * (1 + extendIcc hδ.le f τ)
  have hρf_int : ∀ f : Icc (0 : ℝ) δ →ᵇ ℝ,
      IntegrableOn (fun τ ↦ ρ τ * (1 + extendIcc hδ.le f τ)) (Ioc 0 δ) := fun f ↦
    (kernel_bound_and_lip measurableSet_Ioc hρ_δ (hρ_cont.mono hIsub) le_rfl).1
      (continuous_extendIcc hδ.le f).continuousOn (fun τ _ ↦ abs_extendIcc_le hδ.le f τ) |>.1
  have hg_cont : ∀ f, ContinuousOn (g f) (Ioc 0 δ) := fun f ↦
    (hw_cont.mono hIsub).mul
      ((continuousOn_setIntegral_Ioc_zero hδ.le (hρf_int f)).mono Ioc_subset_Icc_self)
  have hg_bound : ∀ f, ∀ s ∈ Ioc 0 δ, ‖g f s‖ ≤ (1 + ‖f‖) * M s := fun f s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (kernel_bound_and_lip measurableSet_Ioc (hρ_δ.mono_set (Ioc_subset_Ioc_right hs.2))
      (hρ_cont.mono (hIsub.trans' (Ioc_subset_Ioc_right hs.2))) (hw_nonneg s (hIsub hs))).1
      (continuous_extendIcc hδ.le f).continuousOn (fun τ _ ↦ abs_extendIcc_le hδ.le f τ) |>.2
  have hg_lip : ∀ f₁ f₂, ∀ s ∈ Ioc 0 δ, ‖g f₁ s - g f₂ s‖ ≤ ‖f₁ - f₂‖ * M s := fun f₁ f₂ s hs ↦ by
    rw [Real.norm_eq_abs, show g f₁ s - g f₂ s = w s *
      ((∫ τ in Ioc 0 s, ρ τ * (1 + extendIcc hδ.le f₁ τ)) -
        ∫ τ in Ioc 0 s, ρ τ * (1 + extendIcc hδ.le f₂ τ)) by simp only [g]; ring,
      abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (kernel_bound_and_lip measurableSet_Ioc (hρ_δ.mono_set (Ioc_subset_Ioc_right hs.2))
      (hρ_cont.mono (hIsub.trans' (Ioc_subset_Ioc_right hs.2))) (hw_nonneg s (hIsub hs))).2
      (continuous_extendIcc hδ.le f₁).continuousOn (continuous_extendIcc hδ.le f₂).continuousOn
      (fun τ _ ↦ by simpa [extendIcc] using abs_extendIcc_le hδ.le (f₁ - f₂) τ)
      ((hρf_int f₁).mono_set (Ioc_subset_Ioc_right hs.2))
      ((hρf_int f₂).mono_set (Ioc_subset_Ioc_right hs.2))
  obtain ⟨hf_pt, hnorm, hh_deriv, hh_tend, hh_bound⟩ :=
    exists_fixedPoint_Ioc_integral hδ (fun s hs ↦ hM_nonneg s (hIsub hs))
      (hM_int.mono_set hIsub) hδ_le g hg_cont hg_bound hg_lip
  let h : ℝ → ℝ := extendIcc hδ.le hf_pt
  let h' : ℝ → ℝ := g hf_pt
  have hdiv : ∀ r ∈ Ioc 0 δ, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
      (ρ r * (1 + h r)) (Ioc 0 δ) r := fun r hr ↦
    (hasDerivWithinAt_setIntegral_Ioc_zero hδ (hρf_int hf_pt)
      (continuousOn_mul_one_add (hρ_cont.mono hIsub) (continuous_extendIcc hδ.le hf_pt)) hr).congr
      (fun s hs ↦ by
        dsimp only [h', g, h]
        rw [← mul_assoc, weight_mul_cancel hs.1 (hU_ne s (hIsub hs)), one_mul])
      (by
        dsimp only [h', g, h]
        rw [← mul_assoc, weight_mul_cancel hr.1 (hU_ne r (hIsub hr)), one_mul])
  obtain ⟨u, u', hu_sol, hu_agree⟩ := exists_isRadialSturmSol_agree_on hW ordConnected_Ioc
    Ioc_subset_Ioi_self ⟨δ, hδ, le_rfl⟩ (isRadialSturmSolOn_mul_one_add_of_divergence
      Ioc_subset_Ioi_self (hU.mono hIsub) (fun r hr ↦ hU_ne r (hIsub hr)) hh_deriv hdiv)
  refine ⟨δ, hδ_mem, u, u', h, h', hu_sol, hu_sol.contDiffOn_two hW,
    fun r hr ↦ (hu_agree r hr).1, fun r hr ↦ (hu_agree r hr).2, hh_deriv, hdiv, hh_tend,
    hh_bound, fun r hr ↦ ?_⟩
  simpa only [M, w, mul_assoc] using
    abs_h'_le_two_mul hnorm (hM_nonneg r (hIsub hr)) (hg_bound hf_pt r hr)

/-- **Perturbative fundamental solution near `0` (Case (ii), tail-integrable `ρ`).**
Suppose `a > 0`, `W` is continuous on `(0, ∞)`, `Q` is continuous on `(0, a]`, `(U, U')` solves
`U'' + ((d - 1) / r) U' - Q(r) U = 0` on `(0, a]` with `U(r) ≠ 0`, and
`s ↦ s^(1 - d) (U(s)^2)⁻¹ ∫ τ in Ioc s a, |ρ(τ)|` is integrable on `(0, a]`.
Then there exist `δ ∈ (0, a)`, a global `C²` solution `(u, u')` on `(0, ∞)`, and `(h, h')` on
`(0, δ]` with `u = U(1 + h)`, `u' = U'(1 + h) + U h'`, `(r^(d - 1) U(r)^2 h'(r))' = ρ(r)(1 + h(r))`,
`h(r) → 0` as `r → 0⁺`, and sharp factor-`2` integral bounds on `|h|` and `|h'|`. -/
theorem exists_radialSturm_perturb_zero_of_tail_integrable (ha : 0 < a)
    (hW : ContinuousOn W (Ioi 0)) (hQ : ContinuousOn Q (Ioc 0 a))
    (hU : IsRadialSturmSolOn d Q (Ioc 0 a) U U') (hU_ne : ∀ r ∈ Ioc 0 a, U r ≠ 0)
    (hM_int : IntegrableOn (fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹ *
      ∫ τ in Ioc s a, |radialSturmPerturbDensity d W Q U τ|) (Ioc 0 a)) :
    ∃ δ ∈ Ioo 0 a, ∃ u u' h h' : ℝ → ℝ,
      IsRadialSturmSol d W u u' ∧
      ContDiffOn ℝ 2 u (Ioi 0) ∧
      (∀ r ∈ Ioc 0 δ, u r = U r * (1 + h r)) ∧
      (∀ r ∈ Ioc 0 δ, u' r = U' r * (1 + h r) + U r * h' r) ∧
      (∀ r ∈ Ioc 0 δ, HasDerivWithinAt h (h' r) (Ioc 0 δ) r) ∧
      (∀ r ∈ Ioc 0 δ, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
        (radialSturmPerturbDensity d W Q U r * (1 + h r)) (Ioc 0 δ) r) ∧
      Tendsto h (𝓝[>] 0) (𝓝 0) ∧
      (∀ r ∈ Ioc 0 δ, |h r| ≤ 2 * ∫ s in Ioc 0 r,
        s ^ (1 - d) * (U s ^ 2)⁻¹ * ∫ τ in Ioc s a, |radialSturmPerturbDensity d W Q U τ|) ∧
      (∀ r ∈ Ioc 0 δ, |h' r| ≤ 2 * r ^ (1 - d) * (U r ^ 2)⁻¹ *
        ∫ τ in Ioc r δ, |radialSturmPerturbDensity d W Q U τ|) := by
  let ρ := radialSturmPerturbDensity d W Q U
  let w : ℝ → ℝ := fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹
  let M : ℝ → ℝ := fun s ↦ w s * ∫ τ in Ioc s a, |ρ τ|
  have hw_nonneg : ∀ s ∈ Ioc 0 a, 0 ≤ w s :=
    fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.1.le _) (inv_nonneg.2 (sq_nonneg _))
  have hM_nonneg : ∀ s ∈ Ioc 0 a, 0 ≤ M s := fun s hs ↦
    mul_nonneg (hw_nonneg s hs)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
  have ⟨hρ_cont, hw_cont⟩ := continuousOn_density_and_weight Ioc_subset_Ioi_self hW hQ hU hU_ne
  obtain ⟨δ, hδ_le, hδ_mem⟩ := (((tendsto_setIntegral_Ioc_zero ha hM_int).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (Ioo_mem_nhdsGT ha)).exists
  have hδ : 0 < δ := hδ_mem.1
  have hδa : δ ≤ a := hδ_mem.2.le
  have hIsub : Ioc 0 δ ⊆ Ioc 0 a := Ioc_subset_Ioc_right hδa
  have hρ_loc : ∀ s ∈ Ioc 0 a, IntegrableOn ρ (Ioc s a) := fun s hs ↦
    ((hρ_cont.mono (Icc_subset_Ioc hs.1 le_rfl)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have htail_le : ∀ s ∈ Ioc 0 δ, ∫ τ in Ioc s δ, |ρ τ| ≤ ∫ τ in Ioc s a, |ρ τ| := fun s hs ↦
    MeasureTheory.setIntegral_mono_set (hρ_loc s (hIsub hs)).norm
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right hδa))
  let g : (Icc (0 : ℝ) δ →ᵇ ℝ) → ℝ → ℝ :=
    fun f s ↦ -(w s * ∫ τ in Ioc s δ, ρ τ * (1 + extendIcc hδ.le f τ))
  have hg_cont : ∀ f, ContinuousOn (g f) (Ioc 0 δ) := fun f ↦
    ((hw_cont.mono hIsub).mul fun s hs ↦ (hasDerivWithinAt_setIntegral_Ioc_right hδ
      (continuousOn_mul_one_add (hρ_cont.mono hIsub) (continuous_extendIcc hδ.le f))
      hs).continuousWithinAt).neg
  have hg_bound_δ : ∀ f, ∀ s ∈ Ioc 0 δ, ‖g f s‖ ≤ (1 + ‖f‖) * (w s * ∫ τ in Ioc s δ, |ρ τ|) := by
    intro f s hs
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (kernel_bound_and_lip measurableSet_Ioc
      ((hρ_loc s (hIsub hs)).mono_set (Ioc_subset_Ioc_right hδa))
      (hρ_cont.mono (Ioc_subset_Ioc hs.1.le hδa)) (hw_nonneg s (hIsub hs))).1
      (continuous_extendIcc hδ.le f).continuousOn (fun τ _ ↦ abs_extendIcc_le hδ.le f τ) |>.2
  have hg_bound : ∀ f, ∀ s ∈ Ioc 0 δ, ‖g f s‖ ≤ (1 + ‖f‖) * M s := fun f s hs ↦
    (hg_bound_δ f s hs).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (htail_le s hs) (hw_nonneg s (hIsub hs))) (by positivity))
  have hg_lip : ∀ f₁ f₂, ∀ s ∈ Ioc 0 δ, ‖g f₁ s - g f₂ s‖ ≤ ‖f₁ - f₂‖ * M s := fun f₁ f₂ s hs ↦ by
    have hker := kernel_bound_and_lip measurableSet_Ioc
      ((hρ_loc s (hIsub hs)).mono_set (Ioc_subset_Ioc_right hδa))
      (hρ_cont.mono (Ioc_subset_Ioc hs.1.le hδa)) (hw_nonneg s (hIsub hs))
    rw [Real.norm_eq_abs, show g f₁ s - g f₂ s = -(w s *
      ((∫ τ in Ioc s δ, ρ τ * (1 + extendIcc hδ.le f₁ τ)) -
        ∫ τ in Ioc s δ, ρ τ * (1 + extendIcc hδ.le f₂ τ))) by simp only [g]; ring,
      abs_neg, abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (hker.2 (continuous_extendIcc hδ.le f₁).continuousOn
      (continuous_extendIcc hδ.le f₂).continuousOn
      (fun τ _ ↦ by simpa [extendIcc] using abs_extendIcc_le hδ.le (f₁ - f₂) τ)
      (hker.1 (continuous_extendIcc hδ.le f₁).continuousOn
        (fun τ _ ↦ abs_extendIcc_le hδ.le f₁ τ)).1
      (hker.1 (continuous_extendIcc hδ.le f₂).continuousOn
        (fun τ _ ↦ abs_extendIcc_le hδ.le f₂ τ)).1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htail_le s hs)
        (hw_nonneg s (hIsub hs))) (norm_nonneg _))
  obtain ⟨hf_pt, hnorm, hh_deriv, hh_tend, hh_bound⟩ :=
    exists_fixedPoint_Ioc_integral hδ (fun s hs ↦ hM_nonneg s (hIsub hs))
      (hM_int.mono_set hIsub) hδ_le g hg_cont hg_bound hg_lip
  let h : ℝ → ℝ := extendIcc hδ.le hf_pt
  let h' : ℝ → ℝ := g hf_pt
  have hdiv : ∀ r ∈ Ioc 0 δ, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
      (ρ r * (1 + h r)) (Ioc 0 δ) r := fun r hr ↦ by
    have hneg := (hasDerivWithinAt_setIntegral_Ioc_right hδ
      (continuousOn_mul_one_add (hρ_cont.mono hIsub) (continuous_extendIcc hδ.le hf_pt)) hr).neg
    rw [neg_neg] at hneg
    exact hneg.congr
      (fun s hs ↦ by
        change s ^ (d - 1) * U s ^ 2 * (-(w s * ∫ τ in Ioc s δ, ρ τ * (1 + h τ))) =
          -(∫ τ in Ioc s δ, ρ τ * (1 + h τ))
        rw [mul_neg, ← mul_assoc, weight_mul_cancel hs.1 (hU_ne s (hIsub hs)), one_mul])
      (by
        change r ^ (d - 1) * U r ^ 2 * (-(w r * ∫ τ in Ioc r δ, ρ τ * (1 + h τ))) =
          -(∫ τ in Ioc r δ, ρ τ * (1 + h τ))
        rw [mul_neg, ← mul_assoc, weight_mul_cancel hr.1 (hU_ne r (hIsub hr)), one_mul])
  obtain ⟨u, u', hu_sol, hu_agree⟩ := exists_isRadialSturmSol_agree_on hW ordConnected_Ioc
    Ioc_subset_Ioi_self ⟨δ, hδ, le_rfl⟩ (isRadialSturmSolOn_mul_one_add_of_divergence
      Ioc_subset_Ioi_self (hU.mono hIsub) (fun r hr ↦ hU_ne r (hIsub hr)) hh_deriv hdiv)
  refine ⟨δ, hδ_mem, u, u', h, h', hu_sol, hu_sol.contDiffOn_two hW,
    fun r hr ↦ (hu_agree r hr).1, fun r hr ↦ (hu_agree r hr).2, hh_deriv, hdiv, hh_tend,
    hh_bound, fun r hr ↦ ?_⟩
  have hnonneg : 0 ≤ w r * ∫ τ in Ioc r δ, |ρ τ| :=
    mul_nonneg (hw_nonneg r (hIsub hr))
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
  simpa only [w, mul_assoc] using abs_h'_le_two_mul hnorm hnonneg (hg_bound_δ hf_pt r hr)

/-- **Perturbative fundamental solution near `∞` (Case (iii), prefix-integrable `ρ`).**
Suppose `a > 0`, `W` is continuous on `(0, ∞)`, `Q` is continuous on `[a, ∞)`, `(U, U')` solves
`U'' + ((d - 1) / r) U' - Q(r) U = 0` on `[a, ∞)` with `U(r) ≠ 0`, and
`s ↦ s^(1 - d) (U(s)^2)⁻¹ ∫ τ in Icc a s, |ρ(τ)|` is integrable on `[a, ∞)`.
Then there exist `R > a`, a global `C²` solution `(u, u')` on `(0, ∞)`, and `(h, h')` on `[R, ∞)`
with `u = U(1 + h)`, `u' = U'(1 + h) + U h'`, `(r^(d - 1) U(r)^2 h'(r))' = ρ(r)(1 + h(r))`,
`h(r) → 0` as `r → ∞`, and sharp factor-`2` integral bounds on `|h|` and `|h'|`. -/
theorem exists_radialSturm_perturb_atTop_of_prefix_integrable (ha : 0 < a)
    (hW : ContinuousOn W (Ioi 0)) (hQ : ContinuousOn Q (Ici a))
    (hU : IsRadialSturmSolOn d Q (Ici a) U U') (hU_ne : ∀ r ∈ Ici a, U r ≠ 0)
    (hM_int : IntegrableOn (fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹ *
      ∫ τ in Icc a s, |radialSturmPerturbDensity d W Q U τ|) (Ici a)) :
    ∃ R > a, ∃ u u' h h' : ℝ → ℝ,
      IsRadialSturmSol d W u u' ∧
      ContDiffOn ℝ 2 u (Ioi 0) ∧
      (∀ r ∈ Ici R, u r = U r * (1 + h r)) ∧
      (∀ r ∈ Ici R, u' r = U' r * (1 + h r) + U r * h' r) ∧
      (∀ r ∈ Ici R, HasDerivWithinAt h (h' r) (Ici R) r) ∧
      (∀ r ∈ Ici R, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
        (radialSturmPerturbDensity d W Q U r * (1 + h r)) (Ici R) r) ∧
      Tendsto h atTop (𝓝 0) ∧
      (∀ r ∈ Ici R, |h r| ≤ 2 * ∫ s in Ici r,
        s ^ (1 - d) * (U s ^ 2)⁻¹ * ∫ τ in Icc a s, |radialSturmPerturbDensity d W Q U τ|) ∧
      (∀ r ∈ Ici R, |h' r| ≤ 2 * r ^ (1 - d) * (U r ^ 2)⁻¹ *
        ∫ τ in Icc R r, |radialSturmPerturbDensity d W Q U τ|) := by
  let ρ := radialSturmPerturbDensity d W Q U
  let w : ℝ → ℝ := fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹
  let M : ℝ → ℝ := fun s ↦ w s * ∫ τ in Icc a s, |ρ τ|
  have hIpos : Ici a ⊆ Ioi 0 := fun _ hr ↦ ha.trans_le hr
  have hw_nonneg : ∀ s ∈ Ici a, 0 ≤ w s :=
    fun s hs ↦ mul_nonneg (Real.rpow_nonneg (hIpos hs).le _) (inv_nonneg.2 (sq_nonneg _))
  have hM_nonneg : ∀ s ∈ Ici a, 0 ≤ M s := fun s hs ↦
    mul_nonneg (hw_nonneg s hs)
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
  have ⟨hρ_cont, hw_cont⟩ := continuousOn_density_and_weight hIpos hW hQ hU hU_ne
  obtain ⟨R, hR_le, hRa⟩ := (((tendsto_setIntegral_Ici_atTop hM_int).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop a)).exists
  have hIsub : Ici R ⊆ Ici a := Ici_subset_Ici.2 hRa.le
  have hpre_le : ∀ s ∈ Ici R, ∫ τ in Icc R s, |ρ τ| ≤ ∫ τ in Icc a s, |ρ τ| := fun s _ ↦
    MeasureTheory.setIntegral_mono_set
      ((hρ_cont.mono Icc_subset_Ici_self).norm.integrableOn_Icc)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_left hRa.le))
  let g : (Ici R →ᵇ ℝ) → ℝ → ℝ :=
    fun f s ↦ w s * ∫ τ in Icc R s, ρ τ * (1 + extendIci R f τ)
  have hg_cont : ∀ f, ContinuousOn (g f) (Ici R) := fun f ↦
    (hw_cont.mono hIsub).mul fun s hs ↦ (hasDerivWithinAt_setIntegral_Icc_left
      (continuousOn_mul_one_add (hρ_cont.mono hIsub) (continuous_extendIci R f))
      hs).continuousWithinAt
  have hg_bound_R : ∀ f, ∀ s ∈ Ici R, ‖g f s‖ ≤ (1 + ‖f‖) * (w s * ∫ τ in Icc R s, |ρ τ|) := by
    intro f s hs
    have hρs : IntegrableOn ρ (Icc R s) :=
      ((hρ_cont.mono hIsub).mono Icc_subset_Ici_self).integrableOn_Icc
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (kernel_bound_and_lip measurableSet_Icc hρs
      ((hρ_cont.mono hIsub).mono Icc_subset_Ici_self) (hw_nonneg s (hIsub hs))).1
      (continuous_extendIci R f).continuousOn (fun τ _ ↦ abs_extendIci_le R f τ) |>.2
  have hg_bound : ∀ f, ∀ s ∈ Ici R, ‖g f s‖ ≤ (1 + ‖f‖) * M s := fun f s hs ↦
    (hg_bound_R f s hs).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpre_le s hs) (hw_nonneg s (hIsub hs))) (by positivity))
  have hg_lip : ∀ f₁ f₂, ∀ s ∈ Ici R, ‖g f₁ s - g f₂ s‖ ≤ ‖f₁ - f₂‖ * M s := fun f₁ f₂ s hs ↦ by
    have hρs : IntegrableOn ρ (Icc R s) :=
      ((hρ_cont.mono hIsub).mono Icc_subset_Ici_self).integrableOn_Icc
    have hker := kernel_bound_and_lip measurableSet_Icc hρs
      ((hρ_cont.mono hIsub).mono Icc_subset_Ici_self) (hw_nonneg s (hIsub hs))
    rw [Real.norm_eq_abs, show g f₁ s - g f₂ s = w s *
      ((∫ τ in Icc R s, ρ τ * (1 + extendIci R f₁ τ)) -
        ∫ τ in Icc R s, ρ τ * (1 + extendIci R f₂ τ)) by simp only [g]; ring,
      abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (hker.2 (continuous_extendIci R f₁).continuousOn (continuous_extendIci R f₂).continuousOn
      (fun τ _ ↦ by simpa [extendIci] using abs_extendIci_le R (f₁ - f₂) τ)
      (hker.1 (continuous_extendIci R f₁).continuousOn (fun τ _ ↦ abs_extendIci_le R f₁ τ)).1
      (hker.1 (continuous_extendIci R f₂).continuousOn
        (fun τ _ ↦ abs_extendIci_le R f₂ τ)).1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpre_le s hs)
        (hw_nonneg s (hIsub hs))) (norm_nonneg _))
  obtain ⟨hf_pt, hnorm, hh_deriv, hh_tend, hh_bound⟩ :=
    exists_fixedPoint_Ici_integral (fun s hs ↦ hM_nonneg s (hIsub hs))
      (hM_int.mono_set hIsub) hR_le g hg_cont hg_bound hg_lip
  let h : ℝ → ℝ := extendIci R hf_pt
  let h' : ℝ → ℝ := g hf_pt
  have hdiv : ∀ r ∈ Ici R, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
      (ρ r * (1 + h r)) (Ici R) r := fun r hr ↦
    (hasDerivWithinAt_setIntegral_Icc_left
      (continuousOn_mul_one_add (hρ_cont.mono hIsub) (continuous_extendIci R hf_pt)) hr).congr
      (fun s hs ↦ by
        dsimp only [h', g, h]
        rw [← mul_assoc, weight_mul_cancel (hIpos (hIsub hs)) (hU_ne s (hIsub hs)), one_mul])
      (by
        dsimp only [h', g, h]
        rw [← mul_assoc, weight_mul_cancel (hIpos (hIsub hr)) (hU_ne r (hIsub hr)), one_mul])
  obtain ⟨u, u', hu_sol, hu_agree⟩ := exists_isRadialSturmSol_agree_on hW ordConnected_Ici
    (hIsub.trans hIpos) ⟨R, le_rfl⟩ (isRadialSturmSolOn_mul_one_add_of_divergence
      (hIsub.trans hIpos) (hU.mono hIsub) (fun r hr ↦ hU_ne r (hIsub hr)) hh_deriv hdiv)
  refine ⟨R, hRa, u, u', h, h', hu_sol, hu_sol.contDiffOn_two hW,
    fun r hr ↦ (hu_agree r hr).1, fun r hr ↦ (hu_agree r hr).2, hh_deriv, hdiv, hh_tend,
    hh_bound, fun r hr ↦ ?_⟩
  have hnonneg : 0 ≤ w r * ∫ τ in Icc R r, |ρ τ| :=
    mul_nonneg (hw_nonneg r (hIsub hr))
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
  simpa only [w, mul_assoc] using abs_h'_le_two_mul hnorm hnonneg (hg_bound_R hf_pt r hr)

/-- **Perturbative fundamental solution near `∞` (Case (iv), integrable `ρ`).**
Suppose `a > 0`, `W` is continuous on `(0, ∞)`, `Q` is continuous on `[a, ∞)`, `(U, U')` solves
`U'' + ((d - 1) / r) U' - Q(r) U = 0` on `[a, ∞)` with `U(r) ≠ 0`, and both `ρ` and
`s ↦ s^(1 - d) (U(s)^2)⁻¹ ∫ τ in Ici s, |ρ(τ)|` are integrable on `[a, ∞)`.
Then there exist `R > a`, a global `C²` solution `(u, u')` on `(0, ∞)`, and `(h, h')` on `[R, ∞)`
with `u = U(1 + h)`, `u' = U'(1 + h) + U h'`, `(r^(d - 1) U(r)^2 h'(r))' = ρ(r)(1 + h(r))`,
`h(r) → 0` as `r → ∞`, and sharp factor-`2` integral bounds on `|h|` and `|h'|`. -/
theorem exists_radialSturm_perturb_atTop_of_integrable (ha : 0 < a)
    (hW : ContinuousOn W (Ioi 0)) (hQ : ContinuousOn Q (Ici a))
    (hU : IsRadialSturmSolOn d Q (Ici a) U U') (hU_ne : ∀ r ∈ Ici a, U r ≠ 0)
    (hρ_int : IntegrableOn (radialSturmPerturbDensity d W Q U) (Ici a))
    (hM_int : IntegrableOn (fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹ *
      ∫ τ in Ici s, |radialSturmPerturbDensity d W Q U τ|) (Ici a)) :
    ∃ R > a, ∃ u u' h h' : ℝ → ℝ,
      IsRadialSturmSol d W u u' ∧
      ContDiffOn ℝ 2 u (Ioi 0) ∧
      (∀ r ∈ Ici R, u r = U r * (1 + h r)) ∧
      (∀ r ∈ Ici R, u' r = U' r * (1 + h r) + U r * h' r) ∧
      (∀ r ∈ Ici R, HasDerivWithinAt h (h' r) (Ici R) r) ∧
      (∀ r ∈ Ici R, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
        (radialSturmPerturbDensity d W Q U r * (1 + h r)) (Ici R) r) ∧
      Tendsto h atTop (𝓝 0) ∧
      (∀ r ∈ Ici R, |h r| ≤ 2 * ∫ s in Ici r,
        s ^ (1 - d) * (U s ^ 2)⁻¹ * ∫ τ in Ici s, |radialSturmPerturbDensity d W Q U τ|) ∧
      (∀ r ∈ Ici R, |h' r| ≤ 2 * r ^ (1 - d) * (U r ^ 2)⁻¹ *
        ∫ τ in Ici r, |radialSturmPerturbDensity d W Q U τ|) := by
  let ρ := radialSturmPerturbDensity d W Q U
  let w : ℝ → ℝ := fun s ↦ s ^ (1 - d) * (U s ^ 2)⁻¹
  let M : ℝ → ℝ := fun s ↦ w s * ∫ τ in Ici s, |ρ τ|
  have hIpos : Ici a ⊆ Ioi 0 := fun _ hr ↦ ha.trans_le hr
  have hw_nonneg : ∀ s ∈ Ici a, 0 ≤ w s :=
    fun s hs ↦ mul_nonneg (Real.rpow_nonneg (hIpos hs).le _) (inv_nonneg.2 (sq_nonneg _))
  have hM_nonneg : ∀ s ∈ Ici a, 0 ≤ M s := fun s hs ↦
    mul_nonneg (hw_nonneg s hs)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _)
  have ⟨hρ_cont, hw_cont⟩ := continuousOn_density_and_weight hIpos hW hQ hU hU_ne
  obtain ⟨R, hR_le, hRa⟩ := (((tendsto_setIntegral_Ici_atTop hM_int).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop a)).exists
  have hIsub : Ici R ⊆ Ici a := Ici_subset_Ici.2 hRa.le
  have hρ_R : IntegrableOn ρ (Ici R) := hρ_int.mono_set hIsub
  let g : (Ici R →ᵇ ℝ) → ℝ → ℝ :=
    fun f s ↦ -(w s * ∫ τ in Ici s, ρ τ * (1 + extendIci R f τ))
  have hρf_int : ∀ f : Ici R →ᵇ ℝ,
      IntegrableOn (fun τ ↦ ρ τ * (1 + extendIci R f τ)) (Ici R) := fun f ↦
    (kernel_bound_and_lip measurableSet_Ici hρ_R (hρ_cont.mono hIsub) le_rfl).1
      (continuous_extendIci R f).continuousOn (fun τ _ ↦ abs_extendIci_le R f τ) |>.1
  have hg_cont : ∀ f, ContinuousOn (g f) (Ici R) := fun f ↦
    ((hw_cont.mono hIsub).mul (continuousOn_setIntegral_Ici (hρf_int f))).neg
  have hg_bound : ∀ f, ∀ s ∈ Ici R, ‖g f s‖ ≤ (1 + ‖f‖) * M s := fun f s hs ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (kernel_bound_and_lip measurableSet_Ici (hρ_R.mono_set (Ici_subset_Ici.2 hs))
      (hρ_cont.mono ((Ici_subset_Ici.2 hs).trans hIsub)) (hw_nonneg s (hIsub hs))).1
      (continuous_extendIci R f).continuousOn (fun τ _ ↦ abs_extendIci_le R f τ) |>.2
  have hg_lip : ∀ f₁ f₂, ∀ s ∈ Ici R, ‖g f₁ s - g f₂ s‖ ≤ ‖f₁ - f₂‖ * M s := fun f₁ f₂ s hs ↦ by
    rw [Real.norm_eq_abs, show g f₁ s - g f₂ s = -(w s *
      ((∫ τ in Ici s, ρ τ * (1 + extendIci R f₁ τ)) -
        ∫ τ in Ici s, ρ τ * (1 + extendIci R f₂ τ))) by simp only [g]; ring,
      abs_neg, abs_mul, abs_of_nonneg (hw_nonneg s (hIsub hs))]
    exact (kernel_bound_and_lip measurableSet_Ici (hρ_R.mono_set (Ici_subset_Ici.2 hs))
      (hρ_cont.mono ((Ici_subset_Ici.2 hs).trans hIsub)) (hw_nonneg s (hIsub hs))).2
      (continuous_extendIci R f₁).continuousOn (continuous_extendIci R f₂).continuousOn
      (fun τ _ ↦ by simpa [extendIci] using abs_extendIci_le R (f₁ - f₂) τ)
      ((hρf_int f₁).mono_set (Ici_subset_Ici.2 hs))
      ((hρf_int f₂).mono_set (Ici_subset_Ici.2 hs))
  obtain ⟨hf_pt, hnorm, hh_deriv, hh_tend, hh_bound⟩ :=
    exists_fixedPoint_Ici_integral (fun s hs ↦ hM_nonneg s (hIsub hs))
      (hM_int.mono_set hIsub) hR_le g hg_cont hg_bound hg_lip
  let h : ℝ → ℝ := extendIci R hf_pt
  let h' : ℝ → ℝ := g hf_pt
  have hdiv : ∀ r ∈ Ici R, HasDerivWithinAt (fun s ↦ s ^ (d - 1) * U s ^ 2 * h' s)
      (ρ r * (1 + h r)) (Ici R) r := fun r hr ↦ by
    have hneg := (hasDerivWithinAt_setIntegral_Ici (hρf_int hf_pt)
      (continuousOn_mul_one_add (hρ_cont.mono hIsub) (continuous_extendIci R hf_pt)) hr).neg
    rw [neg_neg] at hneg
    exact hneg.congr
      (fun s hs ↦ by
        change s ^ (d - 1) * U s ^ 2 * (-(w s * ∫ τ in Ici s, ρ τ * (1 + h τ))) =
          -(∫ τ in Ici s, ρ τ * (1 + h τ))
        rw [mul_neg, ← mul_assoc,
          weight_mul_cancel (hIpos (hIsub hs)) (hU_ne s (hIsub hs)), one_mul])
      (by
        change r ^ (d - 1) * U r ^ 2 * (-(w r * ∫ τ in Ici r, ρ τ * (1 + h τ))) =
          -(∫ τ in Ici r, ρ τ * (1 + h τ))
        rw [mul_neg, ← mul_assoc,
          weight_mul_cancel (hIpos (hIsub hr)) (hU_ne r (hIsub hr)), one_mul])
  obtain ⟨u, u', hu_sol, hu_agree⟩ := exists_isRadialSturmSol_agree_on hW ordConnected_Ici
    (hIsub.trans hIpos) ⟨R, le_rfl⟩ (isRadialSturmSolOn_mul_one_add_of_divergence
      (hIsub.trans hIpos) (hU.mono hIsub) (fun r hr ↦ hU_ne r (hIsub hr)) hh_deriv hdiv)
  refine ⟨R, hRa, u, u', h, h', hu_sol, hu_sol.contDiffOn_two hW,
    fun r hr ↦ (hu_agree r hr).1, fun r hr ↦ (hu_agree r hr).2, hh_deriv, hdiv, hh_tend,
    hh_bound, fun r hr ↦ ?_⟩
  simpa only [M, w, mul_assoc] using
    abs_h'_le_two_mul hnorm (hM_nonneg r (hIsub hr)) (hg_bound hf_pt r hr)

end PerturbationTheorems

/-! ### Nontrivial Positive, Negative, and Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive and negative witnesses for `ODE.IsRadialSturmSol` in dimension `d = 3`
with zero potential: `u₁(r) = 1` and `u₂(r) = r⁻¹` solve the radial Laplace equation on `(0, ∞)`
with constant nonzero radial Wronskian `1`, whereas `v(r) = r` fails to solve it. -/
theorem exists_radialSturm_witnesses :
    (∃ u₁ u₁' u₂ u₂' : ℝ → ℝ,
      IsRadialSturmSol 3 (fun _ ↦ 0) u₁ u₁' ∧
      IsRadialSturmSol 3 (fun _ ↦ 0) u₂ u₂' ∧
      ∀ r ∈ Ioi (0 : ℝ), r ^ ((3 : ℝ) - 1) * (u₁' r * u₂ r - u₁ r * u₂' r) = 1) ∧
    (∃ v v' : ℝ → ℝ, ¬ IsRadialSturmSol 3 (fun _ ↦ 0) v v') := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun r ↦ r⁻¹, fun r ↦ -(r ^ 2)⁻¹, ?_, ?_, ?_⟩,
    ⟨id, fun _ ↦ 1, ?_⟩⟩
  · intro r _
    exact ⟨hasDerivAt_const r 1, by simpa using hasDerivAt_const r (0 : ℝ)⟩
  · intro r hr
    have hrpos : 0 < r := hr
    refine ⟨hasDerivAt_inv hrpos.ne', ?_⟩
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      have h := (hasDerivAt_id r).pow 2
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hinv : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) (2 * r / (r ^ 2) ^ 2) r := by
      have h := (hpow.inv (pow_ne_zero 2 hrpos.ne')).neg
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine hinv.congr_deriv ?_
    field_simp [hrpos.ne']
    ring
  · intro r hr
    have hrpos : 0 < r := hr
    have h2 : ((3 : ℝ) - 1) = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]
    field_simp [hrpos.ne']
    ring
  · intro h
    have h1 := (h 1 (by norm_num)).2
    have hc : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 1 := hasDerivAt_const 1 1
    have heq := h1.unique hc
    norm_num at heq

/-- Concrete non-vacuity witness for `ODE.exists_radialSturm_perturb_zero_of_integrable`:
perturbing the `d = 3`, `Q = 0` harmonic solution `U(r) = 1` to `W(r) = 1` on `(0, 1]` satisfies
every hypothesis of Case (i) and produces a global `C²` solution on `(0, ∞)` tending to `1` at
`0⁺`. -/
theorem exists_radialSturm_perturb_witness :
    ∃ u u' : ℝ → ℝ, IsRadialSturmSol 3 (fun _ ↦ 1) u u' ∧
      ContDiffOn ℝ 2 u (Ioi 0) ∧ Tendsto u (𝓝[>] 0) (𝓝 1) := by
  have hU : IsRadialSturmSolOn 3 (fun _ ↦ 0) (Ioc 0 1) (fun _ ↦ 1) (fun _ ↦ 0) := fun r _ ↦
    ⟨hasDerivWithinAt_const r _ 1, by simpa using hasDerivWithinAt_const r _ (0 : ℝ)⟩
  have hρ_eq : radialSturmPerturbDensity 3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) =
      fun τ ↦ τ ^ 2 := by
    ext τ
    have h2 : ((3 : ℝ) - 1) = (2 : ℕ) := by norm_num
    rw [radialSturmPerturbDensity_apply, h2, Real.rpow_natCast]
    ring
  have hρ_int : IntegrableOn (radialSturmPerturbDensity 3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1))
      (Ioc 0 1) := by
    rw [hρ_eq]
    exact (continuousOn_pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hM_int : IntegrableOn (fun s ↦ s ^ (1 - (3 : ℝ)) * ((1 : ℝ) ^ 2)⁻¹ *
      ∫ τ in Ioc 0 s, |radialSturmPerturbDensity 3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) τ|)
      (Ioc 0 1) := by
    refine (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
    · have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (1 - (3 : ℝ)) * ((1 : ℝ) ^ 2)⁻¹ *
          ∫ τ in Ioc 0 s, |radialSturmPerturbDensity 3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) τ|)
          (Ioc 0 1) := by
        have hrp : ContinuousOn (fun s : ℝ ↦ s ^ (1 - (3 : ℝ))) (Ioc 0 1) :=
          fun s hs ↦ (Real.continuousAt_rpow_const s _
            (Or.inl (mem_Ioc.1 hs).1.ne')).continuousWithinAt
        exact (hrp.mul continuousOn_const).mul
          ((continuousOn_setIntegral_Ioc_zero zero_le_one hρ_int.norm).mono Ioc_subset_Icc_self)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      have hspos : 0 < s := hs.1
      have hnonneg : 0 ≤ ∫ τ in Ioc 0 s, |τ ^ 2| :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
      have hint_le : ∫ τ in Ioc 0 s, |τ ^ 2| ≤ s ^ 3 := by
        calc ∫ τ in Ioc 0 s, |τ ^ 2|
            ≤ ∫ _ in Ioc 0 s, s ^ 2 := by
              refine MeasureTheory.setIntegral_mono_on
                ((continuousOn_pow 2).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                measurableSet_Ioc fun τ hτ ↦ ?_
              rw [abs_of_nonneg (sq_nonneg τ)]
              exact sq_le_sq' (by linarith [hτ.1, hspos]) hτ.2
          _ = s * s ^ 2 := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                sub_zero, ENNReal.toReal_ofReal hspos.le]
          _ = s ^ 3 := by ring
      have hrp : s ^ (1 - (3 : ℝ)) = (s ^ 2)⁻¹ := by
        have h13 : (1 - (3 : ℝ)) = -((2 : ℕ) : ℝ) := by norm_num
        rw [h13, Real.rpow_neg hspos.le, Real.rpow_natCast]
      rw [hρ_eq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg hspos.le _) (by norm_num)) hnonneg), hrp, one_pow, inv_one, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 (sq_nonneg s))
      have hcancel : (s ^ 2)⁻¹ * s ^ 3 = s := by field_simp [hspos.ne']
      have hid : id s = s := rfl
      linarith
  obtain ⟨δ, hδ, u, u', h, _, hu, hC2, hu_eq, _, _, _, hh_tend, _, _⟩ :=
    exists_radialSturm_perturb_zero_of_integrable zero_lt_one continuousOn_const continuousOn_const
      hU (fun _ _ ↦ one_ne_zero) hρ_int hM_int
  refine ⟨u, u', hu, hC2, ?_⟩
  have h1 : Tendsto (fun r ↦ (1 : ℝ) * (1 + h r)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hh_tend.const_add 1).const_mul 1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with r hr
  exact (hu_eq r ⟨hr.1, hr.2.le⟩).symm

end Witnesses

end ODE
