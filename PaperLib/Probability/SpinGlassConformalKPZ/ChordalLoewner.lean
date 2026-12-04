module

public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianMultiplicativeChaos
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chordal Loewner Chains, Half-Plane Capacity, and Schramm–Loewner Evolution

This module formalizes the chordal Loewner vector field in the upper half-plane, chordal Loewner
differential trajectories, vertical-slit quadratic invariants and explicit zero-driver trajectories,
hydrodynamic capacity normalization and Möbius Schwarzian vanishing, and the Schramm–Loewner
evolution ($\mathrm{SLE}_\kappa$) central charge, boundary scaling exponent, Bessel dimension, and
Duplantier–Sheffield matter–Liouville anomaly cancellation:

1. **Chordal Loewner vector field and trajectories**
   (`ProbabilityTheory.chordalLoewnerField`, `ProbabilityTheory.IsChordalLoewnerTrajectory`):
   real and imaginary part formulas, strict negativity of the imaginary velocity in the open upper
   half-plane, spatial derivative $-2 / (w - u)^2$ and logarithmic Jacobian real-part curvature
   formula `ProbabilityTheory.re_neg_two_div_sub_sq`.
2. **Upper half-plane monotonicity, translation covariance, and parabolic scaling**:
   strictly negative derivative of $t \mapsto \mathrm{Im}\,\gamma(t)$ along any chordal Loewner
   trajectory, strict antitonicity on convex time domains and closed intervals $[a, b]$, real shift
   covariance (`ProbabilityTheory.IsChordalLoewnerTrajectory.add_real`), and Brownian-compatible
   parabolic rescaling $t \mapsto r\,\gamma(t / r^2)$ driven by $t \mapsto r\,U(t / r^2)$
   (`ProbabilityTheory.IsChordalLoewnerTrajectory.parabolicScale`).
3. **Vertical-slit conservation, hydrodynamic limit, and Möbius Schwarzian vanishing**:
   the quadratic vertical-slit invariant `ProbabilityTheory.verticalSlitInvariant`, exact
   zero-driver conservation of $\gamma(t)^2 - 4t$ on convex intervals
   (`ProbabilityTheory.IsChordalLoewnerTrajectory.sq_sub_four_mul_eq`), hydrodynamic normalization
   $z\,V_{\mathrm{Loew}}(u, z) \to 2$ as $|z| \to \infty$, Schwarzian vanishing for nondegenerate
   complex and real Möbius transformations via `TauCeti.schwarzian_moebius`, and the explicit
   vertical-slit trajectory `ProbabilityTheory.unitVerticalSlitTrajectory` contrasted with constant
   non-trajectories.
4. **Duplantier–Sheffield SLE–LQG central-charge duality and Bessel phase threshold**
   (`ProbabilityTheory.sleCentralCharge`, `ProbabilityTheory.sleBoundaryExponent`,
   `ProbabilityTheory.chordalBesselDim`): $\kappa \leftrightarrow 16 / \kappa$ central-charge
   symmetry, universal bound $c_{\mathrm{SLE}}(\kappa) \le 1$ with equality iff $\kappa = 4$,
   vanishing locus $\kappa \in \{8 / 3, 6\}$, exact matter–Liouville anomaly cancellation
   $c_{\mathrm{SLE}}(\gamma^2) + c_{\mathrm{LQG}}(\gamma) = 26$ (and dual $\kappa = 16 / \gamma^2$),
   and the Rohde–Schramm simple-curve Bessel threshold $d_{\mathrm{Bes}}(\kappa) \le 2 \iff
   \kappa \ge 4$.

## Main declarations

* `ProbabilityTheory.chordalLoewnerField`: chordal Loewner vector field $2 / (z - u)$ on
  $\mathbb{C}$.
* `ProbabilityTheory.IsChordalLoewnerTrajectory`: predicate for upper-half-plane curves solving
  $\gamma'(t) = 2 / (\gamma(t) - U(t))$ on a time set $I \subseteq \mathbb{R}$.
* `ProbabilityTheory.verticalSlitInvariant`, `ProbabilityTheory.unitVerticalSlitTrajectory`:
  algebraic vertical-slit invariant $z^2 + 4t$ and explicit zero-driver chordal Loewner trajectory
  $t \mapsto 2\mathrm{i}\sqrt{1 - t}$ on $(-\infty, 1)$.
* `ProbabilityTheory.sleCentralCharge`, `ProbabilityTheory.sleBoundaryExponent`,
  `ProbabilityTheory.chordalBesselDim`: $\mathrm{SLE}_\kappa$ central charge, chordal $(1, 2)$
  boundary exponent, and chordal Bessel dimension.
* `ProbabilityTheory.re_chordalLoewnerField`, `ProbabilityTheory.im_chordalLoewnerField`,
  `ProbabilityTheory.im_chordalLoewnerField_neg`,
  `ProbabilityTheory.IsChordalLoewnerTrajectory.hasDerivAt_im`,
  `ProbabilityTheory.IsChordalLoewnerTrajectory.strictAntiOn_im`,
  `ProbabilityTheory.hasDerivAt_chordalLoewnerField`, `ProbabilityTheory.re_neg_two_div_sub_sq`:
  upper-half-plane imaginary-part monotonicity and spatial derivative formulas.
* `ProbabilityTheory.IsChordalLoewnerTrajectory.add_real`,
  `ProbabilityTheory.IsChordalLoewnerTrajectory.parabolicScale`: translation covariance and
  parabolic scale invariance.
* `ProbabilityTheory.IsChordalLoewnerTrajectory.hasDerivAt_sq_sub_four_mul`,
  `ProbabilityTheory.IsChordalLoewnerTrajectory.sq_sub_four_mul_eq`,
  `ProbabilityTheory.tendsto_mul_chordalLoewnerField_cobounded`,
  `ProbabilityTheory.schwarzian_moebius_id`, `ProbabilityTheory.schwarzian_real_moebius_id`:
  zero-driver conservation, hydrodynamic limit at infinity, and Möbius Schwarzian vanishing.
* `ProbabilityTheory.sleCentralCharge_sixteen_div`, `ProbabilityTheory.sleCentralCharge_le_one`,
  `ProbabilityTheory.sleCentralCharge_eq_one_iff`,
  `ProbabilityTheory.sleCentralCharge_eq_zero_iff`,
  `ProbabilityTheory.sleCentralCharge_sq_add_lqgCentralCharge`,
  `ProbabilityTheory.sleCentralCharge_sixteen_div_sq_add_lqgCentralCharge`,
  `ProbabilityTheory.chordalBesselDim_le_two_iff`: SLE–LQG central-charge duality, anomaly
  cancellation, and Bessel dimension phase threshold.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set Real

namespace ProbabilityTheory

/-! ### Chordal Loewner vector field, trajectories, and vertical-slit invariant -/

section LoewnerDefs

/-- The **chordal Loewner vector field** `V_{Loew}(u, z) = 2 / (z - u)` on `ℂ` with real driving
point `u : ℝ`, totalized by `2 / 0 = 0` at the driving singularity `z = u`. -/
def chordalLoewnerField (u : ℝ) (z : ℂ) : ℂ :=
  2 / (z - (u : ℂ))

/-- Definitional expansion of `chordalLoewnerField`. -/
theorem chordalLoewnerField_def (u : ℝ) (z : ℂ) :
    chordalLoewnerField u z = 2 / (z - (u : ℂ)) :=
  rfl

/-- At the driving singularity `z = u`, the totalized chordal Loewner vector field evaluates to
`0`. -/
@[simp, grind =]
theorem chordalLoewnerField_self (u : ℝ) :
    chordalLoewnerField u (u : ℂ) = 0 := by
  simp [chordalLoewnerField_def]

/-- Horizontal translation invariance of the chordal Loewner vector field under simultaneous real
shifts of the driving point and complex coordinate. -/
@[simp, grind =]
theorem chordalLoewnerField_shift (u x₀ : ℝ) (z : ℂ) :
    chordalLoewnerField (u + x₀) (z + (x₀ : ℂ)) = chordalLoewnerField u z := by
  rw [chordalLoewnerField_def, chordalLoewnerField_def, Complex.ofReal_add]
  congr 1
  ring

/-- Homogeneous scaling of the chordal Loewner vector field under nonzero real dilation `r ≠ 0`. -/
theorem chordalLoewnerField_mul_ofReal {r : ℝ} (hr : r ≠ 0) (u : ℝ) (z : ℂ) :
    chordalLoewnerField (r * u) ((r : ℂ) * z) = (r : ℂ)⁻¹ * chordalLoewnerField u z := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [chordalLoewnerField_def, chordalLoewnerField_def, Complex.ofReal_mul]
  by_cases hzu : z - (u : ℂ) = 0
  · have hmul : (r : ℂ) * z - (r : ℂ) * (u : ℂ) = 0 := by
      rw [← mul_sub, hzu, mul_zero]
    simp [hzu, hmul]
  · field_simp [hrc, hzu]

/-- Any point `z` in the open upper half-plane (`0 < z.im`) is distinct from every real point `u`,
so `chordalLoewnerField u z` is nonzero. -/
theorem chordalLoewnerField_ne_zero (u : ℝ) {z : ℂ} (hz : 0 < z.im) :
    chordalLoewnerField u z ≠ 0 := by
  rw [chordalLoewnerField_def]
  refine div_ne_zero two_ne_zero ?_
  intro hsub
  have him := congr_arg Complex.im hsub
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
  linarith

/-- Predicate asserting that `γ : ℝ → ℂ` is a **chordal Loewner trajectory** on `I : Set ℝ`
driven by `U : ℝ → ℝ`: for every `t ∈ I`, `γ t` lies in the open upper half-plane `0 < (γ t).im`
and `γ` has derivative `chordalLoewnerField (U t) (γ t)` at `t`. -/
def IsChordalLoewnerTrajectory (U : ℝ → ℝ) (I : Set ℝ) (γ : ℝ → ℂ) : Prop :=
  (∀ t ∈ I, 0 < (γ t).im) ∧ ∀ t ∈ I, HasDerivAt γ (chordalLoewnerField (U t) (γ t)) t

/-- Definitional equality for `IsChordalLoewnerTrajectory`. -/
theorem isChordalLoewnerTrajectory_def (U : ℝ → ℝ) (I : Set ℝ) (γ : ℝ → ℂ) :
    IsChordalLoewnerTrajectory U I γ =
      ((∀ t ∈ I, 0 < (γ t).im) ∧ ∀ t ∈ I, HasDerivAt γ (chordalLoewnerField (U t) (γ t)) t) :=
  rfl

/-- Characterization of `IsChordalLoewnerTrajectory` as upper-half-plane membership together with
the chordal Loewner differential equation on `I`. -/
@[simp, grind =]
theorem isChordalLoewnerTrajectory_iff (U : ℝ → ℝ) (I : Set ℝ) (γ : ℝ → ℂ) :
    IsChordalLoewnerTrajectory U I γ ↔
      (∀ t ∈ I, 0 < (γ t).im) ∧ ∀ t ∈ I, HasDerivAt γ (chordalLoewnerField (U t) (γ t)) t :=
  Iff.rfl

/-- Empty-domain base case for `IsChordalLoewnerTrajectory`. -/
theorem isChordalLoewnerTrajectory_empty (U : ℝ → ℝ) (γ : ℝ → ℂ) :
    IsChordalLoewnerTrajectory U ∅ γ :=
  ⟨fun _ ht ↦ False.elim ht, fun _ ht ↦ False.elim ht⟩

/-- Domain monotonicity of `IsChordalLoewnerTrajectory` under subset inclusion `J ⊆ I`. -/
theorem IsChordalLoewnerTrajectory.mono {U : ℝ → ℝ} {I J : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) (hJI : J ⊆ I) :
    IsChordalLoewnerTrajectory U J γ :=
  ⟨fun t ht ↦ hγ.1 t (hJI ht), fun t ht ↦ hγ.2 t (hJI ht)⟩

/-- Along a chordal Loewner trajectory on `I`, every point `γ t` (`t ∈ I`) lies in the open upper
half-plane. -/
theorem IsChordalLoewnerTrajectory.im_pos {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) {t : ℝ} (ht : t ∈ I) :
    0 < (γ t).im :=
  hγ.1 t ht

/-- Along a chordal Loewner trajectory on `I`, `γ` has derivative
`chordalLoewnerField (U t) (γ t)` at each `t ∈ I`. -/
theorem IsChordalLoewnerTrajectory.hasDerivAt {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt γ (chordalLoewnerField (U t) (γ t)) t :=
  hγ.2 t ht

/-- Along a chordal Loewner trajectory on `I`, `γ` has within-set derivative
`chordalLoewnerField (U t) (γ t)` relative to `I` at each `t ∈ I`. -/
theorem IsChordalLoewnerTrajectory.hasDerivWithinAt {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γ (chordalLoewnerField (U t) (γ t)) I t :=
  (hγ.2 t ht).hasDerivWithinAt

/-- Every chordal Loewner trajectory on `I` is continuous on `I`. -/
theorem IsChordalLoewnerTrajectory.continuousOn {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) :
    ContinuousOn γ I :=
  fun t ht ↦ (hγ.2 t ht).continuousAt.continuousWithinAt

/-- The **vertical-slit quadratic invariant** `Q^{slit}_t(z) = z^2 + 4 * t` encoding the square of
the zero-driver vertical-slit conformal map `z ↦ √(z^2 + 4t)` and its inverse `w ↦ √(w^2 - 4t)`. -/
def verticalSlitInvariant (t : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + 4 * (t : ℂ)

/-- Definitional expansion of `verticalSlitInvariant`. -/
theorem verticalSlitInvariant_def (t : ℝ) (z : ℂ) :
    verticalSlitInvariant t z = z ^ 2 + 4 * (t : ℂ) :=
  rfl

/-- At time `t = 0`, `verticalSlitInvariant 0 z` reduces to `z ^ 2`. -/
@[simp, grind =]
theorem verticalSlitInvariant_zero_time (z : ℂ) :
    verticalSlitInvariant 0 z = z ^ 2 := by
  simp [verticalSlitInvariant_def]

/-- At spatial coordinate `z = 0`, `verticalSlitInvariant t 0` equals `4 * (t : ℂ)`. -/
@[simp, grind =]
theorem verticalSlitInvariant_zero_coord (t : ℝ) :
    verticalSlitInvariant t 0 = 4 * (t : ℂ) := by
  simp [verticalSlitInvariant_def]

/-- Exact algebraic cancellation `Q^{slit}_t(w) - 4t = w^2` and `Q^{slit}_{-t}(Q^{slit}_t(z)^{1/2})`
for the vertical-slit quadratic invariant under time reversal `t ↦ -t`. -/
@[simp, grind =]
theorem verticalSlitInvariant_neg_sub (t : ℝ) (w : ℂ) :
    verticalSlitInvariant (-t) w + 4 * (t : ℂ) = w ^ 2 := by
  rw [verticalSlitInvariant_def, Complex.ofReal_neg]
  ring

end LoewnerDefs

/-! ### Upper half-plane monotonicity and spatial derivative of the Loewner field -/

section HalfPlaneAndSpatialDeriv

/-- Real part of the chordal Loewner vector field:
`Re(2 / (z - u)) = 2 * (Re(z) - u) / ‖z - u‖^2`. -/
theorem re_chordalLoewnerField (u : ℝ) (z : ℂ) :
    (chordalLoewnerField u z).re = 2 * (z.re - u) / ‖z - (u : ℂ)‖ ^ 2 := by
  rw [chordalLoewnerField_def, Complex.div_re, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.ofReal_re, zero_mul,
    zero_div, add_zero]

/-- Imaginary part of the chordal Loewner vector field:
`Im(2 / (z - u)) = -(2 * Im(z)) / ‖z - u‖^2`. -/
theorem im_chordalLoewnerField (u : ℝ) (z : ℂ) :
    (chordalLoewnerField u z).im = -(2 * z.im) / ‖z - (u : ℂ)‖ ^ 2 := by
  rw [chordalLoewnerField_def, Complex.div_im, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.sub_im, Complex.ofReal_im, sub_zero,
    zero_mul, zero_div, zero_sub]
  ring

/-- Strict downward imaginary drift in the open upper half-plane: for every real driving point `u`
and `z ∈ ℂ` with `0 < z.im`, `(chordalLoewnerField u z).im < 0`. -/
theorem im_chordalLoewnerField_neg (u : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (chordalLoewnerField u z).im < 0 := by
  rw [im_chordalLoewnerField]
  have hne : z - (u : ℂ) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
    linarith
  have hnorm : 0 < ‖z - (u : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact div_neg_of_neg_of_pos (by linarith) hnorm

/-- Along any chordal Loewner trajectory `γ` on `I` driven by `U`, the imaginary-part height
`s ↦ (γ s).im` has derivative `-(2 * (γ t).im) / ‖γ t - U t‖^2` at every `t ∈ I`. -/
theorem IsChordalLoewnerTrajectory.hasDerivAt_im {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ (γ s).im) (-(2 * (γ t).im) / ‖γ t - (U t : ℂ)‖ ^ 2) t := by
  have hd : HasDerivAt (fun s ↦ imCLM (γ s)) (imCLM (chordalLoewnerField (U t) (γ t))) t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (hγ.2 t ht)
  simpa only [imCLM_apply, im_chordalLoewnerField] using hd

/-- Along any chordal Loewner trajectory `γ` on `I`, the derivative of `s ↦ (γ s).im` is strictly
negative at every `t ∈ I`. -/
theorem IsChordalLoewnerTrajectory.deriv_im_neg {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ (γ s).im) t < 0 := by
  rw [(hγ.hasDerivAt_im ht).deriv, ← im_chordalLoewnerField]
  exact im_chordalLoewnerField_neg (U t) (hγ.1 t ht)

/-- On any convex subset `I ⊆ ℝ`, the imaginary part `t ↦ (γ t).im` of a chordal Loewner
trajectory `γ` is strictly decreasing (`StrictAntiOn`). -/
theorem IsChordalLoewnerTrajectory.strictAntiOn_im {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) (hI : Convex ℝ I) :
    StrictAntiOn (fun t ↦ (γ t).im) I := by
  have hcont : ContinuousOn (fun t ↦ (γ t).im) I := fun t ht ↦
    (hγ.hasDerivAt_im ht).continuousAt.continuousWithinAt
  exact strictAntiOn_of_deriv_neg hI hcont fun _ ht ↦ hγ.deriv_im_neg (interior_subset ht)

/-- Specialization of `strictAntiOn_im` to any closed interval `[a, b]`: along a chordal Loewner
trajectory on `Set.Icc a b`, `t ↦ (γ t).im` is strictly decreasing on `[a, b]`. -/
theorem IsChordalLoewnerTrajectory.strictAntiOn_im_Icc {U : ℝ → ℝ} {a b : ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U (Set.Icc a b) γ) :
    StrictAntiOn (fun t ↦ (γ t).im) (Set.Icc a b) :=
  hγ.strictAntiOn_im (convex_Icc a b)

/-- Complex spatial derivative of the chordal Loewner vector field away from the driving point:
for `w ≠ u`, `∂_w (2 / (w - u)) = -2 / (w - u)^2`. -/
theorem hasDerivAt_chordalLoewnerField (u : ℝ) {w : ℂ} (hw : w ≠ (u : ℂ)) :
    HasDerivAt (chordalLoewnerField u) (-2 / (w - (u : ℂ)) ^ 2) w := by
  have hsub : w - (u : ℂ) ≠ 0 := sub_ne_zero.mpr hw
  have h1 : HasDerivAt (fun z : ℂ ↦ (z - (u : ℂ))⁻¹) (-1 / (w - (u : ℂ)) ^ 2) w :=
    ((hasDerivAt_id w).sub_const (u : ℂ)).inv hsub
  have h2 : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) * (z - (u : ℂ))⁻¹)
      ((2 : ℂ) * (-1 / (w - (u : ℂ)) ^ 2)) w := h1.const_mul (2 : ℂ)
  have heq : chordalLoewnerField u = fun z : ℂ ↦ (2 : ℂ) * (z - (u : ℂ))⁻¹ := by
    ext z
    rw [chordalLoewnerField_def, div_eq_mul_inv]
  rw [heq]
  exact h2.congr_deriv (by ring)

/-- Closed form for `deriv (chordalLoewnerField u) w` when `w ≠ u`. -/
theorem deriv_chordalLoewnerField (u : ℝ) {w : ℂ} (hw : w ≠ (u : ℂ)) :
    deriv (chordalLoewnerField u) w = -2 / (w - (u : ℂ)) ^ 2 :=
  (hasDerivAt_chordalLoewnerField u hw).deriv

/-- Real part of the spatial derivative `-2 / (w - u)^2` governing logarithmic derivative growth
under the chordal Loewner flow:
`Re(-2 / (w - u)^2) = 2 * (Im(w)^2 - (Re(w) - u)^2) / ‖w - u‖^4`. -/
theorem re_neg_two_div_sub_sq (u : ℝ) (w : ℂ) :
    ((-2 : ℂ) / (w - (u : ℂ)) ^ 2).re =
      2 * (w.im ^ 2 - (w.re - u) ^ 2) / ‖w - (u : ℂ)‖ ^ 4 := by
  have hnorm : Complex.normSq ((w - (u : ℂ)) ^ 2) = ‖w - (u : ℂ)‖ ^ 4 := by
    rw [map_pow, Complex.normSq_eq_norm_sq]
    ring
  rw [Complex.div_re, hnorm]
  have hre : ((w - (u : ℂ)) ^ 2).re = (w.re - u) ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have him : (-2 : ℂ).im = 0 := by simp
  have hre2 : (-2 : ℂ).re = -2 := by simp
  rw [hre, him, hre2]
  ring

end HalfPlaneAndSpatialDeriv

/-! ### Translation covariance, parabolic scaling, zero-driver conservation, and Schwarzian -/

section SymmetryAndConservation

/-- Horizontal translation covariance of chordal Loewner trajectories: shifting both `γ` and `U`
by a real constant `x₀` preserves `IsChordalLoewnerTrajectory` on `I`. -/
theorem IsChordalLoewnerTrajectory.add_real {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) (x₀ : ℝ) :
    IsChordalLoewnerTrajectory (fun t ↦ U t + x₀) I (fun t ↦ γ t + (x₀ : ℂ)) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa using hγ.1 t ht
  · rw [chordalLoewnerField_shift]
    simpa using (hγ.2 t ht).add_const (x₀ : ℂ)

/-- Parabolic scaling covariance of chordal Loewner trajectories: for any `r > 0`, if `γ` is a
chordal Loewner trajectory on `I` driven by `U`, then `t ↦ r * γ(t / r^2)` is a chordal Loewner
trajectory on `(r^2 * ·) '' I` driven by `t ↦ r * U(t / r^2)`. -/
theorem IsChordalLoewnerTrajectory.parabolicScale {U : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory U I γ) {r : ℝ} (hr : 0 < r) :
    IsChordalLoewnerTrajectory (fun t ↦ r * U (t / r ^ 2)) ((fun s ↦ r ^ 2 * s) '' I)
      (fun t ↦ (r : ℂ) * γ (t / r ^ 2)) := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with ⟨s, hs, rfl⟩
    dsimp only
    have hdiv : r ^ 2 * s / r ^ 2 = s := mul_div_cancel_left₀ s (pow_ne_zero 2 hr_ne)
    rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hr (hγ.1 s hs)
  · rcases ht with ⟨s, hs, rfl⟩
    dsimp only
    have hdiv : r ^ 2 * s / r ^ 2 = s := mul_div_cancel_left₀ s (pow_ne_zero 2 hr_ne)
    have hinner : HasDerivAt (fun t : ℝ ↦ t / r ^ 2) (1 / r ^ 2) (r ^ 2 * s) := by
      simpa only [id_eq, one_div] using (hasDerivAt_id (r ^ 2 * s)).div_const (r ^ 2)
    have hg : HasDerivAt γ (chordalLoewnerField (U s) (γ s)) (r ^ 2 * s / r ^ 2) := by
      rw [hdiv]
      exact hγ.2 s hs
    have hcomp : HasDerivAt (fun t : ℝ ↦ γ (t / r ^ 2))
        ((1 / r ^ 2 : ℝ) • chordalLoewnerField (U s) (γ s)) (r ^ 2 * s) :=
      HasDerivAt.scomp (r ^ 2 * s) hg hinner
    have hmul : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * γ (t / r ^ 2))
        ((r : ℂ) * ((1 / r ^ 2 : ℝ) • chordalLoewnerField (U s) (γ s))) (r ^ 2 * s) :=
      hcomp.const_mul (r : ℂ)
    refine hmul.congr_deriv ?_
    rw [hdiv, Complex.real_smul, chordalLoewnerField_def, chordalLoewnerField_def]
    push_cast
    field_simp [hrc_ne]

/-- Zero-driver differential conservation law: along any chordal Loewner trajectory `γ` on `I`
with identically zero driver `U = 0`, `s ↦ γ s ^ 2 - 4 * s` has derivative `0` at every `t ∈ I`. -/
theorem IsChordalLoewnerTrajectory.hasDerivAt_sq_sub_four_mul {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory 0 I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s : ℝ ↦ γ s ^ 2 - 4 * (s : ℂ)) 0 t := by
  have hne : γ t ≠ 0 := by
    intro h0
    have him := hγ.1 t ht
    simp [h0] at him
  have h1 : HasDerivAt (fun s : ℝ ↦ γ s ^ 2)
      (chordalLoewnerField 0 (γ t) * γ t + γ t * chordalLoewnerField 0 (γ t)) t := by
    have hm := (hγ.2 t ht).mul (hγ.2 t ht)
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (γ s))
  have h2 : HasDerivAt (fun s : ℝ ↦ (4 : ℂ) * (s : ℂ)) (4 * 1) t :=
    ((hasDerivAt_id t).ofReal_comp).const_mul (4 : ℂ)
  refine (h1.sub h2).congr_deriv ?_
  rw [chordalLoewnerField_def]
  simp only [Complex.ofReal_zero, sub_zero]
  field_simp [hne]
  ring

/-- Zero-driver vertical-slit conservation on convex time intervals: if `γ` is a chordal Loewner
trajectory on a convex set `I ⊆ ℝ` with identically zero driver `U = 0`, then
`γ s ^ 2 - 4 * s = γ t ^ 2 - 4 * t` (equivalently `verticalSlitInvariant (-s) (γ s) =
verticalSlitInvariant (-t) (γ t)`) for all `s, t ∈ I`. -/
theorem IsChordalLoewnerTrajectory.sq_sub_four_mul_eq {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory 0 I γ) (hI : Convex ℝ I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    γ s ^ 2 - 4 * (s : ℂ) = γ t ^ 2 - 4 * (t : ℂ) := by
  let f : ℝ → ℂ := fun u ↦ γ u ^ 2 - 4 * (u : ℂ)
  have hf : ∀ u ∈ I, HasDerivAt f 0 u := fun u hu ↦ hγ.hasDerivAt_sq_sub_four_mul hu
  have hlip : LipschitzOnWith 0 f I :=
    hI.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun u hu ↦ (hf u hu).hasDerivWithinAt) (fun _ _ ↦ by simp)
  have hdist : dist (f s) (f t) ≤ 0 := by
    simpa using hlip.dist_le_mul s hs t ht
  exact dist_le_zero.mp hdist

/-- Reformulation of zero-driver conservation in terms of `verticalSlitInvariant`: on a convex
interval `I`, `verticalSlitInvariant (-s) (γ s)` is constant for any zero-driver trajectory `γ`. -/
theorem IsChordalLoewnerTrajectory.verticalSlitInvariant_neg_eq {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsChordalLoewnerTrajectory 0 I γ) (hI : Convex ℝ I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    verticalSlitInvariant (-s) (γ s) = verticalSlitInvariant (-t) (γ t) := by
  simpa only [verticalSlitInvariant_def, Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using
    hγ.sq_sub_four_mul_eq hI hs ht

/-- Hydrodynamic capacity normalization at infinity: for every real driving point `u : ℝ`,
`z * chordalLoewnerField u z → 2` along `Bornology.cobounded ℂ`. -/
theorem tendsto_mul_chordalLoewnerField_cobounded (u : ℝ) :
    Tendsto (fun z : ℂ ↦ z * chordalLoewnerField u z) (Bornology.cobounded ℂ) (𝓝 2) := by
  have hinv : Tendsto (fun z : ℂ ↦ (u : ℂ) * z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).const_mul (u : ℂ)
  have hden : Tendsto (fun z : ℂ ↦ (1 : ℂ) - (u : ℂ) * z⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hinv
  have hquot : Tendsto (fun z : ℂ ↦ (2 : ℂ) / ((1 : ℂ) - (u : ℂ) * z⁻¹))
      (Bornology.cobounded ℂ) (𝓝 (2 / 1)) :=
    (tendsto_const_nhds (x := (2 : ℂ))).div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop 1
  filter_upwards [hev] with z hz
  have hzne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
  rw [chordalLoewnerField_def]
  field_simp [hzne]

/-- Vanishing of the Schwarzian derivative (`TauCeti.schwarzian`) for any nondegenerate complex
Möbius transformation `w ↦ (a * w + b) / (c * w + d)` (`a * d - b * c ≠ 0`) away from its pole
`c * z + d ≠ 0`. -/
theorem schwarzian_moebius_id {a b c d z : ℂ} (hD : a * d - b * c ≠ 0) (hz : c * z + d ≠ 0) :
    TauCeti.schwarzian (fun w : ℂ ↦ (a * w + b) / (c * w + d)) z = 0 := by
  have h := TauCeti.schwarzian_moebius (f := fun w : ℂ ↦ 1 * w + 0) (x := z) hD
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    (by simpa only [one_mul, add_zero] using hz)
  rw [TauCeti.schwarzian_affine 1 0 z] at h
  simpa only [one_mul, add_zero] using h

/-- Specialization of Möbius Schwarzian vanishing to real-coefficient upper-half-plane Möbius maps
`w ↦ (a * w + b) / (c * w + d)` (`a * d - b * c ≠ 0`, `a, b, c, d : ℝ`) away from `c * z + d = 0`
(in particular everywhere on the open upper half-plane). -/
theorem schwarzian_real_moebius_id {a b c d : ℝ} {z : ℂ} (hD : a * d - b * c ≠ 0)
    (hz : (c : ℂ) * z + (d : ℂ) ≠ 0) :
    TauCeti.schwarzian (fun w : ℂ ↦ ((a : ℂ) * w + (b : ℂ)) / ((c : ℂ) * w + (d : ℂ))) z = 0 := by
  refine schwarzian_moebius_id ?_ hz
  exact_mod_cast hD

end SymmetryAndConservation

/-! ### Schramm–Loewner central charge, Bessel dimension, and SLE–LQG duality -/

section SLECentralCharge

/-- The **Schramm–Loewner evolution central charge**
`c_{SLE}(κ) = (3 * κ - 8) * (6 - κ) / (2 * κ)` for diffusivity parameter `κ : ℝ`. -/
def sleCentralCharge (κ : ℝ) : ℝ :=
  (3 * κ - 8) * (6 - κ) / (2 * κ)

/-- Definitional expansion of `sleCentralCharge`. -/
theorem sleCentralCharge_def (κ : ℝ) :
    sleCentralCharge κ = (3 * κ - 8) * (6 - κ) / (2 * κ) :=
  rfl

/-- At critical Gaussian-free-field level-line diffusivity `κ = 4`, `sleCentralCharge 4 = 1`. -/
@[simp, grind =]
theorem sleCentralCharge_four : sleCentralCharge 4 = 1 := by
  rw [sleCentralCharge_def]
  norm_num

/-- At percolation exploration diffusivity `κ = 6`, `sleCentralCharge 6 = 0`. -/
@[simp, grind =]
theorem sleCentralCharge_six : sleCentralCharge 6 = 0 := by
  rw [sleCentralCharge_def]
  norm_num

/-- At self-avoiding-walk / Brownian-frontier diffusivity `κ = 8 / 3`,
`sleCentralCharge (8 / 3) = 0`. -/
@[simp, grind =]
theorem sleCentralCharge_eight_div_three : sleCentralCharge (8 / 3) = 0 := by
  rw [sleCentralCharge_def]
  norm_num

/-- The **chordal SLE `(1, 2)` boundary scaling exponent** `h_{1, 2}(κ) = (6 - κ) / (2 * κ)`. -/
def sleBoundaryExponent (κ : ℝ) : ℝ :=
  (6 - κ) / (2 * κ)

/-- Definitional expansion of `sleBoundaryExponent`. -/
theorem sleBoundaryExponent_def (κ : ℝ) :
    sleBoundaryExponent κ = (6 - κ) / (2 * κ) :=
  rfl

/-- At percolation diffusivity `κ = 6`, the chordal boundary scaling exponent vanishes. -/
@[simp, grind =]
theorem sleBoundaryExponent_six : sleBoundaryExponent 6 = 0 := by
  rw [sleBoundaryExponent_def]
  norm_num

/-- Algebraic relation `c_{SLE}(κ) = (3 * κ - 8) * h_{1, 2}(κ)` valid for all `κ : ℝ`. -/
theorem sleCentralCharge_eq_mul_sleBoundaryExponent (κ : ℝ) :
    sleCentralCharge κ = (3 * κ - 8) * sleBoundaryExponent κ := by
  rw [sleCentralCharge_def, sleBoundaryExponent_def, mul_div_assoc]

/-- The **chordal Bessel dimension** `d_{Bes}(κ) = 1 + 4 / κ` governing the real-line Bessel
process associated with chordal $\mathrm{SLE}_\kappa$. -/
def chordalBesselDim (κ : ℝ) : ℝ :=
  1 + 4 / κ

/-- Definitional expansion of `chordalBesselDim`. -/
theorem chordalBesselDim_def (κ : ℝ) :
    chordalBesselDim κ = 1 + 4 / κ :=
  rfl

/-- At `κ = 4`, the chordal Bessel dimension equals the critical recurrent threshold `2`. -/
@[simp, grind =]
theorem chordalBesselDim_four : chordalBesselDim 4 = 2 := by
  rw [chordalBesselDim_def]
  norm_num

/-- Linear relation between `sleBoundaryExponent` and `chordalBesselDim` for `κ > 0`:
`4 * sleBoundaryExponent κ + 2 = 3 * (chordalBesselDim κ - 1)`. -/
theorem four_mul_sleBoundaryExponent_add_two {κ : ℝ} (hκ : 0 < κ) :
    4 * sleBoundaryExponent κ + 2 = 3 * (chordalBesselDim κ - 1) := by
  rw [sleBoundaryExponent_def, chordalBesselDim_def]
  have hne : κ ≠ 0 := hκ.ne'
  field_simp [hne]
  ring

/-- Duplantier $\kappa \leftrightarrow 16 / \kappa$ SLE central-charge duality: for every `κ > 0`,
`sleCentralCharge (16 / κ) = sleCentralCharge κ`. -/
theorem sleCentralCharge_sixteen_div {κ : ℝ} (hκ : 0 < κ) :
    sleCentralCharge (16 / κ) = sleCentralCharge κ := by
  rw [sleCentralCharge_def, sleCentralCharge_def]
  have hne : κ ≠ 0 := hκ.ne'
  field_simp [hne]
  ring

/-- Exact quadratic defect identity `1 - c_{SLE}(κ) = 3 * (κ - 4)^2 / (2 * κ)` for `κ > 0`. -/
theorem one_sub_sleCentralCharge {κ : ℝ} (hκ : 0 < κ) :
    1 - sleCentralCharge κ = 3 * (κ - 4) ^ 2 / (2 * κ) := by
  rw [sleCentralCharge_def]
  have hne : κ ≠ 0 := hκ.ne'
  field_simp [hne]
  ring

/-- Universal upper bound `sleCentralCharge κ ≤ 1` for every diffusivity `κ > 0`. -/
theorem sleCentralCharge_le_one {κ : ℝ} (hκ : 0 < κ) :
    sleCentralCharge κ ≤ 1 := by
  have hsub : 0 ≤ 1 - sleCentralCharge κ := by
    rw [one_sub_sleCentralCharge hκ]
    positivity
  linarith

/-- Critical central-charge characterization: for `κ > 0`, `sleCentralCharge κ = 1` if and only if
`κ = 4`. -/
theorem sleCentralCharge_eq_one_iff {κ : ℝ} (hκ : 0 < κ) :
    sleCentralCharge κ = 1 ↔ κ = 4 := by
  have hne : 2 * κ ≠ 0 := by positivity
  constructor
  · intro h
    have h0 : 3 * (κ - 4) ^ 2 / (2 * κ) = 0 := by
      rw [← one_sub_sleCentralCharge hκ, h, sub_self]
    rcases div_eq_zero_iff.mp h0 with hnum | hden
    · have hsq : (κ - 4) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · exact False.elim (hne hden)
  · rintro rfl
    exact sleCentralCharge_four

/-- Vanishing central-charge locus: for `κ > 0`, `sleCentralCharge κ = 0` if and only if
`κ = 8 / 3` or `κ = 6`. -/
theorem sleCentralCharge_eq_zero_iff {κ : ℝ} (hκ : 0 < κ) :
    sleCentralCharge κ = 0 ↔ κ = 8 / 3 ∨ κ = 6 := by
  rw [sleCentralCharge_def, div_eq_zero_iff]
  have hden : 2 * κ ≠ 0 := by positivity
  simp only [hden, or_false, mul_eq_zero]
  constructor
  · rintro (h1 | h2)
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; norm_num
    · right; norm_num

/-- Duplantier–Sheffield matter–Liouville anomaly cancellation: for every Liouville coupling
`γ > 0`, coupling $\mathrm{SLE}_{\gamma^2}$ to $\gamma$-Liouville quantum gravity satisfies
`sleCentralCharge (γ ^ 2) + lqgCentralCharge γ = 26`. -/
theorem sleCentralCharge_sq_add_lqgCentralCharge {γ : ℝ} (hγ : 0 < γ) :
    sleCentralCharge (γ ^ 2) + lqgCentralCharge γ = 26 := by
  rw [sleCentralCharge_def, lqgCentralCharge_def, lqgBackgroundCharge_def]
  have hne : γ ≠ 0 := hγ.ne'
  field_simp [hne]
  ring

/-- Dual Duplantier–Sheffield matter–Liouville anomaly cancellation at $\kappa = 16 / \gamma^2$:
for every `γ > 0`, `sleCentralCharge (16 / γ ^ 2) + lqgCentralCharge γ = 26`. -/
theorem sleCentralCharge_sixteen_div_sq_add_lqgCentralCharge {γ : ℝ} (hγ : 0 < γ) :
    sleCentralCharge (16 / γ ^ 2) + lqgCentralCharge γ = 26 := by
  rw [sleCentralCharge_sixteen_div (sq_pos_of_pos hγ),
    sleCentralCharge_sq_add_lqgCentralCharge hγ]

/-- Rohde–Schramm Bessel phase threshold: for `κ > 0`, the chordal Bessel dimension satisfies
`chordalBesselDim κ ≤ 2` if and only if `4 ≤ κ` (separating the simple-curve phase `0 < κ ≤ 4`
from the self-touching / space-filling phases `κ > 4`). -/
theorem chordalBesselDim_le_two_iff {κ : ℝ} (hκ : 0 < κ) :
    chordalBesselDim κ ≤ 2 ↔ 4 ≤ κ := by
  rw [chordalBesselDim_def]
  constructor
  · intro h
    have hdiv : 4 / κ ≤ 1 := by linarith
    exact (div_le_one hκ).mp hdiv
  · intro h
    have hdiv : 4 / κ ≤ 1 := (div_le_one hκ).mpr h
    linarith

end SLECentralCharge

/-! ### Explicit vertical-slit witness and separation non-trajectory -/

section Witnesses

/-- Explicit zero-driver chordal Loewner vertical-slit trajectory
`unitVerticalSlitTrajectory t = 2 * I * √(1 - t)` descending from `2 * I` at `t = 0` toward the
origin as `t → 1⁻`. -/
def unitVerticalSlitTrajectory (t : ℝ) : ℂ :=
  2 * Complex.I * ((1 - t).sqrt : ℂ)

/-- Definitional expansion of `unitVerticalSlitTrajectory`. -/
theorem unitVerticalSlitTrajectory_def (t : ℝ) :
    unitVerticalSlitTrajectory t = 2 * Complex.I * ((1 - t).sqrt : ℂ) :=
  rfl

/-- Initial position `unitVerticalSlitTrajectory 0 = 2 * Complex.I` of the vertical-slit
trajectory. -/
@[simp, grind =]
theorem unitVerticalSlitTrajectory_zero :
    unitVerticalSlitTrajectory 0 = 2 * Complex.I := by
  simp [unitVerticalSlitTrajectory_def]

/-- Terminal boundary point `unitVerticalSlitTrajectory 1 = 0` at the hitting time `t = 1`. -/
@[simp, grind =]
theorem unitVerticalSlitTrajectory_one :
    unitVerticalSlitTrajectory 1 = 0 := by
  simp [unitVerticalSlitTrajectory_def]

/-- Positive witness for `IsChordalLoewnerTrajectory`: `unitVerticalSlitTrajectory` is a genuine
chordal Loewner trajectory on `(-∞, 1)` (`Set.Iio 1`) with identically zero driver `U = 0`. -/
theorem isChordalLoewnerTrajectory_unitVerticalSlitTrajectory :
    IsChordalLoewnerTrajectory 0 (Set.Iio 1) unitVerticalSlitTrajectory := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Set.mem_Iio] at ht
    have hpos : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht)
    simp [unitVerticalSlitTrajectory_def, hpos]
  · rw [Set.mem_Iio] at ht
    have hpos : 0 < 1 - t := sub_pos.mpr ht
    have hsq_pos : 0 < √(1 - t) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ ↦ √(1 - s)) (1 / (2 * √(1 - t)) * (0 - 1)) t :=
      HasDerivAt.comp t (hasDerivAt_sqrt hpos.ne') h1
    have h3 : HasDerivAt unitVerticalSlitTrajectory
        (2 * Complex.I * (((1 / (2 * √(1 - t)) * (0 - 1)) : ℝ) : ℂ)) t :=
      h2.ofReal_comp.const_mul (2 * Complex.I)
    refine h3.congr_deriv ?_
    rw [chordalLoewnerField_def, unitVerticalSlitTrajectory_def]
    simp only [Pi.zero_apply, Complex.ofReal_zero, sub_zero]
    have hsc_ne : ((√(1 - t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    have hi_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hsc_ne, hi_ne]
    rw [Complex.I_sq]
    ring

/-- Negative witness for `IsChordalLoewnerTrajectory`: no constant upper-half-plane curve
`fun _ ↦ z₀` can solve the chordal Loewner equation on any nonempty time set `I` under any driver
`U`, because the imaginary velocity of `chordalLoewnerField` is strictly negative in the upper
half-plane. -/
theorem not_isChordalLoewnerTrajectory_const (U : ℝ → ℝ) {I : Set ℝ} (hI : I.Nonempty) (z₀ : ℂ) :
    ¬ IsChordalLoewnerTrajectory U I (fun _ ↦ z₀) := by
  intro hγ
  rcases hI with ⟨t, ht⟩
  have him_pos : 0 < z₀.im := hγ.1 t ht
  have hd0 : HasDerivAt (fun _ : ℝ ↦ z₀) 0 t := hasDerivAt_const t z₀
  have heq : chordalLoewnerField (U t) z₀ = 0 := (hγ.2 t ht).unique hd0
  exact chordalLoewnerField_ne_zero (U t) him_pos heq

/-- Combined `[Nontrivial]` separation witness on `Set.Icc (-1 : ℝ) 0`:
`unitVerticalSlitTrajectory` satisfies `IsChordalLoewnerTrajectory 0 (Set.Icc (-1) 0)`, whereas
the constant upper-half-plane curve `fun _ ↦ 2 * Complex.I` does not. -/
theorem exists_isChordalLoewnerTrajectory_and_not :
    IsChordalLoewnerTrajectory 0 (Set.Icc (-1) 0) unitVerticalSlitTrajectory ∧
      ¬ IsChordalLoewnerTrajectory 0 (Set.Icc (-1) 0) (fun _ ↦ 2 * Complex.I) := by
  refine ⟨isChordalLoewnerTrajectory_unitVerticalSlitTrajectory.mono fun t ht ↦ ?_,
    not_isChordalLoewnerTrajectory_const 0 ⟨0, by norm_num⟩ (2 * Complex.I)⟩
  exact lt_of_le_of_lt ht.2 zero_lt_one

end Witnesses

end ProbabilityTheory
