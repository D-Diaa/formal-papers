module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Poincaré Ball Discrepancy, Stirling Decay Exponents, and Asai Conductors

Reusable archimedean and measure-theoretic infrastructure for quantitative equidistribution and
period integrals of Maass forms on the Poincaré upper half-plane $\mathbb{H}$:

* **Logarithmic cross-ratio formula for the Poincaré distance**: identity
  $\|z - \overline{w}\|^2 - \|z - w\|^2 = 4\,(\mathrm{Im}\,z)(\mathrm{Im}\,w)$, positivity of
  $\|z - \overline{w}\| - \|z - w\|$, and closed-form cross-ratio identity
  $d_{\mathbb{H}}(z, w) = \log\bigl((\|z - \overline{w}\| + \|z - w\|) /
  (\|z - \overline{w}\| - \|z - w\|)\bigr)$ derived from `UpperHalfPlane.exp_half_dist`;
* **Hyperbolic geodesic-ball discrepancy functionals**: full discrepancy
  `ModularForm.ballDiscrepancy`, compact-part truncation `ModularForm.ballDiscrepancyBelow`,
  high-cusp truncation `ModularForm.ballDiscrepancyAbove`, monotonicity, height-splitting
  `ballDiscrepancy = max (ballDiscrepancyBelow ...) (ballDiscrepancyAbove ...)`, quadratic
  splitting, and signed discrepancy `ModularForm.measureSignedDiscrepancy` for finite and
  probability Borel measures;
* **Stirling archimedean exponents, Asai conductors, and hybrid Maass kernel bounds**:
  piecewise real-quadratic Stirling exponent `ModularForm.asaiRealOmega` and its closed-form
  `max` identities, imaginary-quadratic Stirling exponent `ModularForm.asaiImagOmega`, Asai
  archimedean conductor `ModularForm.asaiArchConductor`, uniform hybrid Maass spectral kernel
  bound `ModularForm.discrete_archimedean_ratio_le`, vertical-line nonvanishing
  `ModularForm.completedRiemannZeta_one_add_mul_I_ne_zero`, and pole-regularized reciprocal
  `ModularForm.invCompletedZetaLine`;
* **Under standard Lean axioms, non-vacuity and sharpness witnesses**: explicit evaluation
  $d_{\mathbb{H}}(i, 2i) = \log 2$, positive distinct height-split ball discrepancy witness,
  unboundedness sharpness counterexample showing `BddAbove` cannot be omitted in
  `ballDiscrepancy_eq_max`, and oscillatory vs. exponential-decay evaluations of
  `asaiRealOmega` and `asaiImagOmega`.

## Main declarations

- `ModularForm.norm_sub_star_sq_sub_norm_sub_sq`, `ModularForm.norm_sub_star_sub_norm_sub_pos`,
  `ModularForm.norm_sub_lt_norm_sub_star`, `ModularForm.exp_dist_eq_crossRatio`,
  `ModularForm.dist_eq_log_crossRatio`
- `ModularForm.ballDiscrepancy`, `ModularForm.ballDiscrepancyBelow`,
  `ModularForm.ballDiscrepancyAbove`, `ModularForm.ballDiscrepancy_mono`,
  `ModularForm.ballDiscrepancyBelow_le`, `ModularForm.ballDiscrepancyAbove_le`,
  `ModularForm.ballDiscrepancy_eq_max`, `ModularForm.ballDiscrepancy_sq_le_add`,
  `ModularForm.measureSignedDiscrepancy`, `ModularForm.bddAbove_measureSignedDiscrepancy`,
  `ModularForm.ballDiscrepancy_measureSignedDiscrepancy_le`,
  `ModularForm.ballDiscrepancy_measureSignedDiscrepancy_one_le_one`
- `ModularForm.asaiRealOmega`, `ModularForm.asaiRealOmega_eq_max`,
  `ModularForm.asaiRealOmega_eq_max_abs`, `ModularForm.asaiRealOmega_eq_zero_iff`,
  `ModularForm.asaiImagOmega`, `ModularForm.asaiImagOmega_eq_zero_iff`,
  `ModularForm.asaiRealOmega_self_eq_asaiImagOmega`, `ModularForm.asaiArchConductor`,
  `ModularForm.eightyOne_le_asaiArchConductor`,
  `ModularForm.three_add_abs_add_le_sqrt_asaiArchConductor`,
  `ModularForm.three_add_abs_sub_le_sqrt_asaiArchConductor`, `ModularForm.asaiArchConductor_self`,
  `ModularForm.discrete_archimedean_ratio_le`,
  `ModularForm.completedRiemannZeta_one_add_mul_I_ne_zero`, `ModularForm.invCompletedZetaLine`
- `ModularForm.dist_I_two_mul_I`, `ModularForm.exists_ballDiscrepancy_pos_split_strict`,
  `ModularForm.exists_not_bddAbove_ballDiscrepancy_split_ne`,
  `ModularForm.asaiRealOmega_four_three_two`, `ModularForm.asaiRealOmega_seven_three_two`,
  `ModularForm.asaiImagOmega_three_two`, `ModularForm.asaiImagOmega_seven_two`
-/

public section

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. Logarithmic Cross-Ratio Identity for Poincaré Distance on `ℍ` -/

section PoincareCrossRatio

/-- Algebraic defect identity
$\|z - \overline{w}\|^2 - \|z - w\|^2 = 4\,(\mathrm{Im}\,z)(\mathrm{Im}\,w)$ for points
$z, w \in \mathbb{H}$. -/
theorem norm_sub_star_sq_sub_norm_sub_sq (z w : ℍ) :
    ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 - ‖(z : ℂ) - (w : ℂ)‖ ^ 2 = 4 * z.im * w.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  ring

/-- Strict positivity $0 < \|z - \overline{w}\| - \|z - w\|$ for all $z, w \in \mathbb{H}$. -/
theorem norm_sub_star_sub_norm_sub_pos (z w : ℍ) :
    0 < ‖(z : ℂ) - star (w : ℂ)‖ - ‖(z : ℂ) - (w : ℂ)‖ := by
  have hsq : 0 < ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 - ‖(z : ℂ) - (w : ℂ)‖ ^ 2 := by
    rw [norm_sub_star_sq_sub_norm_sub_sq]
    have hz := z.im_pos
    have hw := w.im_pos
    positivity
  have hsum : 0 ≤ ‖(z : ℂ) - star (w : ℂ)‖ + ‖(z : ℂ) - (w : ℂ)‖ := by positivity
  nlinarith

/-- Every point $z \in \mathbb{H}$ is strictly closer in $\mathbb{C}$ to $w \in \mathbb{H}$ than to
its conjugate $\overline{w}$. -/
theorem norm_sub_lt_norm_sub_star (z w : ℍ) :
    ‖(z : ℂ) - (w : ℂ)‖ < ‖(z : ℂ) - star (w : ℂ)‖ :=
  sub_pos.mp (norm_sub_star_sub_norm_sub_pos z w)

/-- Exponential cross-ratio identity
$\exp(d_{\mathbb{H}}(z, w)) = (\|z - \overline{w}\| + \|z - w\|) /
(\|z - \overline{w}\| - \|z - w\|)$ on $\mathbb{H}$. -/
theorem exp_dist_eq_crossRatio (z w : ℍ) :
    Real.exp (dist z w) =
      (‖(z : ℂ) - star (w : ℂ)‖ + ‖(z : ℂ) - (w : ℂ)‖) /
        (‖(z : ℂ) - star (w : ℂ)‖ - ‖(z : ℂ) - (w : ℂ)‖) := by
  have hhalf := UpperHalfPlane.exp_half_dist z w
  rw [dist_eq_norm, dist_eq_norm, ← Complex.star_def] at hhalf
  have hdiff_pos : 0 < ‖(z : ℂ) - star (w : ℂ)‖ - ‖(z : ℂ) - (w : ℂ)‖ :=
    norm_sub_star_sub_norm_sub_pos z w
  have hsum_pos : 0 < ‖(z : ℂ) - star (w : ℂ)‖ + ‖(z : ℂ) - (w : ℂ)‖ := by
    linarith [norm_nonneg ((z : ℂ) - (w : ℂ))]
  have him_pos : 0 < z.im * w.im := mul_pos z.im_pos w.im_pos
  have hexp : Real.exp (dist z w) = Real.exp (dist z w / 2) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    ring_nf
  rw [hexp, hhalf, div_pow, mul_pow, Real.sq_sqrt him_pos.le, add_comm ‖(z : ℂ) - (w : ℂ)‖]
  have h4 : (2 : ℝ) ^ 2 * (z.im * w.im) =
      (‖(z : ℂ) - star (w : ℂ)‖ + ‖(z : ℂ) - (w : ℂ)‖) *
        (‖(z : ℂ) - star (w : ℂ)‖ - ‖(z : ℂ) - (w : ℂ)‖) := by
    linear_combination -(norm_sub_star_sq_sub_norm_sub_sq z w)
  rw [h4, sq, mul_div_mul_left _ _ hsum_pos.ne']

/-- Logarithmic cross-ratio formula for the curvature $-1$ Poincaré distance on $\mathbb{H}$:
$d_{\mathbb{H}}(z, w) = \log\bigl((\|z - \overline{w}\| + \|z - w\|) /
(\|z - \overline{w}\| - \|z - w\|)\bigr)$. -/
theorem dist_eq_log_crossRatio (z w : ℍ) :
    dist z w =
      Real.log ((‖(z : ℂ) - star (w : ℂ)‖ + ‖(z : ℂ) - (w : ℂ)‖) /
        (‖(z : ℂ) - star (w : ℂ)‖ - ‖(z : ℂ) - (w : ℂ)‖)) := by
  rw [← exp_dist_eq_crossRatio, Real.log_exp]

end PoincareCrossRatio

/-! ### 2. Hyperbolic Geodesic-Ball Discrepancy Functionals on `ℍ` -/

section BallDiscrepancy

/-- Supremum discrepancy $\sup_{(w, r) \in \Omega} |\delta(w, r)|$ of a signed ball discrepancy
functional $\delta : \mathbb{H} \to \mathbb{R} \to \mathbb{R}$ over an admissible family
$\Omega \subseteq \mathbb{H} \times \mathbb{R}$ (taking value $0$ on $\emptyset$). -/
noncomputable def ballDiscrepancy (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) : ℝ :=
  ⨆ p : Ω, |δ p.1.1 p.1.2|

/-- Definitional unfolding of `ModularForm.ballDiscrepancy`. -/
lemma ballDiscrepancy_def (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) :
    ballDiscrepancy Ω δ = ⨆ p : Ω, |δ p.1.1 p.1.2| := by rfl

/-- Compact-part ball discrepancy over centers $(w, r) \in \Omega$ with $\mathrm{Im}(w) < T$. -/
noncomputable def ballDiscrepancyBelow (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) (T : ℝ) : ℝ :=
  ballDiscrepancy {p ∈ Ω | p.1.im < T} δ

/-- Definitional unfolding of `ModularForm.ballDiscrepancyBelow`. -/
lemma ballDiscrepancyBelow_def (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) (T : ℝ) :
    ballDiscrepancyBelow Ω δ T = ballDiscrepancy {p ∈ Ω | p.1.im < T} δ := by rfl

/-- High-cusp ball discrepancy over centers $(w, r) \in \Omega$ with $T \le \mathrm{Im}(w)$. -/
noncomputable def ballDiscrepancyAbove (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) (T : ℝ) : ℝ :=
  ballDiscrepancy {p ∈ Ω | T ≤ p.1.im} δ

/-- Definitional unfolding of `ModularForm.ballDiscrepancyAbove`. -/
lemma ballDiscrepancyAbove_def (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) (T : ℝ) :
    ballDiscrepancyAbove Ω δ T = ballDiscrepancy {p ∈ Ω | T ≤ p.1.im} δ := by rfl

@[simp, grind =]
theorem ballDiscrepancy_empty (δ : ℍ → ℝ → ℝ) : ballDiscrepancy ∅ δ = 0 := by
  simp [ballDiscrepancy_def]

@[simp, grind =]
theorem ballDiscrepancy_singleton (w : ℍ) (r : ℝ) (δ : ℍ → ℝ → ℝ) :
    ballDiscrepancy {(w, r)} δ = |δ w r| := by
  rw [ballDiscrepancy_def]
  exact ciSup_unique

/-- Nonnegativity of `ModularForm.ballDiscrepancy`. -/
theorem ballDiscrepancy_nonneg (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) :
    0 ≤ ballDiscrepancy Ω δ := by
  rw [ballDiscrepancy_def]
  exact Real.iSup_nonneg fun p ↦ abs_nonneg _

/-- Nonnegativity of `ModularForm.ballDiscrepancyBelow`. -/
theorem ballDiscrepancyBelow_nonneg (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) (T : ℝ) :
    0 ≤ ballDiscrepancyBelow Ω δ T :=
  ballDiscrepancy_nonneg _ _

/-- Nonnegativity of `ModularForm.ballDiscrepancyAbove`. -/
theorem ballDiscrepancyAbove_nonneg (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ) (T : ℝ) :
    0 ≤ ballDiscrepancyAbove Ω δ T :=
  ballDiscrepancy_nonneg _ _

/-- Pointwise bound $|\delta(w, r)| \le D_{\Omega}(\delta)$ for $(w, r) \in \Omega$ when the
discrepancy range on $\Omega$ is bounded above. -/
theorem abs_le_ballDiscrepancy {Ω : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} {w : ℍ} {r : ℝ}
    (hp : (w, r) ∈ Ω) (hbdd : BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|))) :
    |δ w r| ≤ ballDiscrepancy Ω δ := by
  rw [ballDiscrepancy_def]
  exact le_ciSup hbdd ⟨(w, r), hp⟩

/-- Subset preservation of `BddAbove` for discrepancy values. -/
theorem bddAbove_ballDiscrepancy_mono {Ω₁ Ω₂ : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ}
    (hsub : Ω₁ ⊆ Ω₂) (hbdd : BddAbove (Set.range (fun p : Ω₂ ↦ |δ p.1.1 p.1.2|))) :
    BddAbove (Set.range (fun p : Ω₁ ↦ |δ p.1.1 p.1.2|)) := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro y ⟨p, rfl⟩
  exact hM ⟨⟨p.1, hsub p.2⟩, rfl⟩

/-- Monotonicity of `ModularForm.ballDiscrepancy` with respect to $\Omega_1 \subseteq \Omega_2$
when the discrepancy range on $\Omega_2$ is bounded above. -/
theorem ballDiscrepancy_mono {Ω₁ Ω₂ : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} (hsub : Ω₁ ⊆ Ω₂)
    (hbdd : BddAbove (Set.range (fun p : Ω₂ ↦ |δ p.1.1 p.1.2|))) :
    ballDiscrepancy Ω₁ δ ≤ ballDiscrepancy Ω₂ δ := by
  rw [ballDiscrepancy_def]
  refine Real.iSup_le (fun p ↦ ?_) (ballDiscrepancy_nonneg Ω₂ δ)
  exact abs_le_ballDiscrepancy (hsub p.2) hbdd

/-- The compact-part discrepancy $D_{\Omega, < T}(\delta)$ is at most $D_{\Omega}(\delta)$ under
`BddAbove`. -/
theorem ballDiscrepancyBelow_le {Ω : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} (T : ℝ)
    (hbdd : BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|))) :
    ballDiscrepancyBelow Ω δ T ≤ ballDiscrepancy Ω δ :=
  ballDiscrepancy_mono (sep_subset Ω _) hbdd

/-- The high-cusp discrepancy $D_{\Omega, \ge T}(\delta)$ is at most $D_{\Omega}(\delta)$ under
`BddAbove`. -/
theorem ballDiscrepancyAbove_le {Ω : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} (T : ℝ)
    (hbdd : BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|))) :
    ballDiscrepancyAbove Ω δ T ≤ ballDiscrepancy Ω δ :=
  ballDiscrepancy_mono (sep_subset Ω _) hbdd

/-- Exact height-truncation decomposition
$D_{\Omega}(\delta) = \max\{D_{\Omega, < T}(\delta), D_{\Omega, \ge T}(\delta)\}$ when
$\{|\delta(w, r)| : (w, r) \in \Omega\}$ is bounded above. -/
theorem ballDiscrepancy_eq_max {Ω : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} (T : ℝ)
    (hbdd : BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|))) :
    ballDiscrepancy Ω δ = max (ballDiscrepancyBelow Ω δ T) (ballDiscrepancyAbove Ω δ T) := by
  refine le_antisymm ?_ (max_le (ballDiscrepancyBelow_le T hbdd) (ballDiscrepancyAbove_le T hbdd))
  have hmax_nonneg : 0 ≤ max (ballDiscrepancyBelow Ω δ T) (ballDiscrepancyAbove Ω δ T) :=
    le_trans (ballDiscrepancyBelow_nonneg Ω δ T) (le_max_left _ _)
  rw [ballDiscrepancy_def]
  refine Real.iSup_le (fun p ↦ ?_) hmax_nonneg
  rcases lt_or_ge p.1.1.im T with hlt | hge
  · exact le_trans
      (abs_le_ballDiscrepancy (Ω := {q ∈ Ω | q.1.im < T}) ⟨p.2, hlt⟩
        (bddAbove_ballDiscrepancy_mono (sep_subset Ω _) hbdd))
      (le_max_left _ _)
  · exact le_trans
      (abs_le_ballDiscrepancy (Ω := {q ∈ Ω | T ≤ q.1.im}) ⟨p.2, hge⟩
        (bddAbove_ballDiscrepancy_mono (sep_subset Ω _) hbdd))
      (le_max_right _ _)

/-- Quadratic height-truncation bound
$D_{\Omega}(\delta)^2 \le D_{\Omega, < T}(\delta)^2 + D_{\Omega, \ge T}(\delta)^2$ under
`BddAbove`. -/
theorem ballDiscrepancy_sq_le_add {Ω : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} (T : ℝ)
    (hbdd : BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|))) :
    ballDiscrepancy Ω δ ^ 2 ≤
      ballDiscrepancyBelow Ω δ T ^ 2 + ballDiscrepancyAbove Ω δ T ^ 2 := by
  rw [ballDiscrepancy_eq_max T hbdd]
  rcases le_total (ballDiscrepancyBelow Ω δ T) (ballDiscrepancyAbove Ω δ T) with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (ballDiscrepancyBelow Ω δ T)]
  · rw [max_eq_left h]; linarith [sq_nonneg (ballDiscrepancyAbove Ω δ T)]

/-- Automatic `BddAbove` from a uniform pointwise bound $|\delta(w, r)| \le M$ on $\Omega$. -/
theorem bddAbove_ballDiscrepancy_of_le {Ω : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} {M : ℝ}
    (hM : ∀ p ∈ Ω, |δ p.1 p.2| ≤ M) :
    BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|)) := by
  refine ⟨M, ?_⟩
  rintro y ⟨p, rfl⟩
  exact hM p.1 p.2

/-- Upper bound $D_{\Omega}(\delta) \le M$ whenever $0 \le M$ and $|\delta(w, r)| \le M$ on
$\Omega$. -/
theorem ballDiscrepancy_le_of_le {Ω : Set (ℍ × ℝ)} {δ : ℍ → ℝ → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p ∈ Ω, |δ p.1 p.2| ≤ M) :
    ballDiscrepancy Ω δ ≤ M := by
  rw [ballDiscrepancy_def]
  exact Real.iSup_le (fun p ↦ hM p.1 p.2) hM0

/-- Signed measure discrepancy $\mu(B(w, r)) - c\,\nu(B(w, r))$ of two measures $\mu, \nu$ on a
measurable space $X$ over a family of subsets
$B : \mathbb{H} \to \mathbb{R} \to \mathrm{Set}\,X$. -/
noncomputable def measureSignedDiscrepancy {X : Type*} [MeasurableSpace X]
    (B : ℍ → ℝ → Set X) (μ ν : Measure X) (c : ℝ) (w : ℍ) (r : ℝ) : ℝ :=
  μ.real (B w r) - c * ν.real (B w r)

/-- Definitional unfolding of `ModularForm.measureSignedDiscrepancy`. -/
lemma measureSignedDiscrepancy_def {X : Type*} [MeasurableSpace X]
    (B : ℍ → ℝ → Set X) (μ ν : Measure X) (c : ℝ) (w : ℍ) (r : ℝ) :
    measureSignedDiscrepancy B μ ν c w r = μ.real (B w r) - c * ν.real (B w r) := by rfl

@[simp, grind =]
theorem measureSignedDiscrepancy_apply {X : Type*} [MeasurableSpace X]
    (B : ℍ → ℝ → Set X) (μ ν : Measure X) (c : ℝ) (w : ℍ) (r : ℝ) :
    measureSignedDiscrepancy B μ ν c w r = μ.real (B w r) - c * ν.real (B w r) := by rfl

/-- Pointwise total-mass bound $|\mu(B(w, r)) - c\,\nu(B(w, r))| \le \mu(X) + |c|\,\nu(X)$ for
finite measures $\mu, \nu$. -/
theorem abs_measureSignedDiscrepancy_le_univ {X : Type*} [MeasurableSpace X]
    (B : ℍ → ℝ → Set X) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c : ℝ) (w : ℍ) (r : ℝ) :
    |measureSignedDiscrepancy B μ ν c w r| ≤ μ.real Set.univ + |c| * ν.real Set.univ := by
  rw [measureSignedDiscrepancy_def]
  have hμ0 : 0 ≤ μ.real (B w r) := measureReal_nonneg
  have hμ1 : μ.real (B w r) ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
  have hν0 : 0 ≤ ν.real (B w r) := measureReal_nonneg
  have hν1 : ν.real (B w r) ≤ ν.real Set.univ := measureReal_mono (subset_univ _)
  calc |μ.real (B w r) - c * ν.real (B w r)|
      ≤ |μ.real (B w r)| + |c * ν.real (B w r)| := abs_sub _ _
    _ = μ.real (B w r) + |c| * ν.real (B w r) := by
        rw [abs_of_nonneg hμ0, abs_mul, abs_of_nonneg hν0]
    _ ≤ μ.real Set.univ + |c| * ν.real Set.univ := by gcongr

/-- Automatic `BddAbove` for `ModularForm.measureSignedDiscrepancy` of finite measures over any
family $\Omega \subseteq \mathbb{H} \times \mathbb{R}$. -/
theorem bddAbove_measureSignedDiscrepancy {X : Type*} [MeasurableSpace X]
    (Ω : Set (ℍ × ℝ)) (B : ℍ → ℝ → Set X) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : ℝ) :
    BddAbove (Set.range (fun p : Ω ↦ |measureSignedDiscrepancy B μ ν c p.1.1 p.1.2|)) :=
  bddAbove_ballDiscrepancy_of_le fun p _ ↦
    abs_measureSignedDiscrepancy_le_univ B μ ν c p.1 p.2

/-- Total-mass bound on `ModularForm.ballDiscrepancy` for finite measures $\mu, \nu$. -/
theorem ballDiscrepancy_measureSignedDiscrepancy_le {X : Type*} [MeasurableSpace X]
    (Ω : Set (ℍ × ℝ)) (B : ℍ → ℝ → Set X) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : ℝ) :
    ballDiscrepancy Ω (measureSignedDiscrepancy B μ ν c) ≤
      μ.real Set.univ + |c| * ν.real Set.univ :=
  ballDiscrepancy_le_of_le (by positivity) fun p _ ↦
    abs_measureSignedDiscrepancy_le_univ B μ ν c p.1 p.2

/-- Exact height-truncation split for `ModularForm.measureSignedDiscrepancy` of finite measures,
requiring no external `BddAbove` hypothesis. -/
theorem ballDiscrepancy_measureSignedDiscrepancy_eq_max {X : Type*} [MeasurableSpace X]
    (Ω : Set (ℍ × ℝ)) (B : ℍ → ℝ → Set X) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c T : ℝ) :
    ballDiscrepancy Ω (measureSignedDiscrepancy B μ ν c) =
      max (ballDiscrepancyBelow Ω (measureSignedDiscrepancy B μ ν c) T)
        (ballDiscrepancyAbove Ω (measureSignedDiscrepancy B μ ν c) T) :=
  ballDiscrepancy_eq_max T (bddAbove_measureSignedDiscrepancy Ω B μ ν c)

/-- Unit discrepancy bound $D_{\Omega}(\mu - \nu) \le 1$ for probability measures $\mu, \nu$. -/
theorem ballDiscrepancy_measureSignedDiscrepancy_one_le_one {X : Type*} [MeasurableSpace X]
    (Ω : Set (ℍ × ℝ)) (B : ℍ → ℝ → Set X) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ballDiscrepancy Ω (measureSignedDiscrepancy B μ ν 1) ≤ 1 := by
  refine ballDiscrepancy_le_of_le zero_le_one fun p _ ↦ ?_
  rw [measureSignedDiscrepancy_def, one_mul, abs_le]
  have hμ0 : 0 ≤ μ.real (B p.1 p.2) := measureReal_nonneg
  have hμ1 : μ.real (B p.1 p.2) ≤ 1 := measureReal_le_one
  have hν0 : 0 ≤ ν.real (B p.1 p.2) := measureReal_nonneg
  have hν1 : ν.real (B p.1 p.2) ≤ 1 := measureReal_le_one
  constructor <;> linarith

end BallDiscrepancy

/-! ### 3. Archimedean Stirling Exponents, Asai Conductors, and Spectral Kernel Bounds -/

section ArchimedeanConductors

/-- Piecewise Stirling exponential-decay exponent $\Omega(t, t_1, t_2)$ governing real-quadratic
Asai $\times\,\mathrm{GL}_2$ gamma ratios. -/
noncomputable def asaiRealOmega (t t₁ t₂ : ℝ) : ℝ :=
  if (|t₂| ≤ |t₁| ∧ |t₁| - |t₂| ≤ |t| ∧ |t| ≤ |t₁| + |t₂|) ∨
      (|t₁| ≤ |t₂| ∧ |t₂| - |t₁| ≤ |t| ∧ |t| ≤ |t₁| + |t₂|) then 0
  else if |t₂| ≤ |t₁| ∧ |t| ≤ |t₁| - |t₂| then |t₁| - |t₂| - |t|
  else if |t₁| ≤ |t₂| ∧ |t| ≤ |t₂| - |t₁| then |t₂| - |t₁| - |t|
  else |t| - |t₁| - |t₂|

/-- Definitional unfolding of `ModularForm.asaiRealOmega`. -/
lemma asaiRealOmega_def (t t₁ t₂ : ℝ) :
    asaiRealOmega t t₁ t₂ =
      if (|t₂| ≤ |t₁| ∧ |t₁| - |t₂| ≤ |t| ∧ |t| ≤ |t₁| + |t₂|) ∨
          (|t₁| ≤ |t₂| ∧ |t₂| - |t₁| ≤ |t| ∧ |t| ≤ |t₁| + |t₂|) then 0
      else if |t₂| ≤ |t₁| ∧ |t| ≤ |t₁| - |t₂| then |t₁| - |t₂| - |t|
      else if |t₁| ≤ |t₂| ∧ |t| ≤ |t₂| - |t₁| then |t₂| - |t₁| - |t|
      else |t| - |t₁| - |t₂| := by rfl

/-- Four-branch maximum representation of `ModularForm.asaiRealOmega`. -/
theorem asaiRealOmega_eq_max (t t₁ t₂ : ℝ) :
    asaiRealOmega t t₁ t₂ =
      max 0 (max (|t₁| - |t₂| - |t|) (max (|t₂| - |t₁| - |t|) (|t| - |t₁| - |t₂|))) := by
  have ha : 0 ≤ |t| := abs_nonneg t
  have hb : 0 ≤ |t₁| := abs_nonneg t₁
  have hc : 0 ≤ |t₂| := abs_nonneg t₂
  rw [asaiRealOmega_def]
  split_ifs with h1 h2 h3
  · symm
    refine max_eq_left (max_le ?_ (max_le ?_ ?_))
    · rcases h1 with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> linarith
    · rcases h1 with ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> linarith
    · rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> linarith
  · rcases h2 with ⟨hcb, habc⟩
    have hm1 : max (|t₂| - |t₁| - |t|) (|t| - |t₁| - |t₂|) ≤ |t₁| - |t₂| - |t| :=
      max_le (by linarith) (by linarith)
    rw [max_eq_left hm1, max_eq_right (by linarith)]
  · rcases h3 with ⟨hbc, hacb⟩
    have hm2 : |t| - |t₁| - |t₂| ≤ |t₂| - |t₁| - |t| := by linarith
    rw [max_eq_left hm2,
      max_eq_right (by linarith : |t₁| - |t₂| - |t| ≤ |t₂| - |t₁| - |t|),
      max_eq_right (by linarith)]
  · push Not at h1 h2 h3
    have hgt : |t₁| + |t₂| < |t| := by
      rcases le_total |t₂| |t₁| with hcb | hbc
      · exact h1.1 hcb (h2 hcb).le
      · exact h1.2 hbc (h3 hbc).le
    rw [max_eq_right (by linarith : |t₂| - |t₁| - |t| ≤ |t| - |t₁| - |t₂|),
      max_eq_right (by linarith : |t₁| - |t₂| - |t| ≤ |t| - |t₁| - |t₂|),
      max_eq_right (by linarith)]

/-- Compact absolute-difference maximum formula
$\Omega(t, t_1, t_2) = \max\bigl(0,\, \max(|t| - |t_1| - |t_2|,\, ||t_1| - |t_2|| - |t|)\bigr)$. -/
theorem asaiRealOmega_eq_max_abs (t t₁ t₂ : ℝ) :
    asaiRealOmega t t₁ t₂ = max 0 (max (|t| - |t₁| - |t₂|) (|(|t₁| - |t₂|)| - |t|)) := by
  rw [asaiRealOmega_eq_max]
  congr 1
  have habs : |(|t₁| - |t₂|)| - |t| = max (|t₁| - |t₂| - |t|) (|t₂| - |t₁| - |t|) := by
    rcases le_total |t₂| |t₁| with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (by linarith)]
      ring
  rw [habs, max_comm (|t| - |t₁| - |t₂|), max_assoc]

/-- Nonnegativity of `ModularForm.asaiRealOmega`. -/
theorem asaiRealOmega_nonneg (t t₁ t₂ : ℝ) : 0 ≤ asaiRealOmega t t₁ t₂ := by
  rw [asaiRealOmega_eq_max]; exact le_max_left _ _

/-- Vanishing characterization of `ModularForm.asaiRealOmega`. -/
@[simp, grind =]
theorem asaiRealOmega_eq_zero_iff (t t₁ t₂ : ℝ) :
    asaiRealOmega t t₁ t₂ = 0 ↔ |(|t₁| - |t₂|)| ≤ |t| ∧ |t| ≤ |t₁| + |t₂| := by
  rw [asaiRealOmega_eq_max_abs, max_eq_left_iff, max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Symmetry of `ModularForm.asaiRealOmega` in the two Hilbert spectral parameters $(t_1, t_2)$. -/
theorem asaiRealOmega_symm (t t₁ t₂ : ℝ) :
    asaiRealOmega t t₁ t₂ = asaiRealOmega t t₂ t₁ := by
  rw [asaiRealOmega_eq_max_abs, asaiRealOmega_eq_max_abs, sub_right_comm |t| |t₁| |t₂|,
    abs_sub_comm |t₁| |t₂|]

@[simp, grind =]
theorem asaiRealOmega_neg_left (t t₁ t₂ : ℝ) :
    asaiRealOmega (-t) t₁ t₂ = asaiRealOmega t t₁ t₂ := by
  simp only [asaiRealOmega_eq_max_abs, abs_neg]

@[simp, grind =]
theorem asaiRealOmega_neg_mid (t t₁ t₂ : ℝ) :
    asaiRealOmega t (-t₁) t₂ = asaiRealOmega t t₁ t₂ := by
  simp only [asaiRealOmega_eq_max_abs, abs_neg]

@[simp, grind =]
theorem asaiRealOmega_neg_right (t t₁ t₂ : ℝ) :
    asaiRealOmega t t₁ (-t₂) = asaiRealOmega t t₁ t₂ := by
  simp only [asaiRealOmega_eq_max_abs, abs_neg]

/-- Exponential damping bound $\exp(-c\,\Omega(t, t_1, t_2)) \le 1$ for $c \ge 0$. -/
theorem exp_neg_mul_asaiRealOmega_le_one {c : ℝ} (hc : 0 ≤ c) (t t₁ t₂ : ℝ) :
    Real.exp (-c * asaiRealOmega t t₁ t₂) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith [asaiRealOmega_nonneg t t₁ t₂]

/-- Imaginary-quadratic Stirling exponential-decay exponent
$\Omega(t, t_\phi) = \max(0, |t| - 2|t_\phi|)$ for Bianchi Asai $\times\,\mathrm{GL}_2$ gamma
ratios. -/
def asaiImagOmega (t tφ : ℝ) : ℝ := max 0 (|t| - 2 * |tφ|)

/-- Definitional unfolding of `ModularForm.asaiImagOmega`. -/
lemma asaiImagOmega_def (t tφ : ℝ) : asaiImagOmega t tφ = max 0 (|t| - 2 * |tφ|) := by rfl

/-- Nonnegativity of `ModularForm.asaiImagOmega`. -/
theorem asaiImagOmega_nonneg (t tφ : ℝ) : 0 ≤ asaiImagOmega t tφ := by
  rw [asaiImagOmega_def]
  exact le_max_left _ _

/-- Vanishing characterization of `ModularForm.asaiImagOmega`. -/
@[simp, grind =]
theorem asaiImagOmega_eq_zero_iff (t tφ : ℝ) :
    asaiImagOmega t tφ = 0 ↔ |t| ≤ 2 * |tφ| := by
  rw [asaiImagOmega_def, max_eq_left_iff, sub_nonpos]

@[simp, grind =]
theorem asaiImagOmega_neg_left (t tφ : ℝ) :
    asaiImagOmega (-t) tφ = asaiImagOmega t tφ := by
  simp [asaiImagOmega_def]

@[simp, grind =]
theorem asaiImagOmega_neg_right (t tφ : ℝ) :
    asaiImagOmega t (-tφ) = asaiImagOmega t tφ := by
  simp [asaiImagOmega_def]

/-- Evaluation of `ModularForm.asaiImagOmega` in the oscillatory regime $|t| \le 2|t_\phi|$. -/
theorem asaiImagOmega_of_le {t tφ : ℝ} (h : |t| ≤ 2 * |tφ|) : asaiImagOmega t tφ = 0 :=
  (asaiImagOmega_eq_zero_iff t tφ).mpr h

/-- Evaluation of `ModularForm.asaiImagOmega` in the exponential-decay regime
$2|t_\phi| \le |t|$. -/
theorem asaiImagOmega_of_ge {t tφ : ℝ} (h : 2 * |tφ| ≤ |t|) :
    asaiImagOmega t tφ = |t| - 2 * |tφ| := by
  rw [asaiImagOmega_def]
  exact max_eq_right (sub_nonneg.mpr h)

/-- Exponential damping bound $\exp(-c\,\Omega(t, t_\phi)) \le 1$ for $c \ge 0$. -/
theorem exp_neg_mul_asaiImagOmega_le_one {c : ℝ} (hc : 0 ≤ c) (t tφ : ℝ) :
    Real.exp (-c * asaiImagOmega t tφ) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith [asaiImagOmega_nonneg t tφ]

/-- Diagonal specialization identifying $\Omega_{\mathbb{R}}(t, t_\phi, t_\phi)$ with
$\Omega_{\mathbb{C}}(t, t_\phi)$. -/
@[simp, grind =]
theorem asaiRealOmega_self_eq_asaiImagOmega (t tφ : ℝ) :
    asaiRealOmega t tφ tφ = asaiImagOmega t tφ := by
  rw [asaiRealOmega_eq_max_abs, asaiImagOmega_def, sub_self, abs_zero, zero_sub]
  have hneg : -|t| ≤ 0 := neg_nonpos.mpr (abs_nonneg t)
  rcases le_total (|t| - |tφ| - |tφ|) (-|t|) with h | h
  · rw [max_eq_right h, max_eq_left hneg, max_eq_left (by linarith)]
  · rw [max_eq_left h]
    ring_nf

/-- Archimedean analytic conductor
$C_{\infty}(\mathrm{As}; t_1, t_2) = (3 + |t_1 + t_2|)^2 (3 + |t_1 - t_2|)^2$ of the Asai
transfer of a Hilbert Hecke--Maass form. -/
def asaiArchConductor (t₁ t₂ : ℝ) : ℝ := (3 + |t₁ + t₂|) ^ 2 * (3 + |t₁ - t₂|) ^ 2

/-- Definitional unfolding of `ModularForm.asaiArchConductor`. -/
lemma asaiArchConductor_def (t₁ t₂ : ℝ) :
    asaiArchConductor t₁ t₂ = (3 + |t₁ + t₂|) ^ 2 * (3 + |t₁ - t₂|) ^ 2 := by rfl

/-- Uniform lower bound $81 \le C_{\infty}(\mathrm{As}; t_1, t_2)$ for all $t_1, t_2 \in
\mathbb{R}$. -/
theorem eightyOne_le_asaiArchConductor (t₁ t₂ : ℝ) : 81 ≤ asaiArchConductor t₁ t₂ := by
  rw [asaiArchConductor_def]
  have h1 : 3 ≤ 3 + |t₁ + t₂| := by linarith [abs_nonneg (t₁ + t₂)]
  have h2 : 3 ≤ 3 + |t₁ - t₂| := by linarith [abs_nonneg (t₁ - t₂)]
  have h1sq : 9 ≤ (3 + |t₁ + t₂|) ^ 2 := by nlinarith
  have h2sq : 9 ≤ (3 + |t₁ - t₂|) ^ 2 := by nlinarith
  nlinarith

/-- Strict lower bound $1 < C_{\infty}(\mathrm{As}; t_1, t_2)$. -/
theorem one_lt_asaiArchConductor (t₁ t₂ : ℝ) : 1 < asaiArchConductor t₁ t₂ :=
  lt_of_lt_of_le (by norm_num) (eightyOne_le_asaiArchConductor t₁ t₂)

/-- Strict positivity of `ModularForm.asaiArchConductor`. -/
theorem asaiArchConductor_pos (t₁ t₂ : ℝ) : 0 < asaiArchConductor t₁ t₂ :=
  lt_trans zero_lt_one (one_lt_asaiArchConductor t₁ t₂)

/-- Symmetry of `ModularForm.asaiArchConductor` in $(t_1, t_2)$. -/
theorem asaiArchConductor_symm (t₁ t₂ : ℝ) :
    asaiArchConductor t₁ t₂ = asaiArchConductor t₂ t₁ := by
  rw [asaiArchConductor_def, asaiArchConductor_def, add_comm t₁ t₂, abs_sub_comm]

@[simp, grind =]
theorem asaiArchConductor_neg_left (t₁ t₂ : ℝ) :
    asaiArchConductor (-t₁) t₂ = asaiArchConductor t₁ t₂ := by
  rw [asaiArchConductor_def, asaiArchConductor_def,
    show -t₁ + t₂ = -(t₁ - t₂) by ring, show -t₁ - t₂ = -(t₁ + t₂) by ring, abs_neg, abs_neg,
    mul_comm]

@[simp, grind =]
theorem asaiArchConductor_neg_right (t₁ t₂ : ℝ) :
    asaiArchConductor t₁ (-t₂) = asaiArchConductor t₁ t₂ := by
  rw [asaiArchConductor_symm, asaiArchConductor_neg_left, asaiArchConductor_symm]

/-- Lower bound $9(3 + |t_1 + t_2|)^2 \le C_{\infty}(\mathrm{As}; t_1, t_2)$. -/
theorem nine_mul_add_sq_le_asaiArchConductor (t₁ t₂ : ℝ) :
    9 * (3 + |t₁ + t₂|) ^ 2 ≤ asaiArchConductor t₁ t₂ := by
  rw [asaiArchConductor_def]
  have h2 : 3 ≤ 3 + |t₁ - t₂| := by linarith [abs_nonneg (t₁ - t₂)]
  have h2sq : 9 ≤ (3 + |t₁ - t₂|) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (3 + |t₁ + t₂|)]

/-- Lower bound $9(3 + |t_1 - t_2|)^2 \le C_{\infty}(\mathrm{As}; t_1, t_2)$. -/
theorem nine_mul_sub_sq_le_asaiArchConductor (t₁ t₂ : ℝ) :
    9 * (3 + |t₁ - t₂|) ^ 2 ≤ asaiArchConductor t₁ t₂ := by
  simpa [sub_eq_add_neg] using nine_mul_add_sq_le_asaiArchConductor t₁ (-t₂)

/-- Sum-factor bound $3 + |t_1 + t_2| \le \frac{1}{3}\sqrt{C_{\infty}(\mathrm{As}; t_1, t_2)}$. -/
theorem three_add_abs_add_le_sqrt_asaiArchConductor (t₁ t₂ : ℝ) :
    3 + |t₁ + t₂| ≤ Real.sqrt (asaiArchConductor t₁ t₂) / 3 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm]
  calc 3 * (3 + |t₁ + t₂|)
      = Real.sqrt ((3 * (3 + |t₁ + t₂|)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt (9 * (3 + |t₁ + t₂|) ^ 2) := by ring_nf
    _ ≤ Real.sqrt (asaiArchConductor t₁ t₂) :=
        Real.sqrt_le_sqrt (nine_mul_add_sq_le_asaiArchConductor t₁ t₂)

/-- Difference-factor bound
$3 + |t_1 - t_2| \le \frac{1}{3}\sqrt{C_{\infty}(\mathrm{As}; t_1, t_2)}$. -/
theorem three_add_abs_sub_le_sqrt_asaiArchConductor (t₁ t₂ : ℝ) :
    3 + |t₁ - t₂| ≤ Real.sqrt (asaiArchConductor t₁ t₂) / 3 := by
  simpa [sub_eq_add_neg] using three_add_abs_add_le_sqrt_asaiArchConductor t₁ (-t₂)

/-- Base-change diagonal identity $C_{\infty}(\mathrm{As}; t, t) = 9(3 + 2|t|)^2$. -/
theorem asaiArchConductor_self (t : ℝ) :
    asaiArchConductor t t = 9 * (3 + 2 * |t|) ^ 2 := by
  rw [asaiArchConductor_def, sub_self, abs_zero, add_zero, ← two_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Uniform archimedean spectral kernel inequality
$\frac{(1 + |t_k|)(1 + |t_\varphi|)}{(1 + |2t_\varphi - t_k|^{1/2})
(1 + |2t_\varphi + t_k|^{1/2})} \le 2(1 + |t_k|^{3/2})$ for all $t_\varphi, t_k \in \mathbb{R}$. -/
theorem discrete_archimedean_ratio_le (tφ tk : ℝ) :
    (1 + |tk|) * (1 + |tφ|) /
        ((1 + |2 * tφ - tk| ^ (1 / 2 : ℝ)) * (1 + |2 * tφ + tk| ^ (1 / 2 : ℝ))) ≤
      2 * (1 + |tk| ^ (3 / 2 : ℝ)) := by
  set a : ℝ := |tφ|
  set b : ℝ := |tk|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  set r₁ : ℝ := |2 * tφ - tk| ^ (1 / 2 : ℝ)
  set r₂ : ℝ := |2 * tφ + tk| ^ (1 / 2 : ℝ)
  have hr₁ : 0 ≤ r₁ := Real.rpow_nonneg (abs_nonneg _) _
  have hr₂ : 0 ≤ r₂ := Real.rpow_nonneg (abs_nonneg _) _
  rw [div_le_iff₀ (by positivity)]
  set u : ℝ := b ^ (1 / 2 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hb _
  have hu2 : u ^ 2 = b := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hb]
    norm_num
  have hu3 : u ^ 3 = b ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hb]
    norm_num
  rcases le_total a b with hab | hba
  · have hsum : 2 * b ≤ |2 * tφ - tk| + |2 * tφ + tk| := by
      have htri := abs_sub_le (2 * tφ + tk) 0 (2 * tφ - tk)
      rw [sub_zero, zero_sub, abs_neg] at htri
      have heq : 2 * tφ + tk - (2 * tφ - tk) = 2 * tk := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hmax : b ≤ |2 * tφ - tk| ∨ b ≤ |2 * tφ + tk| := by
      by_contra h; push Not at h; linarith
    have hden : 1 + u ≤ (1 + r₁) * (1 + r₂) := by
      rcases hmax with h1 | h2
      · have hle : u ≤ r₁ := Real.rpow_le_rpow hb h1 (by norm_num)
        nlinarith
      · have hle : u ≤ r₂ := Real.rpow_le_rpow hb h2 (by norm_num)
        nlinarith
    calc (1 + b) * (1 + a)
        ≤ (1 + u ^ 2) ^ 2 := by rw [hu2]; nlinarith
      _ ≤ 2 * (1 + u ^ 3) * (1 + u) := by nlinarith [sq_nonneg (1 - u ^ 2)]
      _ ≤ 2 * (1 + u ^ 3) * ((1 + r₁) * (1 + r₂)) := by gcongr
      _ = 2 * (1 + b ^ (3 / 2 : ℝ)) * ((1 + r₁) * (1 + r₂)) := by rw [hu3]
  · have h1 : a ≤ |2 * tφ - tk| := by
      have htri := abs_sub_abs_le_abs_sub (2 * tφ) tk
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have h2 : a ≤ |2 * tφ + tk| := by
      have htri := abs_sub_abs_le_abs_sub (2 * tφ) (-tk)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg, sub_neg_eq_add] at htri
      linarith
    set v : ℝ := a ^ (1 / 2 : ℝ)
    have hv : 0 ≤ v := Real.rpow_nonneg ha _
    have hv2 : v ^ 2 = a := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_mul ha]; norm_num
    have hv1 : v ≤ r₁ := Real.rpow_le_rpow ha h1 (by norm_num)
    have hv2' : v ≤ r₂ := Real.rpow_le_rpow ha h2 (by norm_num)
    have hden : 1 + a ≤ (1 + r₁) * (1 + r₂) := by nlinarith
    have hbu : 1 + b ≤ 2 * (1 + b ^ (3 / 2 : ℝ)) := by
      rw [← hu3, ← hu2]
      rcases le_total u 1 with hu1 | hu1
      · nlinarith [sq_nonneg u, pow_nonneg hu 3]
      · nlinarith [sq_nonneg u]
    calc (1 + b) * (1 + a)
        ≤ 2 * (1 + b ^ (3 / 2 : ℝ)) * (1 + a) := by nlinarith
      _ ≤ 2 * (1 + b ^ (3 / 2 : ℝ)) * ((1 + r₁) * (1 + r₂)) := by gcongr

/-- Nonvanishing of `completedRiemannZeta (1 + u * I)` for all $u \in \mathbb{R}$ (at $u \ne 0$
this is the analytic vertical-line value $\xi(1 + i u) \ne 0$, and at $u = 0$ Mathlib's constant
term also happens to be nonzero). -/
theorem completedRiemannZeta_one_add_mul_I_ne_zero (u : ℝ) :
    completedRiemannZeta (1 + (u : ℂ) * Complex.I) ≠ 0 := by
  set s : ℂ := 1 + (u : ℂ) * Complex.I
  have hs_re : s.re = 1 := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  have hzeta : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.ge
  rw [riemannZeta_def_of_ne_zero hs0] at hzeta
  exact left_ne_zero_of_mul hzeta

/-- Complex differentiability of `completedRiemannZeta` at $1 + i u$ for every $u \ne 0$. -/
theorem differentiableAt_completedRiemannZeta_one_add_mul_I {u : ℝ} (hu : u ≠ 0) :
    DifferentiableAt ℂ completedRiemannZeta (1 + (u : ℂ) * Complex.I) := by
  refine differentiableAt_completedZeta ?_ ?_
  · intro h
    have hre : (1 + (u : ℂ) * Complex.I).re = 0 := by simp [h]
    simp at hre
  · intro h
    have him : (1 + (u : ℂ) * Complex.I).im = (1 : ℂ).im := congrArg Complex.im h
    simp [hu] at him

/-- Pole-regularized reciprocal of `completedRiemannZeta (1 + u * I)` along $\mathrm{Re}(s) = 1$,
equal to $0$ at the simple pole $u = 0$. -/
noncomputable def invCompletedZetaLine (u : ℝ) : ℂ :=
  if u = 0 then 0 else (completedRiemannZeta (1 + (u : ℂ) * Complex.I))⁻¹

/-- Definitional unfolding of `ModularForm.invCompletedZetaLine`. -/
lemma invCompletedZetaLine_def (u : ℝ) :
    invCompletedZetaLine u =
      if u = 0 then 0 else (completedRiemannZeta (1 + (u : ℂ) * Complex.I))⁻¹ := by rfl

@[simp, grind =]
theorem invCompletedZetaLine_zero : invCompletedZetaLine 0 = 0 := by
  simp [invCompletedZetaLine_def]

/-- Away from $u = 0$, `ModularForm.invCompletedZetaLine` is the exact reciprocal of
`completedRiemannZeta (1 + u * I)`. -/
theorem invCompletedZetaLine_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    invCompletedZetaLine u = (completedRiemannZeta (1 + (u : ℂ) * Complex.I))⁻¹ := by
  simp [invCompletedZetaLine_def, hu]

@[simp, grind =]
theorem invCompletedZetaLine_eq_zero_iff (u : ℝ) : invCompletedZetaLine u = 0 ↔ u = 0 := by
  rw [invCompletedZetaLine_def]
  split_ifs with hu
  · simp [hu]
  · simp [hu, completedRiemannZeta_one_add_mul_I_ne_zero u]

/-- Exact cancellation $\xi(1 + i u)\,\widetilde{\xi}(1 + i u)^{-1} = 1$ for every $u \ne 0$. -/
theorem completedRiemannZeta_mul_invCompletedZetaLine {u : ℝ} (hu : u ≠ 0) :
    completedRiemannZeta (1 + (u : ℂ) * Complex.I) * invCompletedZetaLine u = 1 := by
  rw [invCompletedZetaLine_of_ne_zero hu,
    mul_inv_cancel₀ (completedRiemannZeta_one_add_mul_I_ne_zero u)]

end ArchimedeanConductors

/-! ### 4. standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit Poincaré distance evaluation $d_{\mathbb{H}}(i, 2i) = \log 2$ proved directly from
`ModularForm.dist_eq_log_crossRatio`. -/
theorem dist_I_two_mul_I :
    dist UpperHalfPlane.I ⟨2 * Complex.I, by norm_num⟩ = Real.log 2 := by
  rw [dist_eq_log_crossRatio]
  have h1 : ((UpperHalfPlane.I : ℂ) - star ((⟨2 * Complex.I, by norm_num⟩ : ℍ) : ℂ)) =
      (3 : ℝ) * Complex.I := by
    change Complex.I - star (2 * Complex.I) = (3 : ℝ) * Complex.I; simp; ring
  have h2 : ((UpperHalfPlane.I : ℂ) - ((⟨2 * Complex.I, by norm_num⟩ : ℍ) : ℂ)) =
      -Complex.I := by
    change Complex.I - 2 * Complex.I = -Complex.I; ring
  rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I]
  norm_num

/-- Concrete non-vacuity witness for `ModularForm.ballDiscrepancy`: an admissible pair set
$\Omega \subseteq \mathbb{H} \times \mathbb{R}$ and discrepancy $\delta$ at height $T = 2$ for
which both `ballDiscrepancyBelow` and `ballDiscrepancyAbove` are strictly positive and strictly
distinct, with `ballDiscrepancy` equal to their maximum. -/
theorem exists_ballDiscrepancy_pos_split_strict :
    ∃ (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ),
      BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|)) ∧
      0 < ballDiscrepancyBelow Ω δ 2 ∧ 0 < ballDiscrepancyAbove Ω δ 2 ∧
      ballDiscrepancyBelow Ω δ 2 ≠ ballDiscrepancyAbove Ω δ 2 ∧
      ballDiscrepancy Ω δ = 3 := by
  let w₁ : ℍ := UpperHalfPlane.I
  let w₂ : ℍ := ⟨3 * Complex.I, by norm_num⟩
  let Ω : Set (ℍ × ℝ) := {(w₁, 1), (w₂, 1)}
  let δ : ℍ → ℝ → ℝ := fun w _ ↦ w.im
  have hw₁ : w₁.im = 1 := by simp [w₁]
  have hw₂ : w₂.im = 3 := by change (3 * Complex.I).im = 3; norm_num
  have hbdd : BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|)) :=
    bddAbove_ballDiscrepancy_of_le (M := 3) (by rintro p (rfl | rfl) <;> simp [δ, hw₁, hw₂])
  have hbelow_set : {p ∈ Ω | p.1.im < 2} = {(w₁, 1)} := by
    ext p; simp only [Ω, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨by rintro ⟨rfl | rfl, hlt⟩; exacts [rfl, by linarith [hw₂]],
      by rintro rfl; exact ⟨Or.inl rfl, by linarith [hw₁]⟩⟩
  have habove_set : {p ∈ Ω | 2 ≤ p.1.im} = {(w₂, 1)} := by
    ext p; simp only [Ω, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨by rintro ⟨rfl | rfl, hge⟩; exacts [by linarith [hw₁], rfl],
      by rintro rfl; exact ⟨Or.inr rfl, by linarith [hw₂]⟩⟩
  have hbelow : ballDiscrepancyBelow Ω δ 2 = 1 := by
    rw [ballDiscrepancyBelow_def, hbelow_set, ballDiscrepancy_singleton]; simp [δ, hw₁]
  have habove : ballDiscrepancyAbove Ω δ 2 = 3 := by
    rw [ballDiscrepancyAbove_def, habove_set, ballDiscrepancy_singleton]; simp [δ, hw₂]
  refine ⟨Ω, δ, hbdd, by linarith, by linarith, by linarith, ?_⟩
  rw [ballDiscrepancy_eq_max 2 hbdd, hbelow, habove]; norm_num

/-- Sharpness counterexample showing that the `BddAbove` hypothesis in
`ModularForm.ballDiscrepancyBelow_le` and `ModularForm.ballDiscrepancy_eq_max` cannot be omitted:
when $\delta$ is unbounded on the high-cusp slice, Mathlib's conditional supremum returns $0$ on
$\Omega$ while the bounded compact slice has strictly positive discrepancy $1$. -/
theorem exists_not_bddAbove_ballDiscrepancy_split_ne :
    ∃ (Ω : Set (ℍ × ℝ)) (δ : ℍ → ℝ → ℝ),
      ¬ BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|)) ∧
      ¬ (ballDiscrepancyBelow Ω δ 2 ≤ ballDiscrepancy Ω δ) ∧
      ballDiscrepancy Ω δ ≠ max (ballDiscrepancyBelow Ω δ 2) (ballDiscrepancyAbove Ω δ 2) := by
  let w₁ : ℍ := UpperHalfPlane.I
  let w₂ : ℍ := ⟨3 * Complex.I, by norm_num⟩
  let Ω : Set (ℍ × ℝ) := {(w₁, 1)} ∪ {p : ℍ × ℝ | p.1 = w₂ ∧ 0 ≤ p.2}
  let δ : ℍ → ℝ → ℝ := fun _ r ↦ r
  have hw₁ : w₁.im = 1 := by simp [w₁]
  have hw₂ : w₂.im = 3 := by change (3 * Complex.I).im = 3; norm_num
  have hnot_bdd : ¬ BddAbove (Set.range (fun p : Ω ↦ |δ p.1.1 p.1.2|)) := by
    rintro ⟨M, hM⟩
    let r₀ : ℝ := max M 0 + 1
    have hr₀_nonneg : 0 ≤ r₀ := by positivity
    have hle : |δ w₂ r₀| ≤ M := hM ⟨⟨(w₂, r₀), Or.inr ⟨rfl, hr₀_nonneg⟩⟩, rfl⟩
    simp only [δ, abs_of_nonneg hr₀_nonneg] at hle
    linarith [le_max_left M 0]
  have hfull : ballDiscrepancy Ω δ = 0 := by
    rw [ballDiscrepancy_def, iSup, Real.sSup_of_not_bddAbove hnot_bdd]
  have hbelow_set : {p ∈ Ω | p.1.im < 2} = {(w₁, 1)} := by
    ext p; simp only [Ω, mem_union, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨by rintro ⟨rfl | ⟨hp1, _⟩, hlt⟩; exacts [rfl, by rw [hp1, hw₂] at hlt; linarith],
      by rintro rfl; exact ⟨Or.inl rfl, by linarith [hw₁]⟩⟩
  have hbelow : ballDiscrepancyBelow Ω δ 2 = 1 := by
    rw [ballDiscrepancyBelow_def, hbelow_set, ballDiscrepancy_singleton]; norm_num [δ]
  refine ⟨Ω, δ, hnot_bdd, by rw [hbelow, hfull]; norm_num, ?_⟩
  rw [hfull, hbelow]
  linarith [le_max_left (1 : ℝ) (ballDiscrepancyAbove Ω δ 2)]

/-- Oscillatory evaluation $\Omega_{\mathbb{R}}(4, 3, 2) = 0$ inside $[|3 - 2|, 3 + 2] = [1, 5]$. -/
@[simp, grind =]
theorem asaiRealOmega_four_three_two : asaiRealOmega 4 3 2 = 0 := by
  rw [asaiRealOmega_eq_max_abs]; norm_num

/-- Exponential-decay evaluation $\Omega_{\mathbb{R}}(7, 3, 2) = 2 > 0$ above $3 + 2 = 5$. -/
@[simp, grind =]
theorem asaiRealOmega_seven_three_two : asaiRealOmega 7 3 2 = 2 := by
  rw [asaiRealOmega_eq_max_abs]; norm_num

/-- Spectral-gap exponential-decay evaluation $\Omega_{\mathbb{R}}(1, 5, 2) = 2 > 0$ below
$|5 - 2| = 3$. -/
@[simp, grind =]
theorem asaiRealOmega_one_five_two : asaiRealOmega 1 5 2 = 2 := by
  rw [asaiRealOmega_eq_max_abs]; norm_num

/-- Oscillatory evaluation $\Omega_{\mathbb{C}}(3, 2) = 0$ for $|t| = 3 \le 2 \cdot 2$. -/
@[simp, grind =]
theorem asaiImagOmega_three_two : asaiImagOmega 3 2 = 0 := by
  rw [asaiImagOmega_def]; norm_num

/-- Exponential-decay evaluation $\Omega_{\mathbb{C}}(7, 2) = 3 > 0$ for $|t| = 7 > 2 \cdot 2$. -/
@[simp, grind =]
theorem asaiImagOmega_seven_two : asaiImagOmega 7 2 = 3 := by
  rw [asaiImagOmega_def]; norm_num

end Witnesses

end ModularForm
