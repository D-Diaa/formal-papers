/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.ConvexPotential

/-!
# Centered Euclidean Ball Chord Parameterization and Explicit Potential

This module specializes the convex-domain complex-attenuated X-ray theory to centered Euclidean
balls $B(0, R) \subseteq \mathbb{R}^n$. Chords parallel to a unit vector $v \in \mathbb{R}^n$ are
parameterized symmetrically by their orthogonal midpoint $y \in H_v$ ($\|y\| < R$) and arclength
parameter $s \in [-L, L]$ with $L = \sqrt{R^2 - \|y\|^2}$. Anchoring the domain scalar potential at
the canonical north pole $(R, 0, \dots, 0) \in S(0, R)$ yields explicit closed-ball degree-$0$
injectivity and degree-$1$ solenoidal potential theorems; regularity, line-integral differences,
differentiability, sphere vanishing, and potential uniqueness extend to the degenerate radius
$R = 0$, whereas $\mathcal{B}_{0, \eta} \equiv 0$ shows that $R > 0$ is sharp for value recovery.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.ballChordIntegral`: centered ball chord integral
  $\mathcal{B}_{R, \eta}(f_0, f_1)(v, y)$.
- `PaperLib.MeasureTheory.ballNorthPole`: canonical boundary north pole
  $x_{n, R}^{\mathrm{np}} \in \mathbb{R}^n$.
- `PaperLib.MeasureTheory.ballAttenuatedPotential`: centered ball potential
  $p_{R, \eta}^{\mathrm{ball}}(f_0, f_1)$.

## Main results

- `PaperLib.MeasureTheory.attenuatedChordIntegral_sub_sqrt_eq_exp_mul_ballChordIntegral`,
  `PaperLib.MeasureTheory.ballChordIntegral_eq_zero_of_potential`,
  `PaperLib.MeasureTheory.attenuatedChordIntegral_eq_zero_of_ballChordIntegral_eq_zero`,
  `PaperLib.MeasureTheory.ballChordIntegral_zero_radius`,
  `PaperLib.MeasureTheory.exists_continuousOn_closedBall_zero_ballChordIntegral_eq_zero`,
  `PaperLib.MeasureTheory.eq_zero_on_closedBall_of_ballChordIntegral_zero_eq_zero`: chord gauge
  shift, equivalence with boundary-to-boundary chords of $B(0, R)$, degenerate-radius sharpness at
  $R = 0$, and closed-ball degree-$0$ recovery ($n \ge 2$, $R > 0$).
- `PaperLib.MeasureTheory.ballNorthPole_mem_sphere`,
  `PaperLib.MeasureTheory.continuousOn_ballAttenuatedPotential`,
  `PaperLib.MeasureTheory.eq_on_closedBall_of_hasFDerivAt_of_eq_on_sphere`,
  `PaperLib.MeasureTheory.ballAttenuatedPotential_sub_eq_segment_integral`,
  `PaperLib.MeasureTheory.hasFDerivWithinAt_ballAttenuatedPotential`,
  `PaperLib.MeasureTheory.hasFDerivAt_ballAttenuatedPotential`,
  `PaperLib.MeasureTheory.ballAttenuatedPotential_eq_zero_of_mem_sphere`,
  `PaperLib.MeasureTheory.eq_I_mul_ballAttenuatedPotential_of_ballChordIntegral_eq_zero`,
  `PaperLib.MeasureTheory.eq_ballAttenuatedPotential_of_hasFDerivAt_of_eq_zero_on_sphere`,
  `PaperLib.MeasureTheory.ballChordIntegral_eq_zero_iff_exists_potential`: explicit centered ball
  potential regularity, uniqueness, derivatives, boundary vanishing, and degree-$1$ solenoidal
  characterization on $\overline{B(0, R)}$.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, ISBN
  0-07-100276-6.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, doi:10.1007/978-3-642-61497-2, ISBN
  978-3-642-61497-2.

## Tags

radon transform, attenuated x-ray transform, euclidean ball, solenoidal injectivity
-/

public section

open _root_.MeasureTheory (orthogonalHyperplane mem_orthogonalHyperplane_iff
  sub_inner_smul_mem_orthogonalHyperplane attenuatedChordIntegral attenuatedChordIntegral_apply
  attenuatedChordIntegral_eq_zero_of_potential
  eq_zero_on_closure_of_attenuatedChordIntegral_zero_eq_zero
  attenuatedDomainPotential attenuatedDomainPotential_empty
  continuousOn_attenuatedDomainPotential eq_on_closure_of_hasFDerivAt_of_eq_on_frontier
  attenuatedDomainPotential_sub_eq_segment_integral
  hasFDerivWithinAt_attenuatedDomainPotential
  attenuatedDomainPotential_eq_zero_of_mem_frontier
  eq_I_mul_attenuatedDomainPotential_of_chord_eq_zero)

namespace PaperLib.MeasureTheory

section BallDefinitions

variable {n : ℕ}

/-- Centered Euclidean ball chord integral $\mathcal{B}_{R, \eta}(f_0, f_1)(v, y) =
\int_{-L}^L e^{i \eta s}(f_0(y + s v) + f_1(y + s v) v)\,ds$ with half-chord length
$L = \sqrt{R^2 - \|y\|^2}$. -/
@[expose] noncomputable def ballChordIntegral (R η : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (v y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ s in (-Real.sqrt (R ^ 2 - ‖y‖ ^ 2))..Real.sqrt (R ^ 2 - ‖y‖ ^ 2),
    Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v)

/-- Function-level unfolding of `PaperLib.MeasureTheory.ballChordIntegral`. -/
lemma ballChordIntegral_def (R η : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) :
    ballChordIntegral R η f₀ f₁ = fun v y ↦
      ∫ s in (-Real.sqrt (R ^ 2 - ‖y‖ ^ 2))..Real.sqrt (R ^ 2 - ‖y‖ ^ 2),
        Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v) := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.ballChordIntegral`. -/
theorem ballChordIntegral_apply (R η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (v y : EuclideanSpace ℝ (Fin n)) :
    ballChordIntegral R η f₀ f₁ v y =
      ∫ s in (-Real.sqrt (R ^ 2 - ‖y‖ ^ 2))..Real.sqrt (R ^ 2 - ‖y‖ ^ 2),
        Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v) := rfl

/-- Canonical north-pole boundary basepoint $x_{n, R}^{\mathrm{np}} \in \mathbb{R}^n$, equal to
$(R, 0, \dots, 0)$ when $n \ge 1$ and $0$ when $n = 0$. -/
@[expose] noncomputable def ballNorthPole (n : ℕ) (R : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if h : 1 ≤ n then EuclideanSpace.single ⟨0, h⟩ R else 0

/-- Unfolding of `PaperLib.MeasureTheory.ballNorthPole`. -/
lemma ballNorthPole_def (n : ℕ) (R : ℝ) :
    ballNorthPole n R = if h : 1 ≤ n then EuclideanSpace.single ⟨0, h⟩ R else 0 := rfl

/-- Formula for `ballNorthPole` in positive dimension $n \ge 1$. -/
theorem ballNorthPole_of_one_le (hn : 1 ≤ n) (R : ℝ) :
    ballNorthPole n R = EuclideanSpace.single ⟨0, hn⟩ R := by simp [ballNorthPole_def, hn]

/-- In dimension $0$, `ballNorthPole` equals $0$. -/
@[simp, grind =] theorem ballNorthPole_zero_dim (R : ℝ) : ballNorthPole 0 R = 0 := by
  simp [ballNorthPole_def]

/-- At radius $0$, `ballNorthPole` equals $0$ in every dimension $n$. -/
@[simp, grind =] theorem ballNorthPole_zero_radius (n : ℕ) : ballNorthPole n 0 = 0 := by
  by_cases hn : 1 ≤ n <;> simp [ballNorthPole_def, hn]

/-- Zeroth coordinate of `ballNorthPole` for $n \ge 1$. -/
@[simp] theorem ballNorthPole_apply_zero (hn : 1 ≤ n) (R : ℝ) :
    (ballNorthPole n R).ofLp ⟨0, hn⟩ = R := by
  simp [ballNorthPole_of_one_le hn]

/-- Higher coordinates of `ballNorthPole` vanish for $i \neq 0$. -/
theorem ballNorthPole_apply_ne_zero (R : ℝ) (i : Fin n) (hi : (i : ℕ) ≠ 0) :
    (ballNorthPole n R).ofLp i = 0 := by
  have hn : 1 ≤ n := by omega
  have hne : i ≠ ⟨0, hn⟩ := fun h ↦ hi (congr_arg Fin.val h)
  simp [ballNorthPole_of_one_le hn, hne]

/-- Euclidean norm of `ballNorthPole` in dimension $n \ge 1$. -/
@[simp] theorem norm_ballNorthPole (hn : 1 ≤ n) (R : ℝ) : ‖ballNorthPole n R‖ = |R| := by
  simp [ballNorthPole_of_one_le hn]

/-- Euclidean norm of `ballNorthPole` for $n \ge 1$ and $R \ge 0$. -/
theorem norm_ballNorthPole_of_nonneg (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ‖ballNorthPole n R‖ = R := by
  rw [norm_ballNorthPole hn, abs_of_nonneg hR]

/-- Explicit complex-attenuated scalar potential $p_{R, \eta}^{\mathrm{ball}}(f_0, f_1)$ on the
centered ball $B(0, R)$, anchored at `ballNorthPole n R`. -/
@[expose] noncomputable def ballAttenuatedPotential (R η : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  attenuatedDomainPotential (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) η
    (ballNorthPole n R) f₀ f₁

/-- Function-level unfolding of `PaperLib.MeasureTheory.ballAttenuatedPotential`. -/
lemma ballAttenuatedPotential_def (R η : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) :
    ballAttenuatedPotential R η f₀ f₁ =
      attenuatedDomainPotential (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) η
        (ballNorthPole n R) f₀ f₁ := rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.ballAttenuatedPotential`. -/
theorem ballAttenuatedPotential_apply (R η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ballAttenuatedPotential R η f₀ f₁ x =
      attenuatedDomainPotential (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) η
        (ballNorthPole n R) f₀ f₁ x := rfl

/-- For nonpositive radius $R \le 0$, `ballAttenuatedPotential` vanishes identically since
$B(0, R) = \emptyset$. -/
theorem ballAttenuatedPotential_of_nonpos {R : ℝ} (hR : R ≤ 0) (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ballAttenuatedPotential R η f₀ f₁ x = 0 := by
  rw [ballAttenuatedPotential_apply, Metric.ball_eq_empty.mpr hR, attenuatedDomainPotential_empty]

/-- At radius $R = 0$, `PaperLib.MeasureTheory.ballAttenuatedPotential` vanishes identically. -/
@[simp, grind =] theorem ballAttenuatedPotential_zero_radius (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ballAttenuatedPotential 0 η f₀ f₁ x = 0 :=
  ballAttenuatedPotential_of_nonpos le_rfl η f₀ f₁ x

end BallDefinitions

section BallChordGaugeAndDeg0

open InnerProductSpace

variable {n : ℕ}

private lemma norm_sq_orth_add_smul {v y : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hy : y ∈ orthogonalHyperplane v) (s : ℝ) :
    ‖y + s • v‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
  have hy0 : ⟪y, v⟫_ℝ = 0 := (mem_orthogonalHyperplane_iff v y).mp hy
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs,
    real_inner_smul_right, hy0]
  ring

private lemma add_smul_mem_sphere_of_orth {R : ℝ} (hR : 0 ≤ R)
    {v y : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hy : y ∈ orthogonalHyperplane v)
    {s : ℝ} (hs : s ^ 2 = R ^ 2 - ‖y‖ ^ 2) :
    y + s • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖y + s • v‖ ^ 2 = R ^ 2 := by
    rw [norm_sq_orth_add_smul hv hy s, hs, add_sub_cancel]
  nlinarith [norm_nonneg (y + s • v)]

/-- Arclength shift identity between `attenuatedChordIntegral` from $y - L v$ over horizon $2 L$
and `ballChordIntegral` on $[-L, L]$, where $L = \sqrt{R^2 - \|y\|^2}$. -/
theorem attenuatedChordIntegral_sub_sqrt_eq_exp_mul_ballChordIntegral (R η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (v y : EuclideanSpace ℝ (Fin n)) :
    attenuatedChordIntegral η f₀ f₁ (y - Real.sqrt (R ^ 2 - ‖y‖ ^ 2) • v) v
        (2 * Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) =
      Complex.exp (Complex.I * η * Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) *
        ballChordIntegral R η f₀ f₁ v y := by
  set L := Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
  rw [attenuatedChordIntegral_apply, ballChordIntegral_apply]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun s ↦ Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v)) L
    (a := 0) (b := 2 * L)
  have hb1 : (0 : ℝ) - L = -L := zero_sub L
  have hb2 : 2 * L - L = L := by ring
  rw [hb1, hb2] at hshift
  rw [← hshift, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hpt : y - L • v + r • v = y + (r - L) • v := by rw [sub_smul]; abel
  have hexp : Complex.exp (Complex.I * η * (r : ℂ)) =
      Complex.exp (Complex.I * η * L) * Complex.exp (Complex.I * η * ((r - L : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpt, hexp]; ring

/-- Potential gauge vanishing of `ballChordIntegral`: if $f_0, f_1, p$ are continuous on
$\overline{B(0, R)}$, $dp = f_1$ on $B(0, R)$, $p|_{S(0, R)} = 0$, and $f_0 = i \eta p$ on
$\overline{B(0, R)}$, then $\mathcal{B}_{R, \eta}(f_0, f_1)(v, y) = 0$ for every unit vector $v$
and every $y \in H_v$ with $\|y\| < R$. -/
theorem ballChordIntegral_eq_zero_of_potential {R η : ℝ}
    {f₀ p : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hp_cont : ContinuousOn p (Metric.closedBall 0 R))
    (hp_fd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, HasFDerivAt p (f₁ z) z)
    (hp_sph : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, p z = 0)
    (hf₀_eq : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      f₀ z = Complex.I * η * p z)
    {v y : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hy_orth : y ∈ orthogonalHyperplane v)
    (hy_lt : ‖y‖ < R) :
    ballChordIntegral R η f₀ f₁ v y = 0 := by
  have hR_pos : 0 < R := (norm_nonneg y).trans_lt hy_lt
  have hdiff_pos : 0 < R ^ 2 - ‖y‖ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hy_lt (norm_nonneg y) two_ne_zero)
  set L := Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
  have hL_sq : L ^ 2 = R ^ 2 - ‖y‖ ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
    closure_ball 0 hR_pos.ne'
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.sphere 0 R :=
    frontier_ball 0 hR_pos.ne'
  have hx₁_fr : y - L • v ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    rw [hfr, sub_eq_add_neg, ← neg_smul]
    exact add_smul_mem_sphere_of_orth hR_pos.le hv hy_orth (by rw [neg_sq, hL_sq])
  have hx₂_fr : y - L • v + (2 * L) • v ∈
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    have heq : y - L • v + (2 * L) • v = y + L • v := by module
    rw [hfr, heq]
    exact add_smul_mem_sphere_of_orth hR_pos.le hv hy_orth hL_sq
  have hint : ∀ r ∈ Set.Ioo 0 (2 * L), y - L • v + r • v ∈ Metric.ball 0 R := fun r hr ↦ by
    rw [mem_ball_zero_iff]
    have heq : y - L • v + r • v = y + (r - L) • v := by rw [sub_smul]; abel
    have hsq : ‖y - L • v + r • v‖ ^ 2 < R ^ 2 := by
      rw [heq, norm_sq_orth_add_smul hv hy_orth (r - L)]
      have hrL : (r - L) ^ 2 < L ^ 2 := by nlinarith [hr.1, hr.2]
      linarith
    nlinarith [norm_nonneg (y - L • v + r • v)]
  have hchord0 := attenuatedChordIntegral_eq_zero_of_potential (hcl.symm ▸ hf₀) (hcl.symm ▸ hf₁)
    (hcl.symm ▸ hp_cont) hp_fd (hfr.symm ▸ hp_sph) (hcl.symm ▸ hf₀_eq) hx₁_fr (by positivity)
    hint hx₂_fr
  rw [attenuatedChordIntegral_sub_sqrt_eq_exp_mul_ballChordIntegral] at hchord0
  exact (mul_eq_zero.mp hchord0).resolve_left (Complex.exp_ne_zero _)

/-- Equivalence from vanishing `ballChordIntegral` on $H_v \cap B(0, R)$ to vanishing
`attenuatedChordIntegral` along every boundary-to-boundary chord of $B(0, R)$. -/
theorem attenuatedChordIntegral_eq_zero_of_ballChordIntegral_eq_zero {R η : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (Metric.ball 0 R)) (hv : ‖v‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) (hint : ∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ Metric.ball 0 R)
    (hxτ : x + τ • v ∈ frontier (Metric.ball 0 R)) :
    attenuatedChordIntegral η f₀ f₁ x v τ = 0 := by
  have hmid : x + (τ / 2) • v ∈ Metric.ball 0 R := hint (τ / 2) ⟨half_pos hτ, half_lt_self hτ⟩
  have hR_pos : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp hmid)
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.sphere 0 R :=
    frontier_ball 0 hR_pos.ne'
  have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp (hfr ▸ hx)
  have hxτ_norm : ‖x + τ • v‖ = R := mem_sphere_zero_iff_norm.mp (hfr ▸ hxτ)
  let c := ⟪x, v⟫_ℝ
  let y := x - c • v
  have hy_orth : y ∈ orthogonalHyperplane v := sub_inner_smul_mem_orthogonalHyperplane v hv x
  have hx_eq : x = y + c • v := by dsimp only [y]; rw [sub_add_cancel]
  have hxτ_eq : x + τ • v = y + (c + τ) • v := by rw [hx_eq, add_assoc, ← add_smul]
  have hsq1 : R ^ 2 = ‖y‖ ^ 2 + c ^ 2 := by
    rw [← hx_norm, hx_eq, norm_sq_orth_add_smul hv hy_orth c]
  have hsq2 : R ^ 2 = ‖y‖ ^ 2 + (c + τ) ^ 2 := by
    rw [← hxτ_norm, hxτ_eq, norm_sq_orth_add_smul hv hy_orth (c + τ)]
  have hc_eq : c = -τ / 2 := by
    have hmul : τ * (2 * c + τ) = 0 := by linear_combination hsq2.symm - hsq1.symm
    have h2c : 2 * c + τ = 0 := (mul_eq_zero.mp hmul).resolve_left hτ.ne'
    linarith
  have hy_lt : ‖y‖ < R := by
    have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero (by linarith)
    nlinarith [norm_nonneg y, hsq1, hc_sq_pos]
  have hL_eq : Real.sqrt (R ^ 2 - ‖y‖ ^ 2) = τ / 2 := by
    have hsub_sq : R ^ 2 - ‖y‖ ^ 2 = (τ / 2) ^ 2 := by rw [hsq1, hc_eq]; ring
    rw [hsub_sq, Real.sqrt_sq (half_pos hτ).le]
  have hx_sub : y - Real.sqrt (R ^ 2 - ‖y‖ ^ 2) • v = x := by
    rw [hL_eq]; dsimp only [y]; rw [hc_eq]; module
  have h2L : 2 * Real.sqrt (R ^ 2 - ‖y‖ ^ 2) = τ := by rw [hL_eq]; ring
  rw [← hx_sub, ← h2L, attenuatedChordIntegral_sub_sqrt_eq_exp_mul_ballChordIntegral,
    hB v hv y hy_orth hy_lt, mul_zero]

/-- At the degenerate radius $R = 0$, `ballChordIntegral` vanishes identically for all $v, y$. -/
@[simp, grind =] theorem ballChordIntegral_zero_radius (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (v y : EuclideanSpace ℝ (Fin n)) :
    ballChordIntegral 0 η f₀ f₁ v y = 0 := by
  rw [ballChordIntegral_apply,
    Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg ‖y‖] : (0 : ℝ) ^ 2 - ‖y‖ ^ 2 ≤ 0)]
  simp

/-- Sharpness witness for $R > 0$ at the degenerate radius $R = 0$: the constant function
$f_0 \equiv 1$ is continuous on $\overline{B(0, 0)} = \{0\}$ and satisfies
$\mathcal{B}_{0, \eta}(f_0, 0) \equiv 0$, yet $f_0(0) = 1 \neq 0$. -/
theorem exists_continuousOn_closedBall_zero_ballChordIntegral_eq_zero (η : ℝ) :
    ∃ f₀ : EuclideanSpace ℝ (Fin n) → ℂ,
      ContinuousOn f₀ (Metric.closedBall 0 0) ∧
      (∀ v y, ballChordIntegral 0 η f₀ 0 v y = 0) ∧
      f₀ 0 ≠ 0 :=
  ⟨fun _ ↦ 1, continuousOn_const, fun v y ↦ ballChordIntegral_zero_radius η _ 0 v y, one_ne_zero⟩

/-- Closed-ball degree-$0$ complex-attenuated recovery ($n \ge 2$, $R > 0$): if $f_0$ is continuous
on $\overline{B(0, R)}$ and $\mathcal{B}_{R, \eta}(f_0, 0)(v, y) = 0$ for every unit vector $v$ and
every $y \in H_v$ with $\|y\| < R$, then $f_0(x) = 0$ for every $x \in \overline{B(0, R)}$. -/
theorem eq_zero_on_closedBall_of_ballChordIntegral_zero_eq_zero (hn : 2 ≤ n) {R η : ℝ}
    (hR : 0 < R) {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ 0 v y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 R) :
    f₀ x = 0 := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
    closure_ball 0 hR.ne'
  exact eq_zero_on_closure_of_attenuatedChordIntegral_zero_eq_zero hn Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball 0 R) (hcl.symm ▸ hf₀)
    (fun _ hy _ hv _ hτ hint hyτ ↦
      attenuatedChordIntegral_eq_zero_of_ballChordIntegral_eq_zero hB hy hv hτ hint hyτ)
    (hcl.symm ▸ hx)

end BallChordGaugeAndDeg0

section BallPotentialAndSinjectivity

variable {n : ℕ}

/-- For $n \ge 1$ and $R \ge 0$, the canonical north pole lies on the sphere $S(0, R)$. -/
theorem ballNorthPole_mem_sphere (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ballNorthPole n R ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
  rw [mem_sphere_zero_iff_norm, norm_ballNorthPole_of_nonneg hn hR]

private lemma ballNorthPole_mem_closure_ball (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ballNorthPole n R ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  rw [closure_ball 0 hR.ne']
  exact Metric.sphere_subset_closedBall (ballNorthPole_mem_sphere hn hR.le)

/-- For $n \ge 1$ and $R \ge 0$, if $f_0, f_1$ are continuous on $\overline{B(0, R)}$, then
`ballAttenuatedPotential R η f₀ f₁` is continuous on $\overline{B(0, R)}$. -/
theorem continuousOn_ballAttenuatedPotential (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R)) :
    ContinuousOn (ballAttenuatedPotential R η f₀ f₁) (Metric.closedBall 0 R) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [Metric.closedBall_zero]; exact continuousOn_singleton _ _
  · have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
      closure_ball 0 hR_pos.ne'
    rw [ballAttenuatedPotential_def, ← hcl]
    exact continuousOn_attenuatedDomainPotential Metric.isBounded_ball (convex_ball 0 R) η
      (ballNorthPole_mem_closure_ball hn hR_pos) (hcl.symm ▸ hf₀) (hcl.symm ▸ hf₁)

/-- Potential uniqueness on $\overline{B(0, R)}$ ($n \ge 1$, $R \ge 0$): any two continuous maps
$p_1, p_2$ on $\overline{B(0, R)}$ agreeing on $S(0, R)$ with $dp_1 = dp_2 = f_1$ on $B(0, R)$
coincide on $\overline{B(0, R)}$. -/
theorem eq_on_closedBall_of_hasFDerivAt_of_eq_on_sphere (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hp₁_cont : ContinuousOn p₁ (Metric.closedBall 0 R))
    (hp₂_cont : ContinuousOn p₂ (Metric.closedBall 0 R))
    (hp₁_fd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, HasFDerivAt p₁ (f₁ z) z)
    (hp₂_fd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, HasFDerivAt p₂ (f₁ z) z)
    (hsph : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, p₁ z = p₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 R) :
    p₁ x = p₂ x := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [Metric.closedBall_zero, Set.mem_singleton_iff] at hx
    subst hx; exact hsph 0 (by simp)
  · have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
      closure_ball 0 hR_pos.ne'
    have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.sphere 0 R :=
      frontier_ball 0 hR_pos.ne'
    exact eq_on_closure_of_hasFDerivAt_of_eq_on_frontier hn Metric.isOpen_ball
      Metric.isBounded_ball (convex_ball 0 R) (hcl.symm ▸ hp₁_cont) (hcl.symm ▸ hp₂_cont)
      hp₁_fd hp₂_fd (hfr.symm ▸ hsph) (hcl.symm ▸ hx)

/-- Segment line-integral difference formula for `ballAttenuatedPotential` on $\overline{B(0, R)}$
($n \ge 2$, $R \ge 0$). -/
theorem ballAttenuatedPotential_sub_eq_segment_integral (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R) (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.closedBall 0 R)
    (hb : b ∈ Metric.closedBall 0 R) :
    ballAttenuatedPotential R η f₀ f₁ b - ballAttenuatedPotential R η f₀ f₁ a =
      ∫ t in (0 : ℝ)..1, f₁ (a + t • (b - a)) (b - a) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [Metric.closedBall_zero, Set.mem_singleton_iff] at ha hb
    subst ha; subst hb; simp
  · have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
      closure_ball 0 hR_pos.ne'
    rw [ballAttenuatedPotential_apply, ballAttenuatedPotential_apply]
    exact attenuatedDomainPotential_sub_eq_segment_integral hn Metric.isOpen_ball
      Metric.isBounded_ball (convex_ball 0 R) η (ballNorthPole_mem_closure_ball (by omega) hR_pos)
      (hcl.symm ▸ hf₀) (hcl.symm ▸ hf₁)
      (fun _ hy _ hv _ hτ hint hyτ ↦
        attenuatedChordIntegral_eq_zero_of_ballChordIntegral_eq_zero hB hy hv hτ hint hyτ)
      (hcl.symm ▸ ha) (hcl.symm ▸ hb)

/-- Fréchet differentiability of `ballAttenuatedPotential` within $\overline{B(0, R)}$
($n \ge 2$, $R \ge 0$). -/
theorem hasFDerivWithinAt_ballAttenuatedPotential (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R) (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 R) :
    HasFDerivWithinAt (ballAttenuatedPotential R η f₀ f₁) (f₁ x) (Metric.closedBall 0 R) x := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [Metric.closedBall_zero] at hx ⊢
    rw [Set.mem_singleton_iff] at hx; subst hx
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro _ _
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_
    rw [Set.mem_singleton_iff.mp hy]; simp
  · have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
      closure_ball 0 hR_pos.ne'
    rw [ballAttenuatedPotential_def, ← hcl]
    exact hasFDerivWithinAt_attenuatedDomainPotential hn Metric.isOpen_ball Metric.isBounded_ball
      (convex_ball 0 R) η (ballNorthPole_mem_closure_ball (by omega) hR_pos)
      (hcl.symm ▸ hf₀) (hcl.symm ▸ hf₁)
      (fun _ hy _ hv _ hτ hint hyτ ↦
        attenuatedChordIntegral_eq_zero_of_ballChordIntegral_eq_zero hB hy hv hτ hint hyτ)
      (hcl.symm ▸ hx)

/-- Interior Fréchet differentiability of `ballAttenuatedPotential` on $B(0, R)$ ($n \ge 2$). -/
theorem hasFDerivAt_ballAttenuatedPotential (hn : 2 ≤ n) {R : ℝ} (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R) :
    HasFDerivAt (ballAttenuatedPotential R η f₀ f₁) (f₁ x) x := by
  have hR_pos : 0 < R := (norm_nonneg x).trans_lt (mem_ball_zero_iff.mp hx)
  exact (hasFDerivWithinAt_ballAttenuatedPotential hn hR_pos.le η hf₀ hf₁ hB
    (Metric.ball_subset_closedBall hx)).hasFDerivAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall)

/-- Sphere vanishing of `ballAttenuatedPotential` on $S(0, R)$ ($n \ge 2$, $R \ge 0$). -/
theorem ballAttenuatedPotential_eq_zero_of_mem_sphere (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R) (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 R) :
    ballAttenuatedPotential R η f₀ f₁ x = 0 := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · exact ballAttenuatedPotential_zero_radius η f₀ f₁ x
  · have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
      closure_ball 0 hR_pos.ne'
    have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.sphere 0 R :=
      frontier_ball 0 hR_pos.ne'
    have hnp : ballNorthPole n R ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
      rw [hfr]; exact ballNorthPole_mem_sphere (by omega) hR_pos.le
    rw [ballAttenuatedPotential_apply]
    exact attenuatedDomainPotential_eq_zero_of_mem_frontier hn Metric.isOpen_ball
      Metric.isBounded_ball (convex_ball 0 R) η hnp (hcl.symm ▸ hf₀) (hcl.symm ▸ hf₁)
      (fun _ hy _ hv _ hτ hint hyτ ↦
        attenuatedChordIntegral_eq_zero_of_ballChordIntegral_eq_zero hB hy hv hτ hint hyτ)
      (hfr.symm ▸ hx)

/-- Zeroth-order relation $f_0(x) = i \eta \, p_{R, \eta}^{\mathrm{ball}}(f_0, f_1)(x)$ on
$\overline{B(0, R)}$ ($n \ge 2$, $R > 0$). -/
theorem eq_I_mul_ballAttenuatedPotential_of_ballChordIntegral_eq_zero (hn : 2 ≤ n) {R η : ℝ}
    (hR : 0 < R) {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 R) :
    f₀ x = Complex.I * η * ballAttenuatedPotential R η f₀ f₁ x := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.closedBall 0 R :=
    closure_ball 0 hR.ne'
  rw [ballAttenuatedPotential_apply]
  exact eq_I_mul_attenuatedDomainPotential_of_chord_eq_zero hn Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball 0 R) (ballNorthPole n R) (hcl.symm ▸ hf₀) (hcl.symm ▸ hf₁)
    (fun _ hy _ hv _ hτ hint hyτ ↦
      attenuatedChordIntegral_eq_zero_of_ballChordIntegral_eq_zero hB hy hv hτ hint hyτ)
    (hcl.symm ▸ hx)

/-- Uniqueness characterization of `ballAttenuatedPotential` on $\overline{B(0, R)}$ ($n \ge 2$,
$R \ge 0$): any continuous map $q$ on $\overline{B(0, R)}$ satisfying $dq = f_1$ on $B(0, R)$ and
$q|_{S(0, R)} = 0$ equals `ballAttenuatedPotential R η f₀ f₁` on $\overline{B(0, R)}$. -/
theorem eq_ballAttenuatedPotential_of_hasFDerivAt_of_eq_zero_on_sphere (hn : 2 ≤ n) {R : ℝ}
    (hR : 0 ≤ R) (η : ℝ) {f₀ q : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hB : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0)
    (hq_cont : ContinuousOn q (Metric.closedBall 0 R))
    (hq_fd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, HasFDerivAt q (f₁ z) z)
    (hq_sph : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, q z = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 R) :
    q x = ballAttenuatedPotential R η f₀ f₁ x :=
  eq_on_closedBall_of_hasFDerivAt_of_eq_on_sphere (by omega) hR hq_cont
    (continuousOn_ballAttenuatedPotential (by omega) hR η hf₀ hf₁) hq_fd
    (fun _ hz ↦ hasFDerivAt_ballAttenuatedPotential hn η hf₀ hf₁ hB hz)
    (fun z hz ↦ (hq_sph z hz).trans
      (ballAttenuatedPotential_eq_zero_of_mem_sphere hn hR η hf₀ hf₁ hB hz).symm)
    hx

/-- Necessary and sufficient potential characterization of vanishing `ballChordIntegral` on
$\overline{B(0, R)}$ ($n \ge 2$, $R > 0$). -/
theorem ballChordIntegral_eq_zero_iff_exists_potential (hn : 2 ≤ n) {R η : ℝ} (hR : 0 < R)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (Metric.closedBall 0 R))
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R)) :
    (∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < R →
      ballChordIntegral R η f₀ f₁ v y = 0) ↔
    ∃ q : EuclideanSpace ℝ (Fin n) → ℂ,
      ContinuousOn q (Metric.closedBall 0 R) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        HasFDerivWithinAt q (f₁ z) (Metric.closedBall 0 R) z) ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, HasFDerivAt q (f₁ z) z) ∧
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, q z = 0) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        f₀ z = Complex.I * η * q z) := by
  refine ⟨fun hB ↦ ⟨ballAttenuatedPotential R η f₀ f₁,
    continuousOn_ballAttenuatedPotential (by omega) hR.le η hf₀ hf₁,
    fun _ hz ↦ hasFDerivWithinAt_ballAttenuatedPotential hn hR.le η hf₀ hf₁ hB hz,
    fun _ hz ↦ hasFDerivAt_ballAttenuatedPotential hn η hf₀ hf₁ hB hz,
    fun _ hz ↦ ballAttenuatedPotential_eq_zero_of_mem_sphere hn hR.le η hf₀ hf₁ hB hz,
    fun _ hz ↦ eq_I_mul_ballAttenuatedPotential_of_ballChordIntegral_eq_zero hn hR hf₀ hf₁ hB hz⟩,
    ?_⟩
  rintro ⟨q, hq_cont, _, hq_fd, hq_sph, hf₀_eq⟩ v hv y hy_orth hy_lt
  exact ballChordIntegral_eq_zero_of_potential hf₀ hf₁ hq_cont hq_fd hq_sph hf₀_eq hv hy_orth hy_lt

-- Non-degenerate sanity witness on ℝ² (R = 1, η = 1) using the radial potential 1 - ‖x‖².
example :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℂ)
      (f₁ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)),
      ContinuousOn f₀ (Metric.closedBall 0 1) ∧
      ContinuousOn f₁ (Metric.closedBall 0 1) ∧
      (∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v, ‖y‖ < 1 →
        ballChordIntegral 1 1 f₀ f₁ v y = 0) ∧
      f₀ 0 ≠ 0 := by
  let q : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ((1 - ‖x‖ ^ 2 : ℝ) : ℂ)
  let f₁ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    fun x ↦ Complex.ofRealCLM.comp (-(2 • innerSL ℝ x))
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.I * (1 : ℝ) * q x
  have hq_cont : Continuous q := by fun_prop
  have hf₀_cont : Continuous f₀ := by fun_prop
  have hf₁_cont : Continuous f₁ := by
    change Continuous ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℝ ℂ
      Complex.ofRealCLM) ∘ fun x ↦ -(2 • innerSL ℝ x))
    fun_prop
  have hq_fd : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt q (f₁ z) z := fun z ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hc) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hdiff : q (z + h) - q z - f₁ z h = -(((‖h‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [q, f₁]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, innerSL_apply_apply,
        Complex.ofRealCLM_apply]
      rw [norm_add_sq_real]
      push_cast
      ring
    rw [hdiff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  refine ⟨f₀, f₁, hf₀_cont.continuousOn, hf₁_cont.continuousOn, ?_, ?_⟩
  · refine (ballChordIntegral_eq_zero_iff_exists_potential le_rfl zero_lt_one
      hf₀_cont.continuousOn hf₁_cont.continuousOn).mpr
      ⟨q, hq_cont.continuousOn, fun z _ ↦ (hq_fd z).hasFDerivWithinAt, fun z _ ↦ hq_fd z,
        fun z hz ↦ ?_, fun _ _ ↦ rfl⟩
    simp only [q, mem_sphere_zero_iff_norm.mp hz, one_pow, sub_self, Complex.ofReal_zero]
  · simp [f₀, q]

end BallPotentialAndSinjectivity

end PaperLib.MeasureTheory
