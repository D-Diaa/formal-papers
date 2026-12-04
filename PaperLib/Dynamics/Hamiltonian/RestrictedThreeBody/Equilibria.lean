module

public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.OblateCircular

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Collinear and Triangular Lagrange Equilibria of the Oblate CR3BP

Existence, uniqueness, ordering, primary-distance bounds, equilateral characterization, and planar
exhaustiveness for the equilibrium points of the two-oblate-primary $J_2$-perturbed Circular
Restricted Three-Body Problem:

1. **Collinear equilibria $L_1, L_2, L_3$** (`PaperLib.Dynamics.IsEquilibrium`,
   `PaperLib.Dynamics.collinearForce`, `PaperLib.Dynamics.collinearL1`,
   `PaperLib.Dynamics.collinearL2`, `PaperLib.Dynamics.collinearL3`):
   characterization $\nabla \Omega(\mathbf{r}) = \mathbf{0}$ on $\mathcal{D}_\mu$, strict
   monotonicity and existence-uniqueness of collinear roots on $(-\infty, \mu - 1)$,
   $(\mu - 1, \mu)$, and $(\mu, +\infty)$, and strict ordering
   $x_{L_2} < \mu - 1 < x_{L_1} < \mu < x_{L_3}$.
2. **Triangular equilibria $L_4, L_5$ and unperturbed exhaustiveness**
   (`PaperLib.Dynamics.triangularRadialFn`, `PaperLib.Dynamics.triangularRadius₁`,
   `PaperLib.Dynamics.triangularRadius₂`, `PaperLib.Dynamics.triangularL4`,
   `PaperLib.Dynamics.triangularL5`, `PaperLib.Dynamics.eq_zero_of_isEquilibrium_unperturbed`):
   unique positive radii $0 < r_i \le 1$ solving $g_i(r_i) = n^2$, sum-of-cubes lower bound
   $r_1^3 + r_2^3 \ge \frac{2 + \frac{3}{2}(A_1 + A_2)}{1 + \frac{3}{2}(A_1 + A_2)} > 1$,
   triangle-inequality slack $r_1 + r_2 > 1$, unique symmetric equilibria $L_4 \in \{y > 0, z = 0\}$
   and $L_5 \in \{y < 0, z = 0\}$, equilateral iff $A_1 = A_2 = 0$, and $z = 0$ exhaustiveness
   for $A_1 = A_2 = 0$.

## Main definitions

- `PaperLib.Dynamics.IsEquilibrium`, `PaperLib.Dynamics.collinearForce`,
  `PaperLib.Dynamics.collinearL1`, `PaperLib.Dynamics.collinearL2`,
  `PaperLib.Dynamics.collinearL3`.
- `PaperLib.Dynamics.triangularRadialFn`, `PaperLib.Dynamics.triangularRadius₁`,
  `PaperLib.Dynamics.triangularRadius₂`, `PaperLib.Dynamics.triangularX`,
  `PaperLib.Dynamics.triangularY`, `PaperLib.Dynamics.triangularL4`,
  `PaperLib.Dynamics.triangularL5`.

## Main results

- `PaperLib.Dynamics.isEquilibrium_iff_effPotentialGrad_eq_zero`,
  `PaperLib.Dynamics.isEquilibrium_collinear_iff`, `PaperLib.Dynamics.hasDerivAt_collinearForce`,
  `PaperLib.Dynamics.existsUnique_collinear_equilibria`,
  `PaperLib.Dynamics.collinearL2_lt_primaryTwo`, `PaperLib.Dynamics.primaryTwo_lt_collinearL1`,
  `PaperLib.Dynamics.collinearL1_lt_primaryOne`, `PaperLib.Dynamics.primaryOne_lt_collinearL3`.
- `PaperLib.Dynamics.existsUnique_triangularRadius`,
  `PaperLib.Dynamics.triangularRadius₁_eq_one_iff`,
  `PaperLib.Dynamics.triangularRadius₂_eq_one_iff`,
  `PaperLib.Dynamics.triangularRadius_cube_sum_ge`, `PaperLib.Dynamics.one_lt_triangularRadius_add`,
  `PaperLib.Dynamics.existsUnique_triangular_equilibria`,
  `PaperLib.Dynamics.triangularL4_eq_equilateral_iff`,
  `PaperLib.Dynamics.eq_zero_of_isEquilibrium_unperturbed`.

## References

- K. R. Meyer and D. C. Offin, *Introduction to Hamiltonian Dynamical Systems and the N-Body
  Problem*, 3rd ed., Applied Mathematical Sciences 90, Springer, Cham, 2017.
  DOI: `10.1007/978-3-319-53691-0`, ISBN: `978-3-319-53690-3`.
- C. L. Siegel and J. K. Moser, *Lectures on Celestial Mechanics*, Die Grundlehren der
  mathematischen Wissenschaften 187, Springer-Verlag, Berlin, 1971.
  DOI: `10.1007/978-3-642-87284-6`, ISBN: `978-3-540-58656-2`.
- R. K. Sharma and P. V. Subba Rao, *Collinear equilibria and their characteristic exponents in the
  restricted three-body problem when the primaries are oblate spheroids*, Celestial Mechanics,
  1975. DOI: `10.1007/bf01230211`.
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology

private lemma forall_fin_three_eq (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

/-! ### 1. Equilibrium positions and collinear Lagrange points $L_1, L_2, L_3$ -/

section CollinearEquilibria

/-- An equilibrium position $\mathbf{r} \in \mathcal{D}_\mu$ of the $J_2$-perturbed CR3BP,
defined by $X(\mathbf{r}, \mathbf{0}) = \mathbf{0}$. -/
@[expose] def IsEquilibrium (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Prop :=
  r ∈ collisionFreeDomain μ ∧ cr3bpField μ A₁ A₂ (r, 0) = 0

lemma isEquilibrium_def (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    IsEquilibrium μ A₁ A₂ r = (r ∈ collisionFreeDomain μ ∧ cr3bpField μ A₁ A₂ (r, 0) = 0) :=
  rfl

/-- Equivalence between `IsEquilibrium μ A₁ A₂ r` and vanishing effective gradient
$\nabla \Omega(\mathbf{r}) = \mathbf{0}$ on $\mathcal{D}_\mu$. -/
@[grind =]
theorem isEquilibrium_iff_effPotentialGrad_eq_zero {μ A₁ A₂ : ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} :
    IsEquilibrium μ A₁ A₂ r ↔ r ∈ collisionFreeDomain μ ∧ effPotentialGrad μ A₁ A₂ r = 0 := by
  rw [isEquilibrium_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    refine PiLp.ext ((forall_fin_three_eq _).mpr ⟨?_, ?_, ?_⟩)
    · simpa [cr3bpField_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h2
    · simpa [cr3bpField_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h2
    · simpa [cr3bpField_def, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h2
  · intro h
    refine Prod.ext rfl (PiLp.ext ((forall_fin_three_eq _).mpr ⟨?_, ?_, ?_⟩)) <;>
      simp [cr3bpField_def, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h]

/-- Collinear equilibrium force function $F(x) = \partial_x \Omega(x, 0, 0)$ along the synodic
axis $y = z = 0$. -/
@[expose] noncomputable def collinearForce (μ A₁ A₂ x : ℝ) : ℝ :=
  oblateMeanMotion A₁ A₂ ^ 2 * x -
    (1 - μ) * (x - μ) * (1 / |x - μ| ^ 3 + 3 * A₁ / (2 * |x - μ| ^ 5)) -
    μ * (x - μ + 1) * (1 / |x - μ + 1| ^ 3 + 3 * A₂ / (2 * |x - μ + 1| ^ 5))

lemma collinearForce_def (μ A₁ A₂ x : ℝ) :
    collinearForce μ A₁ A₂ x =
      oblateMeanMotion A₁ A₂ ^ 2 * x -
        (1 - μ) * (x - μ) * (1 / |x - μ| ^ 3 + 3 * A₁ / (2 * |x - μ| ^ 5)) -
        μ * (x - μ + 1) * (1 / |x - μ + 1| ^ 3 + 3 * A₂ / (2 * |x - μ + 1| ^ 5)) := rfl

private lemma norm_collinear_sub_primary (x c : ℝ) :
    ‖WithLp.toLp 2 ![x, 0, 0] - WithLp.toLp 2 ![c, 0, 0]‖ = |x - c| := by
  have hsq : ‖WithLp.toLp 2 ![x, 0, 0] - WithLp.toLp 2 ![c, 0, 0]‖ ^ 2 = |x - c| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (abs_nonneg _)]

private lemma mem_collisionFreeDomain_collinear_iff (μ x : ℝ) :
    WithLp.toLp 2 ![x, 0, 0] ∈ collisionFreeDomain μ ↔ x ≠ μ ∧ x ≠ μ - 1 := by
  rw [mem_collisionFreeDomain_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hx ↦ h1 ?_, fun hx ↦ h2 ?_⟩ <;>
      · ext i; fin_cases i <;> simp [primaryOne_def, primaryTwo_def, hx]
  · rintro ⟨h1, h2⟩
    refine ⟨fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simpa [primaryOne_zero] using h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simpa [primaryTwo_zero] using h0

/-- A collinear point $(x, 0, 0)^\top$ is an equilibrium iff $x \notin \{\mu - 1, \mu\}$ and
$F(x) = 0$. -/
theorem isEquilibrium_collinear_iff {μ A₁ A₂ x : ℝ} :
    IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, 0, 0]) ↔
      (x ≠ μ ∧ x ≠ μ - 1) ∧ collinearForce μ A₁ A₂ x = 0 := by
  rw [isEquilibrium_iff_effPotentialGrad_eq_zero, mem_collisionFreeDomain_collinear_iff]
  refine and_congr_right fun _ ↦ ?_
  have hr1 : ‖WithLp.toLp 2 ![x, 0, 0] - primaryOne μ‖ = |x - μ| := by
    simpa [primaryOne_def] using norm_collinear_sub_primary x μ
  have hr2 : ‖WithLp.toLp 2 ![x, 0, 0] - primaryTwo μ‖ = |x - μ + 1| := by
    rw [primaryTwo_def, norm_collinear_sub_primary]
    congr 1; ring
  have hc1 : radialForceCoeff A₁ (primaryOne μ) (WithLp.toLp 2 ![x, 0, 0]) =
      1 / |x - μ| ^ 3 + 3 * A₁ / (2 * |x - μ| ^ 5) := by
    rw [radialForceCoeff_def, hr1]
    change 1 / |x - μ| ^ 3 + 3 * A₁ / (2 * |x - μ| ^ 5) * (1 - 5 * 0 ^ 2 / |x - μ| ^ 2) = _
    simp
  have hc2 : radialForceCoeff A₂ (primaryTwo μ) (WithLp.toLp 2 ![x, 0, 0]) =
      1 / |x - μ + 1| ^ 3 + 3 * A₂ / (2 * |x - μ + 1| ^ 5) := by
    rw [radialForceCoeff_def, hr2]
    change 1 / |x - μ + 1| ^ 3 +
      3 * A₂ / (2 * |x - μ + 1| ^ 5) * (1 - 5 * 0 ^ 2 / |x - μ + 1| ^ 2) = _
    simp
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [effPotentialGrad_zero] at h0
    simpa [collinearForce_def, hc1, hc2] using h0
  · intro h
    refine PiLp.ext ((forall_fin_three_eq _).mpr ⟨?_, ?_, ?_⟩)
    · rw [effPotentialGrad_zero]
      simpa [collinearForce_def, hc1, hc2] using h
    · simp [effPotentialGrad_one]
    · simp [effPotentialGrad_two, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma hasDerivAt_singleCollinearForce {A c x : ℝ} (hx : x ≠ c) :
    HasDerivAt (fun y ↦ (y - c) * (1 / |y - c| ^ 3 + 3 * A / (2 * |y - c| ^ 5)))
      (-(2 / |x - c| ^ 3 + 6 * A / |x - c| ^ 5)) x := by
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : ∀ᶠ y in 𝓝 x, (y - c) * (1 / |y - c| ^ 3 + 3 * A / (2 * |y - c| ^ 5)) =
        -((c - y) ^ (-2 : ℤ) + (3 * A / 2) * (c - y) ^ (-4 : ℤ)) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      have hcy : 0 < c - y := sub_pos.mpr hy
      rw [abs_of_neg (sub_neg.mpr hy), neg_sub]
      simp only [zpow_neg, zpow_ofNat]
      field_simp [hcy.ne']
      ring
    have hcy : c - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hd1 : HasDerivAt (fun y ↦ c - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub c
    have hp2 := (hasDerivAt_zpow (-2) (c - x) (Or.inl hcy)).comp x hd1
    have hp4 := (hasDerivAt_zpow (-4) (c - x) (Or.inl hcy)).comp x hd1
    have hcomb := (hp2.add (hp4.const_mul (3 * A / 2))).neg
    refine hcomb.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    norm_num [Int.cast_neg, Int.cast_ofNat]
    field_simp [hcy]
    ring
  · have hev : ∀ᶠ y in 𝓝 x, (y - c) * (1 / |y - c| ^ 3 + 3 * A / (2 * |y - c| ^ 5)) =
        (y - c) ^ (-2 : ℤ) + (3 * A / 2) * (y - c) ^ (-4 : ℤ) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      have hyc : 0 < y - c := sub_pos.mpr hy
      rw [abs_of_pos hyc]
      simp only [zpow_neg, zpow_ofNat]
      field_simp [hyc.ne']
    have hd1 : HasDerivAt (fun y ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hp2 := (hasDerivAt_zpow (-2) (x - c) (Or.inl hsub)).comp x hd1
    have hp4 := (hasDerivAt_zpow (-4) (x - c) (Or.inl hsub)).comp x hd1
    have hcomb := hp2.add (hp4.const_mul (3 * A / 2))
    refine hcomb.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [abs_of_pos (sub_pos.mpr hgt)]
    norm_num [Int.cast_neg, Int.cast_ofNat]
    field_simp [hsub]
    ring

/-- Explicit strictly positive derivative of `collinearForce` away from the primaries. -/
theorem hasDerivAt_collinearForce {μ A₁ A₂ x : ℝ} (hx₁ : x ≠ μ) (hx₂ : x ≠ μ - 1) :
    HasDerivAt (collinearForce μ A₁ A₂)
      (oblateMeanMotion A₁ A₂ ^ 2 +
        (1 - μ) * (2 / |x - μ| ^ 3 + 6 * A₁ / |x - μ| ^ 5) +
        μ * (2 / |x - μ + 1| ^ 3 + 6 * A₂ / |x - μ + 1| ^ 5)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ oblateMeanMotion A₁ A₂ ^ 2 * y)
      (oblateMeanMotion A₁ A₂ ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (oblateMeanMotion A₁ A₂ ^ 2)
  have hf1 := (hasDerivAt_singleCollinearForce (A := A₁) hx₁).const_mul (1 - μ)
  have hf2_base := hasDerivAt_singleCollinearForce (A := A₂) (c := μ - 1) hx₂
  have hf2 : HasDerivAt
      (fun y ↦ μ * ((y - μ + 1) * (1 / |y - μ + 1| ^ 3 + 3 * A₂ / (2 * |y - μ + 1| ^ 5))))
      (μ * -(2 / |x - μ + 1| ^ 3 + 6 * A₂ / |x - μ + 1| ^ 5)) x := by
    convert hf2_base.const_mul μ using 2 <;> ring_nf
  have hsum := (hlin.sub hf1).sub hf2
  have hfn : ((fun y ↦ oblateMeanMotion A₁ A₂ ^ 2 * y) -
      fun y ↦ (1 - μ) * ((y - μ) * (1 / |y - μ| ^ 3 + 3 * A₁ / (2 * |y - μ| ^ 5)))) -
      (fun y ↦ μ * ((y - μ + 1) * (1 / |y - μ + 1| ^ 3 + 3 * A₂ / (2 * |y - μ + 1| ^ 5)))) =
      collinearForce μ A₁ A₂ := by
    funext y
    simp only [Pi.sub_apply, collinearForce_def]
    ring
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  ring

private lemma collinearForce_strictMonoOn {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) {D : Set ℝ} (hD : Convex ℝ D)
    (hAvoid : ∀ x ∈ D, x ≠ μ ∧ x ≠ μ - 1) :
    StrictMonoOn (collinearForce μ A₁ A₂) D := by
  have hderiv : ∀ x ∈ D, 0 < deriv (collinearForce μ A₁ A₂) x ∧
      ContinuousWithinAt (collinearForce μ A₁ A₂) D x := fun x hx ↦ by
    have hd := hasDerivAt_collinearForce (A₁ := A₁) (A₂ := A₂) (hAvoid x hx).1 (hAvoid x hx).2
    have hn : 1 ≤ oblateMeanMotion A₁ A₂ ^ 2 := by
      rw [oblateMeanMotion_sq hA₁ hA₂]
      linarith
    have ht1 : 0 ≤ (1 - μ) * (2 / |x - μ| ^ 3 + 6 * A₁ / |x - μ| ^ 5) :=
      mul_nonneg (sub_nonneg.mpr hμ₁.le) (by positivity)
    have ht2 : 0 ≤ μ * (2 / |x - μ + 1| ^ 3 + 6 * A₂ / |x - μ + 1| ^ 5) :=
      mul_nonneg hμ₀.le (by positivity)
    exact ⟨by rw [hd.deriv]; linarith, hd.continuousAt.continuousWithinAt⟩
  exact strictMonoOn_of_deriv_pos hD (fun x hx ↦ (hderiv x hx).2)
    fun x hx ↦ (hderiv x (interior_subset hx)).1

/-- Strict monotonicity of `collinearForce` on $(-\infty, \mu - 1)$, $(\mu - 1, \mu)$, and
$(\mu, +\infty)$. -/
theorem collinearForce_strictMonoOn_Iio {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    StrictMonoOn (collinearForce μ A₁ A₂) (Iio (μ - 1)) :=
  collinearForce_strictMonoOn hμ₀ hμ₁ hA₁ hA₂ (convex_Iio _) fun _ hx ↦
    ⟨by linarith [hx.out], hx.out.ne⟩

theorem collinearForce_strictMonoOn_Ioo {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    StrictMonoOn (collinearForce μ A₁ A₂) (Ioo (μ - 1) μ) :=
  collinearForce_strictMonoOn hμ₀ hμ₁ hA₁ hA₂ (convex_Ioo _ _) fun _ hx ↦
    ⟨hx.2.ne, hx.1.ne'⟩

theorem collinearForce_strictMonoOn_Ioi {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    StrictMonoOn (collinearForce μ A₁ A₂) (Ioi μ) :=
  collinearForce_strictMonoOn hμ₀ hμ₁ hA₁ hA₂ (convex_Ioi _) fun _ hx ↦
    ⟨hx.out.ne', by linarith [hx.out]⟩

private lemma existsUnique_root_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ}
    (hmono : StrictMonoOn f D) (hcont : ∀ x ∈ D, ContinuousAt f x)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ D) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃! x ∈ D, f x = 0 := by
  have hcontIcc : ContinuousOn f (Icc a b) := fun x hx ↦ (hcont x (hsub hx)).continuousWithinAt
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc hab hcontIcc ⟨ha, hb⟩
  exact ⟨x, ⟨hsub hxIcc, hfx⟩, fun y hy ↦ hmono.injOn hy.1 (hsub hxIcc) (hy.2.trans hfx.symm)⟩

private lemma oblate_far_term_le {w A A' x c : ℝ} (hw : 0 ≤ w) (hA : 0 ≤ A) (hA' : A ≤ A')
    (hs : 2 ≤ |x - c|) :
    w * |x - c| * (1 / |x - c| ^ 3 + 3 * A / (2 * |x - c| ^ 5)) ≤ w * (1 + 3 / 2 * A') := by
  set s := |x - c|
  have hs_ne : s ≠ 0 := by linarith
  have hs2 : 4 ≤ s ^ 2 := by nlinarith
  have hs4 : 16 ≤ s ^ 4 := by nlinarith
  have hm : w * s * (1 / s ^ 3 + 3 * A / (2 * s ^ 5)) =
      w * (1 / s ^ 2 + 3 * A / (2 * s ^ 4)) := by field_simp [hs_ne]
  rw [hm]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have h1 : 1 / s ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hs2
  have h2 : 3 * A / (2 * s ^ 4) ≤ 3 * A' / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

private lemma oblate_mid_term_le {w A x c : ℝ} (hw : 0 ≤ w) (hA : 0 ≤ A) (hs : 1 / 2 ≤ |x - c|) :
    w * |x - c| * (1 / |x - c| ^ 3 + 3 * A / (2 * |x - c| ^ 5)) ≤ w * (4 + 24 * A) := by
  set s := |x - c|
  have hs_ne : s ≠ 0 := by linarith
  have hm : w * s * (1 / s ^ 3 + 3 * A / (2 * s ^ 5)) =
      w * (1 / s ^ 2 + 3 * A / (2 * s ^ 4)) := by field_simp [hs_ne]
  rw [hm]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have h1 : 1 / s ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : 3 * A / (2 * s ^ 4) ≤ 24 * A := by
    rw [div_le_iff₀ (by positivity)]
    have hs2 : 1 / 4 ≤ s ^ 2 := by nlinarith
    have hs4 : 1 / 16 ≤ s ^ 4 := by nlinarith
    nlinarith
  linarith

private lemma oblate_near_term_ge (w A B : ℝ) (hw : 0 < w) (hA : 0 ≤ A) (hB : 0 < B) :
    let u := min (1 / 4 : ℝ) (Real.sqrt (w / B))
    0 < u ∧ u ≤ 1 / 4 ∧ B ≤ w * u * (1 / u ^ 3 + 3 * A / (2 * u ^ 5)) := by
  intro u
  have hu_pos : 0 < u := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hu_le : u ≤ 1 / 4 := min_le_left _ _
  have hu_sq : u ^ 2 ≤ w / B := by
    calc u ^ 2 ≤ Real.sqrt (w / B) ^ 2 := by gcongr; exact min_le_right _ _
      _ = w / B := Real.sq_sqrt (by positivity)
  have hB_le : B ≤ w / u ^ 2 := by
    rw [le_div_iff₀ (pow_pos hu_pos 2)]
    calc B * u ^ 2 ≤ B * (w / B) := by gcongr
      _ = w := by field_simp [hB.ne']
  have hnonneg : 0 ≤ w * u * (3 * A / (2 * u ^ 5)) := by positivity
  refine ⟨hu_pos, hu_le, ?_⟩
  calc B ≤ w / u ^ 2 := hB_le
    _ = w * u * (1 / u ^ 3) := by field_simp [hu_pos.ne']
    _ ≤ w * u * (1 / u ^ 3 + 3 * A / (2 * u ^ 5)) := by linarith

/-- Existence and uniqueness of the three collinear Lagrange equilibrium points $L_1 \in (\mu - 1,
\mu)$, $L_2 \in (-\infty, \mu - 1)$, and $L_3 \in (\mu, +\infty)$ for all $\mu \in (0, 1)$ and
$A_1, A_2 \ge 0$. -/
theorem existsUnique_collinear_equilibria {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (∃! x ∈ Iio (μ - 1), IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, 0, 0])) ∧
      (∃! x ∈ Ioo (μ - 1) μ, IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, 0, 0])) ∧
      (∃! x ∈ Ioi μ, IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, 0, 0])) := by
  set nSq := oblateMeanMotion A₁ A₂ ^ 2
  have hnSq : nSq = 1 + 3 / 2 * (A₁ + A₂) := oblateMeanMotion_sq hA₁ hA₂
  have hn1 : 1 ≤ nSq := by linarith
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ₁
  have hcont : ∀ x, x ≠ μ → x ≠ μ - 1 → ContinuousAt (collinearForce μ A₁ A₂) x :=
    fun x h1 h2 ↦ (hasDerivAt_collinearForce h1 h2).continuousAt
  have hL2 : ∃! x ∈ Iio (μ - 1), collinearForce μ A₁ A₂ x = 0 := by
    set u := min (1 / 4 : ℝ) (Real.sqrt (μ / (2 * nSq + 1)))
    obtain ⟨hu_pos, hu_le, ht2_hi⟩ :=
      oblate_near_term_ge μ A₂ (2 * nSq + 1) hμ₀ hA₂ (by positivity)
    set x_lo := μ - 3
    set x_hi := μ - 1 - u
    have hfa : collinearForce μ A₁ A₂ x_lo ≤ 0 := by
      rw [collinearForce_def]
      have hx1 : -(x_lo - μ) = |x_lo - μ| := (abs_of_neg (by linarith)).symm
      have hx2 : -(x_lo - μ + 1) = |x_lo - μ + 1| := (abs_of_neg (by linarith)).symm
      have ht1 := oblate_far_term_le h1μ.le hA₁ (by linarith : A₁ ≤ A₁ + A₂)
        (x := x_lo) (c := μ) (by rw [← hx1]; linarith)
      have ht2 := oblate_far_term_le hμ₀.le hA₂ (by linarith : A₂ ≤ A₁ + A₂) (x := x_lo)
        (c := μ - 1) (by rw [show x_lo - (μ - 1) = x_lo - μ + 1 by ring, ← hx2]; linarith)
      rw [show x_lo - (μ - 1) = x_lo - μ + 1 by ring, ← hnSq] at ht2
      rw [← hnSq] at ht1
      have he1 : -(1 - μ) * (x_lo - μ) = (1 - μ) * |x_lo - μ| := by rw [← hx1]; ring
      have he2 : -μ * (x_lo - μ + 1) = μ * |x_lo - μ + 1| := by rw [← hx2]; ring
      have hn_neg : nSq * x_lo + nSq ≤ 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ nSq) (by linarith : μ - 2 ≤ 0)]
      linarith [show (1 - μ) * (x_lo - μ) * (1 / |x_lo - μ| ^ 3 + 3 * A₁ / (2 * |x_lo - μ| ^ 5)) =
          -((1 - μ) * |x_lo - μ| * (1 / |x_lo - μ| ^ 3 + 3 * A₁ / (2 * |x_lo - μ| ^ 5))) by
            rw [← he1]; ring,
        show μ * (x_lo - μ + 1) * (1 / |x_lo - μ + 1| ^ 3 + 3 * A₂ / (2 * |x_lo - μ + 1| ^ 5)) =
          -(μ * |x_lo - μ + 1| * (1 / |x_lo - μ + 1| ^ 3 + 3 * A₂ / (2 * |x_lo - μ + 1| ^ 5))) by
            rw [← he2]; ring]
    have hfb : 0 ≤ collinearForce μ A₁ A₂ x_hi := by
      rw [collinearForce_def]
      have hx1 : 0 ≤ -(1 - μ) * (x_hi - μ) := by nlinarith
      have ht1 : 0 ≤ (-(1 - μ) * (x_hi - μ)) *
          (1 / |x_hi - μ| ^ 3 + 3 * A₁ / (2 * |x_hi - μ| ^ 5)) :=
        mul_nonneg hx1 (by positivity)
      have h2 : |x_hi - μ + 1| = u := by rw [abs_of_neg (by linarith)]; ring
      have he2 : -μ * (x_hi - μ + 1) = μ * u := by ring
      rw [h2]
      have hn_lo : -(2 * nSq) ≤ nSq * x_hi := by nlinarith
      linarith [show μ * (x_hi - μ + 1) * (1 / u ^ 3 + 3 * A₂ / (2 * u ^ 5)) =
          -(μ * u * (1 / u ^ 3 + 3 * A₂ / (2 * u ^ 5))) by rw [← he2]; ring]
    exact existsUnique_root_of_strictMonoOn (collinearForce_strictMonoOn_Iio hμ₀ hμ₁ hA₁ hA₂)
      (fun x hx ↦ hcont x (by linarith [hx.out]) hx.out.ne) (by linarith)
      (fun _ hx ↦ mem_Iio.mpr (by linarith [hx.2])) hfa hfb
  have hL1 : ∃! x ∈ Ioo (μ - 1) μ, collinearForce μ A₁ A₂ x = 0 := by
    set B₁ := nSq + (1 - μ) * (4 + 24 * A₁)
    set B₂ := nSq + μ * (4 + 24 * A₂)
    set u₂ := min (1 / 4 : ℝ) (Real.sqrt (μ / (B₁ + 1)))
    set u₁ := min (1 / 4 : ℝ) (Real.sqrt ((1 - μ) / (B₂ + 1)))
    obtain ⟨hu₂_pos, hu₂_le, ht2_lo⟩ :=
      oblate_near_term_ge μ A₂ (B₁ + 1) hμ₀ hA₂ (by positivity)
    obtain ⟨hu₁_pos, hu₁_le, ht1_hi⟩ :=
      oblate_near_term_ge (1 - μ) A₁ (B₂ + 1) h1μ hA₁ (by positivity)
    set x_lo := μ - 1 + u₂
    set x_hi := μ - u₁
    have hfa : collinearForce μ A₁ A₂ x_lo ≤ 0 := by
      rw [collinearForce_def]
      have hx1 : -(x_lo - μ) = |x_lo - μ| := (abs_of_neg (by linarith)).symm
      have ht1 := oblate_mid_term_le h1μ.le hA₁ (x := x_lo) (c := μ) (by rw [← hx1]; linarith)
      have he1 : -(1 - μ) * (x_lo - μ) = (1 - μ) * |x_lo - μ| := by rw [← hx1]; ring
      have h2 : |x_lo - μ + 1| = u₂ := by rw [abs_of_pos (by linarith)]; ring
      have he2 : x_lo - μ + 1 = u₂ := by ring
      rw [h2, he2]
      have hn_hi : nSq * x_lo ≤ nSq := by nlinarith
      linarith [show (1 - μ) * (x_lo - μ) * (1 / |x_lo - μ| ^ 3 + 3 * A₁ / (2 * |x_lo - μ| ^ 5)) =
          -((1 - μ) * |x_lo - μ| * (1 / |x_lo - μ| ^ 3 + 3 * A₁ / (2 * |x_lo - μ| ^ 5))) by
            rw [← he1]; ring]
    have hfb : 0 ≤ collinearForce μ A₁ A₂ x_hi := by
      rw [collinearForce_def]
      have h1 : |x_hi - μ| = u₁ := by rw [abs_of_neg (by linarith)]; ring
      have he1 : -(1 - μ) * (x_hi - μ) = (1 - μ) * u₁ := by ring
      have hx2 : x_hi - μ + 1 = |x_hi - μ + 1| := (abs_of_pos (by linarith)).symm
      have ht2 := oblate_mid_term_le hμ₀.le hA₂ (x := x_hi) (c := μ - 1)
        (by rw [show x_hi - (μ - 1) = x_hi - μ + 1 by ring, ← hx2]; linarith)
      rw [show x_hi - (μ - 1) = x_hi - μ + 1 by ring] at ht2
      have he2 : μ * (x_hi - μ + 1) = μ * |x_hi - μ + 1| := by rw [← hx2]
      rw [h1]
      have hn_lo : -nSq ≤ nSq * x_hi := by nlinarith
      linarith [show (1 - μ) * (x_hi - μ) * (1 / u₁ ^ 3 + 3 * A₁ / (2 * u₁ ^ 5)) =
          -((1 - μ) * u₁ * (1 / u₁ ^ 3 + 3 * A₁ / (2 * u₁ ^ 5))) by rw [← he1]; ring,
        show μ * (x_hi - μ + 1) * (1 / |x_hi - μ + 1| ^ 3 + 3 * A₂ / (2 * |x_hi - μ + 1| ^ 5)) =
          μ * |x_hi - μ + 1| * (1 / |x_hi - μ + 1| ^ 3 + 3 * A₂ / (2 * |x_hi - μ + 1| ^ 5)) by
            rw [he2]]
    exact existsUnique_root_of_strictMonoOn (collinearForce_strictMonoOn_Ioo hμ₀ hμ₁ hA₁ hA₂)
      (fun x hx ↦ hcont x hx.2.ne hx.1.ne') (by linarith)
      (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) hfa hfb
  have hL3 : ∃! x ∈ Ioi μ, collinearForce μ A₁ A₂ x = 0 := by
    set v := min (1 / 4 : ℝ) (Real.sqrt ((1 - μ) / (2 * nSq + 1)))
    obtain ⟨hv_pos, hv_le, ht1_lo⟩ :=
      oblate_near_term_ge (1 - μ) A₁ (2 * nSq + 1) h1μ hA₁ (by positivity)
    set x_lo := μ + v
    set x_hi := μ + 2
    have hfa : collinearForce μ A₁ A₂ x_lo ≤ 0 := by
      rw [collinearForce_def]
      have h1 : |x_lo - μ| = v := by rw [abs_of_pos (by linarith)]; ring
      have he1 : x_lo - μ = v := by ring
      have hx2 : 0 ≤ μ * (x_lo - μ + 1) := by nlinarith
      have ht2 : 0 ≤ (μ * (x_lo - μ + 1)) *
          (1 / |x_lo - μ + 1| ^ 3 + 3 * A₂ / (2 * |x_lo - μ + 1| ^ 5)) :=
        mul_nonneg hx2 (by positivity)
      have hn_hi : nSq * x_lo ≤ 2 * nSq := by nlinarith
      rw [h1]
      linarith [show (1 - μ) * (x_lo - μ) * (1 / v ^ 3 + 3 * A₁ / (2 * v ^ 5)) =
          (1 - μ) * v * (1 / v ^ 3 + 3 * A₁ / (2 * v ^ 5)) by rw [he1]]
    have hfb : 0 ≤ collinearForce μ A₁ A₂ x_hi := by
      rw [collinearForce_def]
      have hx1 : x_hi - μ = |x_hi - μ| := (abs_of_pos (by linarith)).symm
      have hx2 : x_hi - μ + 1 = |x_hi - μ + 1| := (abs_of_pos (by linarith)).symm
      have ht1 := oblate_far_term_le h1μ.le hA₁ (by linarith : A₁ ≤ A₁ + A₂)
        (x := x_hi) (c := μ) (by rw [← hx1]; linarith)
      have ht2 := oblate_far_term_le hμ₀.le hA₂ (by linarith : A₂ ≤ A₁ + A₂) (x := x_hi)
        (c := μ - 1) (by rw [show x_hi - (μ - 1) = x_hi - μ + 1 by ring, ← hx2]; linarith)
      rw [show x_hi - (μ - 1) = x_hi - μ + 1 by ring, ← hnSq] at ht2
      rw [← hnSq] at ht1
      have he1 : (1 - μ) * (x_hi - μ) = (1 - μ) * |x_hi - μ| := by rw [← hx1]
      have he2 : μ * (x_hi - μ + 1) = μ * |x_hi - μ + 1| := by rw [← hx2]
      rw [he1, he2]
      have hn_pos : 0 ≤ nSq * x_hi - nSq := by nlinarith
      linarith
    exact existsUnique_root_of_strictMonoOn (collinearForce_strictMonoOn_Ioi hμ₀ hμ₁ hA₁ hA₂)
      (fun x hx ↦ hcont x hx.out.ne' (by linarith [hx.out])) (by linarith)
      (fun _ hx ↦ mem_Ioi.mpr (by linarith [hx.1])) hfa hfb
  have equiv2 : ∀ x ∈ Iio (μ - 1),
      (IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, 0, 0]) ↔ collinearForce μ A₁ A₂ x = 0) :=
    fun x hx ↦ by
      rw [isEquilibrium_collinear_iff]; simp [show x ≠ μ from by linarith [hx.out], hx.out.ne]
  have equiv1 : ∀ x ∈ Ioo (μ - 1) μ,
      (IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, 0, 0]) ↔ collinearForce μ A₁ A₂ x = 0) :=
    fun x hx ↦ by rw [isEquilibrium_collinear_iff]; simp [hx.2.ne, hx.1.ne']
  have equiv3 : ∀ x ∈ Ioi μ,
      (IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, 0, 0]) ↔ collinearForce μ A₁ A₂ x = 0) :=
    fun x hx ↦ by
      rw [isEquilibrium_collinear_iff]; simp [hx.out.ne', show x ≠ μ - 1 from by linarith [hx.out]]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx, hu⟩ := hL2
    exact ⟨x, ⟨hx.1, (equiv2 x hx.1).mpr hx.2⟩, fun y hy ↦ hu y ⟨hy.1, (equiv2 y hy.1).mp hy.2⟩⟩
  · obtain ⟨x, hx, hu⟩ := hL1
    exact ⟨x, ⟨hx.1, (equiv1 x hx.1).mpr hx.2⟩, fun y hy ↦ hu y ⟨hy.1, (equiv1 y hy.1).mp hy.2⟩⟩
  · obtain ⟨x, hx, hu⟩ := hL3
    exact ⟨x, ⟨hx.1, (equiv3 x hx.1).mpr hx.2⟩, fun y hy ↦ hu y ⟨hy.1, (equiv3 y hy.1).mp hy.2⟩⟩

/-- Canonical inner collinear equilibrium position $L_1 = (x_{L_1}, 0, 0)^\top$ with
$x_{L_1} \in (\mu - 1, \mu)$ when $\mu \in (0, 1)$ and $A_1, A_2 \ge 0$ (totalized to
$(\mu - 1/2, 0, 0)^\top$ outside that domain). -/
@[expose] noncomputable def collinearL1 (μ A₁ A₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : 0 < μ ∧ μ < 1 ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ then
    let x := Classical.choose (existsUnique_collinear_equilibria h.1 h.2.1 h.2.2.1 h.2.2.2).2.1
    WithLp.toLp 2 ![x, 0, 0]
  else WithLp.toLp 2 ![μ - 1 / 2, 0, 0]

/-- Canonical outer secondary-side collinear equilibrium position $L_2 = (x_{L_2}, 0, 0)^\top$
with $x_{L_2} \in (-\infty, \mu - 1)$. -/
@[expose] noncomputable def collinearL2 (μ A₁ A₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : 0 < μ ∧ μ < 1 ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ then
    let x := Classical.choose (existsUnique_collinear_equilibria h.1 h.2.1 h.2.2.1 h.2.2.2).1
    WithLp.toLp 2 ![x, 0, 0]
  else WithLp.toLp 2 ![μ - 2, 0, 0]

/-- Canonical far primary-side collinear equilibrium position $L_3 = (x_{L_3}, 0, 0)^\top$
with $x_{L_3} \in (\mu, +\infty)$. -/
@[expose] noncomputable def collinearL3 (μ A₁ A₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : 0 < μ ∧ μ < 1 ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ then
    let x := Classical.choose (existsUnique_collinear_equilibria h.1 h.2.1 h.2.2.1 h.2.2.2).2.2
    WithLp.toLp 2 ![x, 0, 0]
  else WithLp.toLp 2 ![μ + 1, 0, 0]

@[simp, grind =] lemma collinearL1_one (μ A₁ A₂ : ℝ) : (collinearL1 μ A₁ A₂) 1 = 0 := by
  classical
  dsimp [collinearL1]; split_ifs <;> rfl

@[simp, grind =] lemma collinearL1_two (μ A₁ A₂ : ℝ) : (collinearL1 μ A₁ A₂) 2 = 0 := by
  classical
  dsimp [collinearL1]; split_ifs <;> rfl

@[simp, grind =] lemma collinearL2_one (μ A₁ A₂ : ℝ) : (collinearL2 μ A₁ A₂) 1 = 0 := by
  classical
  dsimp [collinearL2]; split_ifs <;> rfl

@[simp, grind =] lemma collinearL2_two (μ A₁ A₂ : ℝ) : (collinearL2 μ A₁ A₂) 2 = 0 := by
  classical
  dsimp [collinearL2]; split_ifs <;> rfl

@[simp, grind =] lemma collinearL3_one (μ A₁ A₂ : ℝ) : (collinearL3 μ A₁ A₂) 1 = 0 := by
  classical
  dsimp [collinearL3]; split_ifs <;> rfl

@[simp, grind =] lemma collinearL3_two (μ A₁ A₂ : ℝ) : (collinearL3 μ A₁ A₂) 2 = 0 := by
  classical
  dsimp [collinearL3]; split_ifs <;> rfl

theorem collinearL1_spec {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (collinearL1 μ A₁ A₂) 0 ∈ Ioo (μ - 1) μ ∧ IsEquilibrium μ A₁ A₂ (collinearL1 μ A₁ A₂) := by
  classical
  have h : 0 < μ ∧ μ < 1 ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ := ⟨hμ₀, hμ₁, hA₁, hA₂⟩
  have hspec := Classical.choose_spec (existsUnique_collinear_equilibria hμ₀ hμ₁ hA₁ hA₂).2.1
  dsimp [collinearL1]
  rw [dite_eq_left h]
  exact ⟨hspec.1.1, hspec.1.2⟩

theorem collinearL2_spec {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (collinearL2 μ A₁ A₂) 0 ∈ Iio (μ - 1) ∧ IsEquilibrium μ A₁ A₂ (collinearL2 μ A₁ A₂) := by
  classical
  have h : 0 < μ ∧ μ < 1 ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ := ⟨hμ₀, hμ₁, hA₁, hA₂⟩
  have hspec := Classical.choose_spec (existsUnique_collinear_equilibria hμ₀ hμ₁ hA₁ hA₂).1
  dsimp [collinearL2]
  rw [dite_eq_left h]
  exact ⟨hspec.1.1, hspec.1.2⟩

theorem collinearL3_spec {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (collinearL3 μ A₁ A₂) 0 ∈ Ioi μ ∧ IsEquilibrium μ A₁ A₂ (collinearL3 μ A₁ A₂) := by
  classical
  have h : 0 < μ ∧ μ < 1 ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ := ⟨hμ₀, hμ₁, hA₁, hA₂⟩
  have hspec := Classical.choose_spec (existsUnique_collinear_equilibria hμ₀ hμ₁ hA₁ hA₂).2.2
  dsimp [collinearL3]
  rw [dite_eq_left h]
  exact ⟨hspec.1.1, hspec.1.2⟩

/-- Collinear ordering $x_{L_2} < \mu - 1 < x_{L_1} < \mu < x_{L_3}$. -/
theorem collinearL2_lt_primaryTwo {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (collinearL2 μ A₁ A₂) 0 < (primaryTwo μ) 0 := by
  rw [primaryTwo_zero]; exact (collinearL2_spec hμ₀ hμ₁ hA₁ hA₂).1

theorem primaryTwo_lt_collinearL1 {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (primaryTwo μ) 0 < (collinearL1 μ A₁ A₂) 0 := by
  rw [primaryTwo_zero]; exact (collinearL1_spec hμ₀ hμ₁ hA₁ hA₂).1.1

theorem collinearL1_lt_primaryOne {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (collinearL1 μ A₁ A₂) 0 < (primaryOne μ) 0 := by
  rw [primaryOne_zero]; exact (collinearL1_spec hμ₀ hμ₁ hA₁ hA₂).1.2

theorem primaryOne_lt_collinearL3 {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (primaryOne μ) 0 < (collinearL3 μ A₁ A₂) 0 := by
  rw [primaryOne_zero]; exact (collinearL3_spec hμ₀ hμ₁ hA₁ hA₂).1

end CollinearEquilibria

/-! ### 2. Triangular equilibria $L_4, L_5$ and unperturbed planar exhaustiveness -/

section TriangularEquilibria

/-- Radial balance function $g_A(r) = r^{-3} + \frac{3}{2} A r^{-5}$ governing the primary
distances of triangular Lagrange points. -/
@[expose] noncomputable def triangularRadialFn (A r : ℝ) : ℝ :=
  r⁻¹ ^ 3 + (3 / 2 : ℝ) * A * r⁻¹ ^ 5

lemma triangularRadialFn_def (A r : ℝ) :
    triangularRadialFn A r = r⁻¹ ^ 3 + (3 / 2 : ℝ) * A * r⁻¹ ^ 5 := rfl

private lemma hasDerivAt_triangularRadialFn {A r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (triangularRadialFn A) (-3 * r⁻¹ ^ 4 - (15 / 2 : ℝ) * A * r⁻¹ ^ 6) r := by
  have hp3 := hasDerivAt_zpow (-3) r (Or.inl hr)
  have hp5 := (hasDerivAt_zpow (-5) r (Or.inl hr)).const_mul ((3 / 2 : ℝ) * A)
  have hfun : ((fun x ↦ x ^ (-3 : ℤ)) + fun y ↦ (3 / 2 : ℝ) * A * y ^ (-5 : ℤ)) =
      triangularRadialFn A := by
    funext x
    simp only [Pi.add_apply, triangularRadialFn_def, zpow_neg, zpow_ofNat]
    ring
  have hcomb := hp3.add hp5
  rw [hfun] at hcomb
  refine hcomb.congr_deriv ?_
  norm_num [Int.cast_neg, Int.cast_ofNat]
  ring

theorem triangularRadialFn_strictAntiOn {A : ℝ} (hA : 0 ≤ A) :
    StrictAntiOn (triangularRadialFn A) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact fun r hr ↦
      (hasDerivAt_triangularRadialFn (A := A) hr.out.ne').continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    have hrp : 0 < r := hr
    rw [(hasDerivAt_triangularRadialFn (A := A) hrp.ne').deriv]
    have ht1 : 0 < 3 * r⁻¹ ^ 4 := by positivity
    have ht2 : 0 ≤ (15 / 2 : ℝ) * A * r⁻¹ ^ 6 := by positivity
    linarith

/-- Unique positive root $r \in (0, 1]$ of $g_A(r) = n(A, A')^2$ when $A, A' \ge 0$. -/
theorem existsUnique_triangularRadius {A A_other : ℝ} (hA : 0 ≤ A) (hAo : 0 ≤ A_other) :
    ∃! r ∈ Ioi (0 : ℝ), triangularRadialFn A r = oblateMeanMotion A A_other ^ 2 ∧ r ≤ 1 := by
  set n := oblateMeanMotion A A_other
  have hn : 1 ≤ n := one_le_oblateMeanMotion hA hAo
  have hnSq : n ^ 2 = 1 + 3 / 2 * (A + A_other) := oblateMeanMotion_sq hA hAo
  set r_lo := (2 * n)⁻¹
  have hr_lo_pos : 0 < r_lo := by positivity
  have hr_lo_le : r_lo ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
  have hflo : n ^ 2 ≤ triangularRadialFn A r_lo := by
    rw [triangularRadialFn_def, inv_inv]
    have hnonneg : 0 ≤ (3 / 2 : ℝ) * A * (2 * n) ^ 5 := by positivity
    have hcube : n ^ 2 ≤ (2 * n) ^ 3 := by nlinarith
    linarith
  have hfhi : triangularRadialFn A 1 ≤ n ^ 2 := by
    rw [triangularRadialFn_def, inv_one, one_pow, one_pow, mul_one, hnSq]
    linarith
  have hcont : ContinuousOn (fun r ↦ triangularRadialFn A r) (Icc r_lo 1) := fun r hr ↦
    (hasDerivAt_triangularRadialFn (hr_lo_pos.trans_le hr.1).ne').continuousAt.continuousWithinAt
  obtain ⟨r, hrIcc, hfr⟩ := intermediate_value_Icc' hr_lo_le hcont ⟨hfhi, hflo⟩
  refine ⟨r, ⟨hr_lo_pos.trans_le hrIcc.1, hfr, hrIcc.2⟩, fun y hy ↦ ?_⟩
  exact (triangularRadialFn_strictAntiOn hA).injOn hy.1 (hr_lo_pos.trans_le hrIcc.1)
    (hy.2.1.trans hfr.symm)

/-- Unique primary-1 distance $r_1 \in (0, 1]$ solving $g_1(r_1) = n^2$ for triangular
equilibria (totalized to $1$ outside $A_1, A_2 \ge 0$). -/
@[expose] noncomputable def triangularRadius₁ (A₁ A₂ : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ A₁ ∧ 0 ≤ A₂ then
    Classical.choose (existsUnique_triangularRadius h.1 h.2)
  else 1

/-- Unique primary-2 distance $r_2 \in (0, 1]$ solving $g_2(r_2) = n^2$ for triangular
equilibria (totalized to $1$ outside $A_1, A_2 \ge 0$). -/
@[expose] noncomputable def triangularRadius₂ (A₁ A₂ : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ A₁ ∧ 0 ≤ A₂ then
    Classical.choose (existsUnique_triangularRadius h.2 h.1)
  else 1

theorem triangularRadius₁_spec {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    0 < triangularRadius₁ A₁ A₂ ∧ triangularRadius₁ A₁ A₂ ≤ 1 ∧
      triangularRadialFn A₁ (triangularRadius₁ A₁ A₂) = oblateMeanMotion A₁ A₂ ^ 2 := by
  classical
  have hspec := Classical.choose_spec (existsUnique_triangularRadius hA₁ hA₂)
  dsimp [triangularRadius₁]
  rw [dite_eq_left ⟨hA₁, hA₂⟩]
  exact ⟨hspec.1.1, hspec.1.2.2, hspec.1.2.1⟩

theorem triangularRadius₂_spec {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    0 < triangularRadius₂ A₁ A₂ ∧ triangularRadius₂ A₁ A₂ ≤ 1 ∧
      triangularRadialFn A₂ (triangularRadius₂ A₁ A₂) = oblateMeanMotion A₁ A₂ ^ 2 := by
  classical
  have hspec := Classical.choose_spec (existsUnique_triangularRadius hA₂ hA₁)
  dsimp [triangularRadius₂]
  rw [dite_eq_left ⟨hA₁, hA₂⟩]
  have hn : oblateMeanMotion A₂ A₁ = oblateMeanMotion A₁ A₂ := by
    simp only [oblateMeanMotion_def, add_comm]
  exact ⟨hspec.1.1, hspec.1.2.2, by simpa only [hn] using hspec.1.2.1⟩

/-- Radius characterization $r_1 = 1 \iff A_2 = 0$. -/
theorem triangularRadius₁_eq_one_iff {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    triangularRadius₁ A₁ A₂ = 1 ↔ A₂ = 0 := by
  obtain ⟨hr_pos, _, hreq⟩ := triangularRadius₁_spec hA₁ hA₂
  constructor
  · intro h1
    rw [h1, triangularRadialFn_def, inv_one, one_pow, one_pow, mul_one,
      oblateMeanMotion_sq hA₁ hA₂] at hreq
    linarith
  · intro h0
    have hval1 : triangularRadialFn A₁ 1 = oblateMeanMotion A₁ A₂ ^ 2 := by
      rw [triangularRadialFn_def, inv_one, one_pow, one_pow, mul_one,
        oblateMeanMotion_sq hA₁ hA₂, h0, add_zero]
    exact (triangularRadialFn_strictAntiOn hA₁).injOn hr_pos (by norm_num) (hreq.trans hval1.symm)

/-- Radius characterization $r_2 = 1 \iff A_1 = 0$. -/
theorem triangularRadius₂_eq_one_iff {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    triangularRadius₂ A₁ A₂ = 1 ↔ A₁ = 0 := by
  obtain ⟨hr_pos, _, hreq⟩ := triangularRadius₂_spec hA₁ hA₂
  constructor
  · intro h1
    rw [h1, triangularRadialFn_def, inv_one, one_pow, one_pow, mul_one,
      oblateMeanMotion_sq hA₁ hA₂] at hreq
    linarith
  · intro h0
    have hval1 : triangularRadialFn A₂ 1 = oblateMeanMotion A₁ A₂ ^ 2 := by
      rw [triangularRadialFn_def, inv_one, one_pow, one_pow, mul_one,
        oblateMeanMotion_sq hA₁ hA₂, h0, zero_add]
    exact (triangularRadialFn_strictAntiOn hA₂).injOn hr_pos (by norm_num) (hreq.trans hval1.symm)

private lemma mul_cube_ge_of_triangularRadialFn {A A' r : ℝ} (hA : 0 ≤ A) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (heq : triangularRadialFn A r = oblateMeanMotion A A' ^ 2) :
    1 + 3 / 2 * A ≤ oblateMeanMotion A A' ^ 2 * r ^ 3 := by
  have h1 : 1 ≤ r⁻¹ ^ 2 := by
    have : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1
    nlinarith
  have hm : oblateMeanMotion A A' ^ 2 * r ^ 3 = 1 + 3 / 2 * A * r⁻¹ ^ 2 := by
    rw [← heq, triangularRadialFn_def]
    field_simp [hr0.ne']
  rw [hm]
  nlinarith

/-- Lower bound $r_1^3 + r_2^3 \ge \frac{2 + \frac{3}{2}(A_1 + A_2)}{1 + \frac{3}{2}(A_1 + A_2)}
> 1$. -/
theorem triangularRadius_cube_sum_ge {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (2 + (3 / 2 : ℝ) * (A₁ + A₂)) / (1 + (3 / 2 : ℝ) * (A₁ + A₂)) ≤
        triangularRadius₁ A₁ A₂ ^ 3 + triangularRadius₂ A₁ A₂ ^ 3 ∧
      1 < (2 + (3 / 2 : ℝ) * (A₁ + A₂)) / (1 + (3 / 2 : ℝ) * (A₁ + A₂)) := by
  obtain ⟨hr1_pos, hr1_le, hr1_eq⟩ := triangularRadius₁_spec hA₁ hA₂
  obtain ⟨hr2_pos, hr2_le, hr2_eq⟩ := triangularRadius₂_spec hA₁ hA₂
  have hnSq : oblateMeanMotion A₁ A₂ ^ 2 = 1 + 3 / 2 * (A₁ + A₂) := oblateMeanMotion_sq hA₁ hA₂
  have hn_pos : 0 < oblateMeanMotion A₁ A₂ ^ 2 := by linarith
  have hb1 := mul_cube_ge_of_triangularRadialFn hA₁ hr1_pos hr1_le hr1_eq
  have hn_sym : oblateMeanMotion A₂ A₁ = oblateMeanMotion A₁ A₂ := by
    simp only [oblateMeanMotion_def, add_comm]
  have hr2_eq' : triangularRadialFn A₂ (triangularRadius₂ A₁ A₂) = oblateMeanMotion A₂ A₁ ^ 2 := by
    rw [hn_sym]; exact hr2_eq
  have hb2 : 1 + 3 / 2 * A₂ ≤ oblateMeanMotion A₁ A₂ ^ 2 * triangularRadius₂ A₁ A₂ ^ 3 := by
    simpa only [hn_sym] using mul_cube_ge_of_triangularRadialFn hA₂ hr2_pos hr2_le hr2_eq'
  refine ⟨?_, ?_⟩
  · rw [← hnSq, div_le_iff₀ hn_pos]; linarith
  · rw [one_lt_div (by linarith)]; linarith

/-- Strict triangle-inequality slack $r_1 + r_2 > 1$. -/
theorem one_lt_triangularRadius_add {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    1 < triangularRadius₁ A₁ A₂ + triangularRadius₂ A₁ A₂ := by
  obtain ⟨hr1_pos, _, _⟩ := triangularRadius₁_spec hA₁ hA₂
  obtain ⟨hr2_pos, _, _⟩ := triangularRadius₂_spec hA₁ hA₂
  obtain ⟨hsum, h1⟩ := triangularRadius_cube_sum_ge hA₁ hA₂
  have hcube : 1 < (triangularRadius₁ A₁ A₂ + triangularRadius₂ A₁ A₂) ^ 3 := by
    have : 0 < 3 * triangularRadius₁ A₁ A₂ ^ 2 * triangularRadius₂ A₁ A₂ +
        3 * triangularRadius₁ A₁ A₂ * triangularRadius₂ A₁ A₂ ^ 2 := by positivity
    linarith [show (triangularRadius₁ A₁ A₂ + triangularRadius₂ A₁ A₂) ^ 3 =
      triangularRadius₁ A₁ A₂ ^ 3 + triangularRadius₂ A₁ A₂ ^ 3 +
        (3 * triangularRadius₁ A₁ A₂ ^ 2 * triangularRadius₂ A₁ A₂ +
          3 * triangularRadius₁ A₁ A₂ * triangularRadius₂ A₁ A₂ ^ 2) by ring]
  by_contra! hle
  have hle3 : (triangularRadius₁ A₁ A₂ + triangularRadius₂ A₁ A₂) ^ 3 ≤ 1 ^ 3 := by gcongr
  linarith

/-- Horizontal coordinate $x_* = \mu - \frac{1}{2} + \frac{r_2^2 - r_1^2}{2}$ of the triangular
Lagrange points $L_4, L_5$. -/
@[expose] noncomputable def triangularX (μ A₁ A₂ : ℝ) : ℝ :=
  μ - 1 / 2 + (triangularRadius₂ A₁ A₂ ^ 2 - triangularRadius₁ A₁ A₂ ^ 2) / 2

lemma triangularX_def (μ A₁ A₂ : ℝ) :
    triangularX μ A₁ A₂ =
      μ - 1 / 2 + (triangularRadius₂ A₁ A₂ ^ 2 - triangularRadius₁ A₁ A₂ ^ 2) / 2 := rfl

/-- Vertical coordinate magnitude $y_* = \sqrt{r_1^2 - (x_* - \mu)^2} > 0$ of $L_4, L_5$. -/
@[expose] noncomputable def triangularY (A₁ A₂ : ℝ) : ℝ :=
  Real.sqrt (triangularRadius₁ A₁ A₂ ^ 2 -
    (-1 / 2 + (triangularRadius₂ A₁ A₂ ^ 2 - triangularRadius₁ A₁ A₂ ^ 2) / 2) ^ 2)

lemma triangularY_def (A₁ A₂ : ℝ) :
    triangularY A₁ A₂ = Real.sqrt (triangularRadius₁ A₁ A₂ ^ 2 -
      (-1 / 2 + (triangularRadius₂ A₁ A₂ ^ 2 - triangularRadius₁ A₁ A₂ ^ 2) / 2) ^ 2) := rfl

/-- Triangular Lagrange equilibrium $L_4 = (x_*, y_*, 0)^\top$ in $\{y > 0, z = 0\}$. -/
@[expose] noncomputable def triangularL4 (μ A₁ A₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![triangularX μ A₁ A₂, triangularY A₁ A₂, 0]

lemma triangularL4_def (μ A₁ A₂ : ℝ) :
    triangularL4 μ A₁ A₂ = WithLp.toLp 2 ![triangularX μ A₁ A₂, triangularY A₁ A₂, 0] := rfl

@[simp, grind =] lemma triangularL4_zero (μ A₁ A₂ : ℝ) :
    triangularL4 μ A₁ A₂ 0 = triangularX μ A₁ A₂ := rfl

@[simp, grind =] lemma triangularL4_one (μ A₁ A₂ : ℝ) :
    triangularL4 μ A₁ A₂ 1 = triangularY A₁ A₂ := rfl

@[simp, grind =] lemma triangularL4_two (μ A₁ A₂ : ℝ) : triangularL4 μ A₁ A₂ 2 = 0 := rfl

/-- Triangular Lagrange equilibrium $L_5 = (x_*, -y_*, 0)^\top$ in $\{y < 0, z = 0\}$. -/
@[expose] noncomputable def triangularL5 (μ A₁ A₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![triangularX μ A₁ A₂, -triangularY A₁ A₂, 0]

lemma triangularL5_def (μ A₁ A₂ : ℝ) :
    triangularL5 μ A₁ A₂ = WithLp.toLp 2 ![triangularX μ A₁ A₂, -triangularY A₁ A₂, 0] := rfl

@[simp, grind =] lemma triangularL5_zero (μ A₁ A₂ : ℝ) :
    triangularL5 μ A₁ A₂ 0 = triangularX μ A₁ A₂ := rfl

@[simp, grind =] lemma triangularL5_one (μ A₁ A₂ : ℝ) :
    triangularL5 μ A₁ A₂ 1 = -triangularY A₁ A₂ := rfl

@[simp, grind =] lemma triangularL5_two (μ A₁ A₂ : ℝ) : triangularL5 μ A₁ A₂ 2 = 0 := rfl

private lemma triangularY_radicand_pos {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    0 < triangularRadius₁ A₁ A₂ ^ 2 -
      (-1 / 2 + (triangularRadius₂ A₁ A₂ ^ 2 - triangularRadius₁ A₁ A₂ ^ 2) / 2) ^ 2 := by
  obtain ⟨hr1_pos, hr1_le, _⟩ := triangularRadius₁_spec hA₁ hA₂
  obtain ⟨hr2_pos, hr2_le, _⟩ := triangularRadius₂_spec hA₁ hA₂
  have hadd := one_lt_triangularRadius_add hA₁ hA₂
  set r₁ := triangularRadius₁ A₁ A₂
  set r₂ := triangularRadius₂ A₁ A₂
  have hid : 4 * (r₁ ^ 2 - (-1 / 2 + (r₂ ^ 2 - r₁ ^ 2) / 2) ^ 2) =
      (r₁ + r₂ + 1) * (r₁ + 1 - r₂) * (r₂ + 1 - r₁) * (r₁ + r₂ - 1) := by ring
  have hpos : 0 < (r₁ + r₂ + 1) * (r₁ + 1 - r₂) * (r₂ + 1 - r₁) * (r₁ + r₂ - 1) := by
    have f1 : 0 < r₁ + r₂ + 1 := by linarith
    have f2 : 0 < r₁ + 1 - r₂ := by linarith
    have f3 : 0 < r₂ + 1 - r₁ := by linarith
    have f4 : 0 < r₁ + r₂ - 1 := by linarith
    exact mul_pos (mul_pos (mul_pos f1 f2) f3) f4
  linarith [hid]

theorem triangularY_pos {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    0 < triangularY A₁ A₂ :=
  Real.sqrt_pos.mpr (triangularY_radicand_pos hA₁ hA₂)

private lemma triangularY_sq {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    triangularY A₁ A₂ ^ 2 =
      triangularRadius₁ A₁ A₂ ^ 2 -
        (-1 / 2 + (triangularRadius₂ A₁ A₂ ^ 2 - triangularRadius₁ A₁ A₂ ^ 2) / 2) ^ 2 :=
  Real.sq_sqrt (triangularY_radicand_pos hA₁ hA₂).le

private lemma isEquilibrium_planar_noncollinear_iff {μ A₁ A₂ x y : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hy : y ≠ 0) :
    IsEquilibrium μ A₁ A₂ (WithLp.toLp 2 ![x, y, 0]) ↔
      let r₁ := ‖WithLp.toLp 2 ![x, y, 0] - primaryOne μ‖
      let r₂ := ‖WithLp.toLp 2 ![x, y, 0] - primaryTwo μ‖
      triangularRadialFn A₁ r₁ = oblateMeanMotion A₁ A₂ ^ 2 ∧
        triangularRadialFn A₂ r₂ = oblateMeanMotion A₁ A₂ ^ 2 := by
  set p := (WithLp.toLp 2 ![x, y, 0] : EuclideanSpace ℝ (Fin 3))
  have hp0 : p 0 = x := rfl
  have hp1 : p 1 = y := rfl
  have hp2 : p 2 = 0 := rfl
  have hr1_pos : 0 < ‖p - primaryOne μ‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    have hy0 : y = 0 := by simpa only [hp1, primaryOne_one] using h1
    exact hy hy0
  have hr2_pos : 0 < ‖p - primaryTwo μ‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    have hy0 : y = 0 := by simpa only [hp1, primaryTwo_one] using h1
    exact hy hy0
  have hmem : p ∈ collisionFreeDomain μ := by
    rw [mem_collisionFreeDomain_iff]
    exact ⟨sub_ne_zero.mp (norm_pos_iff.mp hr1_pos), sub_ne_zero.mp (norm_pos_iff.mp hr2_pos)⟩
  have hc1 : radialForceCoeff A₁ (primaryOne μ) p = triangularRadialFn A₁ ‖p - primaryOne μ‖ := by
    rw [radialForceCoeff_def, triangularRadialFn_def, hp2]
    field_simp [hr1_pos.ne']; ring
  have hc2 : radialForceCoeff A₂ (primaryTwo μ) p = triangularRadialFn A₂ ‖p - primaryTwo μ‖ := by
    rw [radialForceCoeff_def, triangularRadialFn_def, hp2]
    field_simp [hr2_pos.ne']; ring
  rw [isEquilibrium_iff_effPotentialGrad_eq_zero]
  simp only [hmem, true_and]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    rw [effPotentialGrad_zero, hc1, hc2, hp0] at h0
    rw [effPotentialGrad_one, hc1, hc2, hp1] at h1
    change _ = (0 : ℝ) at h0
    change _ * y = (0 : ℝ) at h1
    have hy1 := (mul_eq_zero.mp h1).resolve_right hy
    have hμ_prod : μ * (1 - μ) ≠ 0 := mul_ne_zero hμ₀.ne' (sub_ne_zero.mpr hμ₁.ne')
    have hdiff : μ * (1 - μ) * (triangularRadialFn A₁ ‖p - primaryOne μ‖ -
        triangularRadialFn A₂ ‖p - primaryTwo μ‖) = 0 := by
      linear_combination h0 - x * hy1
    have heq := (mul_eq_zero.mp hdiff).resolve_left hμ_prod
    have hg1_eq : triangularRadialFn A₁ ‖p - primaryOne μ‖ =
        triangularRadialFn A₂ ‖p - primaryTwo μ‖ := sub_eq_zero.mp heq
    have hg2 : triangularRadialFn A₂ ‖p - primaryTwo μ‖ = oblateMeanMotion A₁ A₂ ^ 2 := by
      rw [hg1_eq] at hy1; linarith
    exact ⟨hg1_eq.trans hg2, hg2⟩
  · rintro ⟨hg1, hg2⟩
    refine PiLp.ext ((forall_fin_three_eq _).mpr ⟨?_, ?_, ?_⟩)
    · rw [effPotentialGrad_zero, hc1, hc2, hp0, hg1, hg2]
      change _ = (0 : ℝ); ring
    · rw [effPotentialGrad_one, hc1, hc2, hp1, hg1, hg2]
      change _ = (0 : ℝ); ring
    · rw [effPotentialGrad_two, hp2]; simp

private lemma norm_planar_sub_primaries (x y μ : ℝ) :
    ‖WithLp.toLp 2 ![x, y, 0] - primaryOne μ‖ ^ 2 = (x - μ) ^ 2 + y ^ 2 ∧
      ‖WithLp.toLp 2 ![x, y, 0] - primaryTwo μ‖ ^ 2 = (x - μ + 1) ^ 2 + y ^ 2 := by
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [primaryOne_def]
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, primaryTwo_zero, primaryTwo_one, primaryTwo_two]
    ring

/-- Existence and uniqueness of the symmetric triangular Lagrange points $L_4 \in \{y > 0, z = 0\}$
and $L_5 \in \{y < 0, z = 0\}$. -/
theorem existsUnique_triangular_equilibria {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (∃! r : EuclideanSpace ℝ (Fin 3), 0 < r 1 ∧ r 2 = 0 ∧ IsEquilibrium μ A₁ A₂ r) ∧
      (∃! r : EuclideanSpace ℝ (Fin 3), r 1 < 0 ∧ r 2 = 0 ∧ IsEquilibrium μ A₁ A₂ r) ∧
      (triangularL4 μ A₁ A₂) 0 = triangularX μ A₁ A₂ ∧
      (triangularL4 μ A₁ A₂) 1 = triangularY A₁ A₂ ∧
      (triangularL5 μ A₁ A₂) 0 = triangularX μ A₁ A₂ ∧
      (triangularL5 μ A₁ A₂) 1 = -(triangularY A₁ A₂) ∧
      IsEquilibrium μ A₁ A₂ (triangularL4 μ A₁ A₂) ∧
      IsEquilibrium μ A₁ A₂ (triangularL5 μ A₁ A₂) := by
  obtain ⟨hr1_pos, _, hr1_eq⟩ := triangularRadius₁_spec hA₁ hA₂
  obtain ⟨hr2_pos, _, hr2_eq⟩ := triangularRadius₂_spec hA₁ hA₂
  have hy_pos := triangularY_pos hA₁ hA₂
  have hy_sq := triangularY_sq hA₁ hA₂
  have hn₁ : ‖triangularL4 μ A₁ A₂ - primaryOne μ‖ = triangularRadius₁ A₁ A₂ := by
    have hsq : ‖triangularL4 μ A₁ A₂ - primaryOne μ‖ ^ 2 = triangularRadius₁ A₁ A₂ ^ 2 := by
      rw [triangularL4, (norm_planar_sub_primaries _ _ _).1, triangularX, hy_sq]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr1_pos.le]
  have hn₂ : ‖triangularL4 μ A₁ A₂ - primaryTwo μ‖ = triangularRadius₂ A₁ A₂ := by
    have hsq : ‖triangularL4 μ A₁ A₂ - primaryTwo μ‖ ^ 2 = triangularRadius₂ A₁ A₂ ^ 2 := by
      rw [triangularL4, (norm_planar_sub_primaries _ _ _).2, triangularX, hy_sq]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr2_pos.le]
  have heq4 : IsEquilibrium μ A₁ A₂ (triangularL4 μ A₁ A₂) := by
    rw [triangularL4, isEquilibrium_planar_noncollinear_iff hμ₀ hμ₁ hy_pos.ne']
    rw [← triangularL4, hn₁, hn₂]
    exact ⟨hr1_eq, hr2_eq⟩
  have heq5 : IsEquilibrium μ A₁ A₂ (triangularL5 μ A₁ A₂) := by
    have hn1_5 : ‖triangularL5 μ A₁ A₂ - primaryOne μ‖ = triangularRadius₁ A₁ A₂ := by
      have hsame : ‖triangularL5 μ A₁ A₂ - primaryOne μ‖ ^ 2 =
          ‖triangularL4 μ A₁ A₂ - primaryOne μ‖ ^ 2 := by
        rw [triangularL5, triangularL4, (norm_planar_sub_primaries _ _ _).1,
          (norm_planar_sub_primaries _ _ _).1]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsame, hn₁, Real.sqrt_sq hr1_pos.le]
    have hn2_5 : ‖triangularL5 μ A₁ A₂ - primaryTwo μ‖ = triangularRadius₂ A₁ A₂ := by
      have hsame : ‖triangularL5 μ A₁ A₂ - primaryTwo μ‖ ^ 2 =
          ‖triangularL4 μ A₁ A₂ - primaryTwo μ‖ ^ 2 := by
        rw [triangularL5, triangularL4, (norm_planar_sub_primaries _ _ _).2,
          (norm_planar_sub_primaries _ _ _).2]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsame, hn₂, Real.sqrt_sq hr2_pos.le]
    rw [triangularL5, isEquilibrium_planar_noncollinear_iff hμ₀ hμ₁ (neg_ne_zero.mpr hy_pos.ne')]
    rw [← triangularL5, hn1_5, hn2_5]
    exact ⟨hr1_eq, hr2_eq⟩
  have huniq : ∀ r : EuclideanSpace ℝ (Fin 3), r 1 ≠ 0 → r 2 = 0 → IsEquilibrium μ A₁ A₂ r →
      r 0 = triangularX μ A₁ A₂ ∧ r 1 ^ 2 = triangularY A₁ A₂ ^ 2 := by
    intro r hy2 hz heq
    have hvec : r = WithLp.toLp 2 ![r 0, r 1, 0] := by ext i; fin_cases i <;> simp [hz]
    rw [hvec] at heq
    obtain ⟨hg1, hg2⟩ := (isEquilibrium_planar_noncollinear_iff hμ₀ hμ₁ hy2).mp heq
    have hr1'_pos : 0 < ‖WithLp.toLp 2 ![r 0, r 1, 0] - primaryOne μ‖ := by
      rw [norm_pos_iff, sub_ne_zero]; intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
      have hy0 : r 1 = 0 := by
        simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, primaryOne_one] using h1
      exact hy2 hy0
    have hr2'_pos : 0 < ‖WithLp.toLp 2 ![r 0, r 1, 0] - primaryTwo μ‖ := by
      rw [norm_pos_iff, sub_ne_zero]; intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
      have hy0 : r 1 = 0 := by
        simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, primaryTwo_one] using h1
      exact hy2 hy0
    have hd1 : ‖WithLp.toLp 2 ![r 0, r 1, 0] - primaryOne μ‖ = triangularRadius₁ A₁ A₂ :=
      (triangularRadialFn_strictAntiOn hA₁).injOn hr1'_pos hr1_pos (hg1.trans hr1_eq.symm)
    have hd2 : ‖WithLp.toLp 2 ![r 0, r 1, 0] - primaryTwo μ‖ = triangularRadius₂ A₁ A₂ :=
      (triangularRadialFn_strictAntiOn hA₂).injOn hr2'_pos hr2_pos (hg2.trans hr2_eq.symm)
    obtain ⟨hp1, hp2⟩ := norm_planar_sub_primaries (r 0) (r 1) μ
    rw [hd1] at hp1; rw [hd2] at hp2
    have hx : r 0 = triangularX μ A₁ A₂ := by rw [triangularX]; linarith
    have hx0 : (r 0 - μ) ^ 2 =
        (-1 / 2 + (triangularRadius₂ A₁ A₂ ^ 2 - triangularRadius₁ A₁ A₂ ^ 2) / 2) ^ 2 := by
      rw [hx, triangularX]; ring
    refine ⟨hx, ?_⟩
    rw [hy_sq]
    linear_combination -hp1 - hx0
  refine ⟨⟨triangularL4 μ A₁ A₂, ⟨hy_pos, rfl, heq4⟩, fun r ⟨hr1, hr2, heq⟩ ↦ ?_⟩,
      ⟨triangularL5 μ A₁ A₂, ⟨neg_lt_zero.mpr hy_pos, rfl, heq5⟩, fun r ⟨hr1, hr2, heq⟩ ↦ ?_⟩,
      rfl, rfl, rfl, rfl, heq4, heq5⟩
  · obtain ⟨hx, hysq⟩ := huniq r hr1.ne' hr2 heq
    have hy : r 1 = triangularY A₁ A₂ := by nlinarith [hr1, hy_pos]
    ext i; fin_cases i <;> simp [triangularL4, hx, hy, hr2]
  · obtain ⟨hx, hysq⟩ := huniq r hr1.ne hr2 heq
    have hy : r 1 = -triangularY A₁ A₂ := by nlinarith [hr1, hy_pos]
    ext i; fin_cases i <;> simp [triangularL5, hx, hy, hr2]

/-- Equilateral characterization: $L_4 = (\mu - \frac{1}{2}, \frac{\sqrt{3}}{2}, 0)^\top$
iff $A_1 = A_2 = 0$. -/
theorem triangularL4_eq_equilateral_iff {μ A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    triangularL4 μ A₁ A₂ = WithLp.toLp 2 ![μ - 1 / 2, Real.sqrt 3 / 2, 0] ↔ A₁ = 0 ∧ A₂ = 0 := by
  constructor
  · intro h
    have h0 : triangularX μ A₁ A₂ = μ - 1 / 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 : triangularY A₁ A₂ = Real.sqrt 3 / 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    have hr1_eq_r2 : triangularRadius₁ A₁ A₂ = triangularRadius₂ A₁ A₂ := by
      obtain ⟨hr1_pos, _, _⟩ := triangularRadius₁_spec hA₁ hA₂
      obtain ⟨hr2_pos, _, _⟩ := triangularRadius₂_spec hA₁ hA₂
      rw [triangularX] at h0; nlinarith
    have hsq1 : triangularY A₁ A₂ ^ 2 = 3 / 4 := by
      rw [h1, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hy_sq := triangularY_sq hA₁ hA₂
    rw [hr1_eq_r2, sub_self, zero_div, add_zero] at hy_sq
    have hr2_1 : triangularRadius₂ A₁ A₂ = 1 := by
      obtain ⟨hr2_pos, _, _⟩ := triangularRadius₂_spec hA₁ hA₂; nlinarith
    have hr1_1 : triangularRadius₁ A₁ A₂ = 1 := hr1_eq_r2.trans hr2_1
    exact ⟨(triangularRadius₂_eq_one_iff hA₁ hA₂).mp hr2_1,
      (triangularRadius₁_eq_one_iff hA₁ hA₂).mp hr1_1⟩
  · rintro ⟨rfl, rfl⟩
    have hr1 : triangularRadius₁ 0 0 = 1 := (triangularRadius₁_eq_one_iff le_rfl le_rfl).mpr rfl
    have hr2 : triangularRadius₂ 0 0 = 1 := (triangularRadius₂_eq_one_iff le_rfl le_rfl).mpr rfl
    refine PiLp.ext ((forall_fin_three_eq _).mpr ⟨?_, ?_, ?_⟩)
    · simp [triangularL4, triangularX, hr1, hr2]
    · simp only [triangularL4, Matrix.cons_val_one, Matrix.cons_val_zero, triangularY, hr1, hr2]
      rw [show (1 : ℝ) ^ 2 - (-1 / 2 + (1 ^ 2 - 1 ^ 2) / 2) ^ 2 = 3 / 2 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    · simp [triangularL4, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- In the unperturbed CR3BP ($A_1 = A_2 = 0$), every equilibrium position lies in the orbital
plane $z = 0$ (so $L_1, \dots, L_5$ exhaust all equilibria in $\mathcal{D}_\mu$). -/
theorem eq_zero_of_isEquilibrium_unperturbed {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : IsEquilibrium μ 0 0 r) : r 2 = 0 := by
  obtain ⟨hmem, hgrad⟩ := isEquilibrium_iff_effPotentialGrad_eq_zero.mp hr
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hgrad
  rw [effPotentialGrad_two] at h2
  have htc1 : 0 < verticalForceCoeff 0 (primaryOne μ) r := by
    rw [verticalForceCoeff_eq 0 (mem_collisionFreeDomain_iff.mp hmem).1]
    have hd : 0 < ‖r - primaryOne μ‖ := norm_sub_primaryOne_pos hmem
    simp [pow_pos hd 3]
  have htc2 : 0 < verticalForceCoeff 0 (primaryTwo μ) r := by
    rw [verticalForceCoeff_eq 0 (mem_collisionFreeDomain_iff.mp hmem).2]
    have hd : 0 < ‖r - primaryTwo μ‖ := norm_sub_primaryTwo_pos hmem
    simp [pow_pos hd 3]
  have hsum : 0 < (1 - μ) * verticalForceCoeff 0 (primaryOne μ) r +
      μ * verticalForceCoeff 0 (primaryTwo μ) r := by
    have : 0 < 1 - μ := sub_pos.mpr hμ₁
    positivity
  have hmul : -((1 - μ) * verticalForceCoeff 0 (primaryOne μ) r +
      μ * verticalForceCoeff 0 (primaryTwo μ) r) * r 2 = 0 := by simpa using h2
  exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hsum.ne')

end TriangularEquilibria

/-! ### 3. Unperturbed symmetric and oblate non-equilateral equilibrium witnesses -/

section Witnesses

/-- Unperturbed equal-mass ($\mu = 1/2$, $A_1 = A_2 = 0$) witness: $L_1$ sits at the origin
$(0, 0, 0)^\top$, $r_1 = r_2 = 1$, $L_4 = (0, \sqrt{3}/2, 0)^\top$, and $\mathcal{S}$ fixes
$L_1$ while exchanging $L_4$ and $L_5$. -/
private theorem witness_unperturbed_symmetric_equilibria :
    collinearL1 (1 / 2) 0 0 = 0 ∧
      triangularRadius₁ 0 0 = 1 ∧
      triangularRadius₂ 0 0 = 1 ∧
      triangularL4 (1 / 2) 0 0 = WithLp.toLp 2 ![0, Real.sqrt 3 / 2, 0] ∧
      xzSymmetry (collinearL1 (1 / 2) 0 0, 0) = (collinearL1 (1 / 2) 0 0, 0) ∧
      xzSymmetry (triangularL4 (1 / 2) 0 0, 0) = (triangularL5 (1 / 2) 0 0, 0) := by
  have hμ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hμ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have heq0 : IsEquilibrium (1 / 2) 0 0 (WithLp.toLp 2 ![0, 0, 0]) := by
    rw [isEquilibrium_collinear_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [collinearForce_def]
    norm_num [abs_of_neg, abs_of_pos]
  have hx1 : (collinearL1 (1 / 2) 0 0) 0 = 0 := by
    have huniq := (existsUnique_collinear_equilibria hμ0 hμ1 le_rfl le_rfl).2.1
    have hL1 := collinearL1_spec hμ0 hμ1 le_rfl le_rfl
    have hvec : collinearL1 (1 / 2) 0 0 = WithLp.toLp 2 ![(collinearL1 (1 / 2) 0 0) 0, 0, 0] := by
      refine PiLp.ext ((forall_fin_three_eq _).mpr ⟨rfl, ?_, ?_⟩)
      · exact collinearL1_one _ _ _
      · exact collinearL1_two _ _ _
    have h0_mem : (0 : ℝ) ∈ Ioo ((1 / 2 : ℝ) - 1) (1 / 2) := by constructor <;> norm_num
    exact huniq.unique ⟨hL1.1, hvec ▸ hL1.2⟩ ⟨h0_mem, heq0⟩
  have hL1_zero : collinearL1 (1 / 2) 0 0 = 0 := by
    refine PiLp.ext ((forall_fin_three_eq _).mpr ⟨hx1, ?_, ?_⟩)
    · exact collinearL1_one _ _ _
    · exact collinearL1_two _ _ _
  have hr1 : triangularRadius₁ 0 0 = 1 := (triangularRadius₁_eq_one_iff le_rfl le_rfl).mpr rfl
  have hr2 : triangularRadius₂ 0 0 = 1 := (triangularRadius₂_eq_one_iff le_rfl le_rfl).mpr rfl
  have hL4 : triangularL4 (1 / 2) 0 0 = WithLp.toLp 2 ![0, Real.sqrt 3 / 2, 0] := by
    have heq := (triangularL4_eq_equilateral_iff (μ := 1 / 2) le_rfl le_rfl).mpr ⟨rfl, rfl⟩
    simpa [sub_self] using heq
  have hfix1 : xzSymmetry (collinearL1 (1 / 2) 0 0, (0 : EuclideanSpace ℝ (Fin 3))) =
      (collinearL1 (1 / 2) 0 0, 0) := by
    refine Prod.ext (PiLp.ext ((forall_fin_three_eq _).mpr ⟨rfl, ?_, rfl⟩)) (by simp)
    simp [collinearL1_one]
  have hswap45 : xzSymmetry (triangularL4 (1 / 2) 0 0, (0 : EuclideanSpace ℝ (Fin 3))) =
      (triangularL5 (1 / 2) 0 0, 0) := by
    refine Prod.ext (PiLp.ext ((forall_fin_three_eq _).mpr ⟨rfl, rfl, ?_⟩)) (by simp)
    simp [triangularL4, triangularL5, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨hL1_zero, hr1, hr2, hL4, hfix1, hswap45⟩

/-- Oblate non-equilateral witness: for $\mu = 1/2$ and $A_1 = A_2 = 1/10 > 0$, both triangular
radii satisfy $r_i < 1$, $r_1^3 + r_2^3 > 1$, and $L_4 \neq (0, \sqrt{3}/2, 0)^\top$. -/
private theorem witness_oblate_nonEquilateral_L4 :
    triangularRadius₁ (1 / 10) (1 / 10) < 1 ∧
      triangularRadius₂ (1 / 10) (1 / 10) < 1 ∧
      1 < triangularRadius₁ (1 / 10) (1 / 10) ^ 3 + triangularRadius₂ (1 / 10) (1 / 10) ^ 3 ∧
      IsEquilibrium (1 / 2) (1 / 10) (1 / 10) (triangularL4 (1 / 2) (1 / 10) (1 / 10)) ∧
      triangularL4 (1 / 2) (1 / 10) (1 / 10) ≠ WithLp.toLp 2 ![0, Real.sqrt 3 / 2, 0] := by
  have hA : (0 : ℝ) ≤ 1 / 10 := by norm_num
  obtain ⟨_, hr1_le, _⟩ := triangularRadius₁_spec hA hA
  obtain ⟨_, hr2_le, _⟩ := triangularRadius₂_spec hA hA
  have hr1_ne : triangularRadius₁ (1 / 10) (1 / 10) ≠ 1 :=
    fun h ↦ by have h0 := (triangularRadius₁_eq_one_iff hA hA).mp h; norm_num at h0
  have hr2_ne : triangularRadius₂ (1 / 10) (1 / 10) ≠ 1 :=
    fun h ↦ by have h0 := (triangularRadius₂_eq_one_iff hA hA).mp h; norm_num at h0
  obtain ⟨hsum, h1⟩ := triangularRadius_cube_sum_ge hA hA
  have heq := (existsUnique_triangular_equilibria (μ := 1 / 2) (A₁ := 1 / 10) (A₂ := 1 / 10)
    (by norm_num) (by norm_num) hA hA).2.2.2.2.2.2.1
  have hneq : triangularL4 (1 / 2) (1 / 10) (1 / 10) ≠
      WithLp.toLp 2 ![0, Real.sqrt 3 / 2, 0] := by
    intro heql
    have hiff : triangularL4 (1 / 2) (1 / 10) (1 / 10) =
        WithLp.toLp 2 ![(1 / 2 : ℝ) - 1 / 2, Real.sqrt 3 / 2, 0] := by
      simpa [sub_self] using heql
    have h00 := (triangularL4_eq_equilateral_iff hA hA).mp hiff
    norm_num at h00
  exact ⟨lt_of_le_of_ne hr1_le hr1_ne, lt_of_le_of_ne hr2_le hr2_ne, h1.trans_le hsum, heq, hneq⟩

end Witnesses

end PaperLib.Dynamics
