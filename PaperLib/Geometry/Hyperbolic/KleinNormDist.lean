module

public import PaperLib.Geometry.Hyperbolic.BeltramiKleinKilling
public import PaperLib.Geometry.Hyperbolic.KleinBall

/-!
# Beltrami–Klein Tangent Norm, Straight-Chord Arc Length, and Distance Bounds

Beltrami–Klein tangent norms, closed-ball Euclidean-to-hyperbolic norm comparisons, exact
straight-chord arc-length integration, Lipschitz chord bounds, and the quadratic discriminant
logarithmic distance formula on `PaperLib.Geometry.Hyperbolic.KleinBall E` over any real inner
  product space `E` under
standard Lean axioms.

## Main declarations

- `BeltramiKlein.kleinBallNorm`, `BeltramiKlein.kleinBallNorm_def`,
  `BeltramiKlein.kleinBallNorm_zero_left`, `BeltramiKlein.kleinBallNorm_zero_right`,
  `BeltramiKlein.kleinBallNorm_nonneg`, `BeltramiKlein.kleinBallNorm_pos`,
  `BeltramiKlein.kleinBallNorm_neg`, `BeltramiKlein.kleinBallNorm_smul`,
  `BeltramiKlein.sq_kleinBallNorm`.
- `BeltramiKlein.kleinBallNorm_sq_bounds`, `BeltramiKlein.kleinBallNorm_bounds`:
  uniform comparison bounds on closed concentric balls.
- `BeltramiKlein.intervalIntegrable_kleinBallNorm`,
  `BeltramiKlein.dist_eq_integral_kleinBallNorm`,
  `BeltramiKlein.dist_le_norm_div_one_sub_sq`, `BeltramiKlein.dist_eq_log_discriminant`:
  straight-chord integral formula, Lipschitz upper bound, and quadratic discriminant logarithmic
  distance formula on `PaperLib.Geometry.Hyperbolic.KleinBall E`.
-/

public section
open PaperLib.Geometry.Hyperbolic
open PaperLib.Geometry.Hyperbolic.Hyperboloid

open Set TauCeti
open scoped InnerProductSpace NNReal

namespace BeltramiKlein

/-! ### 1. Beltrami–Klein tangent norm and closed-ball comparison bounds -/

section KleinBallNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Beltrami–Klein tangent norm** `‖v‖_x := √(kleinBallMetric x v v)` at `x : E`. -/
@[expose] noncomputable def kleinBallNorm (x v : E) : ℝ :=
  Real.sqrt (kleinBallMetric x v v)

/-- Definitional unfolding of `kleinBallNorm`. -/
lemma kleinBallNorm_def (x v : E) :
    kleinBallNorm x v = Real.sqrt (kleinBallMetric x v v) := rfl

@[simp, grind =]
theorem kleinBallNorm_zero_left (v : E) : kleinBallNorm (0 : E) v = ‖v‖ := by
  rw [kleinBallNorm_def, kleinBallMetric_zero, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

@[simp, grind =]
theorem kleinBallNorm_zero_right (x : E) : kleinBallNorm x (0 : E) = 0 := by
  rw [kleinBallNorm_def, kleinBallMetric_self, norm_zero, inner_zero_right]; simp

/-- The Beltrami–Klein tangent norm is nonnegative everywhere. -/
theorem kleinBallNorm_nonneg (x v : E) : 0 ≤ kleinBallNorm x v :=
  Real.sqrt_nonneg _

/-- For `‖x‖ < 1` and `v ≠ 0`, `kleinBallNorm x v` is strictly positive. -/
theorem kleinBallNorm_pos {x v : E} (hx : ‖x‖ < 1) (hv : v ≠ 0) : 0 < kleinBallNorm x v :=
  Real.sqrt_pos.mpr (kleinBallMetric_pos hx hv)

/-- Symmetry of `kleinBallNorm` under negation of the tangent vector. -/
theorem kleinBallNorm_neg (x v : E) : kleinBallNorm x (-v) = kleinBallNorm x v := by
  simp [kleinBallNorm_def, kleinBallMetric_self]

/-- Positive homogeneity of `kleinBallNorm` under scalar multiplication of the tangent vector. -/
theorem kleinBallNorm_smul (x : E) (c : ℝ) (v : E) :
    kleinBallNorm x (c • v) = |c| * kleinBallNorm x v := by
  rw [kleinBallNorm_def, kleinBallMetric_self, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, mul_pow, div_eq_mul_inv, div_eq_mul_inv]
  have hfac : c ^ 2 * ‖v‖ ^ 2 * (1 - ‖x‖ ^ 2)⁻¹ + c ^ 2 * ⟪x, v⟫_ℝ ^ 2 * ((1 - ‖x‖ ^ 2) ^ 2)⁻¹ =
      c ^ 2 * (‖v‖ ^ 2 * (1 - ‖x‖ ^ 2)⁻¹ + ⟪x, v⟫_ℝ ^ 2 * ((1 - ‖x‖ ^ 2) ^ 2)⁻¹) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  simp [kleinBallNorm_def, kleinBallMetric_self, div_eq_mul_inv]

/-- For `‖x‖ < 1`, `(kleinBallNorm x v)^2 = kleinBallMetric x v v`. -/
theorem sq_kleinBallNorm {x : E} (hx : ‖x‖ < 1) (v : E) :
    kleinBallNorm x v ^ 2 = kleinBallMetric x v v :=
  Real.sq_sqrt (kleinBallMetric_self_nonneg hx v)

omit [InnerProductSpace ℝ E] in
private lemma one_sub_norm_sq_pos_of_lt {x : E} (hx : ‖x‖ < 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

/-- Squared Euclidean-to-Beltrami–Klein norm comparison on `Metric.closedBall (0 : E) r` for
`0 ≤ r < 1`. -/
theorem kleinBallNorm_sq_bounds {x : E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Metric.closedBall (0 : E) r) (v : E) :
    ‖v‖ ^ 2 ≤ kleinBallNorm x v ^ 2 ∧ kleinBallNorm x v ^ 2 ≤ ‖v‖ ^ 2 / (1 - r ^ 2) ^ 2 := by
  have hxr : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hx1 : ‖x‖ < 1 := hxr.trans_lt hr1
  have hax_pos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_lt hx1
  have har_pos : 0 < 1 - r ^ 2 := by nlinarith
  have har_le_hax : 1 - r ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [sq_kleinBallNorm hx1, kleinBallMetric_self]
  refine ⟨?_, ?_⟩
  · have h1 : ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 / (1 - ‖x‖ ^ 2) :=
      (le_div_iff₀ hax_pos).mpr (by nlinarith [sq_nonneg ‖v‖])
    have h2 : 0 ≤ ⟪x, v⟫_ℝ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2 := by positivity
    linarith
  · have hcs : ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
      simpa only [sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg ⟪x, v⟫_ℝ) (abs_real_inner_le_norm x v) 2
    have hstep1 : ‖v‖ ^ 2 / (1 - ‖x‖ ^ 2) + ⟪x, v⟫_ℝ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2 ≤
        ‖v‖ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2 := by
      have hnum : (1 - ‖x‖ ^ 2) * ‖v‖ ^ 2 + ⟪x, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith
      have hrew : ‖v‖ ^ 2 / (1 - ‖x‖ ^ 2) + ⟪x, v⟫_ℝ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2 =
          ((1 - ‖x‖ ^ 2) * ‖v‖ ^ 2 + ⟪x, v⟫_ℝ ^ 2) / (1 - ‖x‖ ^ 2) ^ 2 := by
        field_simp [hax_pos.ne']
      rw [hrew]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    exact hstep1.trans (by gcongr)

/-- Linear Euclidean-to-Beltrami–Klein norm comparison on `Metric.closedBall (0 : E) r` for
`0 ≤ r < 1`. -/
theorem kleinBallNorm_bounds {x : E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Metric.closedBall (0 : E) r) (v : E) :
    ‖v‖ ≤ kleinBallNorm x v ∧ kleinBallNorm x v ≤ ‖v‖ / (1 - r ^ 2) := by
  obtain ⟨hlo, hhi⟩ := kleinBallNorm_sq_bounds hr0 hr1 hx v
  have har_pos : 0 < 1 - r ^ 2 := by nlinarith
  exact ⟨(sq_le_sq₀ (norm_nonneg v) (kleinBallNorm_nonneg x v)).mp hlo,
    (sq_le_sq₀ (kleinBallNorm_nonneg x v) (div_nonneg (norm_nonneg v) har_pos.le)).mp
      (by rwa [div_pow])⟩

end KleinBallNorm

/-! ### 2. Straight-chord arc length integral, Lipschitz bound, and quadratic distance formula -/

section DistanceFormulas

open PaperLib.Geometry.Hyperbolic.KleinBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_chord_lt_one (u v : KleinBall E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 - t) • u.toBall.1 + t • v.toBall.1‖ < 1 :=
  mem_ball_zero_iff.mp <| convex_ball (0 : E) 1 u.toBall.2 v.toBall.2 (sub_nonneg.mpr ht.2) ht.1
    (by ring)

private lemma continuousOn_kleinBallNorm_chord (u v : KleinBall E) :
    ContinuousOn
      (fun t : ℝ ↦ kleinBallNorm ((1 - t) • u.toBall.1 + t • v.toBall.1) (v.toBall.1 - u.toBall.1))
      (Icc (0 : ℝ) 1) := by
  let γ : ℝ → E := fun t ↦ (1 - t) • u.toBall.1 + t • v.toBall.1
  have hγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let w := v.toBall.1 - u.toBall.1
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ‖γ t‖ ^ 2 ≠ 0 := fun t ht ↦
    (one_sub_norm_sq_pos_of_lt (norm_chord_lt_one u v ht)).ne'
  have hinner : Continuous fun t : ℝ ↦ ⟪γ t, w⟫_ℝ := hγ.inner continuous_const
  have hden_cont : Continuous fun t : ℝ ↦ 1 - ‖γ t‖ ^ 2 :=
    continuous_const.sub ((hγ.norm).pow 2)
  have hmet : ContinuousOn (fun t : ℝ ↦ kleinBallMetric (γ t) w w) (Icc (0 : ℝ) 1) := by
    simp_rw [kleinBallMetric_self]
    exact (continuousOn_const.div hden_cont.continuousOn hden).add
      ((hinner.continuousOn.pow 2).div ((hden_cont.pow 2).continuousOn)
        fun t ht ↦ pow_ne_zero 2 (hden t ht))
  exact hmet.sqrt

/-- The Beltrami–Klein chord integrand `t ↦ kleinBallNorm ((1 - t) • u + t • v) (v - u)` is
interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_kleinBallNorm (u v : KleinBall E) :
    IntervalIntegrable
      (fun t : ℝ ↦ kleinBallNorm ((1 - t) • u.toBall.1 + t • v.toBall.1) (v.toBall.1 - u.toBall.1))
      MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact (continuousOn_kleinBallNorm_chord u v).integrableOn_Icc

private lemma chord_lift_minkowski_eq (u v : KleinBall E) (t : ℝ) :
    let x := u.toBall.1; let y := v.toBall.1
    let ax := 1 - ‖x‖ ^ 2; let ay := 1 - ‖y‖ ^ 2
    let α := (1 - t) * Real.sqrt ax; let β := t * Real.sqrt ay
    let c := Real.cosh (dist u v); let γ := (1 - t) • x + t • y
    (α + β * c) ^ 2 - (β * Real.sinh (dist u v)) ^ 2 = 1 - ‖γ‖ ^ 2 := by
  intro x y ax ay α β c γ
  have hax : 0 < ax := u.one_sub_norm_sq_pos; have hay : 0 < ay := v.one_sub_norm_sq_pos
  have hsax : Real.sqrt ax ≠ 0 := (Real.sqrt_pos.mpr hax).ne'
  have hsay : Real.sqrt ay ≠ 0 := (Real.sqrt_pos.mpr hay).ne'
  have hcosh_val : c = (1 - ⟪x, y⟫_ℝ) / (Real.sqrt ax * Real.sqrt ay) := by
    simp only [c, cosh_dist, Real.sqrt_mul hax.le, ax, ay, x, y]
  have hnorm_γ : ‖γ‖ ^ 2 =
      (1 - t) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - t) * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
    simp only [γ, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
      real_inner_smul_right, mul_pow, sq_abs]
    ring
  have hsinh_sq : Real.sinh (dist u v) ^ 2 = c ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist u v)]
  have hstep : (α + β * c) ^ 2 - (β * Real.sinh (dist u v)) ^ 2 =
      α ^ 2 + 2 * α * β * c + β ^ 2 := by
    rw [show (α + β * c) ^ 2 - (β * Real.sinh (dist u v)) ^ 2 =
      α ^ 2 + 2 * α * β * c + β ^ 2 * (c ^ 2 - Real.sinh (dist u v) ^ 2) by ring, hsinh_sq]
    ring
  rw [hstep, hnorm_γ, hcosh_val]; simp only [α, β]
  have hcross : 2 * ((1 - t) * Real.sqrt ax) * (t * Real.sqrt ay) *
      ((1 - ⟪x, y⟫_ℝ) / (Real.sqrt ax * Real.sqrt ay)) =
      2 * (1 - t) * t * (1 - ⟪x, y⟫_ℝ) := by field_simp [hsax, hsay]
  rw [mul_pow, mul_pow, Real.sq_sqrt hax.le, Real.sq_sqrt hay.le, hcross]
  simp only [ax, ay]; ring

private lemma kleinBallMetric_chord_num_eq (x y : E) (t : ℝ) :
    (1 - ‖(1 - t) • x + t • y‖ ^ 2) * ‖y - x‖ ^ 2 + ⟪(1 - t) • x + t • y, y - x⟫_ℝ ^ 2 =
      (1 - ⟪x, y⟫_ℝ) ^ 2 - (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  have h1 : ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - t) * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2 : ⟪(1 - t) • x + t • y, y - x⟫_ℝ =
      (1 - t) * ⟪x, y⟫_ℝ - (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * ⟪x, y⟫_ℝ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  have h3 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [h1, h2, h3]; ring

/-- **Straight-chord arc-length integral formula**: on `PaperLib.Geometry.Hyperbolic.KleinBall E`,
  the hyperbolic
Cayley–Klein distance `dist u v` equals the path integral of `kleinBallNorm` along the Euclidean
straight chord `t ↦ (1 - t) • u + t • v` for `t ∈ [0, 1]`. -/
theorem dist_eq_integral_kleinBallNorm (u v : KleinBall E) :
    dist u v =
      ∫ t in (0 : ℝ)..1,
        kleinBallNorm ((1 - t) • u.toBall.1 + t • v.toBall.1) (v.toBall.1 - u.toBall.1) := by
  rcases eq_or_ne u v with rfl | huv
  · simp [dist_self]
  let x := u.toBall.1; let y := v.toBall.1
  let ax := 1 - ‖x‖ ^ 2; let ay := 1 - ‖y‖ ^ 2; let L := dist u v
  have hL : 0 < L := dist_pos.mpr huv
  have hax : 0 < ax := u.one_sub_norm_sq_pos; have hay : 0 < ay := v.one_sub_norm_sq_pos
  have hsax_pos : 0 < Real.sqrt ax := Real.sqrt_pos.mpr hax
  have hsay_pos : 0 < Real.sqrt ay := Real.sqrt_pos.mpr hay
  have hshL_pos : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  let D : ℝ → ℝ := fun t ↦ (1 - t) * Real.sqrt ax + t * Real.sqrt ay * Real.cosh L
  let N : ℝ → ℝ := fun t ↦ t * Real.sqrt ay * Real.sinh L
  let Q : ℝ → ℝ := fun t ↦ N t / D t
  let F : ℝ → ℝ := fun t ↦ Real.artanh (Q t)
  have hD_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < D t := fun t ht ↦ by
    have h1 : 0 ≤ (1 - t) * Real.sqrt ax := mul_nonneg (sub_nonneg.mpr ht.2) hsax_pos.le
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [D, hsax_pos]
    · linarith [mul_pos (mul_pos ht0 hsay_pos) (Real.cosh_pos L)]
  have hN_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ N t := fun t ht ↦
    mul_nonneg (mul_nonneg ht.1 hsay_pos.le) hshL_pos.le
  have hD_sq_sub : ∀ t : ℝ, D t ^ 2 - N t ^ 2 = 1 - ‖(1 - t) • x + t • y‖ ^ 2 := fun t ↦ by
    simpa only [D, N, L, ax, ay, x, y] using chord_lift_minkowski_eq u v t
  have hD_sq_sub_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < D t ^ 2 - N t ^ 2 := fun t ht ↦ by
    rw [hD_sq_sub t]; exact one_sub_norm_sq_pos_of_lt (norm_chord_lt_one u v ht)
  have hQ_mem : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have hDp := hD_pos t ht; have hsub := hD_sq_sub_pos t ht
    have hN_lt_D : N t < D t := (sq_lt_sq₀ (hN_nonneg t ht) hDp.le).mp (by linarith)
    exact ⟨lt_of_lt_of_le (by norm_num) (div_nonneg (hN_nonneg t ht) hDp.le),
      (div_lt_one hDp).mpr hN_lt_D⟩
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (kleinBallNorm ((1 - t) • x + t • y) (y - x)) t := fun t ht ↦ by
    have hDp := hD_pos t ht; have hγ_lt := norm_chord_lt_one u v ht
    have haγ : 0 < 1 - ‖(1 - t) • x + t • y‖ ^ 2 := one_sub_norm_sq_pos_of_lt hγ_lt
    have hD_deriv : HasDerivAt D (Real.sqrt ay * Real.cosh L - Real.sqrt ax) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.sqrt ax) (-Real.sqrt ax) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).mul_const (Real.sqrt ax)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * (Real.sqrt ay * Real.cosh L))
          (Real.sqrt ay * Real.cosh L) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sqrt ay * Real.cosh L)
      convert h1.add h2 using 1
      · ext s; simp [D, mul_assoc]
      · ring
    have hN_deriv : HasDerivAt N (Real.sqrt ay * Real.sinh L) t := by
      simpa [N, mul_assoc] using (hasDerivAt_id t).mul_const (Real.sqrt ay * Real.sinh L)
    have hQ_deriv : HasDerivAt Q
        ((Real.sqrt ay * Real.sinh L * D t - N t * (Real.sqrt ay * Real.cosh L - Real.sqrt ax)) /
          D t ^ 2) t := hN_deriv.div hD_deriv hDp.ne'
    have hQ_num : Real.sqrt ay * Real.sinh L * D t -
        N t * (Real.sqrt ay * Real.cosh L - Real.sqrt ax) =
        Real.sqrt ax * Real.sqrt ay * Real.sinh L := by simp only [D, N]; ring
    rw [hQ_num] at hQ_deriv
    have hF_deriv := (Real.hasDerivAt_artanh (hQ_mem t ht)).comp t hQ_deriv
    have hval_deriv :
        (1 - Q t ^ 2)⁻¹ * (Real.sqrt ax * Real.sqrt ay * Real.sinh L / D t ^ 2) =
          kleinBallNorm ((1 - t) • x + t • y) (y - x) := by
      have hQ_sq : 1 - Q t ^ 2 = (1 - ‖(1 - t) • x + t • y‖ ^ 2) / D t ^ 2 := by
        simp only [Q]; rw [← hD_sq_sub t]; field_simp [hDp.ne']
      have hnum_sq : (Real.sqrt ax * Real.sqrt ay * Real.sinh L) ^ 2 =
          (1 - ⟪x, y⟫_ℝ) ^ 2 - ax * ay := by
        have hs : Real.sinh L ^ 2 = Real.cosh L ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq L]
        have hc : Real.cosh L = (1 - ⟪x, y⟫_ℝ) / (Real.sqrt ax * Real.sqrt ay) := by
          simp only [L, cosh_dist, Real.sqrt_mul hax.le, ax, ay, x, y]
        rw [mul_pow, mul_pow, Real.sq_sqrt hax.le, Real.sq_sqrt hay.le, hs, hc]
        field_simp [hsax_pos.ne', hsay_pos.ne']
        rw [Real.sq_sqrt hax.le, Real.sq_sqrt hay.le]
      have h_eq : (1 - Q t ^ 2)⁻¹ * (Real.sqrt ax * Real.sqrt ay * Real.sinh L / D t ^ 2) =
          Real.sqrt ax * Real.sqrt ay * Real.sinh L / (1 - ‖(1 - t) • x + t • y‖ ^ 2) := by
        rw [hQ_sq, inv_div]; field_simp [hDp.ne', haγ.ne']
      rw [h_eq]
      refine (sq_eq_sq₀ (div_nonneg (by positivity) haγ.le) (kleinBallNorm_nonneg _ _)).mp ?_
      rw [div_pow, hnum_sq, sq_kleinBallNorm hγ_lt, kleinBallMetric_self,
        ← kleinBallMetric_chord_num_eq x y t]
      change ((1 - ‖(1 - t) • x + t • y‖ ^ 2) * ‖y - x‖ ^ 2 +
          ⟪(1 - t) • x + t • y, y - x⟫_ℝ ^ 2) / (1 - ‖(1 - t) • x + t • y‖ ^ 2) ^ 2 =
        ‖y - x‖ ^ 2 / (1 - ‖(1 - t) • x + t • y‖ ^ 2) +
          ⟪(1 - t) • x + t • y, y - x⟫_ℝ ^ 2 / (1 - ‖(1 - t) • x + t • y‖ ^ 2) ^ 2
      field_simp [haγ.ne']
    exact hval_deriv ▸ hF_deriv
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht)) (intervalIntegrable_kleinBallNorm u v)
  have hF0 : F 0 = 0 := by simp [F, Q, N]
  have hF1 : F 1 = L := by
    have hQ1 : Q 1 = Real.tanh L := by
      simp only [Q, D, N, sub_self, zero_mul, zero_add, one_mul, Real.tanh_eq_sinh_div_cosh]
      field_simp [hsay_pos.ne', (Real.cosh_pos L).ne']
    simp only [F, hQ1, Real.artanh_tanh]
  linarith

/-- **Closed-ball Lipschitz bound** for the Beltrami–Klein metric: for `0 ≤ r < 1` and
`u, v ∈ Metric.closedBall 0 r`, `dist u v ≤ ‖u.toBall.1 - v.toBall.1‖ / (1 - r ^ 2)`. -/
theorem dist_le_norm_div_one_sub_sq {u v : KleinBall E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : u.toBall.1 ∈ Metric.closedBall (0 : E) r)
    (hv : v.toBall.1 ∈ Metric.closedBall (0 : E) r) :
    dist u v ≤ ‖u.toBall.1 - v.toBall.1‖ / (1 - r ^ 2) := by
  rw [dist_eq_integral_kleinBallNorm]
  have hle : ∫ t in (0 : ℝ)..1,
      kleinBallNorm ((1 - t) • u.toBall.1 + t • v.toBall.1) (v.toBall.1 - u.toBall.1) ≤
      ∫ _t in (0 : ℝ)..1, ‖v.toBall.1 - u.toBall.1‖ / (1 - r ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_kleinBallNorm u v) intervalIntegrable_const fun t ht ↦ ?_
    have hmem : (1 - t) • u.toBall.1 + t • v.toBall.1 ∈ Metric.closedBall (0 : E) r :=
      (convex_closedBall (0 : E) r) hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact (kleinBallNorm_bounds hr0 hr1 hmem (v.toBall.1 - u.toBall.1)).2
  rw [intervalIntegral.integral_const, sub_zero, one_smul, norm_sub_rev] at hle
  exact hle

/-- **Quadratic discriminant logarithmic distance formula** on
  `PaperLib.Geometry.Hyperbolic.KleinBall E`: for distinct
`u ≠ v`, writing `x = u.toBall.1`, `y = v.toBall.1`, `a = ‖y - x‖ ^ 2`, `b = 2 * ⟪x, y - x⟫_ℝ`,
`c = ‖x‖ ^ 2 - 1`, and `Δ = b ^ 2 - 4 * a * c`, we have `0 < Δ`, `0 < √Δ - b - 2 * c`,
`0 < 4 * c ^ 2 + 4 * a * c + 4 * b * c`, and `dist u v =
Real.log (√Δ - b - 2 * c) - (1 / 2) * Real.log (4 * c ^ 2 + 4 * a * c + 4 * b * c)`. -/
theorem dist_eq_log_discriminant {u v : KleinBall E} (huv : u ≠ v) :
    let x := u.toBall.1; let y := v.toBall.1
    let a := ‖y - x‖ ^ 2; let b := 2 * ⟪x, y - x⟫_ℝ; let c := ‖x‖ ^ 2 - 1
    let Δ := b ^ 2 - 4 * a * c
    0 < Δ ∧ 0 < Real.sqrt Δ - b - 2 * c ∧ 0 < 4 * c ^ 2 + 4 * a * c + 4 * b * c ∧
      dist u v = Real.log (Real.sqrt Δ - b - 2 * c) -
        (1 / 2) * Real.log (4 * c ^ 2 + 4 * a * c + 4 * b * c) := by
  intro x y a b c Δ
  have hxy : y - x ≠ 0 := sub_ne_zero.mpr fun h ↦ huv (ext h.symm)
  have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hxy)
  have hc_neg : c < 0 := by linarith [u.one_sub_norm_sq_pos]
  have hΔ_pos : 0 < Δ := by
    have h4ac : 0 < -(4 * a * c) := by nlinarith
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    dsimp only [Δ]; linarith
  have habc_eq : a + b + c = ‖y‖ ^ 2 - 1 := by
    have hny : ‖y‖ ^ 2 = ‖x + (y - x)‖ ^ 2 := by rw [add_sub_cancel]
    rw [hny, norm_add_sq_real]; simp only [a, b, c]; ring
  have hprod_eq : 4 * c ^ 2 + 4 * a * c + 4 * b * c = 4 * (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    have hc4 : 4 * c ^ 2 + 4 * a * c + 4 * b * c = 4 * c * (a + b + c) := by ring
    rw [hc4, habc_eq]; simp only [c]; ring
  have hprod_pos : 0 < 4 * c ^ 2 + 4 * a * c + 4 * b * c := by
    rw [hprod_eq]
    exact mul_pos (mul_pos (by norm_num) u.one_sub_norm_sq_pos) v.one_sub_norm_sq_pos
  have hneg_b_2c : -b - 2 * c = 2 * (1 - ⟪x, y⟫_ℝ) := by
    simp only [b, c]; rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hneg_b_2c_pos : 0 < -b - 2 * c := by
    rw [hneg_b_2c]
    have hcs := abs_real_inner_le_norm x y
    have h1 : ⟪x, y⟫_ℝ < 1 := by
      have hx1 := u.norm_lt_one; have hy1 := v.norm_lt_one
      nlinarith [le_abs_self ⟪x, y⟫_ℝ, norm_nonneg x, norm_nonneg y]
    linarith
  have hsqrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hnum_pos : 0 < Real.sqrt Δ - b - 2 * c := by linarith
  have hΔ_diff : (-b - 2 * c) ^ 2 - Δ = 4 * c ^ 2 + 4 * a * c + 4 * b * c := by
    simp only [Δ]; ring
  have hΔ_norm_eq : Δ = 4 * ((1 - ⟪x, y⟫_ℝ) ^ 2 - (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    have hsq1 : (-b - 2 * c) ^ 2 = 4 * (1 - ⟪x, y⟫_ℝ) ^ 2 := by rw [hneg_b_2c]; ring
    linarith [hsq1, hprod_eq, hΔ_diff]
  let q : ℝ := (1 - ⟪x, y⟫_ℝ) / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))
  have hden_pos : 0 < Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos)
  have hq_sqrt : Real.sqrt (q ^ 2 - 1) =
      Real.sqrt Δ / Real.sqrt (4 * c ^ 2 + 4 * a * c + 4 * b * c) := by
    have hinside : q ^ 2 - 1 = Δ / (4 * c ^ 2 + 4 * a * c + 4 * b * c) := by
      have hax_ne : 1 - ‖x‖ ^ 2 ≠ 0 := u.one_sub_norm_sq_pos.ne'
      have hay_ne : 1 - ‖y‖ ^ 2 ≠ 0 := v.one_sub_norm_sq_pos.ne'
      have hmul_ne : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≠ 0 := mul_ne_zero hax_ne hay_ne
      simp only [q]
      rw [div_pow, Real.sq_sqrt (mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos).le,
        hprod_eq, hΔ_norm_eq]
      change ((1 - ⟪x, y⟫_ℝ) ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) - 1) =
        (4 * ((1 - ⟪x, y⟫_ℝ) ^ 2 - (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) /
          (4 * (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))
      field_simp [hmul_ne]
    rw [hinside, Real.sqrt_div hΔ_pos.le]
  have hq_val : q = (-b - 2 * c) / Real.sqrt (4 * c ^ 2 + 4 * a * c + 4 * b * c) := by
    simp only [q]
    rw [hprod_eq, show (4 : ℝ) * (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) =
        4 * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), hneg_b_2c]
    field_simp [hden_pos.ne']
  have hdist_eq : dist u v =
      Real.log (Real.sqrt Δ - b - 2 * c) -
        (1 / 2) * Real.log (4 * c ^ 2 + 4 * a * c + 4 * b * c) := by
    have har : dist u v = Real.arcosh q := dist_eq u v
    rw [har, Real.arcosh, hq_sqrt, hq_val, ← add_div,
      Real.log_div (by linarith) (Real.sqrt_pos.mpr hprod_pos).ne', Real.log_sqrt hprod_pos.le,
      show -b - 2 * c + Real.sqrt Δ = Real.sqrt Δ - b - 2 * c by ring, one_div,
      div_eq_mul_inv, mul_comm (Real.log _)]
  exact ⟨hΔ_pos, hnum_pos, hprod_pos, hdist_eq⟩

end DistanceFormulas

end BeltramiKlein
