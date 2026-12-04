module

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Online Gradient Descent (Zinkevich)

Formalization of projected online gradient descent (OGD) in a real Hilbert space `H` over a
nonempty, closed, convex feasible set `K ⊆ H`, following Zinkevich (2003).

## Main declarations

- `Optimization.ogdStep`, `Optimization.ogdStep_def`, `Optimization.ogdStep_mem`: single projected
  gradient descent step `P_K(w - η • g)` using the Hilbert metric projection `convexProjection`.
- `Optimization.ogdIterate`, `Optimization.ogdIterate_def`, `Optimization.ogdIterate_zero`,
  `Optimization.ogdIterate_succ`, `Optimization.ogdIterate_mem`: discrete-time OGD trajectory
  initialized at `w₀` with gradient sequence `g : ℕ → H`.
- `Optimization.ogdStep_eq_iff_isMinOn`, `Optimization.ogdStep_isMinOn`: proximal quadratic
  variational characterization identifying `ogdStep K η w g` as the unique minimizer over `K` of
  `u ↦ η * ⟪g, u⟫_ℝ + (1 / 2) * ‖u - w‖ ^ 2`.
- `Optimization.ogdStep_norm_sub_sq_le`: one-step potential inequality
  `2 * η * ⟪g, w - u⟫_ℝ ≤ ‖w - u‖ ^ 2 - ‖ogdStep K η w g - u‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2`.
- `Optimization.linear_regret_ogdIterate_le`: Zinkevich's static linear regret bound over horizon
  `T`.
- `Optimization.convex_regret_ogdIterate_le`: static convex regret bound under first-order
  subgradient inequalities.
- `Optimization.linear_regret_ogdIterate_closedBall_zero_le`: specialization to the centered closed
  ball `Metric.closedBall (0 : H) D` initialized at `w₀ = 0`.
- `Optimization.exists_ogdIterate_closedBall_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` in `Metric.closedBall 0 1` exhibiting both interior steps and active
  boundary projection.
-/

public section

open scoped InnerProductSpace

namespace Optimization

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Single step and trajectory definitions -/

/-- Single step of projected online gradient descent on `K ⊆ H` with step size `η : ℝ`, current
iterate `w : H`, and gradient `g : H`, defined by `convexProjection K (w - η • g)`. -/
noncomputable def ogdStep (K : Set H) (η : ℝ) (w g : H) : H :=
  convexProjection K (w - η • g)

/-- Definitional equation for `ogdStep`. -/
theorem ogdStep_def (K : Set H) (η : ℝ) (w g : H) :
    ogdStep K η w g = convexProjection K (w - η • g) :=
  (rfl)

/-- Feasibility of `ogdStep K η w g` whenever `K` is nonempty, closed, and convex. -/
@[simp]
theorem ogdStep_mem {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (η : ℝ) (w g : H) :
    ogdStep K η w g ∈ K :=
  convexProjection_mem hKne hKcl hKconv (w - η • g)

/-- Trajectory of projected online gradient descent initialized at `w₀ : H` with constant step
size `η : ℝ` and gradient sequence `g : ℕ → H`. -/
noncomputable def ogdIterate (K : Set H) (η : ℝ) (w₀ : H) (g : ℕ → H) : ℕ → H
  | 0 => w₀
  | t + 1 => ogdStep K η (ogdIterate K η w₀ g t) (g t)

/-- Definitional equation for `ogdIterate` as a primitive recursion over `ℕ`. -/
theorem ogdIterate_def (K : Set H) (η : ℝ) (w₀ : H) (g : ℕ → H) :
    ogdIterate K η w₀ g = fun t ↦ Nat.rec w₀ (fun k wk ↦ ogdStep K η wk (g k)) t := by
  funext t
  induction t with
  | zero => exact (rfl)
  | succ t ih => simp [ogdIterate, ih]

/-- At time `0`, `ogdIterate K η w₀ g 0` equals the initial point `w₀`. -/
@[simp, grind =]
theorem ogdIterate_zero (K : Set H) (η : ℝ) (w₀ : H) (g : ℕ → H) :
    ogdIterate K η w₀ g 0 = w₀ :=
  (rfl)

/-- One-step recurrence for `ogdIterate`. -/
@[simp, grind =]
theorem ogdIterate_succ (K : Set H) (η : ℝ) (w₀ : H) (g : ℕ → H) (t : ℕ) :
    ogdIterate K η w₀ g (t + 1) = ogdStep K η (ogdIterate K η w₀ g t) (g t) :=
  (rfl)

/-- Every iterate `ogdIterate K η w₀ g t` remains in `K` whenever `K` is nonempty, closed, and
convex and `w₀ ∈ K`. -/
@[simp]
theorem ogdIterate_mem {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (η : ℝ) {w₀ : H} (hw₀ : w₀ ∈ K) (g : ℕ → H) (t : ℕ) :
    ogdIterate K η w₀ g t ∈ K := by
  induction t with
  | zero => exact hw₀
  | succ t _ => exact ogdStep_mem hKne hKcl hKconv η _ _

/-! ### Proximal variational characterization -/

omit [CompleteSpace H] in
private lemma proximal_quad_sub_eq (η : ℝ) (w g v u : H) :
    (η * ⟪g, u⟫_ℝ + (1 / 2 : ℝ) * ‖u - w‖ ^ 2) -
        (η * ⟪g, v⟫_ℝ + (1 / 2 : ℝ) * ‖v - w‖ ^ 2) =
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 - ⟪(w - η • g) - v, u - v⟫_ℝ := by
  have huw : u - w = (u - v) + (v - w) := by abel
  have hnorm : ‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 + 2 * ⟪u - v, v - w⟫_ℝ + ‖v - w‖ ^ 2 := by
    rw [huw, norm_add_sq_real]
  have hinner_g : η * ⟪g, u⟫_ℝ - η * ⟪g, v⟫_ℝ = ⟪η • g, u - v⟫_ℝ := by
    rw [← mul_sub, ← inner_sub_right, real_inner_smul_left]
  have hinner_proj : ⟪(w - η • g) - v, u - v⟫_ℝ =
      -⟪u - v, v - w⟫_ℝ - ⟪η • g, u - v⟫_ℝ := by
    have hsplit : (w - η • g) - v = -(v - w) - η • g := by abel
    rw [hsplit, inner_sub_left, inner_neg_left, real_inner_comm]
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma inner_le_zero_of_le_half_mul_norm_sq {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t < 1 → a ≤ (1 / 2 : ℝ) * t * b) :
    a ≤ 0 := by
  by_contra ha
  push Not at ha
  let t : ℝ := min (1 / 2 : ℝ) (a / (b + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos ha (by linarith))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hbound : a ≤ (1 / 2 : ℝ) * t * b := h t ht0 ht1
  have ht_le : t ≤ a / (b + 1) := min_le_right _ _
  have h1 : (1 / 2 : ℝ) * t * b ≤ (1 / 2 : ℝ) * (a / (b + 1)) * b := by
    nlinarith
  have h2 : (a / (b + 1)) * b < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Proximal minimization characterization of the projected online gradient descent step: on a
nonempty, closed, convex set `K ⊆ H`, `v = ogdStep K η w g` holds if and only if `v ∈ K` and `v`
minimizes `u ↦ η * ⟪g, u⟫_ℝ + (1 / 2) * ‖u - w‖ ^ 2` over `K`. -/
theorem ogdStep_eq_iff_isMinOn {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (η : ℝ) (w g v : H) :
    v = ogdStep K η w g ↔
      v ∈ K ∧ IsMinOn (fun u ↦ η * ⟪g, u⟫_ℝ + (1 / 2 : ℝ) * ‖u - w‖ ^ 2) K v := by
  rw [eq_comm, ogdStep_def, convexProjection_eq_iff_inner_le_zero hKne hKcl hKconv, isMinOn_iff]
  refine and_congr_right fun hvK ↦ ⟨fun hproj u huK ↦ ?_, fun hmin u huK ↦ ?_⟩
  · have hdiff := proximal_quad_sub_eq η w g v u
    have hproj_u := hproj u huK
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by positivity
    linarith
  · refine inner_le_zero_of_le_half_mul_norm_sq (sq_nonneg ‖u - v‖) fun t ht0 ht1 ↦ ?_
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hutK : (1 - t) • v + t • u ∈ K := hKconv hvK huK h1t0 ht0.le (sub_add_cancel 1 t)
    have hut_eq : (1 - t) • v + t • u = v + t • (u - v) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hle := hmin ((1 - t) • v + t • u) hutK
    have hdiff := proximal_quad_sub_eq η w g v ((1 - t) • v + t • u)
    have hut_sub : ((1 - t) • v + t • u) - v = t • (u - v) := by
      rw [hut_eq]
      abel
    rw [hut_sub, norm_smul, Real.norm_of_nonneg ht0.le, inner_smul_right] at hdiff
    have hquad : 0 ≤ (1 / 2 : ℝ) * (t * ‖u - v‖) ^ 2 - t * ⟪(w - η • g) - v, u - v⟫_ℝ := by
      linarith
    have hmul : t * ⟪(w - η • g) - v, u - v⟫_ℝ ≤ t * ((1 / 2 : ℝ) * t * ‖u - v‖ ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht0

/-- The projected online gradient descent step `ogdStep K η w g` is a global minimizer on `K` of
the proximal linear-quadratic surrogate `u ↦ η * ⟪g, u⟫_ℝ + (1 / 2) * ‖u - w‖ ^ 2`. -/
theorem ogdStep_isMinOn {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (η : ℝ) (w g : H) :
    IsMinOn (fun u ↦ η * ⟪g, u⟫_ℝ + (1 / 2 : ℝ) * ‖u - w‖ ^ 2) K (ogdStep K η w g) :=
  ((ogdStep_eq_iff_isMinOn hKne hKcl hKconv η w g (ogdStep K η w g)).mp rfl).2

/-! ### One-step potential inequality and regret bounds -/

/-- Fundamental one-step potential inequality for projected online gradient descent: for any
nonempty, closed, convex set `K ⊆ H`, `w : H`, `u ∈ K`, `η : ℝ`, and `g : H`,
`2 * η * ⟪g, w - u⟫_ℝ ≤ ‖w - u‖ ^ 2 - ‖ogdStep K η w g - u‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2`. -/
theorem ogdStep_norm_sub_sq_le {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (w : H) {u : H} (hu : u ∈ K) (η : ℝ) (g : H) :
    2 * η * ⟪g, w - u⟫_ℝ ≤ ‖w - u‖ ^ 2 - ‖ogdStep K η w g - u‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
  set v : H := ogdStep K η w g
  have hvproj : ⟪(w - η • g) - v, u - v⟫_ℝ ≤ 0 :=
    convexProjection_inner_le_zero hKne hKcl hKconv (w - η • g) hu
  have hproj_split : ⟪w - v, u - v⟫_ℝ ≤ η * ⟪g, u - v⟫_ℝ := by
    have h1 : (w - η • g) - v = (w - v) - η • g := by abel
    rw [h1, inner_sub_left, real_inner_smul_left] at hvproj
    linarith
  have hvu_norm : ‖v - u‖ ^ 2 = ‖w - u‖ ^ 2 - ‖w - v‖ ^ 2 + 2 * ⟪w - v, u - v⟫_ℝ := by
    have hvu : v - u = (w - u) - (w - v) := by abel
    have hwu : w - u = (w - v) - (u - v) := by abel
    have h1 : ‖v - u‖ ^ 2 = ‖w - u‖ ^ 2 - 2 * ⟪w - u, w - v⟫_ℝ + ‖w - v‖ ^ 2 := by
      rw [hvu, norm_sub_sq_real]
    have h2 : ⟪w - u, w - v⟫_ℝ = ‖w - v‖ ^ 2 - ⟪w - v, u - v⟫_ℝ := by
      rw [hwu, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (u - v) (w - v)]
    linarith
  have huv_split : η * ⟪g, u - v⟫_ℝ = η * ⟪g, w - v⟫_ℝ - η * ⟪g, w - u⟫_ℝ := by
    have h1 : u - v = (w - v) - (w - u) := by abel
    rw [h1, inner_sub_right]
    ring
  have hcomp_sq : 0 ≤ ‖(w - v) - η • g‖ ^ 2 := sq_nonneg _
  have hcomp_exp : ‖(w - v) - η • g‖ ^ 2 =
      ‖w - v‖ ^ 2 - 2 * η * ⟪g, w - v⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (w - v) g, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  linarith

/-- Zinkevich's static linear regret bound for projected online gradient descent: for any nonempty,
closed, convex `K ⊆ H`, initial point `w₀ : H`, comparator `u ∈ K`, positive step size `η > 0`,
gradient sequence `g : ℕ → H`, and horizon `T : ℕ`,
`∑ t ∈ Finset.range T, ⟪g t, ogdIterate K η w₀ g t - u⟫_ℝ ≤
  ‖w₀ - u‖ ^ 2 / (2 * η) + ∑ t ∈ Finset.range T, η / 2 * ‖g t‖ ^ 2`. -/
theorem linear_regret_ogdIterate_le {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (w₀ : H) {u : H} (hu : u ∈ K)
    {η : ℝ} (hη : 0 < η) (g : ℕ → H) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪g t, ogdIterate K η w₀ g t - u⟫_ℝ ≤
      ‖w₀ - u‖ ^ 2 / (2 * η) + ∑ t ∈ Finset.range T, η / 2 * ‖g t‖ ^ 2 := by
  have hstep : ∀ t ∈ Finset.range T,
      2 * η * ⟪g t, ogdIterate K η w₀ g t - u⟫_ℝ ≤
        (‖ogdIterate K η w₀ g t - u‖ ^ 2 - ‖ogdIterate K η w₀ g (t + 1) - u‖ ^ 2) +
          η ^ 2 * ‖g t‖ ^ 2 := by
    intro t _
    rw [ogdIterate_succ]
    exact ogdStep_norm_sub_sq_le hKne hKcl hKconv (ogdIterate K η w₀ g t) hu η (g t)
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ ‖ogdIterate K η w₀ g t - u‖ ^ 2) T, ogdIterate_zero] at hsum
  have hnonneg : 0 ≤ ‖ogdIterate K η w₀ g T - u‖ ^ 2 := sq_nonneg _
  have h2η : 0 < 2 * η := by positivity
  have hdiv : ∑ t ∈ Finset.range T, ⟪g t, ogdIterate K η w₀ g t - u⟫_ℝ ≤
      (‖w₀ - u‖ ^ 2 + ∑ t ∈ Finset.range T, η ^ 2 * ‖g t‖ ^ 2) / (2 * η) := by
    rw [le_div_iff₀ h2η, mul_comm]
    linarith
  have hterm : (∑ t ∈ Finset.range T, η ^ 2 * ‖g t‖ ^ 2) / (2 * η) =
      ∑ t ∈ Finset.range T, η / 2 * ‖g t‖ ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hη_ne : η ≠ 0 := hη.ne'
    field_simp
  rw [add_div, hterm] at hdiv
  exact hdiv

/-- Static convex regret bound for projected online gradient descent: if `f t (w_t) - f t u ≤
⟪g t, w_t - u⟫_ℝ` holds along the trajectory for all `t < T` (in particular whenever `g t` is a
subgradient of a convex loss `f t` at `w_t`), then
`∑ t ∈ Finset.range T, (f t (ogdIterate K η w₀ g t) - f t u) ≤
  ‖w₀ - u‖ ^ 2 / (2 * η) + ∑ t ∈ Finset.range T, η / 2 * ‖g t‖ ^ 2`. -/
theorem convex_regret_ogdIterate_le {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (w₀ : H) {u : H} (hu : u ∈ K)
    {η : ℝ} (hη : 0 < η) (f : ℕ → H → ℝ) (g : ℕ → H) (T : ℕ)
    (hsub : ∀ t < T, f t (ogdIterate K η w₀ g t) - f t u ≤
      ⟪g t, ogdIterate K η w₀ g t - u⟫_ℝ) :
    ∑ t ∈ Finset.range T, (f t (ogdIterate K η w₀ g t) - f t u) ≤
      ‖w₀ - u‖ ^ 2 / (2 * η) + ∑ t ∈ Finset.range T, η / 2 * ‖g t‖ ^ 2 := by
  have hsum : ∑ t ∈ Finset.range T, (f t (ogdIterate K η w₀ g t) - f t u) ≤
      ∑ t ∈ Finset.range T, ⟪g t, ogdIterate K η w₀ g t - u⟫_ℝ :=
    Finset.sum_le_sum fun t ht ↦ hsub t (Finset.mem_range.mp ht)
  exact hsum.trans (linear_regret_ogdIterate_le hKne hKcl hKconv w₀ hu hη g T)

/-- Specialization of Zinkevich's linear regret bound to the centered closed ball
`Metric.closedBall (0 : H) D` (`0 ≤ D`) initialized at `w₀ = 0`: for every
`u ∈ Metric.closedBall (0 : H) D`, `0 < η`, and `T : ℕ`,
`∑ t ∈ Finset.range T, ⟪g t, ogdIterate (Metric.closedBall (0 : H) D) η 0 g t - u⟫_ℝ ≤
  D ^ 2 / (2 * η) + ∑ t ∈ Finset.range T, η / 2 * ‖g t‖ ^ 2`. -/
theorem linear_regret_ogdIterate_closedBall_zero_le {D : ℝ} (hD : 0 ≤ D)
    {u : H} (hu : u ∈ Metric.closedBall (0 : H) D)
    {η : ℝ} (hη : 0 < η) (g : ℕ → H) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪g t, ogdIterate (Metric.closedBall (0 : H) D) η 0 g t - u⟫_ℝ ≤
      D ^ 2 / (2 * η) + ∑ t ∈ Finset.range T, η / 2 * ‖g t‖ ^ 2 := by
  have hKne : (Metric.closedBall (0 : H) D).Nonempty := Metric.nonempty_closedBall.mpr hD
  have hKcl : IsClosed (Metric.closedBall (0 : H) D) := Metric.isClosed_closedBall
  have hKconv : Convex ℝ (Metric.closedBall (0 : H) D) := convex_closedBall (0 : H) D
  have hu_norm : ‖(0 : H) - u‖ ≤ D := by
    simpa [dist_eq_norm] using hu
  have hu_sq : ‖(0 : H) - u‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
  have h2η : 0 < 2 * η := by positivity
  have hinit : ‖(0 : H) - u‖ ^ 2 / (2 * η) ≤ D ^ 2 / (2 * η) :=
    div_le_div_of_nonneg_right hu_sq h2η.le
  exact (linear_regret_ogdIterate_le hKne hKcl hKconv 0 hu hη g T).trans (by linarith)

end HilbertSpace

/-! ### Non-vacuity witness -/

section Witness

private lemma convexProjection_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {x : H} (hx : x ∈ K) :
    convexProjection K x = x := by
  rw [convexProjection_eq_iff_inner_le_zero hKne hKcl hKconv]
  refine ⟨hx, fun w _ ↦ ?_⟩
  simp

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` in `Metric.closedBall 0 1`: taking
`w₀ = 0`, step size `η = 1 / 2`, and constant unit gradient `g t = EuclideanSpace.single 0 1`,
the iterates satisfy `w 1 = -(1 / 2) • e₀`, `w 2 = -e₀`, and `w 3 = -e₀` (exercising both
interior gradient steps and active ball projection) while verifying the linear regret bound. -/
theorem exists_ogdIterate_closedBall_witness :
    ∃ (η : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < η ∧
      let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
      let w := ogdIterate K η 0 g
      w 1 ≠ w 0 ∧
      w 2 ≠ w 1 ∧
      w 3 = w 2 ∧
      w 3 ∈ K ∧
      ∀ u ∈ K, ∑ t ∈ Finset.range 3, ⟪g t, w t - u⟫_ℝ ≤
        1 ^ 2 / (2 * η) + ∑ t ∈ Finset.range 3, η / 2 * ‖g t‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hKne : K.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hKcl : IsClosed K := Metric.isClosed_closedBall
  have hKconv : Convex ℝ K := convex_closedBall 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  refine ⟨(1 / 2 : ℝ), fun _ ↦ e₀, by norm_num, ?_⟩
  dsimp only
  have hw0 : ogdIterate K (1 / 2 : ℝ) 0 (fun _ ↦ e₀) 0 = 0 := (rfl)
  have hmem1 : -(1 / 2 : ℝ) • e₀ ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀_norm]
    norm_num
  have hw1 : ogdIterate K (1 / 2 : ℝ) 0 (fun _ ↦ e₀) 1 = -(1 / 2 : ℝ) • e₀ := by
    rw [ogdIterate_succ, hw0, ogdStep_def, zero_sub, ← neg_smul]
    exact convexProjection_eq_self hKne hKcl hKconv hmem1
  have hmem2 : -e₀ ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₀_norm]
  have hw2 : ogdIterate K (1 / 2 : ℝ) 0 (fun _ ↦ e₀) 2 = -e₀ := by
    rw [ogdIterate_succ, hw1, ogdStep_def]
    have hsub : -(1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₀ = -e₀ := by module
    rw [hsub]
    exact convexProjection_eq_self hKne hKcl hKconv hmem2
  have hw3 : ogdIterate K (1 / 2 : ℝ) 0 (fun _ ↦ e₀) 3 = -e₀ := by
    rw [ogdIterate_succ, hw2, ogdStep_def, convexProjection_eq_iff_inner_le_zero hKne hKcl hKconv]
    refine ⟨hmem2, fun u huK ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at huK
    have hu0_abs : |u 0| ≤ 1 :=
      (PiLp.norm_apply_le u (0 : Fin 2)).trans huK
    have hu0_ge : -1 ≤ u 0 := (abs_le.mp hu0_abs).1
    have hdiff : (-e₀ - (1 / 2 : ℝ) • e₀) - (-e₀) = -(1 / 2 : ℝ) • e₀ := by module
    have hudiff : u - (-e₀) = u + e₀ := sub_neg_eq_add u e₀
    rw [hdiff, hudiff, inner_add_right]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    have he₀u : ⟪e₀, u⟫_ℝ = u 0 := by
      dsimp only [e₀]
      simp [EuclideanSpace.inner_single_left]
    rw [he₀u]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hw1, hw0]
    intro hzero
    have hnorm := congrArg norm hzero
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, norm_zero] at hnorm
    norm_num at hnorm
  · rw [hw2, hw1]
    intro heq
    have hsub : (-e₀) - (-(1 / 2 : ℝ) • e₀) = 0 := sub_eq_zero.mpr heq
    have hrewrite : (-e₀) - (-(1 / 2 : ℝ) • e₀) = -(1 / 2 : ℝ) • e₀ := by module
    rw [hrewrite] at hsub
    have hnorm := congrArg norm hsub
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, norm_zero] at hnorm
    norm_num at hnorm
  · rw [hw3, hw2]
  · rw [hw3]
    exact hmem2
  · intro u huK
    exact linear_regret_ogdIterate_closedBall_zero_le zero_le_one huK (by norm_num) _ 3

end Witness

end Optimization
