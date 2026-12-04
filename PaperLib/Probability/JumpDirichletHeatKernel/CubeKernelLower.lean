module

public import PaperLib.Probability.JumpDirichletHeatKernel.IntervalHeatKernel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cone Geometry and Cube Brownian Dirichlet Heat Kernels

Geometry and product Brownian cube heat-kernel infrastructure for uniform-cone and convex domains:

* `convex_hasUniformConeCondition` and `ball_subset_puncturedConeSet_axis`: every nonempty bounded
  open convex domain satisfies the uniform cone condition, and axis balls stay inside
  `puncturedConeSet`.
* `openCube`, `cubeDirichletKernel`, and its positivity, domination by
  `gaussianWholeSpaceKernel`, exact Chapman–Kolmogorov identity, parabolic scaling lower bound,
  and set-integral Chapman–Kolmogorov identity.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Convex-to-Cone Reduction and Cone Axis Balls -/

section ConeGeometry

/-- Every nonempty bounded open convex set $D$ in a real inner product space satisfies
`ProbabilityTheory.HasUniformConeCondition` for some $\varepsilon > 0$. -/
theorem convex_hasUniformConeCondition {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {D : Set F}
    (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hconv : Convex ℝ D) : ∃ ε : ℝ, HasUniformConeCondition D ε := by
  obtain ⟨x₀, hx₀⟩ := hD_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open x₀ hx₀
  obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_ball x₀
  let R : ℝ := max R₀ r
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos (le_max_right R₀ r)
  have hD_sub_R : D ⊆ Metric.ball x₀ R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ r))
  let ε : ℝ := min (Real.pi / 4) (min (r / 4) (r / (4 * R)))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_pi4 : ε ≤ Real.pi / 4 := min_le_left _ _
  have hε_r4 : ε ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_r4R : ε ≤ r / (4 * R) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε_pos, hε_pi4.trans (by linarith [Real.pi_pos]), fun x hx ↦ ?_⟩
  have hx_notD : x ∉ D := by
    have h2 := hx.2
    rwa [hD_open.interior_eq] at h2
  have hx_cl : x ∈ closure D := hx.1
  let L : ℝ := ‖x₀ - x‖
  have hL_ge : r ≤ L := by
    by_contra hlt
    push Not at hlt
    exact hx_notD (hr_sub (by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]))
  have hL_pos : 0 < L := lt_of_lt_of_le hr_pos hL_ge
  have hL_le : L ≤ R := by
    have hcl_sub : closure D ⊆ Metric.closedBall x₀ R :=
      closure_minimal (hD_sub_R.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    have hmem := hcl_sub hx_cl
    rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
  let ξ : F := L⁻¹ • (x₀ - x)
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  refine ⟨ξ, hξ_norm, fun y hy z hz ↦ ?_⟩
  rcases hy with ⟨hy_cl, hy_ball⟩
  rcases hz with ⟨hcos, hz_pos, hz_lt⟩
  let w : F := ‖z - y‖⁻¹ • (z - y)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  have hinner_ge : Real.cos ε ≤ ⟪w, ξ⟫ := by
    rw [inner_smul_left, RCLike.conj_to_real]
    have h1 := mul_le_mul_of_nonneg_left hcos (inv_nonneg.mpr hz_pos.le)
    rwa [← mul_assoc, mul_comm ‖z - y‖⁻¹ (Real.cos ε), mul_assoc,
      inv_mul_cancel₀ hz_pos.ne', mul_one] at h1
  have h_one_sub_cos : 1 - Real.cos ε ≤ ε ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := ε)]
  have hwξ_sq : ‖w - ξ‖ ^ 2 ≤ ε ^ 2 := by
    rw [norm_sub_sq_real, hw_norm, hξ_norm]; nlinarith
  have hwξ : ‖w - ξ‖ ≤ ε := by
    nlinarith [norm_nonneg (w - ξ), sq_nonneg (‖w - ξ‖ - ε)]
  let lam : ℝ := ‖z - y‖ / L
  have hlam_pos : 0 < lam := div_pos hz_pos hL_pos
  have hlam_lt : lam < 1 := by
    rw [div_lt_one hL_pos]
    calc ‖z - y‖ < ε := hz_lt
      _ ≤ r / 4 := hε_r4
      _ < r := by linarith
      _ ≤ L := hL_ge
  let p : F := y + L • w
  have hp_ball : p ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp : p - x₀ = (y - x) + L • (w - ξ) := by
      have hLξ : L • ξ = x₀ - x := by
        simp only [ξ, smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
      simp only [p, smul_sub, hLξ]; abel
    rw [hdecomp]
    have hyx : ‖y - x‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hLw : ‖L • (w - ξ)‖ ≤ r / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hL_pos.le]
      calc L * ‖w - ξ‖ ≤ R * ε := mul_le_mul hL_le hwξ (norm_nonneg _) hR_pos.le
        _ ≤ R * (r / (4 * R)) := mul_le_mul_of_nonneg_left hε_r4R hR_pos.le
        _ = r / 4 := by field_simp [hR_pos.ne']
    calc ‖(y - x) + L • (w - ξ)‖ ≤ ‖y - x‖ + ‖L • (w - ξ)‖ := norm_add_le _ _
      _ < ε + r / 4 := add_lt_add_of_lt_of_le hyx hLw
      _ ≤ r / 4 + r / 4 := by linarith
      _ < r := by linarith
  have hp_mem : p ∈ D := hr_sub hp_ball
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hD_open p hp_mem
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  obtain ⟨y', hy'D, hy'dist⟩ :=
    Metric.mem_closure_iff.mp hy_cl (lam / (1 - lam) * ρ) (by positivity)
  let p' : F := p + ((1 - lam) / lam) • (y - y')
  have hp'D : p' ∈ D := by
    refine hρ_sub ?_
    rw [Metric.mem_ball, dist_eq_norm, show p' - p = ((1 - lam) / lam) • (y - y') by simp [p'],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hyy' : ‖y - y'‖ < lam / (1 - lam) * ρ := by rwa [dist_eq_norm] at hy'dist
    calc (1 - lam) / lam * ‖y - y'‖
        < (1 - lam) / lam * (lam / (1 - lam) * ρ) :=
          mul_lt_mul_of_pos_left hyy' (by positivity)
      _ = ρ := by field_simp [hlam_pos.ne', h1lam_pos.ne']
  have hz_combo : z = (1 - lam) • y' + lam • p' := by
    have hLw : (lam * L) • w = z - y := by
      dsimp only [lam, w]
      rw [smul_smul, show ‖z - y‖ / L * L * ‖z - y‖⁻¹ = 1 by field_simp [hL_pos.ne', hz_pos.ne'],
        one_smul]
    have hterm : lam • ((1 - lam) / lam) • (y - y') = (1 - lam) • (y - y') := by
      rw [smul_smul, show lam * ((1 - lam) / lam) = 1 - lam by field_simp [hlam_pos.ne']]
    have hstep : (1 - lam) • y' + lam • p' = y + (lam * L) • w := by
      dsimp only [p', p]
      rw [smul_add, smul_add, hterm, smul_smul, smul_sub, sub_smul, one_smul, sub_smul, one_smul]
      abel
    rw [hstep, hLw, add_sub_cancel]
  rw [hz_combo]
  exact hconv hy'D hp'D h1lam_pos.le hlam_pos.le (sub_add_cancel 1 lam)

/-- An open ball of radius $(\sin\varepsilon / 2)\,s$ around an axis point $y + s \xi$ ($0 < s \le
\varepsilon / 2$) lies inside `puncturedConeSet y ξ ε`. -/
theorem ball_subset_puncturedConeSet_axis {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {y ξ : F} {ε s : ℝ}
    (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) (hξ : ‖ξ‖ = 1)
    (hs0 : 0 < s) (hs : s ≤ ε / 2) :
    Metric.ball (y + s • ξ) (Real.sin ε / 2 * s) ⊆ puncturedConeSet y ξ ε := by
  intro z hz
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (hεpi.trans_lt (by linarith [Real.pi_pos]))
  have hsin_le : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hεpi⟩
  let v : F := z - (y + s • ξ)
  have hv : ‖v‖ < Real.sin ε / 2 * s := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hzy : z - y = s • ξ + v := by dsimp only [v]; abel
  have hnorm_ge : s / 2 < ‖z - y‖ := by
    have htri : s ≤ ‖z - y‖ + ‖v‖ := by
      calc s = ‖s • ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le, hξ, mul_one]
        _ = ‖(z - y) + (-v)‖ := by rw [hzy, add_neg_cancel_right]
        _ ≤ ‖z - y‖ + ‖-v‖ := norm_add_le _ _
        _ = ‖z - y‖ + ‖v‖ := by rw [norm_neg]
    nlinarith
  have hnorm_lt : ‖z - y‖ < ε := by
    have htri := norm_add_le (s • ξ) v
    rw [norm_smul, Real.norm_of_nonneg hs0.le, hξ, mul_one, ← hzy] at htri
    nlinarith
  have hinner_ge : ⟪z - y, ξ⟫ ≥ s - ‖v‖ := by
    rw [hzy, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hξ, one_pow, mul_one]
    have hcs := abs_real_inner_le_norm v ξ
    rw [hξ, mul_one] at hcs
    linarith [neg_abs_le ⟪v, ξ⟫]
  have hcos_sq : Real.cos ε ^ 2 * ‖z - y‖ ^ 2 ≤ ⟪z - y, ξ⟫ ^ 2 := by
    have hdecomp : ‖z - y‖ ^ 2 - ⟪z - y, ξ⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖(z - y) - ⟪z - y, ξ⟫ • ξ‖ ^ 2 = ‖z - y‖ ^ 2 - ⟪z - y, ξ⟫ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hξ, mul_one, sq_abs]
        ring
      have h2 : ‖(z - y) - ⟪z - y, ξ⟫ • ξ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have horth : ⟪(z - y) - ⟪z - y, ξ⟫ • ξ, (⟪z - y, ξ⟫ - s) • ξ⟫ = 0 := by
          have h0 : ⟪(z - y) - ⟪z - y, ξ⟫ • ξ, ξ⟫ = 0 := by
            simp [inner_sub_left, inner_smul_left, hξ]
          rw [inner_smul_right, h0, mul_zero]
        have hv_eq : v = ((z - y) - ⟪z - y, ξ⟫ • ξ) + (⟪z - y, ξ⟫ - s) • ξ := by
          rw [hzy, sub_smul]; abel
        have hpyth : ‖v‖ ^ 2 = ‖(z - y) - ⟪z - y, ξ⟫ • ξ‖ ^ 2 + ‖(⟪z - y, ξ⟫ - s) • ξ‖ ^ 2 := by
          conv_lhs => rw [hv_eq]
          rw [norm_add_sq_real, horth]; ring
        linarith [sq_nonneg ‖(⟪z - y, ξ⟫ - s) • ξ‖]
      linarith
    have hsin_sq : Real.cos ε ^ 2 = 1 - Real.sin ε ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ε]
    have hvv : ‖v‖ ^ 2 ≤ Real.sin ε ^ 2 * ‖z - y‖ ^ 2 := by
      have h1 : ‖v‖ ≤ Real.sin ε * ‖z - y‖ := by nlinarith
      nlinarith [norm_nonneg v, norm_nonneg (z - y)]
    rw [hsin_sq]; nlinarith
  have hinner_nn : 0 ≤ ⟪z - y, ξ⟫ := by nlinarith
  have hcos_le : Real.cos ε * ‖z - y‖ ≤ ⟪z - y, ξ⟫ := by
    nlinarith [mul_nonneg hcos_nn (norm_nonneg (z - y)),
      sq_nonneg (Real.cos ε * ‖z - y‖ - ⟪z - y, ξ⟫)]
  exact ⟨hcos_le, by linarith, hnorm_lt⟩

end ConeGeometry

/-! ### 2. $d$-Dimensional Cube Brownian Dirichlet Heat Kernel -/

section CubeDirichletKernel

/-- Open $\ell^\infty$ cube $Q(x_0, a)$ of radius $a$ centered at $x_0$. -/
def openCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - x₀ i| < a}

/-- Openness of `openCube x₀ a`. -/
theorem isOpen_openCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    IsOpen (openCube x₀ a) := by
  have heq : openCube x₀ a = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i - x₀ i| < a} := by
    ext x; simp [openCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((EuclideanSpace.proj i).continuous.sub continuous_const).abs continuous_const

/-- Boundedness of `openCube x₀ a`. -/
theorem isBounded_openCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    Bornology.IsBounded (openCube x₀ a) := by
  refine (Metric.isBounded_ball (x := x₀) (r := max a 0 * Real.sqrt d + 1)).subset fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [PiLp.sub_apply]
  have hsq : ∑ i : Fin d, ‖x i - x₀ i‖ ^ 2 ≤ (max a 0) ^ 2 * d := by
    calc ∑ i : Fin d, ‖x i - x₀ i‖ ^ 2
        ≤ ∑ _i : Fin d, (max a 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          have h1 : |x i - x₀ i| ≤ max a 0 := (hx i).le.trans (le_max_left _ _)
          nlinarith [abs_nonneg (x i - x₀ i)]
      _ = (max a 0) ^ 2 * d := by simp [mul_comm]
  have hsqrt : Real.sqrt (∑ i : Fin d, ‖x i - x₀ i‖ ^ 2) ≤ max a 0 * Real.sqrt d := by
    calc Real.sqrt (∑ i : Fin d, ‖x i - x₀ i‖ ^ 2)
        ≤ Real.sqrt ((max a 0) ^ 2 * d) := Real.sqrt_le_sqrt hsq
      _ = max a 0 * Real.sqrt d := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_max_right _ _)]
  linarith

/-- Euclidean ball $B(x_0, a)$ is contained in `openCube x₀ a`. -/
theorem ball_subset_openCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    Metric.ball x₀ a ⊆ openCube x₀ a := fun x hx i ↦ by
  have h1 : ‖x i - x₀ i‖ ≤ ‖x - x₀‖ := by
    simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (x - x₀) i
  rw [Real.norm_eq_abs] at h1
  exact h1.trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hx)

/-- Closure of `openCube x₀ a` is contained in the open ball $B(x_0, R)$ whenever
$a \sqrt{d} < R$ and $a > 0$. -/
theorem closure_openCube_subset_ball {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {a R : ℝ}
    (ha : 0 < a) (hR : a * Real.sqrt d < R) :
    closure (openCube x₀ a) ⊆ Metric.ball x₀ R := by
  have hsub : openCube x₀ a ⊆ Metric.closedBall x₀ (a * Real.sqrt d) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply]
    have hsq : ∑ i : Fin d, ‖x i - x₀ i‖ ^ 2 ≤ a ^ 2 * d := by
      calc ∑ i : Fin d, ‖x i - x₀ i‖ ^ 2
          ≤ ∑ _i : Fin d, a ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; nlinarith [hx i, abs_nonneg (x i - x₀ i)]
        _ = a ^ 2 * d := by simp [mul_comm]
    calc Real.sqrt (∑ i : Fin d, ‖x i - x₀ i‖ ^ 2)
        ≤ Real.sqrt (a ^ 2 * d) := Real.sqrt_le_sqrt hsq
      _ = a * Real.sqrt d := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  exact (closure_minimal hsub Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball hR)

/-- Product Brownian Dirichlet heat kernel on the open cube $Q(x_0, a) \subset \mathbb{R}^d$. -/
noncomputable def cubeDirichletKernel {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (a t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, dirichlet1DKernel a t (x i - x₀ i) (y i - x₀ i)

/-- Strict positivity of `cubeDirichletKernel` on `openCube x₀ a`. -/
theorem cubeDirichletKernel_pos {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openCube x₀ a) (hy : y ∈ openCube x₀ a) :
    0 < cubeDirichletKernel x₀ a t x y :=
  Finset.prod_pos fun i _ ↦
    dirichlet1DKernel_pos ha ht (abs_lt.mp (hx i)) (abs_lt.mp (hy i))

/-- Nonnegativity of `cubeDirichletKernel` on `openCube x₀ a`. -/
theorem cubeDirichletKernel_nonneg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openCube x₀ a) (hy : y ∈ openCube x₀ a) :
    0 ≤ cubeDirichletKernel x₀ a t x y :=
  (cubeDirichletKernel_pos x₀ ha ht hx hy).le

/-- Joint continuity of `(t, x, y) ↦ cubeDirichletKernel x₀ a t x y` on `(0, ∞) × ℝ^d × ℝ^d`. -/
theorem continuousOn_cubeDirichletKernel {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cubeDirichletKernel x₀ a q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (univ ×ˢ univ)) := by
  unfold cubeDirichletKernel
  have hterm : ∀ i : Fin d, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dirichlet1DKernel a q.1 (q.2.1 i - x₀ i) (q.2.2 i - x₀ i))
      (Ioi 0 ×ˢ (univ ×ˢ univ)) := fun i ↦
    (continuousOn_dirichlet1DKernel ha).comp
      (continuous_fst.prodMk
        (((EuclideanSpace.proj i).continuous.comp
            (continuous_fst.comp continuous_snd) |>.sub continuous_const).prodMk
          ((EuclideanSpace.proj i).continuous.comp
            (continuous_snd.comp continuous_snd) |>.sub continuous_const))).continuousOn
      (fun q hq ↦ ⟨hq.1, trivial, trivial⟩)
  refine Finset.induction_on (s := (Finset.univ : Finset (Fin d))) ?_ ?_
  · simpa using continuousOn_const (c := (1 : ℝ))
  · intro i s hi ih
    exact ((hterm i).mul ih).congr fun q _ ↦ by simp [Finset.prod_insert hi]

/-- Joint measurability of `(t, x, y) ↦ cubeDirichletKernel x₀ a t x y`. -/
theorem measurable_cubeDirichletKernel {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {a : ℝ} (ha : 0 < a) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cubeDirichletKernel x₀ a q.1 q.2.1 q.2.2) := by
  unfold cubeDirichletKernel
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact (measurable_dirichlet1DKernel ha).comp
    (measurable_fst.prodMk
      ((((EuclideanSpace.proj i).continuous.measurable.comp
          (measurable_fst.comp measurable_snd)).sub measurable_const).prodMk
        (((EuclideanSpace.proj i).continuous.measurable.comp
          (measurable_snd.comp measurable_snd)).sub measurable_const)))

/-- Pointwise domination `cubeDirichletKernel x₀ a t x y ≤ gaussianWholeSpaceKernel t x y` on
`openCube x₀ a`. -/
theorem cubeDirichletKernel_le_gaussian {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openCube x₀ a) (hy : y ∈ openCube x₀ a) :
    cubeDirichletKernel x₀ a t x y ≤ gaussianWholeSpaceKernel t x y := by
  have hprod_gauss : ∏ i : Fin d, gauss1D t ((x i - x₀ i) - (y i - x₀ i)) =
      gaussianWholeSpaceKernel t x y := by
    rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    simp_rw [gauss1D_formula ht]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(1 : ℝ) / 2) * (d : ℝ) = -(d : ℝ) / 2 by ring,
      show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring,
      show 4 * (t / 2) = 2 * t by ring]
    congr 2
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]; ring
  rw [← hprod_gauss]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ dirichlet1DKernel_nonneg ha ht (abs_lt.mp (hx i)) (abs_lt.mp (hy i)))
    (fun i _ ↦ dirichlet1DKernel_le_gauss1D ha ht (abs_lt.mp (hx i)) (abs_lt.mp (hy i)))

/-- Exact Chapman–Kolmogorov identity for `cubeDirichletKernel` on `openCube x₀ a`. -/
theorem cubeDirichletKernel_chapmanKolmogorov {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ z in openCube x₀ a, cubeDirichletKernel x₀ a s x z * cubeDirichletKernel x₀ a t z y =
      cubeDirichletKernel x₀ a (s + t) x y := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (ι := Fin d)
  let Qpi : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (x₀ i - a) (x₀ i + a)
  have hpre : e ⁻¹' Qpi = openCube x₀ a := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_Ioo, openCube, mem_ofPred_eq, Qpi, e,
      MeasurableEquiv.coe_toLp_symm]
    refine forall_congr' fun i ↦ ?_
    rw [abs_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  have hchg : (∫ z in e ⁻¹' Qpi,
      cubeDirichletKernel x₀ a s x z * cubeDirichletKernel x₀ a t z y) =
      ∫ z in Qpi,
        cubeDirichletKernel x₀ a s x (e.symm z) * cubeDirichletKernel x₀ a t (e.symm z) y := by
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun w : Fin d → ℝ ↦
        cubeDirichletKernel x₀ a s x (e.symm w) * cubeDirichletKernel x₀ a t (e.symm w) y) Qpi
    simpa only [e.symm_apply_apply] using h1
  rw [hchg]
  have hfn : (fun z : Fin d → ℝ ↦ cubeDirichletKernel x₀ a s x (e.symm z) *
        cubeDirichletKernel x₀ a t (e.symm z) y) =
      fun z ↦ ∏ i : Fin d,
        (dirichlet1DKernel a s (x i - x₀ i) (z i - x₀ i) *
          dirichlet1DKernel a t (z i - x₀ i) (y i - x₀ i)) := by
    ext z; unfold cubeDirichletKernel; rw [Finset.prod_mul_distrib]; rfl
  rw [hfn]
  have hvol_pi : (volume : Measure (Fin d → ℝ)).restrict Qpi =
      Measure.pi fun i : Fin d ↦ (volume : Measure ℝ).restrict (Ioo (x₀ i - a) (x₀ i + a)) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun i ↦ Ioo (x₀ i - a) (x₀ i + a))
  rw [hvol_pi, integral_fintype_prod_eq_prod (f := fun (i : Fin d) (u : ℝ) ↦
    dirichlet1DKernel a s (x i - x₀ i) (u - x₀ i) *
      dirichlet1DKernel a t (u - x₀ i) (y i - x₀ i))]
  unfold cubeDirichletKernel
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have htr := integral_sub_right_eq_self (μ := volume) (fun u ↦ (Ioo (-a) a).indicator
    (fun w ↦ dirichlet1DKernel a s (x i - x₀ i) w * dirichlet1DKernel a t w (y i - x₀ i)) u)
    (x₀ i)
  rw [integral_indicator measurableSet_Ioo] at htr
  have htr' : (∫ u in Ioo (x₀ i - a) (x₀ i + a),
      dirichlet1DKernel a s (x i - x₀ i) (u - x₀ i) *
        dirichlet1DKernel a t (u - x₀ i) (y i - x₀ i)) =
      ∫ w in Ioo (-a) a,
        dirichlet1DKernel a s (x i - x₀ i) w * dirichlet1DKernel a t w (y i - x₀ i) := by
    rw [← htr, ← integral_indicator measurableSet_Ioo]
    congr 1; ext u
    by_cases hu : u ∈ Ioo (x₀ i - a) (x₀ i + a)
    · have hu' : u - x₀ i ∈ Ioo (-a) a := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [indicator_of_mem hu, indicator_of_mem hu']
    · have hu' : u - x₀ i ∉ Ioo (-a) a := fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [indicator_of_notMem hu, indicator_of_notMem hu']
  rw [htr', dirichlet1DKernel_chapmanKolmogorov ha hs ht]

/-- Explicit scale-invariant lower bound for `cubeDirichletKernel` on `openCube x₀ (2 * r)` at time
`r^2` over the inner ball $B(x_0, r)$. -/
theorem exists_cubeDirichletKernel_scaling_lower (d : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ u ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball x₀ r,
        c₀ * r ^ (-(d : ℝ)) ≤ cubeDirichletKernel x₀ (2 * r) (r ^ 2) u v := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_dirichlet1DKernel_quarter_lower
  refine ⟨(c₁ / 2) ^ d, by positivity, fun x₀ r hr u hu v hv ↦ ?_⟩
  have hcoord : ∀ {w : EuclideanSpace ℝ (Fin d)}, w ∈ Metric.ball x₀ r →
      ∀ i : Fin d, (w i - x₀ i) / (2 * r) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun hw i ↦ by
    have h1 := abs_lt.mp (ball_subset_openCube x₀ r hw i)
    exact ⟨by rw [le_div_iff₀ (by positivity)]; linarith [h1.1],
      by rw [div_le_iff₀ (by positivity)]; linarith [h1.2]⟩
  have hterm : ∀ i : Fin d, (c₁ / 2) * r⁻¹ ≤
      dirichlet1DKernel (2 * r) (r ^ 2) (u i - x₀ i) (v i - x₀ i) := fun i ↦ by
    have hsc := dirichlet1DKernel_scale (a := 2 * r) (t := r ^ 2) (by positivity)
      (sq_pos_of_pos hr) ((u i - x₀ i) / (2 * r)) ((v i - x₀ i) / (2 * r))
    rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity),
      show r ^ 2 / (2 * r) ^ 2 = 1 / 4 by field_simp [hr.ne']; ring] at hsc
    rw [hsc]
    have hge := hc₁ _ (hcoord hu i) _ (hcoord hv i)
    calc (c₁ / 2) * r⁻¹ = (2 * r)⁻¹ * c₁ := by field_simp [hr.ne']
      _ ≤ (2 * r)⁻¹ * dirichlet1DKernel 1 (1 / 4) ((u i - x₀ i) / (2 * r))
            ((v i - x₀ i) / (2 * r)) := mul_le_mul_of_nonneg_left hge (by positivity)
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ ↦ by positivity : ∀ i ∈ Finset.univ, 0 ≤ (c₁ / 2) * r⁻¹)
    (fun i _ ↦ hterm i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow,
    ← Real.rpow_natCast r d, ← Real.rpow_neg hr.le] at hprod
  exact hprod

/-- Integrability of `cubeDirichletKernel x₀ a t z` on any measurable subset of `openCube x₀ a`. -/
theorem cubeDirichletKernel_integrableOn {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBQ : B ⊆ openCube x₀ a)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ openCube x₀ a) :
    IntegrableOn (fun w ↦ cubeDirichletKernel x₀ a t z w) B volume := by
  have hgauss :=
    (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  refine (hgauss.integrable ht z).integrableOn.mono' ?_ ?_
  · have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ cubeDirichletKernel x₀ a t z w) :=
      continuousOn_univ.mp ((continuousOn_cubeDirichletKernel x₀ ha).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun _ _ ↦ ⟨ht, trivial, trivial⟩))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hB] with w hw
    rw [Real.norm_of_nonneg (cubeDirichletKernel_nonneg x₀ ha ht hz (hBQ hw))]
    exact cubeDirichletKernel_le_gaussian x₀ ha ht hz (hBQ hw)

/-- Sub-Markov mass bound `∫ w in B, cubeDirichletKernel x₀ a t z w ≤ 1` for $B \subseteq Q$. -/
theorem cubeDirichletKernel_setIntegral_le_one {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBQ : B ⊆ openCube x₀ a)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ openCube x₀ a) :
    ∫ w in B, cubeDirichletKernel x₀ a t z w ≤ 1 := by
  have hgauss :=
    (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  calc ∫ w in B, cubeDirichletKernel x₀ a t z w
      ≤ ∫ w in B, gaussianWholeSpaceKernel t z w :=
        setIntegral_mono_on (cubeDirichletKernel_integrableOn hd x₀ ha ht hB hBQ hz)
          (hgauss.integrable ht z).integrableOn hB
          fun w hw ↦ cubeDirichletKernel_le_gaussian x₀ ha ht hz (hBQ hw)
    _ ≤ ∫ w, gaussianWholeSpaceKernel t z w :=
        setIntegral_le_integral (hgauss.integrable ht z)
          (ae_of_all _ fun w ↦ gaussianWholeSpaceKernel_nonneg _ _ _)
    _ = 1 := integral_gaussianWholeSpaceKernel_eq_one ht z

/-- Set-integral Chapman–Kolmogorov identity for `cubeDirichletKernel` on `openCube x₀ a`. -/
theorem cubeDirichletKernel_chapman_setIntegral {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBQ : B ⊆ openCube x₀ a)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ openCube x₀ a) :
    ∫ w in B, cubeDirichletKernel x₀ a (s + t) z w =
      ∫ u in openCube x₀ a, cubeDirichletKernel x₀ a s z u *
        (∫ w in B, cubeDirichletKernel x₀ a t u w) := by
  let Q := openCube x₀ a
  have hQ_meas : MeasurableSet Q := (isOpen_openCube x₀ a).measurableSet
  have hck_pt : ∀ w, cubeDirichletKernel x₀ a (s + t) z w =
      ∫ u in Q, cubeDirichletKernel x₀ a s z u * cubeDirichletKernel x₀ a t u w :=
    fun w ↦ (cubeDirichletKernel_chapmanKolmogorov x₀ ha hs ht z w).symm
  simp_rw [hck_pt]
  have hprod_int : Integrable (fun wu : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cubeDirichletKernel x₀ a s z wu.2 * cubeDirichletKernel x₀ a t wu.2 wu.1)
      ((volume.restrict B).prod (volume.restrict Q)) := by
    have hcont_prod : Continuous (fun wu : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        cubeDirichletKernel x₀ a s z wu.2 * cubeDirichletKernel x₀ a t wu.2 wu.1) := by
      have hc1 : Continuous (fun wu : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          cubeDirichletKernel x₀ a s z wu.2) :=
        continuousOn_univ.mp ((continuousOn_cubeDirichletKernel x₀ ha).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
          (fun _ _ ↦ ⟨hs, trivial, trivial⟩))
      have hc2 : Continuous (fun wu : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          cubeDirichletKernel x₀ a t wu.2 wu.1) :=
        continuousOn_univ.mp ((continuousOn_cubeDirichletKernel x₀ ha).comp
          (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).continuousOn
          (fun _ _ ↦ ⟨ht, trivial, trivial⟩))
      exact hc1.mul hc2
    have hbd : ∀ r > 0, ∀ p ∈ Q, ∀ q ∈ Q,
        cubeDirichletKernel x₀ a r p q ≤ (2 * Real.pi * r) ^ (-(d : ℝ) / 2) :=
      fun r hr p hp q hq ↦ by
      refine (cubeDirichletKernel_le_gaussian x₀ ha hr hp hq).trans ?_
      rw [gaussianWholeSpaceKernel_of_pos hr]
      have := TauCeti.heatKernel_le (half_pos hr) (p - q)
      rwa [finrank_euclideanSpace_fin, show 4 * Real.pi * (r / 2) = 2 * Real.pi * r by ring] at this
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact ((isBounded_openCube x₀ a).subset hBQ).measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_openCube x₀ a).measure_lt_top⟩
    refine (integrable_const ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) *
      (2 * Real.pi * t) ^ (-(d : ℝ) / 2))).mono' hcont_prod.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hB.prod hQ_meas)] with ⟨w, u⟩ ⟨hw, hu⟩
    rw [Real.norm_of_nonneg (mul_nonneg (cubeDirichletKernel_nonneg x₀ ha hs hz hu)
      (cubeDirichletKernel_nonneg x₀ ha ht hu (hBQ hw)))]
    exact mul_le_mul (hbd s hs z hz u hu) (hbd t ht u hu w (hBQ hw))
      (cubeDirichletKernel_nonneg x₀ ha ht hu (hBQ hw)) (by positivity)
  rw [integral_integral_swap hprod_int]
  exact setIntegral_congr_fun hQ_meas fun u _ ↦ integral_const_mul _ _

end CubeDirichletKernel

end ProbabilityTheory
