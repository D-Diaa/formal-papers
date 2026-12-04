module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import PaperLib.NumericalAnalysis.FiniteVolume.GridReconstruction
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sets.Opens

/-!
# Discrete-to-Continuous Entropy Residual Inequality for 1D Finite-Volume Schemes

Establishes the Lax–Wendroff / Crandall–Majda discrete-to-continuous entropy residual inequality:
if a sequence of bounded-TV piecewise-constant finite-volume approximations
$U_m = \mathrm{fvTimeSpaceApprox}(\Delta t_m, \Delta x_m, u_m)$ satisfies a discrete entropy
inequality
$$\eta(u_m^{n+1}(j)) \le \eta(u_m^n(j)) - \frac{\Delta t_m}{\Delta x_m}(G_m^n(j) - G_m^n(j-1))$$
for a continuous entropy–entropy-flux pair $(\eta, q)$ with consistent numerical entropy flux
$|G_m^n(j) - q(u_m^n(j))| \le L_G |u_m^n(j+1) - u_m^n(j)|$, and converges a.e. on
$(0, \infty) \times \mathbb{R}$ to $u \in L^\infty((0, \infty) \times \mathbb{R})$ as
$\Delta t_m, \Delta x_m \to 0^+$, then the weak entropy production residual against every
nonnegative smooth compactly supported test function on $(0, \infty) \times \mathbb{R}$ is
nonnegative.

## Main declarations

- `NumericalAnalysis.FiniteVolume.test_zero_on_boundary_of_isNonnegSmoothCompactTestOn`:
  a smooth compactly supported test function on $(0, \infty) \times \mathbb{R}$ vanishes at $t = 0$.
- `NumericalAnalysis.FiniteVolume.entropy_residual_nonneg`:
  nonnegativity of the weak entropy residual in the mesh refinement limit
  $\Delta t_m, \Delta x_m \to 0^+$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NumericalAnalysis.FiniteVolume

private lemma integral_Ico_add_right_er (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ x in Set.Ico (a + c) (b + c), f x = ∫ x in Set.Ico a b, f (x + c) := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_add_right]

private lemma setIntegral_finset_sum_er (s : Finset ℤ) (g : ℤ → ℝ → ℝ) (S : Set ℝ)
    (hg : ∀ j ∈ s, IntegrableOn (g j) S volume) :
    ∫ t in S, ∑ j ∈ s, g j t = ∑ j ∈ s, ∫ t in S, g j t := by
  have hsum_int : ∀ t : Finset ℤ, (∀ j ∈ t, IntegrableOn (g j) S volume) →
      IntegrableOn (fun x ↦ ∑ j ∈ t, g j x) S volume := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      have h1 := ht a (Finset.mem_insert_self a t)
      have h2 := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert ha]
      exact h1.add h2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (hsum_int s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma abs_sub_add_sub_dx_mul_deriv_le_er {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {dx : ℝ}
    (hdx : 0 < dx) {x δ : ℝ} (hosc : ∀ y ∈ Set.Icc x (x + dx), |deriv g y - deriv g x| ≤ δ) :
    |g (x + dx) - g x - dx * deriv g x| ≤ dx * δ := by
  have hderiv : ∀ y ∈ Set.uIcc x (x + dx), HasDerivAt g (deriv g y) y := fun y _ ↦
    ((hg.differentiable one_ne_zero y).hasDerivAt)
  have hint : IntervalIntegrable (deriv g) volume x (x + dx) :=
    (hg.continuous_deriv le_rfl).intervalIntegrable x (x + dx)
  have hftc : ∫ y in x..(x + dx), deriv g y = g (x + dx) - g x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hconst : ∫ _ in x..(x + dx), deriv g x = dx * deriv g x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hsub : g (x + dx) - g x - dx * deriv g x =
      ∫ y in x..(x + dx), (deriv g y - deriv g x) := by
    rw [← hftc, ← hconst, intervalIntegral.integral_sub hint intervalIntegrable_const]
  rw [hsub]
  have hnorm : |∫ y in x..(x + dx), (deriv g y - deriv g x)| ≤
      ∫ y in x..(x + dx), |deriv g y - deriv g x| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun y ↦ deriv g y - deriv g x) (by linarith)
  have hmono : ∫ y in x..(x + dx), |deriv g y - deriv g x| ≤ ∫ _ in x..(x + dx), δ := by
    have hcont : Continuous fun y ↦ |deriv g y - deriv g x| :=
      ((hg.continuous_deriv le_rfl).sub continuous_const).abs
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const fun y hy ↦ hosc y hy
  have hc : ∫ _ in x..(x + dx), δ = dx * δ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact hnorm.trans (hmono.trans_eq hc)

/-- A nonnegative smooth test function compactly supported inside $(0, \infty) \times \mathbb{R}$
vanishes identically along the initial boundary $t = 0$. -/
theorem test_zero_on_boundary_of_isNonnegSmoothCompactTestOn
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) (x : ℝ) :
    φ (0, x) = 0 := by
  by_contra hne
  have hmem : ((0 : ℝ), x) ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
  exact lt_irrefl (0 : ℝ) (hφ.1.tsupport_subset hmem).1

private lemma residual_discrete_ibp_lower_bound_er
    {η q : ℝ → ℝ} {dt_m dx_m : ℝ} (hdtm : 0 < dt_m) (hdxm : 0 < dx_m)
    {M_u M_TV L_G M_q R_p M_grad δ_x ρ_x ε : ℝ}
    (hMTV : 0 ≤ M_TV) (hLG : 0 ≤ L_G) (hMq_nonneg : 0 ≤ M_q)
    (hRp_pos : 0 < R_p) (hM_grad_pos : 0 < M_grad) (hδx_pos : 0 < δ_x)
    (hδx_eq : δ_x = ε / (6 * (M_q + 1) * ((R_p + 2) * (2 * R_p + 7))))
    (hdt1 : dt_m < 1) (hdx1 : dx_m < 1) (hdtρ : dt_m < ρ_x) (hdxρ : dx_m < ρ_x)
    (hdxG : dx_m < ε / (3 * (M_grad * (R_p + 2) * L_G * M_TV + 1)))
    {u_m G_m : ℕ → ℤ → ℝ}
    (hu_bdd : ∀ n j, |u_m n j| ≤ M_u)
    (hu_tv : ∀ n, HasBoundedDiscreteTV (u_m n) ∧ discreteTotalVariation (u_m n) ≤ M_TV)
    (hG_cons : ∀ n j, |G_m n j - q (u_m n j)| ≤ L_G * |u_m n (j + 1) - u_m n j|)
    (hineq : ∀ n j, η (u_m (n + 1) j) ≤
      η (u_m n j) - (dt_m / dx_m) * (G_m n j - G_m n (j - 1)))
    (hq_bdd : ∀ s, |s| ≤ M_u → |q s| ≤ M_q)
    {ψ : ℝ → ℝ → ℝ}
    (hψ_c1 : ContDiff ℝ 1 (Function.uncurry ψ))
    (hdx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2)
    (hdx_supp : HasCompactSupport fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2)
    (hψ_grad : ∀ t x, ‖fderiv ℝ (Function.uncurry ψ) (t, x)‖ ≤ M_grad)
    (hρx : ∀ {p q' : ℝ × ℝ}, dist p q' < ρ_x →
      dist (deriv (fun y ↦ ψ p.1 y) p.2) (deriv (fun y ↦ ψ q'.1 y) q'.2) < δ_x)
    {N_t : ℕ} {N_x : ℤ}
    (hNt_def : N_t = Nat.ceil (R_p / dt_m) + 1)
    (hNx_def : N_x = ⌈R_p / dx_m⌉ + 2)
    {φBar : ℕ → ℤ → ℝ}
    (hφBar_def : ∀ n j, φBar n j =
      dx_m⁻¹ * ∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
        ψ ((n : ℝ) * dt_m) x)
    (hφBar_nonneg : ∀ n j, 0 ≤ dx_m * φBar n j)
    (hφBar_zero : ∀ j, φBar 0 j = 0)
    (hφBar_Nt : ∀ j, φBar N_t j = 0)
    (hφBar_left : ∀ n, φBar n (-N_x) = 0)
    (hφBar_right : ∀ n, ∀ j ≥ N_x, φBar n j = 0) :
    -(2 * ε / 3) ≤ ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
      (dx_m * η (u_m n j) * (φBar (n + 1) j - φBar n j) +
        q (u_m n j) * ∫ t in Set.Ico ((n : ℝ) * dt_m) (((n + 1 : ℕ) : ℝ) * dt_m),
          ∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
            deriv (fun y ↦ ψ t y) x) := by
  let area_bd : ℝ := (R_p + 2) * (2 * R_p + 7)
  have hNx_pos : (1 : ℤ) ≤ N_x := by
    have : (0 : ℤ) ≤ ⌈R_p / dx_m⌉ := Int.ceil_nonneg (by positivity)
    omega
  let I_disc : ℕ → ℤ → ℝ := fun n j ↦ dt_m * (φBar (n + 1) (j + 1) - φBar (n + 1) j)
  let I_cont : ℕ → ℤ → ℝ := fun n j ↦
    ∫ t in Set.Ico ((n : ℝ) * dt_m) (((n + 1 : ℕ) : ℝ) * dt_m),
      ∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
        deriv (fun y ↦ ψ t y) x
  have htime_ibp : ∀ j : ℤ,
      ∑ n ∈ Finset.range N_t, dx_m * η (u_m n j) * (φBar (n + 1) j - φBar n j) =
        ∑ n ∈ Finset.range N_t, dx_m * (η (u_m n j) - η (u_m (n + 1) j)) * φBar (n + 1) j := by
    intro j
    have htime_gen : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, dx_m * η (u_m n j) * (φBar (n + 1) j - φBar n j) =
          (∑ n ∈ Finset.range M, dx_m * (η (u_m n j) - η (u_m (n + 1) j)) * φBar (n + 1) j) +
            dx_m * η (u_m M j) * φBar M j - dx_m * η (u_m 0 j) * φBar 0 j := by
      intro M
      induction M with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        ring
    rw [htime_gen N_t, hφBar_Nt j, hφBar_zero j]
    ring
  have hspace_ibp : ∀ n : ℕ,
      ∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * I_disc n j =
        ∑ j ∈ Finset.Icc (-N_x) N_x, dt_m * (G_m n (j - 1) - G_m n j) * φBar (n + 1) j := by
    intro n
    have hleft_eq : ∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * (dt_m * φBar (n + 1) (j + 1)) =
        ∑ j ∈ Finset.Icc (-N_x) N_x, dt_m * G_m n (j - 1) * φBar (n + 1) j := by
      have hbij : ∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * (dt_m * φBar (n + 1) (j + 1)) =
          ∑ j ∈ Finset.Icc (-N_x + 1) (N_x + 1), dt_m * G_m n (j - 1) * φBar (n + 1) j := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; simp only [add_sub_cancel_right]; ring
      rw [hbij]
      have hIcc1 : Finset.Icc (-N_x + 1) (N_x + 1) =
          insert (N_x + 1) (Finset.Icc (-N_x + 1) N_x) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc (-N_x) N_x =
          insert (-N_x) (Finset.Icc (-N_x + 1) N_x) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, hIcc2,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        hφBar_right (n + 1) (N_x + 1) (by omega), hφBar_left (n + 1)]
      simp
    have hright_eq : ∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * (dt_m * φBar (n + 1) j) =
        ∑ j ∈ Finset.Icc (-N_x) N_x, dt_m * G_m n j * φBar (n + 1) j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    calc ∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * I_disc n j
        = (∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * (dt_m * φBar (n + 1) (j + 1))) -
            (∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * (dt_m * φBar (n + 1) j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [I_disc]; ring
      _ = (∑ j ∈ Finset.Icc (-N_x) N_x, dt_m * G_m n (j - 1) * φBar (n + 1) j) -
            (∑ j ∈ Finset.Icc (-N_x) N_x, dt_m * G_m n j * φBar (n + 1) j) := by
          rw [hleft_eq, hright_eq]
      _ = ∑ j ∈ Finset.Icc (-N_x) N_x, dt_m * (G_m n (j - 1) - G_m n j) * φBar (n + 1) j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hres_ibp :
      (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        (dx_m * η (u_m n j) * (φBar (n + 1) j - φBar n j) + q (u_m n j) * I_cont n j)) =
      ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        (dx_m * φBar (n + 1) j *
            (η (u_m n j) - η (u_m (n + 1) j) - (dt_m / dx_m) * (G_m n j - G_m n (j - 1))) +
          (q (u_m n j) - G_m n j) * I_disc n j +
          q (u_m n j) * (I_cont n j - I_disc n j)) := by
    have hswap :
        (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
          dx_m * η (u_m n j) * (φBar (n + 1) j - φBar n j)) =
        ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
          dx_m * (η (u_m n j) - η (u_m (n + 1) j)) * φBar (n + 1) j := by
      rw [Finset.sum_comm]
      simp_rw [htime_ibp]
      rw [Finset.sum_comm]
    calc (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            (dx_m * η (u_m n j) * (φBar (n + 1) j - φBar n j) + q (u_m n j) * I_cont n j))
        = (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            dx_m * η (u_m n j) * (φBar (n + 1) j - φBar n j)) +
          (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            (q (u_m n j) * I_cont n j - G_m n j * I_disc n j)) +
          (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x, G_m n j * I_disc n j) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            dx_m * (η (u_m n j) - η (u_m (n + 1) j)) * φBar (n + 1) j) +
          (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            (q (u_m n j) * I_cont n j - G_m n j * I_disc n j)) +
          (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            dt_m * (G_m n (j - 1) - G_m n j) * φBar (n + 1) j) := by
          rw [hswap]; simp_rw [hspace_ibp]
      _ = ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            (dx_m * φBar (n + 1) j *
                (η (u_m n j) - η (u_m (n + 1) j) - (dt_m / dx_m) * (G_m n j - G_m n (j - 1))) +
              (q (u_m n j) - G_m n j) * I_disc n j +
              q (u_m n j) * (I_cont n j - I_disc n j)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            field_simp [hdxm.ne']
            ring
  have hdiss_nonneg : 0 ≤ ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
      dx_m * φBar (n + 1) j *
        (η (u_m n j) - η (u_m (n + 1) j) - (dt_m / dx_m) * (G_m n j - G_m n (j - 1))) := by
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    refine mul_nonneg (hφBar_nonneg (n + 1) j) ?_
    linarith [hineq n j]
  have hψ_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |ψ t₁ x₁ - ψ t₂ x₂| ≤ M_grad * max |t₁ - t₂| |x₁ - x₂| := by
    intro t₁ t₂ x₁ x₂
    have hconv : Convex ℝ (Set.univ : Set (ℝ × ℝ)) := convex_univ
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le (x := (t₂, x₂)) (y := (t₁, x₁))
      (fun p _ ↦ hψ_c1.differentiable one_ne_zero p)
      (fun p _ ↦ hψ_grad p.1 p.2) trivial trivial
    simpa [Real.norm_eq_abs, Prod.norm_def] using hmvt
  have hIdisc_bd : ∀ n j, |I_disc n j| ≤ M_grad * dt_m * dx_m := fun n j ↦ by
    have hshift :
        ∫ x in Set.Ico (cellLeftEdge dx_m (j + 1)) (cellRightEdge dx_m (j + 1)),
          ψ (((n + 1 : ℕ) : ℝ) * dt_m) x =
        ∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
          ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) := by
      have h1 : cellLeftEdge dx_m (j + 1) = cellLeftEdge dx_m j + dx_m := by
        rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]; ring
      have h2 : cellRightEdge dx_m (j + 1) = cellRightEdge dx_m j + dx_m := by
        rw [cellRightEdge_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
      rw [h1, h2]
      exact integral_Ico_add_right_er _ (cellLeftEdge_lt_cellRightEdge hdxm j).le dx_m
    have hint1 : IntegrableOn (fun x ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m))
        (Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j)) :=
      ((hψ_c1.continuous.comp (continuous_const.prodMk
        (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ico_subset_Icc_self
    have hint2 : IntegrableOn (fun x ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) x)
        (Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j)) :=
      ((hψ_c1.continuous.comp (continuous_const.prodMk
        continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ico_subset_Icc_self
    have hrew : I_disc n j = dt_m * dx_m⁻¹ *
        ∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
          (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
            ψ (((n + 1 : ℕ) : ℝ) * dt_m) x) := by
      dsimp only [I_disc]
      rw [hφBar_def, hφBar_def, hshift, ← mul_sub, ← integral_sub hint1 hint2, mul_assoc]
    rw [hrew, abs_mul, abs_mul, abs_of_pos hdtm, abs_of_pos (inv_pos.mpr hdxm)]
    have hint_sub : IntegrableOn (fun x ↦
        ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) - ψ (((n + 1 : ℕ) : ℝ) * dt_m) x)
        (Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j)) := hint1.sub hint2
    have hle1 : |∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
          (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
            ψ (((n + 1 : ℕ) : ℝ) * dt_m) x)| ≤
        ∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
          |ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
            ψ (((n + 1 : ℕ) : ℝ) * dt_m) x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun x ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
          ψ (((n + 1 : ℕ) : ℝ) * dt_m) x)
        (μ := volume.restrict (Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j)))
    have hle2 : ∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
          |ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
            ψ (((n + 1 : ℕ) : ℝ) * dt_m) x| ≤
        ∫ _ in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j), (M_grad * dx_m) := by
      refine setIntegral_mono_on hint_sub.abs
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ico fun x _ ↦ ?_
      have h1 := hψ_lip (((n + 1 : ℕ) : ℝ) * dt_m) (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) x
      simp only [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hdxm,
        max_eq_right hdxm.le] at h1
      exact h1
    have hconst_int : ∫ _ in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j),
        (M_grad * dx_m) = dx_m * (M_grad * dx_m) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
        (cellLeftEdge_lt_cellRightEdge hdxm j).le, cellRightEdge_sub_cellLeftEdge]
    calc dt_m * dx_m⁻¹ * |∫ x in Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j), _|
        ≤ dt_m * dx_m⁻¹ * (dx_m * (M_grad * dx_m)) :=
          mul_le_mul_of_nonneg_left (hle1.trans (hle2.trans_eq hconst_int))
            (mul_nonneg hdtm.le (inv_nonneg.mpr hdxm.le))
      _ = M_grad * dt_m * dx_m := by field_simp [hdxm.ne']
  have hIdiff_bd : ∀ n j, |I_cont n j - I_disc n j| ≤ 2 * δ_x * dt_m * dx_m := by
    intro n j
    let I_n : Set ℝ := Set.Ico ((n : ℝ) * dt_m) (((n + 1 : ℕ) : ℝ) * dt_m)
    let J_j : Set ℝ := Set.Ico (cellLeftEdge dx_m j) (cellRightEdge dx_m j)
    let I_mid : ℝ := dt_m * ∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x
    have hmid_eq : I_mid = ∫ _ in I_n,
        ∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x := by
      dsimp only [I_mid, I_n]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hdtm.le)]
      congr 1; push_cast; ring
    have htri : |I_cont n j - I_disc n j| ≤ |I_cont n j - I_mid| + |I_mid - I_disc n j| := by
      simpa using abs_add_le (I_cont n j - I_mid) (I_mid - I_disc n j)
    have hpart1 : |I_cont n j - I_mid| ≤ δ_x * dt_m * dx_m := by
      have hint_c : IntegrableOn
          (fun t ↦ ∫ x in J_j, deriv (fun y ↦ ψ t y) x) I_n := by
        have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2)
            ((volume.restrict I_n).prod (volume.restrict J_j)) :=
          (hdx_cont.integrable_of_hasCompactSupport hdx_supp).mono_measure
            (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        exact hprod_int.integral_prod_left
      have hint_m : IntegrableOn
          (fun _ : ℝ ↦ ∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) I_n :=
        integrableOn_const
          (by dsimp only [I_n]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      have hsub_t : I_cont n j - I_mid = ∫ t in I_n,
          ((∫ x in J_j, deriv (fun y ↦ ψ t y) x) -
            (∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x)) := by
        dsimp only [I_cont]; rw [hmid_eq, ← integral_sub hint_c hint_m]
      rw [hsub_t]
      have hle1 : |∫ t in I_n, ((∫ x in J_j, deriv (fun y ↦ ψ t y) x) -
            (∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x))| ≤
          ∫ t in I_n, |(∫ x in J_j, deriv (fun y ↦ ψ t y) x) -
            (∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun t ↦ (∫ x in J_j, deriv (fun y ↦ ψ t y) x) -
            (∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x))
          (μ := volume.restrict I_n)
      have hle2 : ∫ t in I_n, |(∫ x in J_j, deriv (fun y ↦ ψ t y) x) -
            (∫ x in J_j, deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x)| ≤
          ∫ _ in I_n, (dx_m * δ_x) := by
        refine setIntegral_mono_on (hint_c.sub hint_m).abs
          (integrableOn_const
            (by dsimp only [I_n]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ico fun t ht ↦ ?_
        have hint_x1 : IntegrableOn (fun x ↦ deriv (fun y ↦ ψ t y) x) J_j :=
          ((hdx_cont.comp (continuous_const.prodMk
            continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        have hint_x2 : IntegrableOn
            (fun x ↦ deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) J_j :=
          ((hdx_cont.comp (continuous_const.prodMk
            continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        rw [← integral_sub hint_x1 hint_x2]
        have hle_x1 : |∫ x in J_j, (deriv (fun y ↦ ψ t y) x -
              deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x)| ≤
            ∫ x in J_j, |deriv (fun y ↦ ψ t y) x -
              deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun x ↦ deriv (fun y ↦ ψ t y) x -
              deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x)
            (μ := volume.restrict J_j)
        have hle_x2 : ∫ x in J_j, |deriv (fun y ↦ ψ t y) x -
              deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x| ≤
            ∫ _ in J_j, δ_x := by
          refine setIntegral_mono_on (hint_x1.sub hint_x2).abs
            (integrableOn_const
              (by dsimp only [J_j]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico fun x _ ↦ ?_
          have hdist : dist (t, x) ((((n + 1 : ℕ) : ℝ) * dt_m), x) < ρ_x := by
            have ht_nonneg : 0 ≤ (((n + 1 : ℕ) : ℝ) * dt_m) - t := sub_nonneg.mpr ht.2.le
            simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, abs_sub_comm t,
              abs_of_nonneg ht_nonneg, max_eq_left ht_nonneg]
            have hdiff_lt : (((n + 1 : ℕ) : ℝ) * dt_m) - t ≤ dt_m := by
              push_cast at ht ⊢; linarith [ht.1]
            exact hdiff_lt.trans_lt hdtρ
          exact (hρx hdist).le
        have hc : ∫ _ in J_j, δ_x = dx_m * δ_x := by
          dsimp only [J_j]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
            (cellLeftEdge_lt_cellRightEdge hdxm j).le, cellRightEdge_sub_cellLeftEdge]
        exact hle_x1.trans (hle_x2.trans_eq hc)
      have hc_t : ∫ _ in I_n, (dx_m * δ_x) = dt_m * (dx_m * δ_x) := by
        dsimp only [I_n]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hdtm.le)]
        congr 1; push_cast; ring
      exact (hle1.trans (hle2.trans_eq hc_t)).trans_eq (by ring)
    have hpart2 : |I_mid - I_disc n j| ≤ δ_x * dt_m * dx_m := by
      have hshift :
          ∫ x in Set.Ico (cellLeftEdge dx_m (j + 1)) (cellRightEdge dx_m (j + 1)),
            ψ (((n + 1 : ℕ) : ℝ) * dt_m) x =
          ∫ x in J_j, ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) := by
        have h1 : cellLeftEdge dx_m (j + 1) = cellLeftEdge dx_m j + dx_m := by
          rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]; ring
        have h2 : cellRightEdge dx_m (j + 1) = cellRightEdge dx_m j + dx_m := by
          rw [cellRightEdge_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
        rw [h1, h2]
        exact integral_Ico_add_right_er _ (cellLeftEdge_lt_cellRightEdge hdxm j).le dx_m
      have h1 : IntegrableOn (fun x ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m)) J_j :=
        ((hψ_c1.continuous.comp (continuous_const.prodMk
          (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ico_subset_Icc_self
      have h2 : IntegrableOn (fun x ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) x) J_j :=
        ((hψ_c1.continuous.comp (continuous_const.prodMk
          continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self
      have h3 : IntegrableOn
          (fun x ↦ dx_m * deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) J_j :=
        ((continuous_const.mul (hdx_cont.comp (continuous_const.prodMk
          continuous_id))).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self
      have h12 : IntegrableOn (fun x ↦
          ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
            ψ (((n + 1 : ℕ) : ℝ) * dt_m) x) J_j := h1.sub h2
      have hrew : I_mid - I_disc n j = dt_m * dx_m⁻¹ *
          ∫ x in J_j, ((dx_m * deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) -
            (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
              ψ (((n + 1 : ℕ) : ℝ) * dt_m) x)) := by
        dsimp only [I_mid, I_disc]
        rw [hφBar_def, hφBar_def, hshift, integral_sub h3 h12, integral_const_mul]
        field_simp [hdxm.ne']
        dsimp only [J_j]
        congr 1
        simp_rw [mul_comm dt_m (((n + 1 : ℕ) : ℝ))]
        exact (integral_sub h1 h2).symm
      rw [hrew, abs_mul, abs_mul, abs_of_pos hdtm, abs_of_pos (inv_pos.mpr hdxm)]
      have hle_j : |∫ x in J_j, ((dx_m * deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) -
            (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
              ψ (((n + 1 : ℕ) : ℝ) * dt_m) x))| ≤
          dx_m * (dx_m * δ_x) := by
        have hle2 : |∫ x in J_j, ((dx_m * deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) -
              (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
                ψ (((n + 1 : ℕ) : ℝ) * dt_m) x))| ≤
            ∫ x in J_j, |(dx_m * deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) -
              (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
                ψ (((n + 1 : ℕ) : ℝ) * dt_m) x)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun x ↦ dx_m * deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x -
              (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
                ψ (((n + 1 : ℕ) : ℝ) * dt_m) x))
            (μ := volume.restrict J_j)
        have hmono : ∫ x in J_j, |(dx_m * deriv (fun y ↦ ψ (((n + 1 : ℕ) : ℝ) * dt_m) y) x) -
              (ψ (((n + 1 : ℕ) : ℝ) * dt_m) (x + dx_m) -
                ψ (((n + 1 : ℕ) : ℝ) * dt_m) x)| ≤
            ∫ _ in J_j, (dx_m * δ_x) := by
          refine setIntegral_mono_on (h3.sub h12).abs
            (integrableOn_const
              (by dsimp only [J_j]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico fun x _ ↦ ?_
          rw [abs_sub_comm]
          refine abs_sub_add_sub_dx_mul_deriv_le_er
            (hψ_c1.comp (contDiff_const.prodMk contDiff_id)) hdxm fun y hy ↦ ?_
          have hdist : dist ((((n + 1 : ℕ) : ℝ) * dt_m), y)
              ((((n + 1 : ℕ) : ℝ) * dt_m), x) < ρ_x := by
            simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
              abs_of_nonneg (sub_nonneg.mpr hy.1), max_eq_right (sub_nonneg.mpr hy.1)]
            exact (show y - x ≤ dx_m by linarith [hy.2]).trans_lt hdxρ
          exact (hρx hdist).le
        have hc : ∫ _ in J_j, (dx_m * δ_x) = dx_m * (dx_m * δ_x) := by
          dsimp only [J_j]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
            (cellLeftEdge_lt_cellRightEdge hdxm j).le, cellRightEdge_sub_cellLeftEdge]
        exact hle2.trans (hmono.trans_eq hc)
      calc dt_m * dx_m⁻¹ * |∫ x in J_j, _|
          ≤ dt_m * dx_m⁻¹ * (dx_m * (dx_m * δ_x)) :=
            mul_le_mul_of_nonneg_left hle_j (mul_nonneg hdtm.le (inv_nonneg.mpr hdxm.le))
        _ = δ_x * dt_m * dx_m := by field_simp [hdxm.ne']
    calc |I_cont n j - I_disc n j|
        ≤ |I_cont n j - I_mid| + |I_mid - I_disc n j| := htri
      _ ≤ δ_x * dt_m * dx_m + δ_x * dt_m * dx_m := add_le_add hpart1 hpart2
      _ = 2 * δ_x * dt_m * dx_m := by ring
  have hNt_area : (N_t : ℝ) * dt_m ≤ R_p + 2 := by
    have hceil : (Nat.ceil (R_p / dt_m) : ℝ) < R_p / dt_m + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc (N_t : ℝ) * dt_m
        = ((Nat.ceil (R_p / dt_m) : ℝ) + 1) * dt_m := by rw [hNt_def]; push_cast; ring
      _ ≤ (R_p / dt_m + 2) * dt_m := mul_le_mul_of_nonneg_right (by linarith) hdtm.le
      _ = R_p + 2 * dt_m := by field_simp [hdtm.ne']
      _ ≤ R_p + 2 := by linarith
  have hNx_area : ((Finset.Icc (-N_x) N_x).card : ℝ) * dx_m ≤ 2 * R_p + 7 := by
    have hcard_z : ((Finset.Icc (-N_x) N_x).card : ℤ) = 2 * N_x + 1 := by
      rw [Int.card_Icc]; omega
    have hcard : ((Finset.Icc (-N_x) N_x).card : ℝ) = 2 * (N_x : ℝ) + 1 := by
      exact_mod_cast hcard_z
    have hceil : (⌈R_p / dx_m⌉ : ℝ) < R_p / dx_m + 1 := Int.ceil_lt_add_one _
    calc ((Finset.Icc (-N_x) N_x).card : ℝ) * dx_m
        = (2 * ((⌈R_p / dx_m⌉ : ℝ) + 2) + 1) * dx_m := by
          rw [hcard, hNx_def]; push_cast; ring
      _ ≤ (2 * (R_p / dx_m + 3) + 1) * dx_m := mul_le_mul_of_nonneg_right (by linarith) hdxm.le
      _ = 2 * R_p + 7 * dx_m := by field_simp [hdxm.ne']; ring
      _ ≤ 2 * R_p + 7 := by linarith
  have hNt_nonneg : 0 ≤ (N_t : ℝ) * dt_m := mul_nonneg (Nat.cast_nonneg N_t) hdtm.le
  have harea_sum : ∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt_m * dx_m ≤
      area_bd := by
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (N_t : ℝ) * (((Finset.Icc (-N_x) N_x).card : ℝ) * (dt_m * dx_m))
        = ((N_t : ℝ) * dt_m) * (((Finset.Icc (-N_x) N_x).card : ℝ) * dx_m) := by ring
      _ ≤ (R_p + 2) * (2 * R_p + 7) :=
          mul_le_mul hNt_area hNx_area
            (mul_nonneg (Nat.cast_nonneg _) hdxm.le) (by linarith)
  have herr_G_bd : |∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
      (q (u_m n j) - G_m n j) * I_disc n j| ≤ ε / 3 := by
    calc |∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            (q (u_m n j) - G_m n j) * I_disc n j|
        ≤ ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            |(q (u_m n j) - G_m n j) * I_disc n j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            (L_G * |u_m n (j + 1) - u_m n j|) * (M_grad * dt_m * dx_m) := by
          refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hG_cons n j) (hIdisc_bd n j) (abs_nonneg _)
            (mul_nonneg hLG (abs_nonneg _))
      _ = M_grad * (∑ n ∈ Finset.range N_t, dt_m *
            ∑ j ∈ Finset.Icc (-N_x) N_x, |u_m n (j + 1) - u_m n j|) * L_G * dx_m := by
          have h1 : ∀ n, ∑ j ∈ Finset.Icc (-N_x) N_x,
              (L_G * |u_m n (j + 1) - u_m n j|) * (M_grad * dt_m * dx_m) =
              M_grad * (dt_m * ∑ j ∈ Finset.Icc (-N_x) N_x, |u_m n (j + 1) - u_m n j|) *
                L_G * dx_m := fun n ↦ by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [h1, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
      _ ≤ M_grad * ((N_t : ℝ) * dt_m * M_TV) * L_G * dx_m := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ hM_grad_pos.le) hLG) hdxm.le
          calc ∑ n ∈ Finset.range N_t, dt_m *
                ∑ j ∈ Finset.Icc (-N_x) N_x, |u_m n (j + 1) - u_m n j|
              ≤ ∑ _ ∈ Finset.range N_t, dt_m * M_TV := by
                refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ hdtm.le
                have hsum_le : ∑ j ∈ Finset.Icc (-N_x) N_x, |u_m n (j + 1) - u_m n j| ≤
                    discreteTotalVariation (u_m n) :=
                  Summable.sum_le_tsum (Finset.Icc (-N_x) N_x) (fun _ _ ↦ abs_nonneg _)
                    (hu_tv n).1
                exact hsum_le.trans (hu_tv n).2
            _ = (N_t : ℝ) * dt_m * M_TV := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (M_grad * (R_p + 2) * L_G * M_TV + 1) * dx_m := by
          have h1 : M_grad * ((N_t : ℝ) * dt_m * M_TV) * L_G ≤
              M_grad * (R_p + 2) * L_G * M_TV + 1 := by
            have h2 : M_grad * ((N_t : ℝ) * dt_m * M_TV) * L_G ≤
                M_grad * ((R_p + 2) * M_TV) * L_G :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hNt_area hMTV) hM_grad_pos.le) hLG
            linarith
          exact mul_le_mul_of_nonneg_right h1 hdxm.le
      _ ≤ ε / 3 := by
          have h1 := (lt_div_iff₀'
            (by positivity : 0 < 3 * (M_grad * (R_p + 2) * L_G * M_TV + 1))).mp hdxG
          linarith
  have herr_q_bd : |∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
      q (u_m n j) * (I_cont n j - I_disc n j)| ≤ ε / 3 := by
    have harea_nonneg : 0 ≤ ∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt_m * dx_m :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg hdtm.le hdxm.le
    calc |∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            q (u_m n j) * (I_cont n j - I_disc n j)|
        ≤ ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            |q (u_m n j) * (I_cont n j - I_disc n j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            M_q * (2 * δ_x * dt_m * dx_m) := by
          refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hq_bdd _ (hu_bdd n j)) (hIdiff_bd n j) (abs_nonneg _) hMq_nonneg
      _ = (2 * M_q * δ_x) *
            (∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt_m * dx_m) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * (M_q + 1) * δ_x) * area_bd :=
          mul_le_mul (by nlinarith [hδx_pos]) harea_sum harea_nonneg (by positivity)
      _ = ε / 3 := by
          rw [hδx_eq]
          dsimp only [area_bd]
          field_simp [(by positivity : M_q + 1 ≠ 0),
            (by positivity : (R_p + 2) * (2 * R_p + 7) ≠ 0)]
          ring
  rw [hres_ibp]
  have hsplit : ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        (dx_m * φBar (n + 1) j *
            (η (u_m n j) - η (u_m (n + 1) j) - (dt_m / dx_m) * (G_m n j - G_m n (j - 1))) +
          (q (u_m n j) - G_m n j) * I_disc n j +
          q (u_m n j) * (I_cont n j - I_disc n j)) =
      (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        dx_m * φBar (n + 1) j *
          (η (u_m n j) - η (u_m (n + 1) j) - (dt_m / dx_m) * (G_m n j - G_m n (j - 1)))) +
      (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        (q (u_m n j) - G_m n j) * I_disc n j) +
      (∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        q (u_m n j) * (I_cont n j - I_disc n j)) := by
    simp_rw [← Finset.sum_add_distrib]
  rw [hsplit]
  linarith [hdiss_nonneg, (abs_le.mp herr_G_bd).1, (abs_le.mp herr_q_bd).1]

/-- **Discrete-to-Continuous Entropy Residual Inequality**:
Suppose $(\eta, q)$ is a continuous entropy–entropy-flux pair and $u_m^n(j)$ is a uniformly
bounded, uniformly bounded-TV grid sequence satisfying the discrete entropy inequality
$\eta(u_m^{n+1}(j)) \le \eta(u_m^n(j)) - \frac{\Delta t_m}{\Delta x_m}(G_m^n(j) - G_m^n(j-1))$
with consistent numerical entropy flux $|G_m^n(j) - q(u_m^n(j))| \le L_G |u_m^n(j+1) - u_m^n(j)|$.
If the piecewise-constant reconstructions $U_m = \mathrm{fvTimeSpaceApprox}(\Delta t_m, \Delta x_m,
u_m)$ converge a.e. on $(0, \infty) \times \mathbb{R}$ to $u \in L^\infty((0, \infty) \times
\mathbb{R})$ as $\Delta t_m, \Delta x_m \to 0^+$, then for every nonnegative smooth compactly
supported test function $\varphi$ on $(0, \infty) \times \mathbb{R}$,
$$0 \le \int_{(0, \infty) \times \mathbb{R}} (\eta(u)\,\partial_t\varphi +
q(u)\,\partial_x\varphi)\,dt\,dx.$$ -/
theorem entropy_residual_nonneg
    {η q : ℝ → ℝ} (hη_cont : Continuous η) (hq_cont : Continuous q)
    {dt dx : ℕ → ℝ} (hdt_pos : ∀ m, 0 < dt m) (hdx_pos : ∀ m, 0 < dx m)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    {M_u M_TV L_G : ℝ} (hMTV : 0 ≤ M_TV) (hLG : 0 ≤ L_G)
    {u G : ℕ → ℕ → ℤ → ℝ}
    (hu_bdd : ∀ m n j, |u m n j| ≤ M_u)
    (hu_tv : ∀ m n, HasBoundedDiscreteTV (u m n) ∧ discreteTotalVariation (u m n) ≤ M_TV)
    (hG_cons : ∀ m n j, |G m n j - q (u m n j)| ≤ L_G * |u m n (j + 1) - u m n j|)
    (hineq : ∀ m n j, η (u m (n + 1) j) ≤
      η (u m n j) - (dt m / dx m) * (G m n j - G m n (j - 1)))
    {u_lim : ℝ → ℝ → ℝ}
    (hu_memLp : MemLp (Function.uncurry u_lim) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hu_tendsto : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume,
      Tendsto (fun m ↦ fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) atTop
        (𝓝 (u_lim p.1 p.2)))
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) :
    0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (η (u_lim p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        q (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) := by
  let μ_prod : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod volume
  have hprod_eq : volume.restrict (Ioi (0 : ℝ) ×ˢ univ) = μ_prod := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  let ψ : ℝ → ℝ → ℝ := Function.curry φ
  have hψ_c1 : ContDiff ℝ 1 (Function.uncurry ψ) := hφ.1.1.of_le (by exact_mod_cast le_top)
  have hψ_supp : HasCompactSupport (Function.uncurry ψ) := hφ.1.2.1
  have hψ0 : ∀ x, ψ 0 x = 0 := fun x ↦ test_zero_on_boundary_of_isNonnegSmoothCompactTestOn hφ x
  have hu_meas : AEStronglyMeasurable (Function.uncurry u_lim) μ_prod := by
    rw [← hprod_eq]; exact hu_memLp.aestronglyMeasurable
  have hu_bdd_lim : ∀ᵐ p : ℝ × ℝ ∂μ_prod, |u_lim p.1 p.2| ≤ M_u := by
    filter_upwards [hu_tendsto] with p hp
    exact isClosed_le continuous_abs continuous_const |>.mem_of_tendsto hp
      (Eventually.of_forall fun m ↦ abs_fvTimeSpaceApprox_le (u m) (hu_bdd m) p.1 p.2)
  obtain ⟨M_η0, hMη0⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cont.continuousOn
  obtain ⟨M_q0, hMq0⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont.continuousOn
  let M_η : ℝ := max M_η0 0
  let M_q : ℝ := max M_q0 0
  have hMη_nonneg : 0 ≤ M_η := le_max_right _ _
  have hMq_nonneg : 0 ≤ M_q := le_max_right _ _
  have hη_bdd : ∀ s, |s| ≤ M_u → |η s| ≤ M_η := fun s hs ↦
    (hMη0 s (abs_le.mp hs)).trans (le_max_left _ _)
  have hq_bdd : ∀ s, |s| ≤ M_u → |q s| ≤ M_q := fun s hs ↦
    (hMq0 s (abs_le.mp hs)).trans (le_max_left _ _)
  obtain ⟨R_p, hRp_pos, hRp⟩ : ∃ R_p > 0, ∀ x ∈ tsupport (Function.uncurry ψ), ‖x‖ < R_p := by
    obtain ⟨R, hR⟩ := hψ_supp.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
    have hx' := hR hx
    rw [Metric.mem_ball, dist_zero_right] at hx'
    exact hx'.trans_le (le_max_left _ _)
  have hψ_zero : ∀ t x, R_p ≤ max |t| |x| → ψ t x = 0 := by
    intro t x hmax
    by_contra hne
    have hmem : (t, x) ∈ tsupport (Function.uncurry ψ) :=
      subset_tsupport (Function.uncurry ψ) (Function.mem_support.mpr hne)
    have hnorm := hRp (t, x) hmem
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    linarith
  have hψ_dt_zero : ∀ t x, R_p ≤ max |t| |x| → deriv (fun s ↦ ψ s x) t = 0 := by
    intro t x hmax
    by_contra hne
    have hmem : (t, x) ∈ tsupport (Function.uncurry ψ) := by
      by_contra hnot
      have hopen : (tsupport (Function.uncurry ψ))ᶜ ∈ 𝓝 (t, x) :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
      have hcont_slice : Continuous fun s : ℝ ↦ (s, x) := continuous_id.prodMk continuous_const
      have hev : (fun s ↦ ψ s x) =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
        filter_upwards [hcont_slice.continuousAt.preimage_mem_nhds hopen] with s hs
        by_contra hne'
        exact hs (subset_tsupport (Function.uncurry ψ) (Function.mem_support.mpr hne'))
      exact hne (hev.deriv_eq.trans (deriv_const t 0))
    have hnorm := hRp (t, x) hmem
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    linarith
  have hψ_dx_zero : ∀ t x, R_p ≤ max |t| |x| → deriv (fun y ↦ ψ t y) x = 0 := by
    intro t x hmax
    by_contra hne
    have hmem : (t, x) ∈ tsupport (Function.uncurry ψ) := by
      by_contra hnot
      have hopen : (tsupport (Function.uncurry ψ))ᶜ ∈ 𝓝 (t, x) :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
      have hcont_slice : Continuous fun y : ℝ ↦ (t, y) := continuous_const.prodMk continuous_id
      have hev : (fun y ↦ ψ t y) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
        filter_upwards [hcont_slice.continuousAt.preimage_mem_nhds hopen] with y hy
        by_contra hne'
        exact hy (subset_tsupport (Function.uncurry ψ) (Function.mem_support.mpr hne'))
      exact hne (hev.deriv_eq.trans (deriv_const x 0))
    have hnorm := hRp (t, x) hmem
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    linarith
  have hdt_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s p.2) p.1 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry ψ) p (1, 0) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hψ_c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv
    rw [heq]
    exact (hψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry ψ) p (0, 1) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact ((hψ_c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv
    rw [heq]
    exact (hψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdt_supp : HasCompactSupport fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s p.2) p.1 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R_p)
      fun p hp ↦ ?_
    rw [Function.mem_support] at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    by_contra hlt; push Not at hlt
    exact hp (hψ_dt_zero p.1 p.2 hlt.le)
  have hdx_supp : HasCompactSupport fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R_p)
      fun p hp ↦ ?_
    rw [Function.mem_support] at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    by_contra hlt; push Not at hlt
    exact hp (hψ_dx_zero p.1 p.2 hlt.le)
  let bound : ℝ × ℝ → ℝ := fun p ↦
    M_η * |deriv (fun s ↦ ψ s p.2) p.1| + M_q * |deriv (fun y ↦ ψ p.1 y) p.2|
  have hbound_int : Integrable bound μ_prod := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ M_η * |deriv (fun s ↦ ψ s p.2) p.1|) μ_prod :=
      ((continuous_const.mul hdt_cont.abs).integrable_of_hasCompactSupport
        (hdt_supp.norm.mul_left)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have h2 : Integrable (fun p : ℝ × ℝ ↦ M_q * |deriv (fun y ↦ ψ p.1 y) p.2|) μ_prod :=
      ((continuous_const.mul hdx_cont.abs).integrable_of_hasCompactSupport
        (hdx_supp.norm.mul_left)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact h1.add h2
  have hF_meas : ∀ m, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      η (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
        q (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2)
      μ_prod := fun m ↦ by
    have hmU := measurable_fvTimeSpaceApprox (dt m) (dx m) (u m)
    exact ((hη_cont.measurable.comp hmU).aestronglyMeasurable.mul
        hdt_cont.aestronglyMeasurable).add
      ((hq_cont.measurable.comp hmU).aestronglyMeasurable.mul hdx_cont.aestronglyMeasurable)
  have hF_bd : ∀ m, ∀ᵐ p : ℝ × ℝ ∂μ_prod,
      ‖η (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
        q (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2‖ ≤
        bound p := fun m ↦ Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs]
    have hub : |fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2| ≤ M_u :=
      abs_fvTimeSpaceApprox_le (u m) (hu_bdd m) p.1 p.2
    calc |η (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
            q (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2|
        ≤ |η (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1| +
            |q (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2| :=
          abs_add_le _ _
      _ = |η (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2)| * |deriv (fun s ↦ ψ s p.2) p.1| +
            |q (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2)| *
              |deriv (fun y ↦ ψ p.1 y) p.2| := by
          rw [abs_mul, abs_mul]
      _ ≤ bound p := add_le_add
          (mul_le_mul_of_nonneg_right (hη_bdd _ hub) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hq_bdd _ hub) (abs_nonneg _))
  have hU_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      η (u_lim p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
        q (u_lim p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2) μ_prod :=
    ((hη_cont.comp_aestronglyMeasurable hu_meas).mul hdt_cont.aestronglyMeasurable).add
      ((hq_cont.comp_aestronglyMeasurable hu_meas).mul hdx_cont.aestronglyMeasurable)
  have hU_bd : ∀ᵐ p : ℝ × ℝ ∂μ_prod,
      ‖η (u_lim p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
        q (u_lim p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2‖ ≤ bound p := by
    filter_upwards [hu_bdd_lim] with p hp
    rw [Real.norm_eq_abs]
    calc |η (u_lim p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
            q (u_lim p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2|
        ≤ |η (u_lim p.1 p.2)| * |deriv (fun s ↦ ψ s p.2) p.1| +
            |q (u_lim p.1 p.2)| * |deriv (fun y ↦ ψ p.1 y) p.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ bound p := add_le_add
          (mul_le_mul_of_nonneg_right (hη_bdd _ hp) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hq_bdd _ hp) (abs_nonneg _))
  have hU_int : Integrable (fun p : ℝ × ℝ ↦
      η (u_lim p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
        q (u_lim p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2) μ_prod :=
    hbound_int.mono' hU_meas hU_bd
  let L_ent : ℝ := ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
    (η (u_lim t x) * deriv (fun s ↦ ψ s x) t + q (u_lim t x) * deriv (fun y ↦ ψ t y) x)
  have hrew_target : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (η (u_lim p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        q (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) = L_ent := by
    rw [hprod_eq]; exact integral_prod _ hU_int
  rw [hrew_target]
  let res_m : ℕ → ℝ := fun m ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
    (η (fvTimeSpaceApprox (dt m) (dx m) (u m) t x) * deriv (fun s ↦ ψ s x) t +
      q (fvTimeSpaceApprox (dt m) (dx m) (u m) t x) * deriv (fun y ↦ ψ t y) x)
  have hres_tendsto : Tendsto res_m atTop (𝓝 L_ent) := by
    have hprod_lim : Tendsto (fun m ↦ ∫ p : ℝ × ℝ,
        (η (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
          q (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2)
          ∂μ_prod) atTop
        (𝓝 (∫ p : ℝ × ℝ, (η (u_lim p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
          q (u_lim p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2) ∂μ_prod)) := by
      refine tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd ?_
      filter_upwards [hu_tendsto] with p hp
      exact ((hη_cont.tendsto _).comp hp |>.mul tendsto_const_nhds).add
        ((hq_cont.tendsto _).comp hp |>.mul tendsto_const_nhds)
    have hrew_m : ∀ m, ∫ p : ℝ × ℝ,
        (η (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
          q (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2)
          ∂μ_prod = res_m m := fun m ↦ integral_prod _ (hbound_int.mono' (hF_meas m) (hF_bd m))
    have hrew_u : ∫ p : ℝ × ℝ, (η (u_lim p.1 p.2) * deriv (fun s ↦ ψ s p.2) p.1 +
          q (u_lim p.1 p.2) * deriv (fun y ↦ ψ p.1 y) p.2) ∂μ_prod = L_ent :=
      integral_prod _ hU_int
    simpa only [hrew_m, hrew_u] using hprod_lim
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdf_cont : Continuous (fderiv ℝ (Function.uncurry ψ)) :=
    hψ_c1.continuous_fderiv one_ne_zero
  have hsupp_fderiv : HasCompactSupport (fderiv ℝ (Function.uncurry ψ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun p hne ↦ ?_
    by_contra hnot
    have hev : Function.uncurry ψ =ᶠ[𝓝 p] (0 : ℝ × ℝ → ℝ) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with q hq
      by_contra hψne
      have hlt := hRp q (subset_tsupport _ (Function.mem_support.mpr hψne))
      exact hq (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hlt.le))
    exact hne (by rw [hev.fderiv_eq, fderiv_zero]; simp)
  obtain ⟨M_grad, hM_grad_pos, hψ_grad⟩ : ∃ M_grad > 0,
      ∀ t x, ‖fderiv ℝ (Function.uncurry ψ) (t, x)‖ ≤ M_grad := by
    obtain ⟨M, hM⟩ := hsupp_fderiv.exists_bound_of_continuous hdf_cont
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t x ↦
      (hM (t, x)).trans (le_max_left _ _)⟩
  have hψ_uc : UniformContinuous (fderiv ℝ (Function.uncurry ψ)) :=
    hsupp_fderiv.uniformContinuous_of_continuous hdf_cont
  have hdx_uc : UniformContinuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry ψ) p (0, 1) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact ((hψ_c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv
    rw [heq]
    have huc := hψ_uc
    rw [Metric.uniformContinuous_iff] at huc ⊢
    intro δ hδ
    obtain ⟨ρ, hρ_pos, hρ⟩ := huc δ hδ
    refine ⟨ρ, hρ_pos, fun {p q'} hpq ↦ ?_⟩
    calc dist (fderiv ℝ (Function.uncurry ψ) p (0, 1)) (fderiv ℝ (Function.uncurry ψ) q' (0, 1))
        = ‖(fderiv ℝ (Function.uncurry ψ) p - fderiv ℝ (Function.uncurry ψ) q') (0, 1)‖ := rfl
      _ ≤ ‖fderiv ℝ (Function.uncurry ψ) p - fderiv ℝ (Function.uncurry ψ) q'‖ *
          ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (Function.uncurry ψ) p - fderiv ℝ (Function.uncurry ψ) q'‖ * 1 := by
          have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by
            rw [Prod.norm_def]; norm_num
          exact mul_le_mul_of_nonneg_left hnorm01 (norm_nonneg _)
      _ < δ := by simpa [dist_eq_norm] using hρ hpq
  let area_bd : ℝ := (R_p + 2) * (2 * R_p + 7)
  have harea_pos : 0 < area_bd := by positivity
  let δ_x : ℝ := (ε : ℝ) / (6 * (M_q + 1) * area_bd)
  have hδx_pos : 0 < δ_x := by positivity
  obtain ⟨ρ_x, hρx_pos, hρx⟩ := Metric.uniformContinuous_iff.mp hdx_uc δ_x hδx_pos
  have hdt_lt1 : ∀ᶠ m in atTop, dt m < 1 := (tendsto_order.mp hdt_lim).2 1 zero_lt_one
  have hdx_lt1 : ∀ᶠ m in atTop, dx m < 1 := (tendsto_order.mp hdx_lim).2 1 zero_lt_one
  have hdt_ltρ : ∀ᶠ m in atTop, dt m < ρ_x := (tendsto_order.mp hdt_lim).2 ρ_x hρx_pos
  have hdx_ltρ : ∀ᶠ m in atTop, dx m < ρ_x := (tendsto_order.mp hdx_lim).2 ρ_x hρx_pos
  have hdx_ltG : ∀ᶠ m in atTop,
      dx m < (ε : ℝ) / (3 * (M_grad * (R_p + 2) * L_G * M_TV + 1)) :=
    (tendsto_order.mp hdx_lim).2 _ (by positivity)
  have hres_lower : ∀ᶠ m in atTop, -(2 * (ε : ℝ) / 3) ≤ res_m m := by
    filter_upwards [hdt_lt1, hdx_lt1, hdt_ltρ, hdx_ltρ, hdx_ltG] with
      m hdt1 hdx1 hdtρ hdxρ hdxG
    have hdtm := hdt_pos m
    have hdxm := hdx_pos m
    let N_t : ℕ := Nat.ceil (R_p / dt m) + 1
    let N_x : ℤ := ⌈R_p / dx m⌉ + 2
    have hNx_pos : (1 : ℤ) ≤ N_x := by
      have : (0 : ℤ) ≤ ⌈R_p / dx m⌉ := Int.ceil_nonneg (by positivity)
      dsimp only [N_x]; omega
    have hNt_ge : R_p < (N_t : ℝ) * dt m := by
      have h1 : R_p / dt m ≤ (Nat.ceil (R_p / dt m) : ℝ) := Nat.le_ceil _
      have h2 : R_p ≤ (Nat.ceil (R_p / dt m) : ℝ) * dt m := (div_le_iff₀ hdtm).mp h1
      have h3 : (N_t : ℝ) * dt m = (Nat.ceil (R_p / dt m) : ℝ) * dt m + dt m := by
        dsimp only [N_t]; push_cast; ring
      linarith
    have hleft_le : cellLeftEdge (dx m) (-N_x) ≤ -R_p := by
      have h1 : R_p ≤ (⌈R_p / dx m⌉ : ℝ) * dx m := (div_le_iff₀ hdxm).mp (Int.le_ceil _)
      rw [cellLeftEdge_def]; dsimp only [N_x]; push_cast; nlinarith
    have hright_ge : R_p ≤ cellRightEdge (dx m) N_x := by
      have h1 : R_p ≤ (⌈R_p / dx m⌉ : ℝ) * dx m := (div_le_iff₀ hdxm).mp (Int.le_ceil _)
      rw [cellRightEdge_def]; dsimp only [N_x]; push_cast; nlinarith
    have hright_negNx : cellRightEdge (dx m) (-N_x) < -R_p := by
      have h1 : R_p ≤ (⌈R_p / dx m⌉ : ℝ) * dx m := (div_le_iff₀ hdxm).mp (Int.le_ceil _)
      rw [cellRightEdge_def]; dsimp only [N_x]; push_cast; nlinarith
    have hleft_Nx : R_p < cellLeftEdge (dx m) N_x := by
      have h1 : R_p ≤ (⌈R_p / dx m⌉ : ℝ) * dx m := (div_le_iff₀ hdxm).mp (Int.le_ceil _)
      rw [cellLeftEdge_def]; dsimp only [N_x]; push_cast; nlinarith
    let φBar : ℕ → ℤ → ℝ := fun n j ↦
      (dx m)⁻¹ * ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
        ψ ((n : ℝ) * dt m) x
    have hφBar_nonneg : ∀ n j, 0 ≤ dx m * φBar n j := fun n j ↦ by
      dsimp only [φBar]
      have hmul : dx m * ((dx m)⁻¹ *
          ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            ψ ((n : ℝ) * dt m) x) =
          ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            ψ ((n : ℝ) * dt m) x := by
        rw [← mul_assoc, mul_inv_cancel₀ hdxm.ne', one_mul]
      rw [hmul]
      exact setIntegral_nonneg measurableSet_Ico fun x _ ↦ hφ.2 (((n : ℝ) * dt m), x)
    have hφBar_zero : ∀ j, φBar 0 j = 0 := fun j ↦ by
      dsimp only [φBar]; simp [hψ0]
    have hφBar_Nt : ∀ j, φBar N_t j = 0 := fun j ↦ by
      dsimp only [φBar]
      have h0 : ∀ x ∈ Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
          ψ ((N_t : ℝ) * dt m) x = 0 := fun x _ ↦ by
        refine hψ_zero _ _ ?_
        rw [abs_of_pos (mul_pos (Nat.cast_pos.mpr (by dsimp only [N_t]; omega)) hdtm)]
        exact le_max_of_le_left hNt_ge.le
      rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]
    have hφBar_left : ∀ n, φBar n (-N_x) = 0 := fun n ↦ by
      dsimp only [φBar]
      have h0 : ∀ x ∈ Set.Ico (cellLeftEdge (dx m) (-N_x)) (cellRightEdge (dx m) (-N_x)),
          ψ ((n : ℝ) * dt m) x = 0 := fun x hx ↦ by
        refine hψ_zero _ _ ?_
        have hx_neg : x < -R_p := hx.2.trans hright_negNx
        have hx0 : x < 0 := by linarith
        rw [abs_of_neg hx0]
        exact le_max_of_le_right (by linarith)
      rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]
    have hφBar_right : ∀ n, ∀ j ≥ N_x, φBar n j = 0 := fun n j hj ↦ by
      dsimp only [φBar]
      have h0 : ∀ x ∈ Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
          ψ ((n : ℝ) * dt m) x = 0 := fun x hx ↦ by
        refine hψ_zero _ _ ?_
        have hle_edge : cellLeftEdge (dx m) N_x ≤ cellLeftEdge (dx m) j := by
          rw [cellLeftEdge_def, cellLeftEdge_def]
          have hle_j : (N_x : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          exact mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        have hx_pos : R_p < x := hleft_Nx.trans_le (hle_edge.trans hx.1)
        exact le_max_of_le_right (hx_pos.le.trans (le_abs_self x))
      rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]
    have hcell_union :
        (⋃ j ∈ Finset.Icc (-N_x) N_x,
          Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) =
          Set.Ico (cellLeftEdge (dx m) (-N_x)) (cellRightEdge (dx m) N_x) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_Ico, exists_prop]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, hx1, hx2⟩
        have h1 : cellLeftEdge (dx m) (-N_x) ≤ cellLeftEdge (dx m) j := by
          rw [cellLeftEdge_def, cellLeftEdge_def]
          have : ((-N_x : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          exact mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        have h2 : cellRightEdge (dx m) j ≤ cellRightEdge (dx m) N_x := by
          rw [cellRightEdge_def, cellRightEdge_def]
          have : (j : ℝ) ≤ (N_x : ℝ) := by exact_mod_cast hj2
          exact mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        exact ⟨h1.trans hx1, hx2.trans_le h2⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨cellIndex (dx m) x, ⟨?_, ?_⟩, isCellIndex_cellIndex hdxm x⟩
        · by_contra hlt; push Not at hlt
          have hlt' : cellIndex (dx m) x ≤ -N_x - 1 := by omega
          have h2 : cellRightEdge (dx m) (cellIndex (dx m) x) ≤ cellLeftEdge (dx m) (-N_x) := by
            rw [cellRightEdge_def, cellLeftEdge_def]
            have : (cellIndex (dx m) x : ℝ) + 1 / 2 ≤ ((-N_x : ℤ) : ℝ) - 1 / 2 := by
              have : (cellIndex (dx m) x : ℝ) ≤ ((-N_x - 1 : ℤ) : ℝ) := by exact_mod_cast hlt'
              push_cast at this ⊢; linarith
            exact mul_le_mul_of_nonneg_right this hdxm.le
          linarith [(isCellIndex_cellIndex hdxm x).2]
        · by_contra hlt; push Not at hlt
          have hlt' : N_x + 1 ≤ cellIndex (dx m) x := by omega
          have h1 : cellRightEdge (dx m) N_x ≤ cellLeftEdge (dx m) (cellIndex (dx m) x) := by
            rw [cellRightEdge_def, cellLeftEdge_def]
            have : ((N_x : ℤ) : ℝ) + 1 / 2 ≤ (cellIndex (dx m) x : ℝ) - 1 / 2 := by
              have : ((N_x + 1 : ℤ) : ℝ) ≤ (cellIndex (dx m) x : ℝ) := by exact_mod_cast hlt'
              push_cast at this ⊢; linarith
            exact mul_le_mul_of_nonneg_right this hdxm.le
          linarith [(isCellIndex_cellIndex hdxm x).1]
    have hcell_disj : Pairwise fun j k : ℤ ↦ Disjoint
        (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j))
        (Set.Ico (cellLeftEdge (dx m) k) (cellRightEdge (dx m) k)) := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro x hxj hxk
      exact hjk ((eq_cellIndex_of_isCellIndex hdxm hxj).trans
        (eq_cellIndex_of_isCellIndex hdxm hxk).symm)
    have htime_union :
        (⋃ n ∈ Finset.range N_t, Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)) =
          Set.Ico 0 ((N_t : ℝ) * dt m) := by
      ext t
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ico, exists_prop]
      constructor
      · rintro ⟨n, hn, ht1, ht2⟩
        have h0 : (0 : ℝ) ≤ (n : ℝ) * dt m := mul_nonneg (Nat.cast_nonneg n) hdtm.le
        have hN : (((n + 1 : ℕ) : ℝ)) * dt m ≤ (N_t : ℝ) * dt m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hdtm.le
        exact ⟨h0.trans ht1, ht2.trans_le hN⟩
      · rintro ⟨ht1, ht2⟩
        refine ⟨Nat.floor (t / dt m), ?_, ?_, ?_⟩
        · rw [Nat.floor_lt (div_nonneg ht1 hdtm.le)]
          exact (div_lt_iff₀ hdtm).mpr ht2
        · have := (Nat.floor_le (div_nonneg ht1 hdtm.le))
          exact (le_div_iff₀ hdtm).mp this
        · have := Nat.lt_floor_add_one (t / dt m)
          push_cast; exact (div_lt_iff₀ hdtm).mp this
    have htime_disj : Pairwise fun a b : ℕ ↦ Disjoint
        (Set.Ico ((a : ℝ) * dt m) (((a + 1 : ℕ) : ℝ) * dt m))
        (Set.Ico ((b : ℝ) * dt m) (((b + 1 : ℕ) : ℝ) * dt m)) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro t hta htb
      have ha : Nat.floor (t / dt m) = a := Nat.floor_eq_iff (div_nonneg
        ((mul_nonneg (Nat.cast_nonneg a) hdtm.le).trans hta.1) hdtm.le) |>.mpr
        ⟨(le_div_iff₀ hdtm).mpr hta.1, (div_lt_iff₀ hdtm).mpr (by push_cast at hta; exact hta.2)⟩
      have hb : Nat.floor (t / dt m) = b := Nat.floor_eq_iff (div_nonneg
        ((mul_nonneg (Nat.cast_nonneg b) hdtm.le).trans htb.1) hdtm.le) |>.mpr
        ⟨(le_div_iff₀ hdtm).mpr htb.1, (div_lt_iff₀ hdtm).mpr (by push_cast at htb; exact htb.2)⟩
      exact hab (ha.symm.trans hb)
    let G_st : ℝ → ℝ → ℝ := fun t x ↦
      η (fvTimeSpaceApprox (dt m) (dx m) (u m) t x) * deriv (fun s ↦ ψ s x) t +
        q (fvTimeSpaceApprox (dt m) (dx m) (u m) t x) * deriv (fun y ↦ ψ t y) x
    have hGst_prod : Integrable (Function.uncurry G_st) μ_prod :=
      hbound_int.mono' (hF_meas m) (hF_bd m)
    have hGst_slice : ∀ t : ℝ, Integrable (G_st t) volume := fun t ↦ by
      have hmU := measurable_fvSpaceApprox (dx m) (u m (Nat.floor (t / dt m)))
      have hcont_t : Continuous fun x ↦ deriv (fun s ↦ ψ s x) t :=
        hdt_cont.comp (continuous_const.prodMk continuous_id)
      have hcont_x : Continuous fun x ↦ deriv (fun y ↦ ψ t y) x :=
        hdx_cont.comp (continuous_const.prodMk continuous_id)
      have haesm : AEStronglyMeasurable (G_st t) volume :=
        ((hη_cont.measurable.comp hmU).aestronglyMeasurable.mul
            hcont_t.aestronglyMeasurable).add
          ((hq_cont.measurable.comp hmU).aestronglyMeasurable.mul hcont_x.aestronglyMeasurable)
      have hsupp : HasCompactSupport fun x : ℝ ↦
          M_η * |deriv (fun s ↦ ψ s x) t| + M_q * |deriv (fun y ↦ ψ t y) x| := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R_p)
          fun x hx ↦ ?_
        rw [Function.mem_support] at hx
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        by_contra hlt; push Not at hlt
        have h1 := hψ_dt_zero t x (le_max_of_le_right hlt.le)
        have h2 := hψ_dx_zero t x (le_max_of_le_right hlt.le)
        simp [h1, h2] at hx
      have hint_bd : Integrable (fun x : ℝ ↦
          M_η * |deriv (fun s ↦ ψ s x) t| + M_q * |deriv (fun y ↦ ψ t y) x|) volume :=
        ((continuous_const.mul hcont_t.abs).add
          (continuous_const.mul hcont_x.abs)).integrable_of_hasCompactSupport hsupp
      refine hint_bd.mono' haesm (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have hub : |fvTimeSpaceApprox (dt m) (dx m) (u m) t x| ≤ M_u :=
        abs_fvTimeSpaceApprox_le (u m) (hu_bdd m) t x
      calc |G_st t x|
          ≤ |η (fvTimeSpaceApprox (dt m) (dx m) (u m) t x)| * |deriv (fun s ↦ ψ s x) t| +
              |q (fvTimeSpaceApprox (dt m) (dx m) (u m) t x)| * |deriv (fun y ↦ ψ t y) x| := by
            dsimp only [G_st]; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ M_η * |deriv (fun s ↦ ψ s x) t| + M_q * |deriv (fun y ↦ ψ t y) x| :=
            add_le_add (mul_le_mul_of_nonneg_right (hη_bdd _ hub) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (hq_bdd _ hub) (abs_nonneg _))
    have htime_outer : Integrable (fun t ↦ ∫ x : ℝ, G_st t x) (volume.restrict (Ioi 0)) :=
      hGst_prod.integral_prod_left
    have hst_eq : res_m m = ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        (dx m * η (u m n j) * (φBar (n + 1) j - φBar n j) +
          q (u m n j) * ∫ t in Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m),
            ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
              deriv (fun y ↦ ψ t y) x) := by
      have hae_ind : (Ioi (0 : ℝ)).indicator (fun t ↦ ∫ x : ℝ, G_st t x) =ᵐ[volume]
          (Set.Ico (0 : ℝ) ((N_t : ℝ) * dt m)).indicator (fun t ↦ ∫ x : ℝ, G_st t x) := by
        have hnot0 : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hnot0] with t ht0
        by_cases ht_pos : 0 < t
        · by_cases ht_lt : t < (N_t : ℝ) * dt m
          · have hm_ico : t ∈ Set.Ico 0 ((N_t : ℝ) * dt m) := ⟨ht_pos.le, ht_lt⟩
            rw [Set.indicator_of_mem ht_pos, Set.indicator_of_mem hm_ico]
          · have hnm_ico : t ∉ Set.Ico 0 ((N_t : ℝ) * dt m) := fun h ↦ ht_lt h.2
            rw [Set.indicator_of_mem ht_pos, Set.indicator_of_notMem hnm_ico]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun x : ℝ ↦ ?_)
            have hle : R_p ≤ max |t| |x| :=
              hNt_ge.le.trans ((not_lt.mp ht_lt).trans ((le_abs_self t).trans (le_max_left _ _)))
            dsimp only [G_st]
            rw [hψ_dt_zero t x hle, hψ_dx_zero t x hle]
            simp
        · have hnm_ico : t ∉ Set.Ico 0 ((N_t : ℝ) * dt m) :=
            fun h ↦ ht_pos (lt_of_le_of_ne h.1 ht0.symm)
          rw [Set.indicator_of_notMem ht_pos, Set.indicator_of_notMem hnm_ico]
      have h1 : res_m m = ∫ t in Set.Ico 0 ((N_t : ℝ) * dt m), ∫ x : ℝ, G_st t x := by
        dsimp only [res_m]
        rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hae_ind,
          integral_indicator measurableSet_Ico]
      have hIco_int : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, G_st t x)
          (Set.Ico 0 ((N_t : ℝ) * dt m)) volume := by
        have h1' : Integrable ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ∫ x : ℝ, G_st t x)) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr htime_outer
        exact (integrable_indicator_iff measurableSet_Ico).mp (h1'.congr hae_ind)
      rw [h1, ← htime_union,
        integral_biUnion_finset (Finset.range N_t) (fun _ _ ↦ measurableSet_Ico)
          (fun a _ b _ hab ↦ htime_disj hab)
          (fun n _ ↦ hIco_int.mono_set (by
            intro t ht; simp only [Set.mem_Ico] at ht ⊢
            exact ⟨(mul_nonneg (Nat.cast_nonneg n) hdtm.le).trans ht.1,
              ht.2.trans_le (mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.mem_range.mp ‹n ∈ Finset.range N_t›)) hdtm.le)⟩))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hslice_n : ∀ t ∈ Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m),
          ∫ x : ℝ, G_st t x =
            ∑ j ∈ Finset.Icc (-N_x) N_x,
              (η (u m n j) * (∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun s ↦ ψ s x) t) +
              q (u m n j) * (∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun y ↦ ψ t y) x)) := by
        intro t ht
        have hfloor : Nat.floor (t / dt m) = n := by
          rw [Nat.floor_eq_iff (div_nonneg
            ((mul_nonneg (Nat.cast_nonneg n) hdtm.le).trans ht.1) hdtm.le)]
          exact ⟨(le_div_iff₀ hdtm).mpr ht.1,
            (div_lt_iff₀ hdtm).mpr (by push_cast at ht; exact ht.2)⟩
        have h2 : ∫ x : ℝ, G_st t x =
            ∫ x in Set.Ico (cellLeftEdge (dx m) (-N_x)) (cellRightEdge (dx m) N_x), G_st t x := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
          simp only [Set.mem_Ico, not_and, not_lt] at hx
          have hxr : R_p ≤ |x| := by
            by_cases hlt : x < cellLeftEdge (dx m) (-N_x)
            · have : x < -R_p := hlt.trans_le hleft_le
              have hx0 : x < 0 := by linarith
              rw [abs_of_neg hx0]; linarith
            · push Not at hlt
              have : R_p ≤ x := hright_ge.trans (hx hlt)
              exact this.trans (le_abs_self x)
          dsimp only [G_st]
          simp [hψ_dt_zero t x (le_max_of_le_right hxr), hψ_dx_zero t x (le_max_of_le_right hxr)]
        rw [h2, ← hcell_union,
          integral_biUnion_finset (Finset.Icc (-N_x) N_x) (fun _ _ ↦ measurableSet_Ico)
            (fun a _ b _ hab ↦ hcell_disj hab)
            (fun j _ ↦ (hGst_slice t).integrableOn)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq_on : Set.EqOn (G_st t)
            (fun x ↦ η (u m n j) * deriv (fun s ↦ ψ s x) t +
              q (u m n j) * deriv (fun y ↦ ψ t y) x)
            (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) := by
          intro x hx
          dsimp only [G_st]
          rw [fvTimeSpaceApprox_eq_of_mem_Ico hdtm hdxm (u m) ht hx]
        rw [setIntegral_congr_fun measurableSet_Ico heq_on]
        have hint_dt : IntegrableOn (fun x ↦ deriv (fun s ↦ ψ s x) t)
            (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) :=
          ((hdt_cont.comp (continuous_const.prodMk
            continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        have hint_dx : IntegrableOn (fun x ↦ deriv (fun y ↦ ψ t y) x)
            (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) :=
          ((hdx_cont.comp (continuous_const.prodMk
            continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        rw [integral_add (hint_dt.const_mul (η (u m n j))) (hint_dx.const_mul (q (u m n j))),
          integral_const_mul, integral_const_mul]
      have hpi_add : ∀ (j : ℤ) (t : ℝ),
          η (u m n j) *
              (∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun s ↦ ψ s x) t) +
            q (u m n j) *
              (∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun y ↦ ψ t y) x) =
          ((fun t ↦ η (u m n j) *
              (∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun s ↦ ψ s x) t)) +
          (fun t ↦ q (u m n j) *
              (∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun y ↦ ψ t y) x))) t := fun _ _ ↦ rfl
      rw [setIntegral_congr_fun measurableSet_Ico hslice_n]
      simp only [hpi_add]
      rw [setIntegral_finset_sum_er (Finset.Icc (-N_x) N_x) _ _ (fun j _ ↦ by
          have hint_t_dt : IntegrableOn
              (fun t ↦ ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun s ↦ ψ s x) t)
              (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)) := by
            have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s p.2) p.1)
                ((volume.restrict (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m))).prod
                  (volume.restrict (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)))) :=
              (hdt_cont.integrable_of_hasCompactSupport hdt_supp).mono_measure
                (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
            exact hprod_int.integral_prod_left
          have hint_t_dx : IntegrableOn
              (fun t ↦ ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun y ↦ ψ t y) x)
              (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)) := by
            have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2)
                ((volume.restrict (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m))).prod
                  (volume.restrict (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)))) :=
              (hdx_cont.integrable_of_hasCompactSupport hdx_supp).mono_measure
                (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
            exact hprod_int.integral_prod_left
          exact (hint_t_dt.const_mul (η (u m n j))).add (hint_t_dx.const_mul (q (u m n j))))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hint_t_dt : IntegrableOn
          (fun t ↦ ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            deriv (fun s ↦ ψ s x) t)
          (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)) := by
        have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s p.2) p.1)
            ((volume.restrict (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m))).prod
              (volume.restrict (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)))) :=
          (hdt_cont.integrable_of_hasCompactSupport hdt_supp).mono_measure
            (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        exact hprod_int.integral_prod_left
      have hint_t_dx : IntegrableOn
          (fun t ↦ ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            deriv (fun y ↦ ψ t y) x)
          (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)) := by
        have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ p.1 y) p.2)
            ((volume.restrict (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m))).prod
              (volume.restrict (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)))) :=
          (hdx_cont.integrable_of_hasCompactSupport hdx_supp).mono_measure
            (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        exact hprod_int.integral_prod_left
      have hadd_eq := integral_add (hint_t_dt.const_mul (η (u m n j)))
        (hint_t_dx.const_mul (q (u m n j)))
      simp_rw [← hpi_add j]
      rw [hadd_eq, integral_const_mul, integral_const_mul]
      congr 1
      have hprod_fub :
          ∫ t in Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m),
            ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
              deriv (fun s ↦ ψ s x) t =
          ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            ∫ t in Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m),
              deriv (fun s ↦ ψ s x) t := by
        have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s p.2) p.1)
            ((volume.restrict (Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m))).prod
              (volume.restrict (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)))) :=
          (hdt_cont.integrable_of_hasCompactSupport hdt_supp).mono_measure
            (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        exact integral_integral_swap hprod_int
      rw [hprod_fub]
      have hftc_x : ∀ x,
          ∫ t in Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m),
            deriv (fun s ↦ ψ s x) t =
          ψ (((n + 1 : ℕ) : ℝ) * dt m) x - ψ ((n : ℝ) * dt m) x := fun x ↦ by
        have hle : (n : ℝ) * dt m ≤ (((n + 1 : ℕ) : ℝ)) * dt m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hdtm.le
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle]
        have hslice_x : ContDiff ℝ 1 fun s : ℝ ↦ ψ s x :=
          hψ_c1.comp (contDiff_id.prodMk contDiff_const)
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hslice_x.differentiable one_ne_zero s).hasDerivAt)
          ((hslice_x.continuous_deriv le_rfl).intervalIntegrable _ _)
      simp_rw [hftc_x]
      have hint_n1 : IntegrableOn (fun x ↦ ψ (((n + 1 : ℕ) : ℝ) * dt m) x)
          (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) :=
        ((hψ_c1.continuous.comp (continuous_const.prodMk
          continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self
      have hint_n0 : IntegrableOn (fun x ↦ ψ ((n : ℝ) * dt m) x)
          (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) :=
        ((hψ_c1.continuous.comp (continuous_const.prodMk
          continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self
      rw [integral_sub hint_n1 hint_n0]
      dsimp only [φBar]
      field_simp [hdxm.ne']
    rw [hst_eq]
    exact residual_discrete_ibp_lower_bound_er hdtm hdxm hMTV hLG hMq_nonneg hRp_pos
      hM_grad_pos hδx_pos rfl hdt1 hdx1 hdtρ hdxρ hdxG (hu_bdd m) (hu_tv m) (hG_cons m)
      (hineq m) hq_bdd hψ_c1 hdx_cont hdx_supp hψ_grad (fun {_ _} h ↦ hρx h) rfl rfl
      (fun _ _ ↦ rfl) hφBar_nonneg hφBar_zero hφBar_Nt hφBar_left hφBar_right
  have hL_ge : -(2 * (ε : ℝ) / 3) ≤ L_ent :=
    ge_of_tendsto hres_tendsto hres_lower
  linarith [show (0 : ℝ) < ε from hε]

end NumericalAnalysis.FiniteVolume
