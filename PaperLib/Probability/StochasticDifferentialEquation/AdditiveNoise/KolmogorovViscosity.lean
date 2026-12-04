module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn

/-!
# Unconditional Feynman–Kac Viscosity Existence and Uniqueness for Linear Kolmogorov Equations

This module proves the complete, unconditional (under standard Lean axioms) existence and uniqueness
theorems for
polynomially-growing Kolmogorov viscosity solutions of the linear backward PDE
`∂ₜ u(t, x) = ⟪∇_x u(t, x), φ₁(x)⟫ + ∑ i, ∑ j, A i j * (D²_x u(t, x)) i j` on `(0, T) × ℝ^d`,
`u(0, x) = φ₀(x)`, with positive semidefinite diffusion matrix `A`, globally `K`-Lipschitz drift
`φ₁`, and continuous polynomially-growing initial datum `φ₀`:

1. **Parabolic viscosity stability & Existence**: smooth compactly supported polynomial-growth
   approximants `g₀` and smooth `K`-Lipschitz drift mollifications `g₁` yield classical `C^{1,2}`
   Feynman–Kac solutions converging locally uniformly on `[0, T] × ℝ^d` to
   `kolmogorovExpectationSolution A φ₀ φ₁`, which inherits the Kolmogorov viscosity solution
   property via strict local-maximum perturbation `φ + (t - t₀)^2 + ‖x - x₀‖^4`.
2. **Smooth-barrier comparison & Uniqueness**: smooth super-polynomial radial Lyapunov barriers
   `Ψ_m(t, x) = exp ((λ + 1) * t) * (1 + ‖x‖^2)^m` added to the classical approximants `v_k` form
   global `C^{1,2}` upper and lower barriers on `[0, t₁] × ℝ^d`, forcing every polynomially-growing
   Kolmogorov viscosity solution `u` to coincide with `kolmogorovExpectationSolution A φ₀ φ₁` on
   `[0, T] × ℝ^d`.

## Main declarations

* `ProbabilityTheory.isKolmogorovViscositySolution_kolmogorovExpectationSolution`: unconditional
  (under standard Lean axioms) existence of a polynomially-growing Kolmogorov viscosity solution
  given by
  `kolmogorovExpectationSolution A φ₀ φ₁`.
* `ProbabilityTheory.eq_kolmogorovExpectationSolution_of_isKolmogorovViscositySolution`:
  unconditional (under standard Lean axioms) uniqueness of polynomially-growing Kolmogorov viscosity
  solutions on
  `[0, T] × ℝ^d`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Set Topology WithLp
open scoped ENNReal Gradient MatrixOrder NNReal Real

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 4: Parabolic viscosity stability and unconditional existence -/

section StabilityAndExistence

variable {d : ℕ}

/-- Auxiliary `C^∞` strict local-maximum bump `ψ_η(t, x) = η * ((t - t₀)^2 + ‖x - x₀‖^4)` has
vanishing first time derivative, spatial gradient, and spatial Hessian at `(t₀, x₀)`. -/
private lemma parabolic_strict_bump_props (T : ℝ) (t₀ : ℝ) (x₀ : Euc(d)) (η : ℝ) :
    let b : ℝ → Euc(d) → ℝ := fun t x ↦ η * ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 4)
    IsParabolicC12On (Ioo 0 T) univ b ∧
    b t₀ x₀ = 0 ∧
    deriv (fun s ↦ b s x₀) t₀ = 0 ∧
    ∇ (b t₀) x₀ = 0 ∧
    TauCeti.PDE.spatialHessianMatrix b t₀ x₀ = 0 := by
  let b₁ : ℝ → Euc(d) → ℝ := fun t _ ↦ η * (t - t₀) ^ 2
  let b₂ : ℝ → Euc(d) → ℝ := fun _ x ↦ η * ‖x - x₀‖ ^ 4
  have hα : ContDiff ℝ 1 (fun t : ℝ ↦ η * (t - t₀) ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hsq : ContDiff ℝ 2 (fun x : Euc(d) ↦ ‖x - x₀‖ ^ 2) := by
    have h : ContDiff ℝ 2 (fun x : Euc(d) ↦ @inner ℝ _ _ (x - x₀) (x - x₀)) :=
      (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    have heq : (fun x : Euc(d) ↦ @inner ℝ _ _ (x - x₀) (x - x₀)) =
        fun x : Euc(d) ↦ ‖x - x₀‖ ^ 2 := funext fun x ↦ real_inner_self_eq_norm_sq (x - x₀)
    rwa [heq] at h
  have hpow4 : ContDiff ℝ 2 (fun x : Euc(d) ↦ ‖x - x₀‖ ^ 4) := by
    have h : ContDiff ℝ 2 (fun x : Euc(d) ↦ (‖x - x₀‖ ^ 2) ^ 2) := hsq.pow 2
    have heq : (fun x : Euc(d) ↦ (‖x - x₀‖ ^ 2) ^ 2) = fun x : Euc(d) ↦ ‖x - x₀‖ ^ 4 :=
      funext fun x ↦ by ring
    rwa [heq] at h
  have hβ : ContDiff ℝ 2 (fun x : Euc(d) ↦ η * ‖x - x₀‖ ^ 4) :=
    contDiff_const.mul hpow4
  have hb_eq : (fun t x ↦ η * ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) = fun t x ↦ b₁ t x + b₂ t x :=
    funext fun t ↦ funext fun x ↦ by dsimp only [b₁, b₂]; ring
  have hc12_1 : IsParabolicC12On (Ioo 0 T) univ b₁ := by
    simpa [b₁] using isParabolicC12On_mul_sep (Ioo 0 T) (univ : Set (Euc(d))) hα
      (contDiff_const (c := (1 : ℝ)))
  have hc12_2 : IsParabolicC12On (Ioo 0 T) univ b₂ := by
    simpa [b₂] using isParabolicC12On_mul_sep (Ioo 0 T) (univ : Set (Euc(d)))
      (contDiff_const (c := (1 : ℝ))) hβ
  have hc12 : IsParabolicC12On (Ioo 0 T) univ (fun t x ↦ η * ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) := by
    rw [hb_eq]; exact hc12_1.add isOpen_univ hc12_2
  have hdt : deriv (fun s ↦ η * ((s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 4)) t₀ = 0 := by
    have hd : HasDerivAt (fun s : ℝ ↦ η * ((s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 4))
        (η * (2 * (t₀ - t₀) ^ 1 * 1 + 0)) t₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t₀ - t₀) ^ 1 * 1) t₀ :=
        ((hasDerivAt_id t₀).sub_const t₀).pow 2
      exact (h1.add (hasDerivAt_const t₀ _)).const_mul η
    rw [hd.deriv]; simp
  have hfderiv_eq : ∀ x : Euc(d), fderiv ℝ (fun y : Euc(d) ↦ ‖y - x₀‖ ^ 4) x =
      (4 * ‖x - x₀‖ ^ 2) • innerSL ℝ (x - x₀) := fun x ↦ by
    have hinner : HasFDerivAt (fun y : Euc(d) ↦ ‖y - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
      have h1 := ((hasFDerivAt_id x).sub_const x₀).inner ℝ ((hasFDerivAt_id x).sub_const x₀)
      refine (h1.congr_of_eventuallyEq
        (.of_forall fun y ↦ (real_inner_self_eq_norm_sq (y - x₀)).symm)).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul, id_eq]
      rw [real_inner_comm v (x - x₀)]
      ring
    have h4 := hinner.pow 2
    have h4' : HasFDerivAt (fun y : Euc(d) ↦ ‖y - x₀‖ ^ 4)
        ((4 * ‖x - x₀‖ ^ 2) • innerSL ℝ (x - x₀)) x := by
      refine (h4.congr_of_eventuallyEq (.of_forall fun y ↦ by ring)).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.reduceSub, pow_one]
      ring
    exact h4'.fderiv
  have hgrad0 : ∇ (fun x ↦ η * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) x₀ = 0 := by
    have hrew : (fun x : Euc(d) ↦ η * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) =
        fun x ↦ η * ‖x - x₀‖ ^ 4 := funext fun x ↦ by simp
    rw [hrew, gradient]
    have hfd : fderiv ℝ (fun x : Euc(d) ↦ η * ‖x - x₀‖ ^ 4) x₀ = 0 := by
      have h1 := fderiv_const_mul (hpow4.differentiable (by norm_num) x₀) η
      rw [h1, hfderiv_eq x₀]
      simp
    simp [hfd]
  have hhess0 : TauCeti.PDE.spatialHessianMatrix
      (fun t x ↦ η * ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) t₀ x₀ = 0 := by
    have hrew : (fun x : Euc(d) ↦ η * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) =
        fun x ↦ η * ‖x - x₀‖ ^ 4 := funext fun x ↦ by simp
    have hfd_fun : fderiv ℝ (fun x : Euc(d) ↦ η * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) =
        fun x ↦ (4 * η * ‖x - x₀‖ ^ 2) • innerSL ℝ (x - x₀) := funext fun x ↦ by
      rw [hrew, fderiv_const_mul (hpow4.differentiable (by norm_num) x) η,
        hfderiv_eq x, smul_smul]
      ring_nf
    have hd2_zero : HasFDerivAt
        (fun x : Euc(d) ↦ (4 * η * ‖x - x₀‖ ^ 2) • innerSL ℝ (x - x₀))
        (0 : Euc(d) →L[ℝ] (Euc(d) →L[ℝ] ℝ)) x₀ := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_smul, sub_zero,
        zero_apply]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hC : 0 < 4 * |η| + 1 := by positivity
      filter_upwards [ball_mem_nhds (0 : Euc(d)) (Real.sqrt_pos.mpr (div_pos hc hC))] with h hh
      rw [mem_ball_zero_iff] at hh
      have hsq_lt : ‖h‖ ^ 2 < c / (4 * |η| + 1) := by
        calc ‖h‖ ^ 2 < (√(c / (4 * |η| + 1))) ^ 2 :=
              sq_lt_sq' (by linarith [norm_nonneg h, Real.sqrt_nonneg (c / (4 * |η| + 1))]) hh
          _ = c / (4 * |η| + 1) := Real.sq_sqrt (div_nonneg hc.le hC.le)
      have hinner_norm : ‖innerSL ℝ h‖ ≤ ‖h‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun v ↦ by
          simpa using abs_real_inner_le_norm h v
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (sq_nonneg ‖h‖)]
      calc 4 * |η| * ‖h‖ ^ 2 * ‖innerSL ℝ h‖
          ≤ (4 * |η| + 1) * ‖h‖ ^ 2 * ‖h‖ := by
            have h1 : 4 * |η| * ‖h‖ ^ 2 ≤ (4 * |η| + 1) * ‖h‖ ^ 2 := by nlinarith [sq_nonneg ‖h‖]
            exact mul_le_mul h1 hinner_norm (norm_nonneg _) (by positivity)
        _ ≤ (4 * |η| + 1) * (c / (4 * |η| + 1)) * ‖h‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_lt.le hC.le) (norm_nonneg h)
        _ = c * ‖h‖ := by field_simp [hC.ne']
    ext i j
    rw [TauCeti.PDE.spatialHessianMatrix_apply, hfd_fun, hd2_zero.fderiv]
    simp
  exact ⟨hc12, by simp, hdt, hgrad0, hhess0⟩

/-- **Parabolic viscosity stability under locally uniform convergence**: if `u_n` are Kolmogorov
viscosity subsolutions with drifts `φ₁_n → φ₁` uniformly on compact sets and `u_n → u` uniformly on
every compact subset of `(0, T) × ℝ^d`, then `u` is a Kolmogorov viscosity subsolution for `φ₁`. -/
private lemma isKolmogorovViscositySubsolution_of_approx
    {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {φ₁ : Euc(d) → Euc(d)} {u : ℝ → Euc(d) → ℝ}
    (hφ₁_cont : Continuous φ₁)
    (happrox : ∀ (K_t : Set ℝ) (R : ℝ), IsCompact K_t → K_t ⊆ Ioo 0 T → 0 ≤ R →
      ∀ ε > 0, ∃ (u' : ℝ → Euc(d) → ℝ) (φ₁' : Euc(d) → Euc(d)),
        ContinuousOn (Function.uncurry u') (K_t ×ˢ closedBall 0 R) ∧
        IsKolmogorovViscositySubsolution T A φ₁' u' ∧
        (∀ t ∈ K_t, ∀ x ∈ closedBall 0 R, |u' t x - u t x| ≤ ε) ∧
        (∀ x ∈ closedBall 0 R, ‖φ₁' x - φ₁ x‖ ≤ ε)) :
    IsKolmogorovViscositySubsolution T A φ₁ u := by
  rw [isKolmogorovViscositySubsolution_iff]
  intro t₀ x₀ ht₀ φ hφ htouch
  obtain ⟨heq, δ₀, hδ₀_pos, htouch_le⟩ := TauCeti.PDE.touchesParabolicallyFromAbove_iff.mp htouch
  let r : ℝ := min (min (t₀ / 2) ((T - t₀) / 2)) (δ₀ / 4)
  have hr_pos : 0 < r :=
    lt_min (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2))) (by positivity)
  have hr_sub : Icc (t₀ - r) t₀ ⊆ Ioo 0 T := fun t ht ↦ by
    have hr_le1 : r ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  let Q : Set (ℝ × Euc(d)) := Icc (t₀ - r) t₀ ×ˢ closedBall x₀ r
  have hQ_cpt : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hQ_sub : Q ⊆ Ioo 0 T ×ˢ univ := fun p hp ↦ ⟨hr_sub hp.1, mem_univ p.2⟩
  have hQ_touch : ∀ p ∈ Q, u p.1 p.2 ≤ φ p.1 p.2 := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
    have h1 : |t - t₀| ≤ r := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h2 : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have h3 : |t - t₀| + ‖x - x₀‖ < δ₀ := by
      have : r ≤ δ₀ / 4 := min_le_right _ _
      linarith
    exact htouch_le (hr_sub ht) (mem_univ x) ht.2 h3
  let ψ : ℝ → Euc(d) → ℝ := fun t x ↦ φ t x + ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 4)
  obtain ⟨hb_c12, hb_zero, hb_dt, hb_grad, hb_hess⟩ := parabolic_strict_bump_props T t₀ x₀ 1
  have hψ_c12 : IsParabolicC12On (Ioo 0 T) univ ψ := by
    simpa [ψ] using hφ.add isOpen_univ hb_c12
  obtain ⟨_, hφ_dt, _, hφ_c2, _, _⟩ := isParabolicC12On_iff.mp hφ
  obtain ⟨_, hb_dt', _, hb_c2, _, _⟩ := isParabolicC12On_iff.mp hb_c12
  obtain ⟨hψ_cont, _, hψ_dt_cont, _, hψ_fd_cont, hψ_fd2_cont⟩ := isParabolicC12On_iff.mp hψ_c12
  have hψ_eq_val : ψ t₀ x₀ = φ t₀ x₀ := by simp [ψ]
  have hψ_dt : deriv (fun s ↦ ψ s x₀) t₀ = deriv (fun s ↦ φ s x₀) t₀ := by
    have h1 := (hφ_dt t₀ ht₀ x₀ (mem_univ x₀)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 4)
        (deriv (fun s ↦ 1 * ((s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 4)) t₀) t₀ := by
      simpa only [one_mul] using (hb_dt' t₀ ht₀ x₀ (mem_univ x₀)).hasDerivAt
    have h12 : HasDerivAt (fun s ↦ φ s x₀ + ((s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 4))
        (deriv (fun s ↦ φ s x₀) t₀ +
          deriv (fun s ↦ 1 * ((s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 4)) t₀) t₀ := h1.add h2
    rw [show (fun s ↦ ψ s x₀) = fun s ↦ φ s x₀ + ((s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 4) from rfl,
      h12.deriv, hb_dt, add_zero]
  have hψ_grad : ∇ (ψ t₀) x₀ = ∇ (φ t₀) x₀ := by
    have h1 := ((hφ_c2 t₀ ht₀ x₀ (mem_univ x₀)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Euc(d) ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)
        (fderiv ℝ (fun x ↦ 1 * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) x₀) x₀ := by
      simpa only [one_mul] using
        ((hb_c2 t₀ ht₀ x₀ (mem_univ x₀)).differentiableAt (by norm_num)).hasFDerivAt
    have h12 : fderiv ℝ (ψ t₀) x₀ = fderiv ℝ (φ t₀) x₀ +
        fderiv ℝ (fun x ↦ 1 * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) x₀ := (h1.add h2).fderiv
    simp only [gradient, h12, map_add]
    have : (InnerProductSpace.toDual ℝ (Euc(d))).symm
        (fderiv ℝ (fun x ↦ 1 * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 4)) x₀) = 0 := hb_grad
    rw [this, add_zero]
  have hψ_hess : TauCeti.PDE.spatialHessianMatrix ψ t₀ x₀ =
      TauCeti.PDE.spatialHessianMatrix φ t₀ x₀ := by
    ext i j
    have hev : fderiv ℝ (ψ t₀) =ᶠ[𝓝 x₀] fun x ↦ fderiv ℝ (φ t₀) x +
        fderiv ℝ (fun y ↦ 1 * ((t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 4)) x := .of_forall fun y ↦ by
      have h1 := ((hφ_c2 t₀ ht₀ y (mem_univ y)).differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Euc(d) ↦ (t₀ - t₀) ^ 2 + ‖z - x₀‖ ^ 4)
          (fderiv ℝ (fun z ↦ 1 * ((t₀ - t₀) ^ 2 + ‖z - x₀‖ ^ 4)) y) y := by
        simpa only [one_mul] using
          ((hb_c2 t₀ ht₀ y (mem_univ y)).differentiableAt (by norm_num)).hasFDerivAt
      exact (h1.add h2).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (ψ t₀)) x₀ = fderiv ℝ (fderiv ℝ (φ t₀)) x₀ +
        fderiv ℝ (fderiv ℝ (fun y ↦ 1 * ((t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 4))) x₀ := by
      rw [hev.fderiv_eq]
      have hd1 := (((hφ_c2 t₀ ht₀ x₀ (mem_univ x₀)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hd2 := (((hb_c2 t₀ ht₀ x₀ (mem_univ x₀)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hd1.add hd2).fderiv
    have h0 : fderiv ℝ (fderiv ℝ (fun y ↦ 1 * ((t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 4))) x₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
      have := congrFun (congrFun hb_hess i) j
      simpa only [TauCeti.PDE.spatialHessianMatrix_apply, Matrix.zero_apply] using this
    rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply, hfd2,
      add_apply, add_apply, h0, add_zero]
  -- Evaluate the PDE on `ψ` at a sequence of approximate maxima converging to `(t₀, x₀)`
  have hF_cont : ContinuousAt
      (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ ψ s p.2) p.1 -
        kolmogorovOperator A φ₁ p.1 p.2 0 (∇ (ψ p.1) p.2)
          (TauCeti.PDE.spatialHessianMatrix ψ p.1 p.2)) (t₀, x₀) := by
    have hnhds : Ioo 0 T ×ˢ univ ∈ 𝓝 (t₀, x₀) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩
    have h1 : ContinuousAt (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ ψ s p.2) p.1) (t₀, x₀) :=
      hψ_dt_cont.continuousAt hnhds
    have h2 : ContinuousAt (fun p : ℝ × Euc(d) ↦ fderiv ℝ (ψ p.1) p.2 (φ₁ p.2)) (t₀, x₀) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc(d)) (F := ℝ)).continuous.continuousAt.comp
        ((hψ_fd_cont.continuousAt hnhds).prodMk
          ((hφ₁_cont.comp continuous_snd).continuousAt))
    have h3 : ContinuousAt (fun p : ℝ × Euc(d) ↦ ∑ i : Fin d, ∑ j : Fin d,
        A i j * fderiv ℝ (fderiv ℝ (ψ p.1)) p.2 (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) (t₀, x₀) := by
      have hterm : ∀ i j : Fin d, ContinuousAt (fun p : ℝ × Euc(d) ↦
          A i j * fderiv ℝ (fderiv ℝ (ψ p.1)) p.2 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) (t₀, x₀) := fun i j ↦
        continuousAt_const.mul
          ((((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
            (ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ)
              (EuclideanSpace.single i 1))).continuous.continuousAt).comp
            (hψ_fd2_cont.continuousAt hnhds))
      have hsum_cont : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ × Euc(d) → ℝ),
          (∀ k ∈ s, ContinuousAt (f k) (t₀, x₀)) →
          ContinuousAt (fun p ↦ ∑ k ∈ s, f k p) (t₀, x₀) := by
        intro s f hf
        induction s using Finset.cons_induction with
        | empty => simpa using continuousAt_const
        | cons a s ha ih =>
          have hfa := hf a (Finset.mem_cons_self a s)
          have hfs := ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)
          have hadd : ContinuousAt (fun p ↦ f a p + ∑ k ∈ s, f k p) (t₀, x₀) := hfa.add hfs
          simpa only [Finset.sum_cons] using hadd
      exact hsum_cont Finset.univ
        (fun i p ↦ ∑ j : Fin d, A i j * fderiv ℝ (fderiv ℝ (ψ p.1)) p.2
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        fun i _ ↦ hsum_cont Finset.univ
          (fun j p ↦ A i j * fderiv ℝ (fderiv ℝ (ψ p.1)) p.2
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          fun j _ ↦ hterm i j
    have heq_F : (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ ψ s p.2) p.1 -
        kolmogorovOperator A φ₁ p.1 p.2 0 (∇ (ψ p.1) p.2)
          (TauCeti.PDE.spatialHessianMatrix ψ p.1 p.2)) =
        fun p ↦ deriv (fun s ↦ ψ s p.2) p.1 -
          (fderiv ℝ (ψ p.1) p.2 (φ₁ p.2) + ∑ i : Fin d, ∑ j : Fin d,
            A i j * fderiv ℝ (fderiv ℝ (ψ p.1)) p.2 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) := funext fun p ↦ by
      simp [kolmogorovOperator_apply, inner_gradient_left, TauCeti.PDE.spatialHessianMatrix_apply]
    rw [heq_F]
    exact h1.sub (h2.add h3)
  have hMgrad_ex : ∃ G ≥ 0, ∀ p ∈ Q, ‖∇ (ψ p.1) p.2‖ ≤ G := by
    have hcont_g : ContinuousOn (fun p : ℝ × Euc(d) ↦ ‖fderiv ℝ (ψ p.1) p.2‖) Q :=
      (hψ_fd_cont.mono hQ_sub).norm
    obtain ⟨p₁, _, hp₁⟩ := hQ_cpt.exists_isMaxOn ⟨(t₀, x₀), ⟨⟨by linarith, le_rfl⟩,
      mem_closedBall_self hr_pos.le⟩⟩ hcont_g
    refine ⟨‖fderiv ℝ (ψ p₁.1) p₁.2‖, norm_nonneg _, fun p hp ↦ ?_⟩
    simpa [gradient] using hp₁ hp
  obtain ⟨G, hG_nn, hG_bd⟩ := hMgrad_ex
  -- It suffices to show `deriv (ψ · x₀) t₀ - L[ψ](t₀, x₀) ≤ ε` for every `ε > 0`.
  have hgoal_le : ∀ ε > 0, deriv (fun s ↦ ψ s x₀) t₀ -
      kolmogorovOperator A φ₁ t₀ x₀ 0 (∇ (ψ t₀) x₀)
        (TauCeti.PDE.spatialHessianMatrix ψ t₀ x₀) ≤ ε := by
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hF_cont (ε / 2) (half_pos hε)
    let δ : ℝ := min (r / 2) δ₁
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) hδ₁_pos
    let S_out : Set (ℝ × Euc(d)) := Q \ ball (t₀, x₀) δ
    have hS_cpt : IsCompact S_out := hQ_cpt.diff isOpen_ball
    let m : ℝ := min (δ ^ 2) (δ ^ 4)
    have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
    have hgap : ∀ p ∈ S_out, u p.1 p.2 - ψ p.1 p.2 ≤ -m := fun ⟨t, x⟩ ⟨hpQ, hnotB⟩ ↦ by
      have hdist_ge : δ ≤ max |t - t₀| ‖x - x₀‖ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm, not_lt] at hnotB
        exact hnotB
      have hbump_ge : m ≤ (t - t₀) ^ 2 + ‖x - x₀‖ ^ 4 := by
        rcases le_max_iff.mp hdist_ge with ht_ge | hx_ge
        · have h1 : δ ^ 2 ≤ (t - t₀) ^ 2 := by
            have := sq_le_sq' (by linarith [abs_nonneg (t - t₀)]) ht_ge
            simpa [sq_abs] using this
          exact (min_le_left _ _).trans (by linarith [pow_nonneg (norm_nonneg (x - x₀)) 4])
        · have h1 : δ ^ 4 ≤ ‖x - x₀‖ ^ 4 := pow_le_pow_left₀ hδ_pos.le hx_ge 4
          exact (min_le_right _ _).trans (by linarith [sq_nonneg (t - t₀)])
      have hle_φ : u t x ≤ φ t x := hQ_touch (t, x) hpQ
      dsimp only [ψ]; linarith
    let R_big : ℝ := ‖x₀‖ + r
    have hR_big : 0 ≤ R_big := by positivity
    have hball_sub : closedBall x₀ r ⊆ closedBall (0 : Euc(d)) R_big := fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hx
      have := norm_sub_norm_le x x₀
      dsimp only [R_big]; linarith
    let η : ℝ := min (m / 4) (ε / (2 * (G + 1)))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨u', φ₁', hu'_cont, hu'_sub, hu'_approx, hφ₁'_approx⟩ :=
      happrox (Icc (t₀ - r) t₀) R_big isCompact_Icc hr_sub hR_big η hη_pos
    have hdiff_cont : ContinuousOn (fun p : ℝ × Euc(d) ↦ u' p.1 p.2 - ψ p.1 p.2) Q :=
      (hu'_cont.mono (Set.prod_mono Subset.rfl hball_sub)).sub (hψ_cont.mono hQ_sub)
    obtain ⟨⟨t₁, x₁⟩, hp₁Q, hp₁_max⟩ := hQ_cpt.exists_isMaxOn
      ⟨(t₀, x₀), ⟨⟨by linarith, le_rfl⟩, mem_closedBall_self hr_pos.le⟩⟩ hdiff_cont
    have hp₁_ball : (t₁, x₁) ∈ ball (t₀, x₀) δ := by
      by_contra hnot
      have h1 := hgap (t₁, x₁) ⟨hp₁Q, hnot⟩
      have h2 := hu'_approx t₁ hp₁Q.1 x₁ (hball_sub hp₁Q.2)
      have h3 := hu'_approx t₀ ⟨by linarith, le_rfl⟩ x₀ (hball_sub (mem_closedBall_self hr_pos.le))
      have hp₀Q : (t₀, x₀) ∈ Q := ⟨⟨by linarith, le_rfl⟩, mem_closedBall_self hr_pos.le⟩
      have hmax0 : u' t₀ x₀ - ψ t₀ x₀ ≤ u' t₁ x₁ - ψ t₁ x₁ := hp₁_max hp₀Q
      have hu0 : u t₀ x₀ - ψ t₀ x₀ = 0 := by rw [hψ_eq_val, heq, sub_self]
      have hη_le : η ≤ m / 4 := min_le_left _ _
      have ha1 := (abs_le.mp h2).2
      have ha2 := (abs_le.mp h3).1
      linarith
    have hdist_lt : dist (t₁, x₁) (t₀, x₀) < δ := mem_ball.mp hp₁_ball
    have ht₁_gt : t₀ - r < t₁ := by
      have : |t₁ - t₀| < r / 2 := by
        simpa [Prod.dist_eq, Real.dist_eq] using
          ((le_max_left (dist t₁ t₀) (dist x₁ x₀)).trans_lt hdist_lt).trans_le (min_le_left _ _)
      linarith [(abs_lt.mp this).1]
    have hx₁_lt : ‖x₁ - x₀‖ < r := by
      have : ‖x₁ - x₀‖ < r / 2 := by
        simpa [Prod.dist_eq, dist_eq_norm] using
          ((le_max_right (dist t₁ t₀) (dist x₁ x₀)).trans_lt hdist_lt).trans_le (min_le_left _ _)
      linarith
    -- Shifted test function `ψ₁ = ψ + (u' t₁ x₁ - ψ t₁ x₁)` touches `u'` from above at `(t₁, x₁)`.
    let c₁ : ℝ := u' t₁ x₁ - ψ t₁ x₁
    let ψ₁ : ℝ → Euc(d) → ℝ := fun t x ↦ ψ t x + c₁
    have hψ₁_c12 : IsParabolicC12On (Ioo 0 T) univ ψ₁ :=
      hψ_c12.add isOpen_univ (isParabolicC12On_const (Ioo 0 T) univ c₁)
    have htouch₁ : TauCeti.PDE.TouchesParabolicallyFromAbove (Ioo 0 T) univ u' ψ₁ t₁ x₁ := by
      let δ₂ : ℝ := min (t₁ - (t₀ - r)) (r - ‖x₁ - x₀‖)
      have hδ₂_pos : 0 < δ₂ := lt_min (sub_pos.mpr ht₁_gt) (sub_pos.mpr hx₁_lt)
      refine TauCeti.PDE.touchesParabolicallyFromAbove_iff.mpr
        ⟨by dsimp only [ψ₁, c₁]; ring, δ₂, hδ₂_pos, fun t x _ _ htt₁ hdist₂ ↦ ?_⟩
      have ht_mem : t ∈ Icc (t₀ - r) t₀ := by
        have h1 : |t - t₁| < t₁ - (t₀ - r) :=
          (lt_of_le_of_lt (by linarith [norm_nonneg (x - x₁)]) hdist₂).trans_le (min_le_left _ _)
        exact ⟨by linarith [(abs_lt.mp h1).1], htt₁.trans hp₁Q.1.2⟩
      have hx_mem : x ∈ closedBall x₀ r := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 : ‖x - x₁‖ < r - ‖x₁ - x₀‖ :=
          (lt_of_le_of_lt (by linarith [abs_nonneg (t - t₁)]) hdist₂).trans_le (min_le_right _ _)
        have htri : ‖x - x₀‖ ≤ ‖x - x₁‖ + ‖x₁ - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - x₁) (x₁ - x₀)
        linarith
      have hle : u' t x - ψ t x ≤ u' t₁ x₁ - ψ t₁ x₁ := hp₁_max (⟨ht_mem, hx_mem⟩ : (t, x) ∈ Q)
      dsimp only [ψ₁, c₁]; linarith
    have hvisc₁ := isKolmogorovViscositySubsolution_iff.mp hu'_sub (hr_sub hp₁Q.1) hψ₁_c12 htouch₁
    have hdt₁ : deriv (fun s ↦ ψ₁ s x₁) t₁ = deriv (fun s ↦ ψ s x₁) t₁ := by
      dsimp only [ψ₁]
      rw [deriv_add_const]
    have hg₁ : ∇ (ψ₁ t₁) x₁ = ∇ (ψ t₁) x₁ := by
      have : fderiv ℝ (ψ₁ t₁) x₁ = fderiv ℝ (ψ t₁) x₁ := by
        dsimp only [ψ₁]; rw [fderiv_add_const]
      simp [gradient, this]
    have hh₁ : TauCeti.PDE.spatialHessianMatrix ψ₁ t₁ x₁ =
        TauCeti.PDE.spatialHessianMatrix ψ t₁ x₁ := by
      ext i j
      have hfd : fderiv ℝ (ψ₁ t₁) = fderiv ℝ (ψ t₁) := funext fun y ↦ by
        dsimp only [ψ₁]; rw [fderiv_add_const]
      simp [TauCeti.PDE.spatialHessianMatrix_apply, hfd]
    rw [hdt₁, hg₁, hh₁] at hvisc₁
    have hdrift_err : |@inner ℝ _ _ (∇ (ψ t₁) x₁) (φ₁' x₁ - φ₁ x₁)| ≤ ε / 2 := by
      calc |@inner ℝ _ _ (∇ (ψ t₁) x₁) (φ₁' x₁ - φ₁ x₁)|
          ≤ ‖∇ (ψ t₁) x₁‖ * ‖φ₁' x₁ - φ₁ x₁‖ := abs_real_inner_le_norm _ _
        _ ≤ G * η := mul_le_mul (hG_bd (t₁, x₁) hp₁Q)
            (hφ₁'_approx x₁ (hball_sub hp₁Q.2)) (norm_nonneg _) hG_nn
        _ ≤ (G + 1) * (ε / (2 * (G + 1))) :=
            mul_le_mul (by linarith) (min_le_right _ _) hη_pos.le (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : G + 1 ≠ 0)]
    have hF_p₁ : deriv (fun s ↦ ψ s x₁) t₁ -
        kolmogorovOperator A φ₁ t₁ x₁ 0 (∇ (ψ t₁) x₁)
          (TauCeti.PDE.spatialHessianMatrix ψ t₁ x₁) ≤ ε / 2 := by
      simp only [kolmogorovOperator_apply] at hvisc₁ ⊢
      have hlin : @inner ℝ _ _ (∇ (ψ t₁) x₁) (φ₁' x₁) - @inner ℝ _ _ (∇ (ψ t₁) x₁) (φ₁ x₁) =
          @inner ℝ _ _ (∇ (ψ t₁) x₁) (φ₁' x₁ - φ₁ x₁) := (inner_sub_right _ _ _).symm
      have habs := (abs_le.mp hdrift_err).2
      linarith
    have hF_close : |(deriv (fun s ↦ ψ s x₁) t₁ -
        kolmogorovOperator A φ₁ t₁ x₁ 0 (∇ (ψ t₁) x₁)
          (TauCeti.PDE.spatialHessianMatrix ψ t₁ x₁)) -
      (deriv (fun s ↦ ψ s x₀) t₀ -
        kolmogorovOperator A φ₁ t₀ x₀ 0 (∇ (ψ t₀) x₀)
          (TauCeti.PDE.spatialHessianMatrix ψ t₀ x₀))| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ₁ (hdist_lt.trans_le (min_le_right _ _))
    linarith [(abs_lt.mp hF_close).1]
  have hnonpos : deriv (fun s ↦ ψ s x₀) t₀ -
      kolmogorovOperator A φ₁ t₀ x₀ 0 (∇ (ψ t₀) x₀)
        (TauCeti.PDE.spatialHessianMatrix ψ t₀ x₀) ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε ↦ by simpa using hgoal_le ε hε
  rw [hψ_dt, hψ_grad, hψ_hess] at hnonpos
  simp only [kolmogorovOperator_apply] at hnonpos ⊢
  linarith

/-- **Unconditional (under standard Lean axioms) Feynman–Kac viscosity existence theorem**: for `0 <
T`, positive
semidefinite `A`, continuous polynomially-growing `φ₀`, and globally `K`-Lipschitz `φ₁`, the
canonical Feynman–Kac expectation `kolmogorovExpectationSolution A φ₀ φ₁` is a Kolmogorov viscosity
solution on `[0, T] × ℝ^d`. -/
theorem isKolmogorovViscositySolution_kolmogorovExpectationSolution
    {T : ℝ} (hT : 0 < T) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ x, |φ₀ x| ≤ C₀ * (1 + ‖x‖ ^ θ))
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) :
    IsKolmogorovViscositySolution T A φ₀ φ₁ (kolmogorovExpectationSolution A φ₀ φ₁) := by
  have hv_cont := continuousOn_kolmogorovExpectationSolution hT.le hA hφ₀ hC₀ hθ hφ₀_poly hφ₁_lip
  have hsub_of : ∀ {ψ₀ : Euc(d) → ℝ}, Continuous ψ₀ → (∀ x, |ψ₀ x| ≤ C₀ * (1 + ‖x‖ ^ θ)) →
      IsKolmogorovViscositySubsolution T A φ₁ (kolmogorovExpectationSolution A ψ₀ φ₁) := by
    intro ψ₀ hψ₀ hψ₀_poly
    refine isKolmogorovViscositySubsolution_of_approx hφ₁_lip.continuous ?_
    intro K_t R _ hKt_sub hR ε hε
    obtain ⟨g₀, g₁, M₀, M₁, M₂, L₂, hg₀_c, _, _, hM₁, hM₂, hL₂, hg₀_bd, hg₀_d1, hg₀_d2, _, _,
      hg₁_c, hg₁_lip, hg₁_d2, hg₁_eps, _, happrox⟩ :=
      exists_smooth_approx_kolmogorovExpectationSolution hT.le hA hψ₀ hC₀ hθ hψ₀_poly hφ₁_lip
        hR hε zero_lt_one le_rfl
    have hsmooth := isParabolicC12On_and_classical_kolmogorovExpectationSolution (T := T) hA
      (hg₀_c.of_le (by simp)) hg₀_bd hM₁ hM₂ hg₀_d1 hg₀_d2 hg₁_lip
      (hg₁_c.of_le (by simp)) hL₂ hg₁_d2
    have hsol := isKolmogorovViscositySolution_iff.mp (isKolmogorovViscositySolution_of_classical hA
      hsmooth.1 (fun x ↦ kolmogorovExpectationSolution_zero A g₀ g₁ x) hsmooth.2.1 hsmooth.2.2.1)
    exact ⟨kolmogorovExpectationSolution A g₀ g₁, g₁,
      hsmooth.1.mono (Set.prod_mono (fun t ht ↦ ⟨(hKt_sub ht).1.le, (hKt_sub ht).2.le⟩)
        (subset_univ _)),
      hsol.2.2.1, fun t ht x hx ↦ happrox t ⟨(hKt_sub ht).1.le, (hKt_sub ht).2.le⟩ x hx,
      fun x _ ↦ hg₁_eps x⟩
  rw [isKolmogorovViscositySolution_iff]
  refine ⟨hv_cont, fun x ↦ kolmogorovExpectationSolution_zero A φ₀ φ₁ x,
    hsub_of hφ₀ hφ₀_poly, ?_⟩
  -- Supersolution via negation duality `-v(A, φ₀, φ₁) = v(A, -φ₀, φ₁)`
  rw [isKolmogorovViscositySupersolution_iff]
  intro t₀ x₀ ht₀ φ hφ htouch
  have hneg_eq : (fun t x ↦ -kolmogorovExpectationSolution A φ₀ φ₁ t x) =
      kolmogorovExpectationSolution A (-φ₀) φ₁ := funext fun t ↦ funext fun x ↦ by
    simp only [kolmogorovExpectationSolution_def, Pi.neg_apply, integral_neg]
  have hsub_neg := isKolmogorovViscositySubsolution_iff.mp
    (hsub_of hφ₀.neg (fun x ↦ by simpa using hφ₀_poly x))
  rw [← hneg_eq] at hsub_neg
  have htouch' : TauCeti.PDE.TouchesParabolicallyFromAbove (Ioo 0 T) univ
      (fun t x ↦ -kolmogorovExpectationSolution A φ₀ φ₁ t x) (fun t x ↦ -φ t x) t₀ x₀ := by
    obtain ⟨heq, δ, hδ, hle⟩ := TauCeti.PDE.touchesParabolicallyFromBelow_iff.mp htouch
    exact TauCeti.PDE.touchesParabolicallyFromAbove_iff.mpr
      ⟨by linarith, δ, hδ, fun t x ht hx htt₀ hd ↦ by linarith [hle ht hx htt₀ hd]⟩
  have hineq := hsub_neg ht₀ (hφ.neg isOpen_univ) htouch'
  have hd_neg : deriv (fun s ↦ -φ s x₀) t₀ = -deriv (fun s ↦ φ s x₀) t₀ := deriv.neg
  have hg_neg : ∇ (fun x ↦ -φ t₀ x) x₀ = -(∇ (φ t₀) x₀) := by
    simp only [gradient]
    have hf : fderiv ℝ (fun x ↦ -φ t₀ x) x₀ = -fderiv ℝ (φ t₀) x₀ := fderiv_neg
    rw [hf, map_neg]
  have hh_neg : TauCeti.PDE.spatialHessianMatrix (fun t x ↦ -φ t x) t₀ x₀ =
      -TauCeti.PDE.spatialHessianMatrix φ t₀ x₀ := by
    ext i j
    have h1 : fderiv ℝ (fun x ↦ -φ t₀ x) = fun x ↦ -fderiv ℝ (φ t₀) x := funext fun _ ↦ fderiv_neg
    simp [TauCeti.PDE.spatialHessianMatrix_apply, h1]
  rw [hd_neg, hg_neg, hh_neg] at hineq
  simp only [kolmogorovOperator_apply, inner_neg_left, Matrix.neg_apply, mul_neg,
    Finset.sum_neg_distrib] at hineq ⊢
  linarith

end StabilityAndExistence

/-! ### Section 5: Radial Lyapunov barriers and unconditional viscosity uniqueness -/

section Uniqueness

variable {d : ℕ}

/-- Smooth radial Lyapunov barrier `Ψ_m(t, x) = exp ((λ + 1) * t) * (1 + ‖x‖^2)^m` satisfies
`IsParabolicC12On (Ioo 0 T) univ Ψ_m` and the strict supersolution inequality
`L_{A, φ₁} Ψ_m(t, x) < ∂_t Ψ_m(t, x)` everywhere on `(0, T) × ℝ^d` for an explicit `λ ≥ 0`. -/
private lemma exists_radial_lyapunov_barrier
    (T : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) (m : ℕ) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      let Ψ : ℝ → Euc(d) → ℝ := fun t x ↦ Real.exp ((lam + 1) * t) * (1 + ‖x‖ ^ 2) ^ m
      IsParabolicC12On (Ioo 0 T) univ Ψ ∧
      (∀ t x, kolmogorovOperator A φ₁ t x (Ψ t x) (∇ (Ψ t) x)
          (TauCeti.PDE.spatialHessianMatrix Ψ t x) < deriv (fun s ↦ Ψ s x) t) := by
  let S_A : ℝ := ∑ i : Fin d, ∑ j : Fin d, |A i j|
  let lam : ℝ := 2 * (m : ℝ) * (‖φ₁ 0‖ + K) + (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * S_A
  have hlam_nn : 0 ≤ lam := by
    have hSA : 0 ≤ S_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [lam]; positivity
  refine ⟨lam, hlam_nn, ?_, ?_⟩
  · have hα : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp ((lam + 1) * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hsq : ContDiff ℝ 2 (fun x : Euc(d) ↦ 1 + ‖x‖ ^ 2) := by
      have h : ContDiff ℝ 2 (fun x : Euc(d) ↦ 1 + @inner ℝ _ _ x x) :=
        contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
      have heq : (fun x : Euc(d) ↦ 1 + @inner ℝ _ _ x x) = fun x : Euc(d) ↦ 1 + ‖x‖ ^ 2 :=
        funext fun x ↦ by rw [real_inner_self_eq_norm_sq]
      rwa [heq] at h
    exact isParabolicC12On_mul_sep (Ioo 0 T) (univ : Set (Euc(d))) hα (hsq.pow m)
  · intro t x
    let E_t : ℝ := Real.exp ((lam + 1) * t)
    have hEt_pos : 0 < E_t := Real.exp_pos _
    let ρ : Euc(d) → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
    have hρ_pos : ∀ y, 1 ≤ ρ y := fun y ↦ by dsimp only [ρ]; linarith [sq_nonneg ‖y‖]
    have hdt : deriv (fun s ↦ Real.exp ((lam + 1) * s) * ρ x ^ m) t =
        (lam + 1) * E_t * ρ x ^ m := by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp ((lam + 1) * s) * ρ x ^ m)
          ((Real.exp ((lam + 1) * t) * (lam + 1)) * ρ x ^ m) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (lam + 1) * s) (lam + 1) t := by
          simpa using (hasDerivAt_id t).const_mul (lam + 1)
        exact (h1.exp).mul_const (ρ x ^ m)
      rw [hd.deriv]; dsimp only [E_t]; ring
    have hρ_fd : ∀ y, HasFDerivAt ρ ((2 : ℝ) • innerSL ℝ y) y := fun y ↦ by
      have h1 := ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_add (1 : ℝ)
      refine (h1.congr_of_eventuallyEq (.of_forall fun z ↦ by
        simp [ρ])).congr_fderiv ?_
      ext v; simp [real_inner_comm, two_smul]
    have hρm_fd : ∀ y, HasFDerivAt (fun z ↦ ρ z ^ m)
        (((2 * (m : ℝ)) * ρ y ^ (m - 1)) • innerSL ℝ y) y := fun y ↦ by
      cases m with
      | zero =>
        simpa using hasFDerivAt_const (1 : ℝ) y
      | succ k =>
        have h1 := (hρ_fd y).pow (k + 1)
        refine h1.congr_fderiv ?_
        ext v
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        push_cast; ring
    have hgrad : ∇ (fun y ↦ E_t * ρ y ^ m) x = (E_t * (2 * (m : ℝ)) * ρ x ^ (m - 1)) • x := by
      have hfd := ((hρm_fd x).const_mul E_t).fderiv
      have hfd' : fderiv ℝ (fun y ↦ E_t * ρ y ^ m) x =
          (E_t * (2 * (m : ℝ)) * ρ x ^ (m - 1)) • innerSL ℝ x := by
        rw [hfd]; ext v; simp; ring
      rw [gradient, hfd', map_smul,
        show (InnerProductSpace.toDual ℝ (Euc(d))).symm (innerSL ℝ x) = x from by
          apply (InnerProductSpace.toDual ℝ (Euc(d))).injective
          ext v; simp [InnerProductSpace.toDual_apply_apply]]
    have hhess_entry : ∀ i j : Fin d,
        |TauCeti.PDE.spatialHessianMatrix (fun s y ↦ Real.exp ((lam + 1) * s) * ρ y ^ m) t x i j| ≤
          E_t * (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * ρ x ^ m := fun i j ↦ by
      rw [TauCeti.PDE.spatialHessianMatrix_apply]
      have hfd_fun : fderiv ℝ (fun y ↦ E_t * ρ y ^ m) =
          fun y ↦ (E_t * (2 * (m : ℝ)) * ρ y ^ (m - 1)) • innerSL ℝ y := funext fun y ↦ by
        rw [((hρm_fd y).const_mul E_t).fderiv]; ext v; simp; ring
      change |fderiv ℝ (fderiv ℝ (fun y ↦ E_t * ρ y ^ m)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
      rw [hfd_fun]
      cases m with
      | zero =>
        have h0 : (fun y : Euc(d) ↦ (E_t * (2 * ((0 : ℕ) : ℝ)) * ρ y ^ (0 - 1)) • innerSL ℝ y) =
            Function.const (Euc(d)) (0 : Euc(d) →L[ℝ] ℝ) := funext fun y ↦ by simp
        rw [h0, fderiv_const]
        simp
      | succ k =>
        have h1 : HasFDerivAt (fun y : Euc(d) ↦ E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ y ^ k)
            ((E_t * (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ)) * ρ x ^ (k - 1)) • innerSL ℝ x) x := by
          cases k with
          | zero =>
            simpa using hasFDerivAt_const (E_t * (2 * ((1 : ℕ) : ℝ))) x
          | succ k' =>
            have hpow := (hρ_fd x).pow (k' + 1)
            have hmul := hpow.const_mul (E_t * (2 * ((k' + 1 + 1 : ℕ) : ℝ)))
            refine hmul.congr_fderiv ?_
            ext v
            simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
            push_cast; ring
        let innerL : Euc(d) →L[ℝ] (Euc(d) →L[ℝ] ℝ) :=
          { toFun := fun y ↦ innerSL ℝ y
            map_add' := fun y₁ y₂ ↦ by ext v; simp
            map_smul' := fun c y ↦ by ext v; simp
            cont := (innerSL ℝ).continuous }
        have hinnerL_apply : ∀ y v : Euc(d), innerL y v = @inner ℝ (Euc(d)) _ y v := fun _ _ ↦ rfl
        have h2 : HasFDerivAt (fun y : Euc(d) ↦ innerSL ℝ y) innerL x :=
          ContinuousLinearMap.hasFDerivAt innerL
        have hprod := h1.smul h2
        have hprod_eq : (fun y : Euc(d) ↦
              (E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ y ^ (k + 1 - 1)) • innerSL ℝ y) =
            (fun y ↦ E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ y ^ k) • (fun y ↦ innerSL ℝ y) :=
          funext fun y ↦ by simp only [Nat.add_sub_cancel]; rfl
        rw [hprod_eq, hprod.fderiv]
        have hval :
            (((E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k) • innerL +
              ((E_t * (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ)) * ρ x ^ (k - 1)) •
                innerSL ℝ x).smulRight (innerSL ℝ x))
              (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)) =
            E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k *
              @inner ℝ (Euc(d)) _ (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ)) +
            E_t * (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ)) * ρ x ^ (k - 1) *
              @inner ℝ (Euc(d)) _ x (EuclideanSpace.single i (1 : ℝ)) *
              @inner ℝ (Euc(d)) _ x (EuclideanSpace.single j (1 : ℝ)) := by
          simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
            hinnerL_apply, innerSL_apply_apply, smul_eq_mul]
        refine (congrArg abs hval).trans_le ?_
        let ei : Euc(d) := EuclideanSpace.single i (1 : ℝ)
        let ej : Euc(d) := EuclideanSpace.single j (1 : ℝ)
        have hnorm_e : ∀ r : Fin d, ‖(EuclideanSpace.single r (1 : ℝ) : Euc(d))‖ = 1 := fun r ↦ by
          simp
        have hinner_i : |@inner ℝ (Euc(d)) _ x ei| ≤ ‖x‖ := by
          simpa [ei, hnorm_e i] using abs_real_inner_le_norm x ei
        have hinner_j : |@inner ℝ (Euc(d)) _ x ej| ≤ ‖x‖ := by
          simpa [ej, hnorm_e j] using abs_real_inner_le_norm x ej
        have hinner_ee : |@inner ℝ (Euc(d)) _ ei ej| ≤ 1 := by
          simpa [ei, ej, hnorm_e i, hnorm_e j] using abs_real_inner_le_norm ei ej
        have hρ_ge1 : 1 ≤ ρ x := hρ_pos x
        have hx2_le : ‖x‖ ^ 2 ≤ ρ x := by dsimp only [ρ]; linarith
        have hpow_le1 : ρ x ^ k ≤ ρ x ^ (k + 1) :=
          pow_le_pow_right₀ hρ_ge1 (Nat.le_succ k)
        have hpow_le2 : ρ x ^ (k - 1) * ‖x‖ ^ 2 ≤ ρ x ^ (k + 1) := by
          cases k with
          | zero => simp; linarith
          | succ k' =>
            have h1 : ρ x ^ k' * ‖x‖ ^ 2 ≤ ρ x ^ k' * ρ x :=
              mul_le_mul_of_nonneg_left hx2_le (pow_nonneg (by linarith) k')
            have h2 : ρ x ^ k' * ρ x = ρ x ^ (k' + 1) := (pow_succ _ _).symm
            exact (h1.trans_eq h2).trans (pow_le_pow_right₀ hρ_ge1 (Nat.le_succ _))
        have ht1 : |E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k * @inner ℝ (Euc(d)) _ ei ej| ≤
            E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ (k + 1) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k * |@inner ℝ (Euc(d)) _ ei ej|
              ≤ E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k * 1 :=
                mul_le_mul_of_nonneg_left hinner_ee (by positivity)
            _ = E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k := mul_one _
            _ ≤ E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ (k + 1) :=
                mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
        have ht2 : |E_t * (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ)) * ρ x ^ (k - 1) *
            @inner ℝ (Euc(d)) _ x ei * @inner ℝ (Euc(d)) _ x ej| ≤
            E_t * (4 * ((k + 1 : ℕ) : ℝ) ^ 2) * ρ x ^ (k + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          calc E_t * (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ)) * ρ x ^ (k - 1) *
                |@inner ℝ (Euc(d)) _ x ei| * |@inner ℝ (Euc(d)) _ x ej|
              ≤ E_t * (2 * ((k + 1 : ℕ) : ℝ)) * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ (k - 1) *
                ‖x‖ * ‖x‖ := by
                  gcongr
            _ = E_t * (4 * ((k + 1 : ℕ) : ℝ) ^ 2) * (ρ x ^ (k - 1) * ‖x‖ ^ 2) := by ring
            _ ≤ E_t * (4 * ((k + 1 : ℕ) : ℝ) ^ 2) * ρ x ^ (k + 1) :=
                mul_le_mul_of_nonneg_left hpow_le2 (by positivity)
        have htri := abs_add_le
          (E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k * @inner ℝ (Euc(d)) _ ei ej)
          (E_t * (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ)) * ρ x ^ (k - 1) *
            @inner ℝ (Euc(d)) _ x ei * @inner ℝ (Euc(d)) _ x ej)
        linarith
    have hdrift_bd : @inner ℝ _ _ (∇ (fun y ↦ E_t * ρ y ^ m) x) (φ₁ x) ≤
        2 * (m : ℝ) * (‖φ₁ 0‖ + K) * E_t * ρ x ^ m := by
      rw [hgrad, inner_smul_left, starRingEnd_apply, star_trivial]
      have hφ_g : ‖φ₁ x‖ ≤ ‖φ₁ 0‖ + K * ‖x‖ := by
        have h1 := hφ₁_lip.norm_sub_le x 0; have h2 := norm_sub_norm_le (φ₁ x) (φ₁ 0)
        simp only [sub_zero] at h1; linarith
      have hinner : @inner ℝ _ _ x (φ₁ x) ≤ (‖φ₁ 0‖ + K) * ρ x := by
        have h1 : @inner ℝ _ _ x (φ₁ x) ≤ ‖x‖ * (‖φ₁ 0‖ + K * ‖x‖) :=
          (real_inner_le_norm x (φ₁ x)).trans (mul_le_mul_of_nonneg_left hφ_g (norm_nonneg x))
        have hx_le : ‖x‖ ≤ ρ x := by dsimp only [ρ]; nlinarith [sq_nonneg (‖x‖ - 1)]
        have hx2_le : ‖x‖ ^ 2 ≤ ρ x := by dsimp only [ρ]; linarith
        nlinarith [norm_nonneg (φ₁ 0), K.coe_nonneg]
      cases m with
      | zero => simp
      | succ k =>
        have hmul := mul_le_mul_of_nonneg_left hinner
          (by positivity : 0 ≤ E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k)
        calc E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k * @inner ℝ _ _ x (φ₁ x)
            ≤ E_t * (2 * ((k + 1 : ℕ) : ℝ)) * ρ x ^ k * ((‖φ₁ 0‖ + K) * ρ x) := hmul
          _ = 2 * ((k + 1 : ℕ) : ℝ) * (‖φ₁ 0‖ + K) * E_t * (ρ x ^ k * ρ x) := by ring
          _ = 2 * ((k + 1 : ℕ) : ℝ) * (‖φ₁ 0‖ + K) * E_t * ρ x ^ (k + 1) := by rw [← pow_succ]
    have hdiff_bd : ∑ i : Fin d, ∑ j : Fin d, A i j *
        TauCeti.PDE.spatialHessianMatrix (fun s y ↦ Real.exp ((lam + 1) * s) * ρ y ^ m) t x i j ≤
        (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * S_A * E_t * ρ x ^ m := by
      calc ∑ i : Fin d, ∑ j : Fin d, A i j *
            TauCeti.PDE.spatialHessianMatrix (fun s y ↦ Real.exp ((lam + 1) * s) * ρ y ^ m) t x i j
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              |A i j| * (E_t * (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * ρ x ^ m) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              (le_abs_self _).trans (by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hhess_entry i j) (abs_nonneg _))
        _ = (2 * (m : ℝ) + 4 * (m : ℝ) ^ 2) * S_A * E_t * ρ x ^ m := by
            simp_rw [← Finset.sum_mul]; dsimp only [S_A]; ring
    simp only [kolmogorovOperator_apply]
    rw [hdt]
    have hpos : 0 < E_t * ρ x ^ m := mul_pos hEt_pos (pow_pos (by linarith [hρ_pos x]) m)
    dsimp only [lam] at hdt ⊢
    linarith

/-- Super-polynomial radial barrier domination: for `0 ≤ qmax < 2 * m`, `0 < C`, `0 < ε`, and
`‖y‖ ≥ max 1 ((2 * C / ε)^(1 / (2 * m - qmax)) + 1)`, we have
`C * (1 + ‖y‖ ^ qmax) ≤ ε * (1 + ‖y‖^2)^m`. -/
private lemma superpoly_domination {C ε qmax : ℝ} {m : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (hq : 0 ≤ qmax) (hm : qmax < 2 * (m : ℝ))
    {y : Euc(d)} (hy : max 1 ((2 * C / ε) ^ (1 / (2 * (m : ℝ) - qmax)) + 1) ≤ ‖y‖) :
    C * (1 + ‖y‖ ^ qmax) ≤ ε * (1 + ‖y‖ ^ 2) ^ m := by
  have hy1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hy
  have h1 : 1 + ‖y‖ ^ qmax ≤ 2 * ‖y‖ ^ qmax := by
    have := Real.one_le_rpow hy1 hq; linarith
  have h2 : ‖y‖ ^ (2 * (m : ℝ)) ≤ (1 + ‖y‖ ^ 2) ^ m := by
    have hsq : ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 := by linarith
    have := pow_le_pow_left₀ (sq_nonneg ‖y‖) hsq m
    rw [← pow_mul, mul_comm 2 m, ← Real.rpow_natCast] at this
    simpa [Nat.cast_mul, mul_comm] using this
  have hdiff_pos : 0 < 2 * (m : ℝ) - qmax := sub_pos.mpr hm
  have hy_gt : (2 * C / ε) ^ (1 / (2 * (m : ℝ) - qmax)) ≤ ‖y‖ :=
    (by linarith : (2 * C / ε) ^ (1 / (2 * (m : ℝ) - qmax)) ≤
      (2 * C / ε) ^ (1 / (2 * (m : ℝ) - qmax)) + 1).trans ((le_max_right _ _).trans hy)
  have hpow_ge : 2 * C / ε ≤ ‖y‖ ^ (2 * (m : ℝ) - qmax) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hy_gt hdiff_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one] at h
  have hsplit : ‖y‖ ^ (2 * (m : ℝ)) = ‖y‖ ^ qmax * ‖y‖ ^ (2 * (m : ℝ) - qmax) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hy1)]; congr 1; ring
  have hmul : 2 * C * ‖y‖ ^ qmax ≤ ε * ‖y‖ ^ (2 * (m : ℝ)) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hpow_ge hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this
    have := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (norm_nonneg y) qmax)
    linarith
  calc C * (1 + ‖y‖ ^ qmax) ≤ C * (2 * ‖y‖ ^ qmax) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = 2 * C * ‖y‖ ^ qmax := by ring
    _ ≤ ε * ‖y‖ ^ (2 * (m : ℝ)) := hmul
    _ ≤ ε * (1 + ‖y‖ ^ 2) ^ m := mul_le_mul_of_nonneg_left h2 hε.le

/-- Interior maximum exclusion: if `Φ(t, y) = v(t, y) + ε * Ψ(t, y) + η * t` combines a smooth
classical solution `v` (for drift `g₁` with `|⟨∇ v, g₁ - φ₁⟩| ≤ η / 2`) with a strict Lyapunov
barrier `Ψ` (for drift `φ₁`), and `u - Φ` attains its global maximum over `[0, t₁] × ℝ^d` at
`(t₀, x₀)` for a viscosity subsolution `u`, then `t₀ = 0`. -/
private lemma max_time_eq_zero_of_strict_barrier
    {T t₁ t₀ ε η : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {φ₁ g₁ : Euc(d) → Euc(d)}
    {u v Ψ : ℝ → Euc(d) → ℝ} {x₀ : Euc(d)}
    (ht₁ : t₁ ∈ Ioo 0 T) (hε : 0 < ε) (hη : 0 < η)
    (hu_sub : IsKolmogorovViscositySubsolution T A φ₁ u)
    (hv_c12 : IsParabolicC12On (Ioo 0 T) univ v)
    (hv_pde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ v s x) t =
      kolmogorovOperator A g₁ t x (v t x) (∇ (v t) x) (TauCeti.PDE.spatialHessianMatrix v t x))
    (hΨ_c12 : IsParabolicC12On (Ioo 0 T) univ Ψ)
    (hΨ_strict : ∀ t x, kolmogorovOperator A φ₁ t x (Ψ t x) (∇ (Ψ t) x)
        (TauCeti.PDE.spatialHessianMatrix Ψ t x) < deriv (fun s ↦ Ψ s x) t)
    (hdrift_err : ∀ t ∈ Ioo 0 T, ∀ x, |@inner ℝ _ _ (∇ (v t) x) (g₁ x - φ₁ x)| ≤ η / 2)
    (ht₀_mem : t₀ ∈ Icc 0 t₁)
    (hglob_max : ∀ t ∈ Icc 0 t₁, ∀ y : Euc(d),
      u t y - (v t y + ε * Ψ t y + η * t) ≤ u t₀ x₀ - (v t₀ x₀ + ε * Ψ t₀ x₀ + η * t₀)) :
    t₀ = 0 := by
  by_contra hne
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hne)
  have ht₀_Ioo : t₀ ∈ Ioo 0 T := ⟨ht₀_pos, ht₀_mem.2.trans_lt ht₁.2⟩
  let Φ : ℝ → Euc(d) → ℝ := fun t y ↦ v t y + ε * Ψ t y + η * t
  let c₀ : ℝ := u t₀ x₀ - Φ t₀ x₀
  let Φ_c : ℝ → Euc(d) → ℝ := fun t y ↦ Φ t y + c₀
  have hΦ_c12 : IsParabolicC12On (Ioo 0 T) univ Φ := by
    have hlin : IsParabolicC12On (Ioo 0 T) univ (fun t (_ : Euc(d)) ↦ η * t) := by
      simpa using isParabolicC12On_mul_sep (Ioo 0 T) (univ : Set (Euc(d)))
        (contDiff_const.mul contDiff_id) (contDiff_const (c := (1 : ℝ)))
    exact (hv_c12.add isOpen_univ (hΨ_c12.const_mul isOpen_univ ε)).add isOpen_univ hlin
  have hΦc_c12 : IsParabolicC12On (Ioo 0 T) univ Φ_c :=
    hΦ_c12.add isOpen_univ (isParabolicC12On_const (Ioo 0 T) univ c₀)
  have htouch : TauCeti.PDE.TouchesParabolicallyFromAbove (Ioo 0 T) univ u Φ_c t₀ x₀ := by
    refine TauCeti.PDE.touchesParabolicallyFromAbove_iff.mpr
      ⟨by dsimp only [Φ_c, c₀]; ring, 1, zero_lt_one, fun t y ht _ htt₀ _ ↦ ?_⟩
    have hle := hglob_max t ⟨ht.1.le, htt₀.trans ht₀_mem.2⟩ y
    dsimp only [Φ_c, Φ, c₀]; linarith
  have hvisc := isKolmogorovViscositySubsolution_iff.mp hu_sub ht₀_Ioo hΦc_c12 htouch
  obtain ⟨_, hv_dt, _, hv_c2, _, _⟩ := isParabolicC12On_iff.mp hv_c12
  obtain ⟨_, hΨ_dt, _, hΨ_c2, _, _⟩ := isParabolicC12On_iff.mp hΨ_c12
  have hdt_Φ : deriv (fun s ↦ Φ_c s x₀) t₀ =
      deriv (fun s ↦ v s x₀) t₀ + ε * deriv (fun s ↦ Ψ s x₀) t₀ + η := by
    have hd1 : DifferentiableAt ℝ (fun s ↦ v s x₀) t₀ := hv_dt t₀ ht₀_Ioo x₀ (mem_univ x₀)
    have hd2 : DifferentiableAt ℝ (fun s ↦ Ψ s x₀) t₀ := hΨ_dt t₀ ht₀_Ioo x₀ (mem_univ x₀)
    have hd3 : HasDerivAt (fun s : ℝ ↦ η * s) η t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul η
    have htot : HasDerivAt (fun s ↦ Φ_c s x₀)
        (deriv (fun s ↦ v s x₀) t₀ + ε * deriv (fun s ↦ Ψ s x₀) t₀ + η) t₀ := by
      simpa [Φ_c, Φ] using ((hd1.hasDerivAt.add (hd2.hasDerivAt.const_mul ε)).add hd3).add_const c₀
    exact htot.deriv
  have hg_Φ : ∇ (Φ_c t₀) x₀ = ∇ (v t₀) x₀ + ε • ∇ (Ψ t₀) x₀ := by
    have hd1 : DifferentiableAt ℝ (v t₀) x₀ :=
      (hv_c2 t₀ ht₀_Ioo x₀ (mem_univ x₀)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (Ψ t₀) x₀ :=
      (hΨ_c2 t₀ ht₀_Ioo x₀ (mem_univ x₀)).differentiableAt (by norm_num)
    have hfd : fderiv ℝ (Φ_c t₀) x₀ = fderiv ℝ (v t₀) x₀ + ε • fderiv ℝ (Ψ t₀) x₀ :=
      (((hd1.hasFDerivAt.add (hd2.hasFDerivAt.const_mul ε)).add_const (η * t₀)).add_const
        c₀).fderiv
    simp [gradient, hfd]
  have hh_Φ : TauCeti.PDE.spatialHessianMatrix Φ_c t₀ x₀ =
      TauCeti.PDE.spatialHessianMatrix v t₀ x₀ +
        ε • TauCeti.PDE.spatialHessianMatrix Ψ t₀ x₀ := by
    have hfd_eq : fderiv ℝ (Φ_c t₀) = fun y ↦ fderiv ℝ (v t₀) y + ε • fderiv ℝ (Ψ t₀) y :=
      funext fun y ↦ by
        have hd1 : DifferentiableAt ℝ (v t₀) y :=
          (hv_c2 t₀ ht₀_Ioo y (mem_univ y)).differentiableAt (by norm_num)
        have hd2 : DifferentiableAt ℝ (Ψ t₀) y :=
          (hΨ_c2 t₀ ht₀_Ioo y (mem_univ y)).differentiableAt (by norm_num)
        exact (((hd1.hasFDerivAt.add (hd2.hasFDerivAt.const_mul ε)).add_const
          (η * t₀)).add_const c₀).fderiv
    have hd2_1 : DifferentiableAt ℝ (fderiv ℝ (v t₀)) x₀ :=
      ((hv_c2 t₀ ht₀_Ioo x₀ (mem_univ x₀)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hd2_2 : DifferentiableAt ℝ (fderiv ℝ (Ψ t₀)) x₀ :=
      ((hΨ_c2 t₀ ht₀_Ioo x₀ (mem_univ x₀)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hfd2 : fderiv ℝ (fderiv ℝ (Φ_c t₀)) x₀ =
        fderiv ℝ (fderiv ℝ (v t₀)) x₀ + ε • fderiv ℝ (fderiv ℝ (Ψ t₀)) x₀ := by
      rw [hfd_eq]
      exact (hd2_1.hasFDerivAt.add (hd2_2.hasFDerivAt.const_smul ε)).fderiv
    ext i j
    simp only [TauCeti.PDE.spatialHessianMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hfd2, add_apply, smul_apply]
  rw [hdt_Φ, hg_Φ, hh_Φ] at hvisc
  simp only [kolmogorovOperator_apply, inner_add_left, inner_smul_left, starRingEnd_apply,
    star_trivial, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, ← mul_assoc] at hvisc
  have hv_eq : deriv (fun s ↦ v s x₀) t₀ =
      @inner ℝ _ _ (∇ (v t₀) x₀) (g₁ x₀) +
        ∑ i : Fin d, ∑ j : Fin d, A i j * TauCeti.PDE.spatialHessianMatrix v t₀ x₀ i j := by
    simpa only [kolmogorovOperator_apply] using hv_pde t₀ ht₀_Ioo x₀
  have hΨ_lt : @inner ℝ _ _ (∇ (Ψ t₀) x₀) (φ₁ x₀) +
      ∑ i : Fin d, ∑ j : Fin d, A i j * TauCeti.PDE.spatialHessianMatrix Ψ t₀ x₀ i j <
      deriv (fun s ↦ Ψ s x₀) t₀ := by
    simpa only [kolmogorovOperator_apply] using hΨ_strict t₀ x₀
  have hlin_err : @inner ℝ _ _ (∇ (v t₀) x₀) (φ₁ x₀) -
      @inner ℝ _ _ (∇ (v t₀) x₀) (g₁ x₀) ≤ η / 2 := by
    have h1 : @inner ℝ _ _ (∇ (v t₀) x₀) (φ₁ x₀) - @inner ℝ _ _ (∇ (v t₀) x₀) (g₁ x₀) =
        -@inner ℝ _ _ (∇ (v t₀) x₀) (g₁ x₀ - φ₁ x₀) := by
      rw [inner_sub_right]; ring
    linarith [(abs_le.mp (hdrift_err t₀ ht₀_Ioo x₀)).1]
  have hΨ_mul : ε * (@inner ℝ _ _ (∇ (Ψ t₀) x₀) (φ₁ x₀) +
      ∑ i : Fin d, ∑ j : Fin d, A i j * TauCeti.PDE.spatialHessianMatrix Ψ t₀ x₀ i j) <
      ε * deriv (fun s ↦ Ψ s x₀) t₀ := mul_lt_mul_of_pos_left hΨ_lt hε
  have hA_mul : ∑ i : Fin d, ∑ j : Fin d,
      A i j * ε * TauCeti.PDE.spatialHessianMatrix Ψ t₀ x₀ i j =
      ε * ∑ i : Fin d, ∑ j : Fin d,
        A i j * TauCeti.PDE.spatialHessianMatrix Ψ t₀ x₀ i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- One-sided smooth-barrier comparison principle: if `u` is a continuous polynomially-growing
Kolmogorov viscosity subsolution with `u 0 x ≤ φ₀ x`, then
`u t x ≤ kolmogorovExpectationSolution A φ₀ φ₁ t x` for all `t ∈ [0, T]` and `x : Euc(d)`. -/
private lemma le_kolmogorovExpectationSolution_of_isKolmogorovViscositySubsolution
    {T : ℝ} (hT : 0 < T) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ x, |φ₀ x| ≤ C₀ * (1 + ‖x‖ ^ θ))
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁)
    {u : ℝ → Euc(d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hu_init : ∀ x, u 0 x ≤ φ₀ x)
    (hu_sub : IsKolmogorovViscositySubsolution T A φ₁ u)
    (hu_poly : HasSpaceTimePolynomialGrowth T u) :
    ∀ t ∈ Icc 0 T, ∀ x : Euc(d), u t x ≤ kolmogorovExpectationSolution A φ₀ φ₁ t x := by
  obtain ⟨Cu, qu, hCu, hqu, hu_bd⟩ := hasSpaceTimePolynomialGrowth_iff.mp hu_poly
  let qmax : ℝ := max qu θ
  have hqmax_nn : 0 ≤ qmax := le_max_of_le_left hqu
  let m : ℕ := ⌈qmax⌉₊ + 1
  have hm_gt : qmax < 2 * (m : ℝ) := by
    have h1 : qmax ≤ (⌈qmax⌉₊ : ℝ) := Nat.le_ceil qmax
    have h2 : (⌈qmax⌉₊ : ℝ) + 1 = (m : ℝ) := by simp [m]
    linarith
  obtain ⟨lam, hlam_nn, hΨ_c12, hΨ_strict⟩ := exists_radial_lyapunov_barrier T A hφ₁_lip m
  let Ψ : ℝ → Euc(d) → ℝ := fun t x ↦ Real.exp ((lam + 1) * t) * (1 + ‖x‖ ^ 2) ^ m
  have hIoo : ∀ t₁ ∈ Ioo 0 T, ∀ x : Euc(d),
      u t₁ x ≤ kolmogorovExpectationSolution A φ₀ φ₁ t₁ x := by
    intro t₁ ht₁ x
    refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
    have hΨ_pos : 0 < Ψ t₁ x := mul_pos (Real.exp_pos _) (pow_pos (by linarith [sq_nonneg ‖x‖]) m)
    let ε : ℝ := ε₀ / (4 * Ψ t₁ x)
    have hε_pos : 0 < ε := by positivity
    let η : ℝ := ε₀ / (4 * (T + 1))
    have hη_pos : 0 < η := by positivity
    let C₀' : ℝ := C₀ * (1 + (2 : ℝ) ^ θ)
    have hC₀' : 0 ≤ C₀' := by positivity
    let C_dom : ℝ := Cu + C₀ + C₀' + 1
    have hC_dom : 0 < C_dom := by positivity
    let R_min : ℝ := max 1 ((2 * C_dom / ε) ^ (1 / (2 * (m : ℝ) - qmax)) + 1)
    have hR_ge1 : 1 ≤ R_min := le_max_left _ _
    obtain ⟨g₀, g₁, M₀, M₁, M₂, L₂, hg₀_c, _, hM₀, hM₁, hM₂, hL₂, hg₀_bd, hg₀_d1, hg₀_d2,
      hg₀_poly, hg₀_ball, hg₁_c, hg₁_lip, hg₁_d2, _, hg₁_grad_err, happrox⟩ :=
      exists_smooth_approx_kolmogorovExpectationSolution hT.le hA hφ₀ hC₀ hθ hφ₀_poly hφ₁_lip
        (norm_nonneg x) (by positivity : 0 < ε₀ / 4) (by positivity : 0 < η / 2)
        (zero_le_one.trans hR_ge1)
    let v_k := kolmogorovExpectationSolution A g₀ g₁
    have hsmooth := isParabolicC12On_and_classical_kolmogorovExpectationSolution (T := T) hA
      (hg₀_c.of_le (by simp)) hg₀_bd hM₁ hM₂ hg₀_d1 hg₀_d2 hg₁_lip
      (hg₁_c.of_le (by simp)) hL₂ hg₁_d2
    let Φ : ℝ → Euc(d) → ℝ := fun t y ↦ v_k t y + ε * Ψ t y + η * t
    have hv_k_bd : ∀ t ∈ Icc 0 T, ∀ y : Euc(d), |v_k t y| ≤ M₀ := fun t _ y ↦ by
      have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
        (isStandardBrownianVec_canonical d).isProbabilityMeasure
      dsimp only [v_k]
      rw [kolmogorovExpectationSolution_def, ← Real.norm_eq_abs]
      calc ‖∫ a, g₀ _ ∂(canonicalBrownianMeasure d)‖
          ≤ ∫ _a, M₀ ∂(canonicalBrownianMeasure d) :=
            norm_integral_le_of_norm_le (integrable_const M₀)
              (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg₀_bd _)
        _ = M₀ := by simp
    let B₀ : ℝ := |u 0 0 - Φ 0 0| + M₀ + 1
    let R_coerc : ℝ :=
      max R_min (max ‖x‖ (max 1 ((2 * (C_dom + B₀) / ε) ^ (1 / (2 * (m : ℝ) - qmax)) + 1)))
    have hR_coerc_nn : 0 ≤ R_coerc :=
      zero_le_one.trans (hR_ge1.trans (le_max_left _ _))
    have hcoerc : ∀ t ∈ Icc 0 t₁, ∀ y : Euc(d), R_coerc < ‖y‖ →
        u t y - Φ t y < u 0 0 - Φ 0 0 := fun t ht y hy ↦ by
      have hy1 : 1 ≤ ‖y‖ := hR_ge1.trans ((le_max_left _ _).trans hy.le)
      have hCB_pos : 0 < C_dom + B₀ := by dsimp only [B₀]; positivity
      have hbig : (C_dom + B₀) * (1 + ‖y‖ ^ qmax) ≤ ε * (1 + ‖y‖ ^ 2) ^ m :=
        superpoly_domination hCB_pos hε_pos hqmax_nn hm_gt
          (((le_max_right _ _).trans (le_max_right _ _)).trans hy.le)
      have hu_y : u t y ≤ Cu * (1 + ‖y‖ ^ qmax) := by
        have h := (abs_le.mp (hu_bd t ⟨ht.1, ht.2.trans ht₁.2.le⟩ y)).2
        have hpow : ‖y‖ ^ qu ≤ ‖y‖ ^ qmax := Real.rpow_le_rpow_of_exponent_le hy1 (le_max_left _ _)
        nlinarith
      have hv_y : -M₀ ≤ v_k t y := (abs_le.mp (hv_k_bd t ⟨ht.1, ht.2.trans ht₁.2.le⟩ y)).1
      have hΨ_ge : (1 + ‖y‖ ^ 2) ^ m ≤ Ψ t y := by
        have hexp : 1 ≤ Real.exp ((lam + 1) * t) :=
          Real.one_le_exp (mul_nonneg (by linarith) ht.1)
        have hbase_nn : (0 : ℝ) ≤ (1 + ‖y‖ ^ 2) ^ m := pow_nonneg (by positivity) m
        simpa [Ψ] using mul_le_mul_of_nonneg_right hexp hbase_nn
      have hηt : 0 ≤ η * t := mul_nonneg hη_pos.le ht.1
      have h1_pos : 1 ≤ 1 + ‖y‖ ^ qmax := by linarith [Real.rpow_nonneg (norm_nonneg y) qmax]
      have hB₀_ge : B₀ ≤ B₀ * (1 + ‖y‖ ^ qmax) := by
        have hB₀_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
        nlinarith
      have hCu_le : Cu * (1 + ‖y‖ ^ qmax) ≤ C_dom * (1 + ‖y‖ ^ qmax) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_dom]; linarith) (by linarith)
      have hεΨ_ge : ε * (1 + ‖y‖ ^ 2) ^ m ≤ ε * Ψ t y :=
        mul_le_mul_of_nonneg_left hΨ_ge hε_pos.le
      have habs0 : -|u 0 0 - Φ 0 0| ≤ u 0 0 - Φ 0 0 := neg_abs_le _
      have hB₀_def : B₀ = |u 0 0 - Φ 0 0| + M₀ + 1 := rfl
      have hΦ_def : Φ t y = v_k t y + ε * Ψ t y + η * t := rfl
      linarith
    let K_cyl : Set (ℝ × Euc(d)) := Icc 0 t₁ ×ˢ closedBall 0 R_coerc
    have hK_cpt : IsCompact K_cyl := isCompact_Icc.prod (isCompact_closedBall 0 R_coerc)
    have hK_sub : K_cyl ⊆ Icc 0 T ×ˢ univ :=
      Set.prod_mono (fun _ ht ↦ ⟨ht.1, ht.2.trans ht₁.2.le⟩) (subset_univ _)
    have hΦ_cont_Icc : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ) := by
      have hΨ_cont : Continuous (Function.uncurry Ψ) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          ((continuous_const.add (continuous_snd.norm.pow 2)).pow m))
      exact (hsmooth.1.add (continuousOn_const.mul hΨ_cont.continuousOn)).add
        (continuousOn_const.mul continuous_fst.continuousOn)
    have h00_mem : (0, (0 : Euc(d))) ∈ K_cyl :=
      ⟨⟨le_rfl, ht₁.1.le⟩, mem_closedBall_self hR_coerc_nn⟩
    obtain ⟨⟨t₀, x₀⟩, hp₀K, hp₀_max⟩ := hK_cpt.exists_isMaxOn ⟨(0, 0), h00_mem⟩
      ((hu_cont.sub hΦ_cont_Icc).mono hK_sub)
    have hglob_max : ∀ t ∈ Icc 0 t₁, ∀ y : Euc(d), u t y - Φ t y ≤ u t₀ x₀ - Φ t₀ x₀ := by
      intro t ht y
      by_cases hy : y ∈ closedBall (0 : Euc(d)) R_coerc
      · exact hp₀_max (⟨ht, hy⟩ : (t, y) ∈ K_cyl)
      · rw [mem_closedBall_zero_iff, not_le] at hy
        have h0 : u 0 0 - Φ 0 0 ≤ u t₀ x₀ - Φ t₀ x₀ := hp₀_max h00_mem
        exact (hcoerc t ht y hy).le.trans h0
    have hdrift_err : ∀ t ∈ Ioo 0 T, ∀ y : Euc(d),
        |@inner ℝ _ _ (∇ (v_k t) y) (g₁ y - φ₁ y)| ≤ η / 2 := fun t ht y ↦
      calc |@inner ℝ _ _ (∇ (v_k t) y) (g₁ y - φ₁ y)|
          ≤ ‖∇ (v_k t) y‖ * ‖g₁ y - φ₁ y‖ := abs_real_inner_le_norm _ _
        _ ≤ (M₁ * Real.exp (K * T)) * ‖g₁ y - φ₁ y‖ :=
            mul_le_mul_of_nonneg_right (hsmooth.2.2.2 t ⟨ht.1.le, ht.2.le⟩ y) (norm_nonneg _)
        _ ≤ η / 2 := hg₁_grad_err y
    have ht₀_zero : t₀ = 0 :=
      max_time_eq_zero_of_strict_barrier ht₁ hε_pos hη_pos hu_sub hsmooth.2.1 hsmooth.2.2.1
        hΨ_c12 hΨ_strict hdrift_err hp₀K.1 hglob_max
    have hmax_at := hglob_max t₁ ⟨ht₁.1.le, le_rfl⟩ x
    rw [ht₀_zero] at hmax_at
    have h0_bound : u 0 x₀ - Φ 0 x₀ ≤ η / 2 := by
      have hΦ0 : Φ 0 x₀ = g₀ x₀ + ε * (1 + ‖x₀‖ ^ 2) ^ m := by
        simp [Φ, v_k, Ψ]
      rw [hΦ0]
      by_cases hx₀ : ‖x₀‖ ≤ R_min
      · have h1 := (abs_le.mp (hg₀_ball x₀ (by simpa [mem_closedBall_zero_iff] using hx₀))).1
        have h2 := hu_init x₀
        have h3 : 0 ≤ ε * (1 + ‖x₀‖ ^ 2) ^ m := by positivity
        linarith
      · push Not at hx₀
        have hx₀1 : 1 ≤ ‖x₀‖ := hR_ge1.trans hx₀.le
        have h1 : |φ₀ x₀| + |g₀ x₀| ≤ C_dom * (1 + ‖x₀‖ ^ qmax) := by
          have ha := hφ₀_poly x₀
          have hb := hg₀_poly x₀
          have hpow : ‖x₀‖ ^ θ ≤ ‖x₀‖ ^ qmax :=
            Real.rpow_le_rpow_of_exponent_le hx₀1 (le_max_right _ _)
          dsimp only [C_dom, C₀'] at *
          nlinarith [Real.rpow_nonneg (norm_nonneg x₀) qmax]
        have h2 := superpoly_domination hC_dom hε_pos hqmax_nn hm_gt hx₀.le
        have h3 := hu_init x₀
        have h4 : φ₀ x₀ ≤ |φ₀ x₀| := le_abs_self _
        have h5 : -g₀ x₀ ≤ |g₀ x₀| := neg_le_abs _
        linarith
    have hx_mem_ball : x ∈ closedBall (0 : Euc(d)) ‖x‖ := by
      rw [mem_closedBall_zero_iff]
    have hv_err := (abs_le.mp (happrox t₁ ⟨ht₁.1.le, ht₁.2.le⟩ x hx_mem_ball)).2
    have hεΨ : ε * Ψ t₁ x = ε₀ / 4 := by dsimp only [ε]; field_simp [hΨ_pos.ne']
    have hηt : η * t₁ + η / 2 ≤ ε₀ / 2 := by
      have h1 : η * (t₁ + 1) ≤ η * (T + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [ht₁.2]) hη_pos.le
      have h2 : η * (T + 1) = ε₀ / 4 := by
        dsimp only [η]; field_simp [(by positivity : T + 1 ≠ 0)]
      linarith
    dsimp only [Φ, v_k] at hmax_at
    linarith
  -- Extend from `(0, T)` to `[0, T]` using continuity and `t = 0`
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [kolmogorovExpectationSolution_zero]; exact hu_init x
  · rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · rw [ht_eq]
      have hv_cont := continuousOn_kolmogorovExpectationSolution hT.le hA hφ₀ hC₀ hθ hφ₀_poly
        hφ₁_lip
      have hdiff_cont : ContinuousOn (fun s ↦ u s x - kolmogorovExpectationSolution A φ₀ φ₁ s x)
          (Icc 0 T) :=
        ((hu_cont.sub hv_cont).comp (continuousOn_id.prodMk continuousOn_const)
          (fun s hs ↦ ⟨hs, mem_univ x⟩))
      have hlim : Tendsto (fun s ↦ u s x - kolmogorovExpectationSolution A φ₀ φ₁ s x)
          (𝓝[<] T) (𝓝 (u T x - kolmogorovExpectationSolution A φ₀ φ₁ T x)) := by
        have hsub_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T := by
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsLT hT] with s hs
          exact ⟨hs.1.le, hs.2.le⟩
        exact (hdiff_cont.continuousWithinAt ⟨hT.le, le_rfl⟩).tendsto.mono_left hsub_nhds
      have hle_ev : ∀ᶠ s in 𝓝[<] T, u s x - kolmogorovExpectationSolution A φ₀ φ₁ s x ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT hT] with s hs
        linarith [hIoo s hs x]
      have hle0 := le_of_tendsto hlim hle_ev
      linarith
    · exact hIoo t ⟨ht_pos, ht_lt⟩ x

/-- **Unconditional (under standard Lean axioms) Kolmogorov viscosity uniqueness theorem**: for `0 <
T`, positive
semidefinite `A`, continuous polynomially-growing `φ₀`, and globally `K`-Lipschitz `φ₁`, ANY
polynomially-growing Kolmogorov viscosity solution `u` on `[0, T] × ℝ^d` coincides everywhere on
`[0, T] × ℝ^d` with the canonical Feynman–Kac expectation
`kolmogorovExpectationSolution A φ₀ φ₁`. -/
theorem eq_kolmogorovExpectationSolution_of_isKolmogorovViscositySolution
    {T : ℝ} (hT : 0 < T) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ x, |φ₀ x| ≤ C₀ * (1 + ‖x‖ ^ θ))
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁)
    {u : ℝ → Euc(d) → ℝ}
    (hu_visc : IsKolmogorovViscositySolution T A φ₀ φ₁ u)
    (hu_poly : HasSpaceTimePolynomialGrowth T u) :
    ∀ t ∈ Icc 0 T, ∀ x : Euc(d), u t x = kolmogorovExpectationSolution A φ₀ φ₁ t x := by
  obtain ⟨hu_cont, hu_init, hu_sub, hu_sup⟩ := isKolmogorovViscositySolution_iff.mp hu_visc
  have hle := le_kolmogorovExpectationSolution_of_isKolmogorovViscositySubsolution hT hA hφ₀ hC₀ hθ
    hφ₀_poly hφ₁_lip hu_cont (fun x ↦ (hu_init x).le) hu_sub hu_poly
  have hneg_poly : HasSpaceTimePolynomialGrowth T (fun t x ↦ -u t x) := by
    obtain ⟨C, q, hC, hq, hbd⟩ := hasSpaceTimePolynomialGrowth_iff.mp hu_poly
    exact hasSpaceTimePolynomialGrowth_iff.mpr
      ⟨C, q, hC, hq, fun t ht x ↦ by simpa [abs_neg] using hbd t ht x⟩
  have hneg_cont : ContinuousOn (Function.uncurry (fun t x ↦ -u t x)) (Icc 0 T ×ˢ univ) :=
    hu_cont.neg
  have hge := le_kolmogorovExpectationSolution_of_isKolmogorovViscositySubsolution hT hA
    (φ₀ := fun y ↦ -φ₀ y) hφ₀.neg hC₀ hθ (fun x ↦ by simpa [abs_neg] using hφ₀_poly x) hφ₁_lip
    hneg_cont (fun x ↦ by simp [hu_init x])
    (isKolmogorovViscositySubsolution_neg hu_sup) hneg_poly
  intro t ht x
  have h1 := hle t ht x
  have h2 := hge t ht x
  have hneg_sol : kolmogorovExpectationSolution A (fun y ↦ -φ₀ y) φ₁ t x =
      -kolmogorovExpectationSolution A φ₀ φ₁ t x := by
    simp only [kolmogorovExpectationSolution_def, integral_neg]
  linarith

end Uniqueness

end ProbabilityTheory

