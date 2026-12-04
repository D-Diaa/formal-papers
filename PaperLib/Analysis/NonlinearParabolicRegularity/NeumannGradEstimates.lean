module

public import PaperLib.Analysis.NonlinearParabolicRegularity.DaviesGaussian
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannKernelOp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Gradient Estimates for the Neumann Heat Semigroup and Kernel

This module establishes the short-time Bernstein, `L¹`-row, and pointwise gradient bounds for the
homogeneous Neumann heat semigroup and heat kernel on a smooth bounded connected domain `Ω ⊆ ℝⁿ`
(`n ≥ 2`):

* `exists_bochner_barrier`: smooth exponential curvature barrier `ψ(x) = exp((2κ + 1) ρ(x))` with
  `1 ≤ ψ ≤ M_ψ`, `⟪∇ψ, ∇ρ⟫ = (2κ + 1) ψ` on `∂Ω`, and `|Δψ| + 2‖∇ψ‖² ≤ α` on `closure Ω`.
* `continuousOn_neumannHeatSemigroup_closure`: joint continuity up to `t = 0` on
  `closure Ω × [0, ∞)` for continuous initial data `f ∈ C(closure Ω)`, proved from the Gaussian
  heat kernel bound.
* `laplacian_gradient_eq_gradient_laplacian`, `contDiffAt_gradient_neumannHeatSemigroup_uncurry`,
  `deriv_gradient_neumannHeatSemigroup_eq_laplacian`, `hessian_symm_neumannHeatSemigroup`: vector
  heat equation and boundary symmetry for `∇(e^{tΔ_N} h)`.
* `exists_norm_gradient_semigroup_Linf_bound`: Bernstein `L^∞ → L^∞` gradient bound
  `‖∇(e^{tΔ_N} h)(x)‖ ≤ C_B t^{-1/2} M_u` for `0 < t ≤ 1`.
* `exists_integral_norm_gradient_neumannHeatKernel_row_bound`: `L¹` row bound
  `∫_Ω ‖∇_x p(t, x, y)‖ dy ≤ C_row t^{-1/2}` for `0 < t ≤ 1`.
* `exists_norm_gradient_neumannHeatKernel_pointwise_bound`: pointwise bound
  `‖∇_x p(t, x, y)‖ ≤ C_pt t^{-1/2 - n/2}` for `0 < t ≤ 1`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

/-! ### Section 1: Curvature Barrier and Initial Continuity on `closure Ω × [0, ∞)` -/

section BarrierAndContinuity

variable {n : ℕ}

private theorem fderiv_apply_eq_inner_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (_hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫_ℝ := by
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v)
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply
      (fderiv ℝ f x))).symm

/-- Smooth exponential curvature barrier `ψ(x) = exp((2κ + 1) ρ(x))` on a smooth bounded domain
with global smooth defining function `ρ`. -/
theorem exists_bochner_barrier {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) :
    ∃ (κ : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (M_ψ α : ℝ),
      0 ≤ κ ∧ 1 ≤ M_ψ ∧ 0 ≤ α ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ (gradient ρ) x‖ ≤ κ) ∧
      (∀ x ∈ closure Ω, 1 ≤ ψ x ∧ ψ x ≤ M_ψ) ∧
      (∀ x ∈ frontier Ω, ⟪gradient ψ x, gradient ρ x⟫_ℝ = (2 * κ + 1) * ψ x) ∧
      (∀ x ∈ closure Ω, |Laplacian.laplacian ψ x| + 2 * ‖gradient ψ x‖ ^ 2 ≤ α) := by
  have hgradρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ_cd.fderiv_right (m := ∞) (by simp))
  obtain ⟨κ₀, hκ₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (hgradρ_cd.continuous_fderiv (by simp)).continuousOn
  let κ : ℝ := max 0 κ₀
  have hκ_nn : 0 ≤ κ := le_max_left 0 κ₀
  have hκ_bd : ∀ x ∈ closure Ω, ‖fderiv ℝ (gradient ρ) x‖ ≤ κ := fun x hx ↦
    (hκ₀ x hx).trans (le_max_right 0 κ₀)
  let c : ℝ := 2 * κ + 1
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (c * ρ x)
  have hψ_cd : ContDiff ℝ ∞ ψ := ((contDiff_const (c := c)).mul hρ_cd).exp
  obtain ⟨M₀, hM₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hψ_cd.continuous.continuousOn
  let M_ψ : ℝ := max 1 M₀
  have hMψ_ge1 : 1 ≤ M_ψ := le_max_left 1 M₀
  have hψ_bd : ∀ x ∈ closure Ω, 1 ≤ ψ x ∧ ψ x ≤ M_ψ := fun x hx ↦ by
    have hρ_nn : 0 ≤ ρ x := by
      by_cases hxΩ : x ∈ Ω
      · exact (hρ_pos x hxΩ).le
      · have hfr : x ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]
          exact ⟨hx, hxΩ⟩
        exact (hρ_zero x hfr).ge
    refine ⟨?_, ?_⟩
    · dsimp only [ψ]
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (c * ρ x) := Real.exp_le_exp.mpr (mul_nonneg hc_pos.le hρ_nn)
    · have hle : |ψ x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x hx
      exact (le_abs_self _).trans (hle.trans (le_max_right 1 M₀))
  have hψ_bc : ∀ x ∈ frontier Ω, ⟪gradient ψ x, gradient ρ x⟫_ℝ = c * ψ x := fun x hx ↦ by
    have hψ_grad : HasGradientAt ψ ((c * ψ x) • gradient ρ x) x := by
      have hd1 : HasFDerivAt (fun y ↦ c * ρ y) (c • fderiv ℝ ρ x) x :=
        (hρ_cd.differentiable (by simp) x).hasFDerivAt.const_mul c
      have hd2 := (Real.hasDerivAt_exp (c * ρ x)).comp_hasFDerivAt x hd1
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hd2.congr_fderiv ?_
      ext v
      have hfd_ρ : fderiv ℝ ρ x v = ⟪gradient ρ x, v⟫_ℝ :=
        fderiv_apply_eq_inner_gradient (hρ_cd.differentiable (by simp) x) v
      change Real.exp (c * ρ x) * (c * fderiv ℝ ρ x v) =
        InnerProductSpace.toDual ℝ _ ((c * ψ x) • gradient ρ x) v
      rw [hfd_ρ, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      dsimp only [ψ]
      ring
    rw [hψ_grad.gradient, real_inner_smul_left, real_inner_self_eq_norm_sq, hρ_norm x hx]
    ring
  have hgradψ_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hψ_cd.continuous_fderiv (by simp))
  have hψ_cd2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (by simp)
  have hlapψ_cont : Continuous (Laplacian.laplacian ψ) := hψ_cd2.continuous_laplacian
  have hcomb_cont : Continuous (fun x ↦ |Laplacian.laplacian ψ x| + 2 * ‖gradient ψ x‖ ^ 2) :=
    hlapψ_cont.abs.add (continuous_const.mul (hgradψ_cont.norm.pow 2))
  obtain ⟨α₀, hα₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hcomb_cont.continuousOn
  let α : ℝ := max 0 α₀
  have hα_bd : ∀ x ∈ closure Ω, |Laplacian.laplacian ψ x| + 2 * ‖gradient ψ x‖ ^ 2 ≤ α :=
    fun x hx ↦ by
      have hle : |(|Laplacian.laplacian ψ x| + 2 * ‖gradient ψ x‖ ^ 2)| ≤ α₀ := by
        simpa [Real.norm_eq_abs] using hα₀ x hx
      exact (le_abs_self _).trans (hle.trans (le_max_right 0 α₀))
  exact ⟨κ, ψ, M_ψ, α, hκ_nn, hMψ_ge1, le_max_left 0 α₀, hψ_cd, hκ_bd, hψ_bd, hψ_bc, hα_bd⟩

variable {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Joint continuity on `closure Ω × [0, ∞)` of the Neumann heat semigroup for any continuous
initial datum `f` on `closure Ω`. -/
theorem continuousOn_neumannHeatSemigroup_closure (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure (Ω : Set _)))
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hh : (h : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    ContinuousOn
      (Function.uncurry fun x t ↦ if 0 < t then neumannHeatSemigroup S h t x else f x)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici (0 : ℝ)) := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if 0 < t then neumannHeatSemigroup S h t x else f x
  obtain ⟨C_G, hCG_pos, hG⟩ := exists_neumannHeatKernel_gaussian_bound S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm
  obtain ⟨M_f, hMf⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hf
  let M : ℝ := 2 * max 0 M_f + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_left (0 : ℝ) M_f]
  have hf_diff_bd : ∀ z ∈ closure (Ω : Set _), ∀ x₀ ∈ closure (Ω : Set _),
      |f z - f x₀| ≤ M := fun z hz x₀ hx₀ ↦ by
    have h1 : |f z| ≤ max 0 M_f :=
      (by simpa [Real.norm_eq_abs] using hMf z hz : |f z| ≤ M_f).trans (le_max_right 0 M_f)
    have h2 : |f x₀| ≤ max 0 M_f :=
      (by simpa [Real.norm_eq_abs] using hMf x₀ hx₀ : |f x₀| ≤ M_f).trans (le_max_right 0 M_f)
    have htri := abs_sub (f z) (f x₀)
    dsimp only [M]; linarith
  intro p hp
  rcases p with ⟨x₀, t₀⟩
  rcases hp with ⟨hx₀, ht₀⟩
  change 0 ≤ t₀ at ht₀
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · -- Continuity at `(x₀, 0)`.
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hf_c := Metric.continuousWithinAt_iff.mp (hf x₀ hx₀) (ε / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_c
    let c : ℝ := δ ^ 2 / 64
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    let A : ℝ := V * M * C_G * (((n + 1).factorial : ℝ) / c ^ (n + 1))
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    let r : ℝ := min (min (δ / 2) 1) (ε / (2 * (A + 1)))
    have hr_pos : 0 < r := lt_min (lt_min (by linarith) zero_lt_one) (by positivity)
    refine ⟨r, hr_pos, fun q ⟨hqx, hqt⟩ hdist ↦ ?_⟩
    rcases q with ⟨x, t⟩
    change 0 ≤ t at hqt
    have hx_dist : ‖x - x₀‖ < δ / 2 := by
      have h1 : dist x x₀ < r := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hdist)
      have h2 : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      rw [← dist_eq_norm]; exact h1.trans_le h2
    have ht_lt1 : t < 1 := by
      have h1 : dist t 0 < r := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hdist)
      have h2 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hqt] at h1
      exact h1.trans_le h2
    have ht_ltA : t < ε / (2 * (A + 1)) := by
      have h1 : dist t 0 < r := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hdist)
      have h2 : r ≤ ε / (2 * (A + 1)) := min_le_right _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hqt] at h1
      exact h1.trans_le h2
    change dist (u x t) (u x₀ 0) < ε
    have hu0 : u x₀ 0 = f x₀ := by simp [u]
    rw [hu0, Real.dist_eq]
    rcases eq_or_lt_of_le hqt with rfl | ht_pos
    · have hu_x0 : u x 0 = f x := by simp [u]
      rw [hu_x0]
      have hdx : dist x x₀ < δ := by rw [dist_eq_norm]; linarith
      have hfx := hδ hqx hdx
      rw [Real.dist_eq] at hfx
      linarith
    · have hu_xt : u x t = neumannHeatSemigroup S h t x := by simp [u, ht_pos]
      rw [hu_xt, neumannHeatSemigroup_eq_integral S h ht_pos x]
      have hp_cont : Continuous (fun z ↦ neumannHeatKernel S t x z) :=
        (contDiff_neumannHeatKernel_uncurry_space S ht_pos).continuous.comp
          (continuous_const.prodMk continuous_id)
      have hp_int : IntegrableOn (fun z ↦ neumannHeatKernel S t x z) (Ω : Set _) :=
        (hp_cont.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
          subset_closure
      have hpf_int : IntegrableOn (fun z ↦ neumannHeatKernel S t x z * f z) (Ω : Set _) :=
        ((hp_cont.continuousOn.mul hf).integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hdiff_eq : (∫ z in (Ω : Set _), neumannHeatKernel S t x z * h z) - f x₀ =
          ∫ z in (Ω : Set _), neumannHeatKernel S t x z * (f z - f x₀) := by
        have h1 : ∫ z in (Ω : Set _), neumannHeatKernel S t x z * h z =
            ∫ z in (Ω : Set _), neumannHeatKernel S t x z * f z :=
          integral_congr_ae (hh.mono fun z hz ↦ by dsimp only; rw [hz])
        have h2 : f x₀ = ∫ z in (Ω : Set _), neumannHeatKernel S t x z * f x₀ := by
          rw [integral_mul_const, integral_neumannHeatKernel_eq_one S ht_pos hqx, one_mul]
        calc (∫ z in (Ω : Set _), neumannHeatKernel S t x z * h z) - f x₀
            = (∫ z in (Ω : Set _), neumannHeatKernel S t x z * f z) -
                ∫ z in (Ω : Set _), neumannHeatKernel S t x z * f x₀ := by rw [h1, ← h2]
          _ = ∫ z in (Ω : Set _),
                (neumannHeatKernel S t x z * f z - neumannHeatKernel S t x z * f x₀) :=
              (integral_sub hpf_int (hp_int.mul_const (f x₀))).symm
          _ = ∫ z in (Ω : Set _), neumannHeatKernel S t x z * (f z - f x₀) :=
              setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ by ring
      rw [hdiff_eq]
      let B_t : ℝ := M * C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-c / t)
      have hBt_nn : 0 ≤ B_t := by dsimp only [B_t]; positivity
      have hsub_int : IntegrableOn (fun z ↦ neumannHeatKernel S t x z * (f z - f x₀)) (Ω : Set _) :=
        ((hp_cont.continuousOn.mul (hf.sub continuousOn_const)).integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hBt_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ B_t) (Ω : Set _) :=
        integrableOn_const hΩ.isBounded.measure_lt_top.ne
      have hrhs_int :
          IntegrableOn (fun z ↦ (ε / 2) * neumannHeatKernel S t x z + B_t) (Ω : Set _) :=
        (hp_int.const_mul (ε / 2)).add hBt_int
      have hpt : ∀ z ∈ (Ω : Set _),
          |neumannHeatKernel S t x z * (f z - f x₀)| ≤
            (ε / 2) * neumannHeatKernel S t x z + B_t := fun z hz ↦ by
        have hp_nn : 0 ≤ neumannHeatKernel S t x z :=
          neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm ht_pos hqx
            (subset_closure hz)
        rw [abs_mul, abs_of_nonneg hp_nn]
        by_cases hzd : ‖z - x₀‖ < δ
        · have hfz : |f z - f x₀| < ε / 2 := by
            have := hδ (subset_closure hz) (by rwa [dist_eq_norm])
            rwa [Real.dist_eq] at this
          have h1 : neumannHeatKernel S t x z * |f z - f x₀| ≤
              (ε / 2) * neumannHeatKernel S t x z := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfz.le hp_nn
          linarith
        · push Not at hzd
          have hxz_ge : δ / 2 ≤ ‖x - z‖ := by
            have htri : ‖z - x₀‖ ≤ ‖x - z‖ + ‖x - x₀‖ := by
              have heq : z - x₀ = -(x - z) + (x - x₀) := by abel
              calc ‖z - x₀‖ = ‖-(x - z) + (x - x₀)‖ := by rw [heq]
                _ ≤ ‖-(x - z)‖ + ‖x - x₀‖ := norm_add_le _ _
                _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_neg]
            linarith
          have hexp_le : -‖x - z‖ ^ 2 / (16 * t) ≤ -c / t := by
            have hsq : c * 16 ≤ ‖x - z‖ ^ 2 := by
              have h1 : (δ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 :=
                pow_le_pow_left₀ (by positivity) hxz_ge 2
              dsimp only [c]; linarith
            rw [div_le_div_iff₀ (by positivity) ht_pos]
            nlinarith
          have hp_bd : neumannHeatKernel S t x z ≤
              C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-c / t) :=
            (hG ht_pos ht_lt1.le x hqx z (subset_closure hz)).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
          have hfz : |f z - f x₀| ≤ M := hf_diff_bd z (subset_closure hz) x₀ hx₀
          have h1 : neumannHeatKernel S t x z * |f z - f x₀| ≤ B_t := by
            dsimp only [B_t]
            calc neumannHeatKernel S t x z * |f z - f x₀|
                ≤ (C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-c / t)) * M :=
                  mul_le_mul hp_bd hfz (abs_nonneg _) (by positivity)
              _ = M * C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-c / t) := by ring
          have h2 : 0 ≤ (ε / 2) * neumannHeatKernel S t x z := by positivity
          linarith
      have hint_le : |∫ z in (Ω : Set _), neumannHeatKernel S t x z * (f z - f x₀)| ≤
          ε / 2 + V * B_t := by
        calc |∫ z in (Ω : Set _), neumannHeatKernel S t x z * (f z - f x₀)|
            ≤ ∫ z in (Ω : Set _), |neumannHeatKernel S t x z * (f z - f x₀)| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun z ↦ neumannHeatKernel S t x z * (f z - f x₀))
          _ ≤ ∫ z in (Ω : Set _), ((ε / 2) * neumannHeatKernel S t x z + B_t) :=
              setIntegral_mono_on hsub_int.norm hrhs_int Ω.isOpen.measurableSet hpt
          _ = (∫ z in (Ω : Set _), (ε / 2) * neumannHeatKernel S t x z) +
                ∫ _ : EuclideanSpace ℝ (Fin n) in (Ω : Set _), B_t :=
              integral_add (hp_int.const_mul (ε / 2)) hBt_int
          _ = ε / 2 + V * B_t := by
              rw [integral_const_mul, integral_neumannHeatKernel_eq_one S ht_pos hqx, mul_one]
              simp [V, Measure.real]
      have hexp_t : t ^ (-(n : ℝ) / 2) * Real.exp (-c / t) ≤
          (((n + 1).factorial : ℝ) / c ^ (n + 1)) * t := by
        have hfac := Real.pow_div_factorial_le_exp (c / t) (by positivity) (n + 1)
        have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
        have hexp_neg :
            Real.exp (-c / t) ≤ (((n + 1).factorial : ℝ) / c ^ (n + 1)) * t ^ (n + 1) := by
          rw [show -c / t = -(c / t) by ring, Real.exp_neg]
          have hinv : (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ (n + 1) / ((n + 1).factorial : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) hfac
          refine hinv.trans_eq ?_
          rw [inv_div, div_pow, div_div_eq_mul_div]; ring
        have ht_rpow : t ^ (-(n : ℝ) / 2) * t ^ (n + 1) ≤ t := by
          rw [← Real.rpow_natCast t (n + 1), ← Real.rpow_add ht_pos]
          calc t ^ (-(n : ℝ) / 2 + ((n + 1 : ℕ) : ℝ))
              ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt1.le
                (by push_cast; linarith)
            _ = t := Real.rpow_one t
        calc t ^ (-(n : ℝ) / 2) * Real.exp (-c / t)
            ≤ t ^ (-(n : ℝ) / 2) * ((((n + 1).factorial : ℝ) / c ^ (n + 1)) * t ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hexp_neg (Real.rpow_nonneg ht_pos.le _)
          _ = (((n + 1).factorial : ℝ) / c ^ (n + 1)) * (t ^ (-(n : ℝ) / 2) * t ^ (n + 1)) := by
              ring
          _ ≤ (((n + 1).factorial : ℝ) / c ^ (n + 1)) * t :=
              mul_le_mul_of_nonneg_left ht_rpow (by positivity)
      have hVBt_le : V * B_t ≤ A * t := by
        dsimp only [B_t, A]
        calc V * (M * C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-c / t))
            = V * M * C_G * (t ^ (-(n : ℝ) / 2) * Real.exp (-c / t)) := by ring
          _ ≤ V * M * C_G * ((((n + 1).factorial : ℝ) / c ^ (n + 1)) * t) :=
              mul_le_mul_of_nonneg_left hexp_t (by positivity)
          _ = V * M * C_G * (((n + 1).factorial : ℝ) / c ^ (n + 1)) * t := by ring
      have hAt_lt : A * t < ε / 2 := by
        have h1 : (A + 1) * t < ε / 2 := by
          have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (A + 1) by positivity)).mp ht_ltA
          linarith
        nlinarith
      linarith
  · -- Continuity at `(x₀, t₀)` with `0 < t₀`.
    have hc_at : ContinuousAt
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h z.2 z.1) (x₀, t₀) :=
      (contDiffAt_neumannHeatSemigroup_uncurry S h ht₀_pos x₀).continuousAt
    have hev : (Function.uncurry u) =ᶠ[𝓝 (x₀, t₀)]
        fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h z.2 z.1 := by
      have hmem : Set.univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (x₀, t₀) :=
        (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht₀_pos⟩
      filter_upwards [hmem] with z hz
      have hpos : 0 < z.2 := hz.2
      simp [Function.uncurry, u, hpos]
    exact (hc_at.congr hev.symm).continuousWithinAt

end BarrierAndContinuity

/-! ### Section 2: Vector Heat Equation and Boundary Symmetry for `∇(e^{tΔ_N} h)` -/

section VectorHeatEquation

variable {n : ℕ}

/-- Commutation of the Laplacian and gradient for any `C³` scalar function on `ℝⁿ`. -/
theorem laplacian_gradient_eq_gradient_laplacian {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x) :
    Laplacian.laplacian (gradient u) x = gradient (Laplacian.laplacian u) x := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hgrad_cd : ContDiffAt ℝ 2 (gradient u) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 2) (by norm_num))
  have hgrad_diff2 : DifferentiableAt ℝ (fderiv ℝ (gradient u)) x :=
    (hgrad_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 u y := hu.eventually (by simp)
  have hlap_cd : ContDiffAt ℝ 1 (Laplacian.laplacian u) x := by
    have hD2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) x :=
      (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ∑ k : Fin n, (ContinuousLinearMap.apply ℝ ℝ (b k)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (b k))
    have hL_eq : Laplacian.laplacian u =ᶠ[𝓝 x] fun y ↦ L (fderiv ℝ (fderiv ℝ u) y) := by
      filter_upwards [hu_ev] with y hy
      have hdy : DifferentiableAt ℝ (fderiv ℝ u) y :=
        (hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdy]
      simp only [L, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fderiv_clm_apply hdy (differentiableAt_const _)]
      simp
    exact (L.contDiff.contDiffAt.comp x hD2).congr_of_eventuallyEq hL_eq
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hgrad_diff2, sum_inner,
    ← fderiv_apply_eq_inner_gradient (hlap_cd.differentiableAt (by norm_num))]
  let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun k z ↦ fderiv ℝ u z (b k)
  have hg_cd : ∀ k : Fin n, ContDiffAt ℝ 2 (g k) x := fun k ↦
    (ContinuousLinearMap.apply ℝ ℝ (b k)).contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 2) (by norm_num))
  have hterm : ∀ k : Fin n,
      ⟪fderiv ℝ (fun y ↦ fderiv ℝ (gradient u) y (b k)) x (b k), v⟫_ℝ =
        fderiv ℝ (fun y ↦ fderiv ℝ (g k) y (b k)) x v := fun k ↦ by
    have hd_bk : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (gradient u) y (b k)) x :=
      hgrad_diff2.clm_apply (differentiableAt_const _)
    have h1 : ⟪fderiv ℝ (fun y ↦ fderiv ℝ (gradient u) y (b k)) x (b k), v⟫_ℝ =
        fderiv ℝ (fun y ↦ ⟪fderiv ℝ (gradient u) y (b k), v⟫_ℝ) x (b k) := by
      have hc := ((innerSL ℝ v).hasFDerivAt.comp x hd_bk.hasFDerivAt).fderiv
      have hcomm : (fun y ↦ ⟪fderiv ℝ (gradient u) y (b k), v⟫_ℝ) =
          (innerSL ℝ v) ∘ fun y ↦ fderiv ℝ (gradient u) y (b k) :=
        funext fun y ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
      rw [hcomm, hc, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    have hev_k : (fun y ↦ ⟪fderiv ℝ (gradient u) y (b k), v⟫_ℝ) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (g k) y v := by
      filter_upwards [hu_ev] with y hy
      have hf' : DifferentiableAt ℝ (fderiv ℝ u) y :=
        (hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
      have hfd_g : fderiv ℝ (gradient u) y =
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
            (fderiv ℝ (fderiv ℝ u) y) :=
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.hasFDerivAt.comp
          y hf'.hasFDerivAt).fderiv
      have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
      rw [hfd_g, ContinuousLinearMap.comp_apply]
      change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fderiv ℝ u) y (b k)), v⟫_ℝ = _
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply,
        hy2.isSymmSndFDerivAt (by simp) (b k) v]
      dsimp only [g]
      rw [fderiv_clm_apply hf' (differentiableAt_const _)]
      simp
    have hdg : DifferentiableAt ℝ (fderiv ℝ (g k)) x :=
      ((hg_cd k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [h1, hev_k.fderiv_eq, fderiv_clm_apply hdg (differentiableAt_const _),
      fderiv_clm_apply hdg (differentiableAt_const _)]
    simp [(hg_cd k).isSymmSndFDerivAt (by simp) (b k) v]
  simp_rw [hterm]
  have hsum_fd : HasFDerivAt (fun y ↦ ∑ k : Fin n, fderiv ℝ (g k) y (b k))
      (∑ k : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ (g k) y (b k)) x) x :=
    HasFDerivAt.fun_sum fun k _ ↦
      ((((hg_cd k).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).clm_apply (differentiableAt_const _)).hasFDerivAt
  have hlap_ev : (fun y ↦ ∑ k : Fin n, fderiv ℝ (g k) y (b k)) =ᶠ[𝓝 x] Laplacian.laplacian u := by
    filter_upwards [hu_ev] with y hy
    have hdy : DifferentiableAt ℝ (fderiv ℝ u) y :=
      (hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdy).symm
  rw [← hlap_ev.fderiv_eq, hsum_fd.fderiv]
  simp

variable {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Joint `C^∞` smoothness of `(x, t) ↦ ∇(e^{tΔ_N} h)(x)` at every `(x₀, t₀)` with `t₀ > 0`. -/
theorem contDiffAt_gradient_neumannHeatSemigroup_uncurry (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (neumannHeatSemigroup S h z.2) z.1)
      (x₀, t₀) := by
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ neumannHeatSemigroup S h z.2 z.1
  have hF : ContDiffAt ℝ ∞ F (x₀, t₀) :=
    contDiffAt_neumannHeatSemigroup_uncurry S h ht₀ x₀
  let T : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  have hev : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (neumannHeatSemigroup S h z.2) z.1)
      =ᶠ[𝓝 (x₀, t₀)] fun z ↦ T (fderiv ℝ F z) := by
    have hmem : Set.univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (x₀, t₀) :=
      (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht₀⟩
    filter_upwards [hmem] with z hz
    have hFz : DifferentiableAt ℝ F z :=
      (contDiffAt_neumannHeatSemigroup_uncurry S h hz.2 z.1).differentiableAt (by simp)
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, z.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp : HasFDerivAt (F ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ (y, z.2))
        ((fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) z.1 :=
      hFz.hasFDerivAt.comp z.1 hinl
    have hfun : (F ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ (y, z.2)) =
        neumannHeatSemigroup S h z.2 := rfl
    rw [hfun] at hcomp
    unfold gradient
    rw [hcomp.fderiv]
    rfl
  exact (T.contDiff.contDiffAt.comp (x₀, t₀)
    (hF.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq hev

/-- Vector heat equation `∂_t (∇u) = Δ(∇u)` in `Ω × (0, ∞)` for `u = neumannHeatSemigroup S h`. -/
theorem deriv_gradient_neumannHeatSemigroup_eq_laplacian (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _)) :
    deriv (fun s ↦ gradient (neumannHeatSemigroup S h s) x) t =
      Laplacian.laplacian (gradient (neumannHeatSemigroup S h t)) x := by
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ neumannHeatSemigroup S h z.2 z.1
  have hF : ContDiffAt ℝ ∞ F (x, t) := contDiffAt_neumannHeatSemigroup_uncurry S h ht x
  have hF_diff2 : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hgrad_t_diff : DifferentiableAt ℝ (fun s ↦ gradient (neumannHeatSemigroup S h s) x) t := by
    have hc := (contDiffAt_gradient_neumannHeatSemigroup_uncurry S h ht x).differentiableAt
      (by simp)
    exact hc.comp t ((differentiableAt_const x).prodMk differentiableAt_id)
  have hlap_cd : ContDiffAt ℝ 1 (Laplacian.laplacian (neumannHeatSemigroup S h t)) x :=
    ((contDiff_neumannHeatSemigroup_space S h ht).laplacian (m := 1) (by simp)).contDiffAt
  have hpart_x : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > 0, ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ F (y, s) (v, 0) = ⟪gradient (neumannHeatSemigroup S h s) y, v⟫_ℝ :=
    fun y s hs v ↦ by
      have hFz : DifferentiableAt ℝ F (y, s) :=
        (contDiffAt_neumannHeatSemigroup_uncurry S h hs y).differentiableAt (by simp)
      have hinl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (w, s))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
      have hcomp := (hFz.hasFDerivAt.comp y hinl).fderiv
      have hfun : (F ∘ fun w : EuclideanSpace ℝ (Fin n) ↦ (w, s)) =
          neumannHeatSemigroup S h s := rfl
      rw [hfun] at hcomp
      have hdiff_u : DifferentiableAt ℝ (neumannHeatSemigroup S h s) y :=
        (contDiff_neumannHeatSemigroup_space S h hs).differentiable (by simp) y
      rw [← fderiv_apply_eq_inner_gradient hdiff_u, hcomp]
      rfl
  have hpart_t : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > 0,
      fderiv ℝ F (y, s) (0, 1) = deriv (fun r ↦ neumannHeatSemigroup S h r y) s := fun y s hs ↦ by
    have hFz : DifferentiableAt ℝ F (y, s) :=
      (contDiffAt_neumannHeatSemigroup_uncurry S h hs y).differentiableAt (by simp)
    have hinr : HasDerivAt (fun r : ℝ ↦ (y, r)) (0, (1 : ℝ)) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    exact (hFz.hasFDerivAt.comp_hasDerivAt s hinr).deriv.symm
  refine ext_inner_right ℝ fun v ↦ ?_
  have hF2 : ContDiffAt ℝ 2 F (x, t) := hF.of_le (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ F) (x, t) (0, (1 : ℝ)) (v, (0 : ℝ)) =
      fderiv ℝ (fderiv ℝ F) (x, t) (v, (0 : ℝ)) (0, (1 : ℝ)) :=
    hF2.isSymmSndFDerivAt (by simp) (0, 1) (v, 0)
  have hlhs : fderiv ℝ (fderiv ℝ F) (x, t) (0, (1 : ℝ)) (v, (0 : ℝ)) =
      ⟪deriv (fun s ↦ gradient (neumannHeatSemigroup S h s) x) t, v⟫_ℝ := by
    have h1 : fderiv ℝ (fderiv ℝ F) (x, t) (0, (1 : ℝ)) (v, (0 : ℝ)) =
        fderiv ℝ (fun z ↦ fderiv ℝ F z (v, (0 : ℝ))) (x, t) (0, (1 : ℝ)) := by
      rw [fderiv_clm_apply hF_diff2 (differentiableAt_const _)]; simp
    have hd_ev : DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z (v, (0 : ℝ))) (x, t) :=
      hF_diff2.clm_apply (differentiableAt_const _)
    have hinr : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h2 : fderiv ℝ (fun z ↦ fderiv ℝ F z (v, (0 : ℝ))) (x, t) (0, (1 : ℝ)) =
        deriv (fun s ↦ fderiv ℝ F (x, s) (v, (0 : ℝ))) t :=
      (hd_ev.hasFDerivAt.comp_hasDerivAt t hinr).deriv.symm
    have hev : (fun s ↦ fderiv ℝ F (x, s) (v, (0 : ℝ))) =ᶠ[𝓝 t]
        fun s ↦ ⟪gradient (neumannHeatSemigroup S h s) x, v⟫_ℝ :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hpart_x x s hs v
    have h3 : deriv (fun s ↦ ⟪gradient (neumannHeatSemigroup S h s) x, v⟫_ℝ) t =
        ⟪deriv (fun s ↦ gradient (neumannHeatSemigroup S h s) x) t, v⟫_ℝ := by
      have hd := ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hgrad_t_diff.hasDerivAt).deriv
      have hcomm : (fun s ↦ ⟪gradient (neumannHeatSemigroup S h s) x, v⟫_ℝ) =
          (innerSL ℝ v) ∘ fun s ↦ gradient (neumannHeatSemigroup S h s) x :=
        funext fun s ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
      rw [hcomm, hd, innerSL_apply_apply, real_inner_comm]
    rw [h1, h2, hev.deriv_eq, h3]
  have hrhs : fderiv ℝ (fderiv ℝ F) (x, t) (v, (0 : ℝ)) (0, (1 : ℝ)) =
      ⟪Laplacian.laplacian (gradient (neumannHeatSemigroup S h t)) x, v⟫_ℝ := by
    have h1 : fderiv ℝ (fderiv ℝ F) (x, t) (v, (0 : ℝ)) (0, (1 : ℝ)) =
        fderiv ℝ (fun z ↦ fderiv ℝ F z (0, (1 : ℝ))) (x, t) (v, (0 : ℝ)) := by
      rw [fderiv_clm_apply hF_diff2 (differentiableAt_const _)]; simp
    have hd_ev : DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z (0, (1 : ℝ))) (x, t) :=
      hF_diff2.clm_apply (differentiableAt_const _)
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have h2 : fderiv ℝ (fun z ↦ fderiv ℝ F z (0, (1 : ℝ))) (x, t) (v, (0 : ℝ)) =
        fderiv ℝ (fun y ↦ fderiv ℝ F (y, t) (0, (1 : ℝ))) x v := by
      have hcomp := (hd_ev.hasFDerivAt.comp x hinl).fderiv
      change fderiv ℝ (fun y ↦ fderiv ℝ F (y, t) (0, (1 : ℝ))) x = _ at hcomp
      rw [hcomp]; rfl
    have hev : (fun y ↦ fderiv ℝ F (y, t) (0, (1 : ℝ))) =ᶠ[𝓝 x]
        Laplacian.laplacian (neumannHeatSemigroup S h t) :=
      Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) fun y hy ↦ by
        change fderiv ℝ F (y, t) (0, (1 : ℝ)) = Laplacian.laplacian (neumannHeatSemigroup S h t) y
        rw [hpart_t y t ht]
        exact deriv_neumannHeatSemigroup_eq_laplacian S h ht (subset_closure hy)
    rw [h1, h2, hev.fderiv_eq,
      fderiv_apply_eq_inner_gradient (hlap_cd.differentiableAt (by norm_num)),
      laplacian_gradient_eq_gradient_laplacian
        ((contDiff_neumannHeatSemigroup_space S h ht).contDiffAt.of_le (by simp))]
  rw [← hlhs, hsymm, hrhs]

/-- Symmetry of the Hessian of `neumannHeatSemigroup S h t` in the directions `∇ρ` and `∇u`. -/
theorem hessian_symm_neumannHeatSemigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradient (neumannHeatSemigroup S h t)) x (gradient ρ x),
        gradient (neumannHeatSemigroup S h t) x⟫_ℝ =
      ⟪fderiv ℝ (gradient (neumannHeatSemigroup S h t)) x
          (gradient (neumannHeatSemigroup S h t) x),
        gradient ρ x⟫_ℝ := by
  have hu_cd : ContDiffAt ℝ 2 (neumannHeatSemigroup S h t) x :=
    (contDiff_neumannHeatSemigroup_space S h ht).contDiffAt.of_le (by simp)
  have hf' : DifferentiableAt ℝ (fderiv ℝ (neumannHeatSemigroup S h t)) x :=
    (hu_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd : fderiv ℝ (gradient (neumannHeatSemigroup S h t)) x =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ (neumannHeatSemigroup S h t)) x) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.hasFDerivAt.comp
      x hf'.hasFDerivAt).fderiv
  have hdual : ∀ v w : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (gradient (neumannHeatSemigroup S h t)) x v, w⟫_ℝ =
        fderiv ℝ (fderiv ℝ (neumannHeatSemigroup S h t)) x v w := fun v w ↦ by
    rw [hfd, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (fderiv ℝ (neumannHeatSemigroup S h t)) x v), w⟫_ℝ = _
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
  rw [hdual, hdual]
  exact hu_cd.isSymmSndFDerivAt (by simp) (gradient ρ x) (gradient (neumannHeatSemigroup S h t) x)

end VectorHeatEquation

/-! ### Section 3: Bernstein `L^∞ → L^∞`, Row `L¹`, and Pointwise Gradient Bounds -/

section BernsteinRowPointwise

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Bernstein `L^∞ → L^∞` short-time gradient bound** (`0 < t ≤ 1`):
if `|h| ≤ M_u` a.e. on `Ω`, then `‖∇(e^{tΔ_N} h)(x)‖ ≤ C_B t^{-1/2} M_u` on `closure Ω`. -/
theorem exists_norm_gradient_semigroup_Linf_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} {M_u : ℝ},
        0 ≤ M_u → (∀ᵐ y ∂(volume.restrict (Ω : Set _)), |h y| ≤ M_u) →
        ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖gradient (neumannHeatSemigroup S h t) x‖ ≤ C_B * t ^ (-(1 : ℝ) / 2) * M_u := by
  obtain ⟨κ, ψ, M_ψ, α, hκ_nn, hMψ_ge1, hα_nn, hψ_cd, hκ_bd, hψ_bd, hψ_bc, hα_bd⟩ :=
    exists_bochner_barrier hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero hρ_norm
  let C_B : ℝ := Real.sqrt (M_ψ * Real.exp α / 2)
  have hCB_pos : 0 < C_B := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C_B, hCB_pos, fun {h} {M_u} hMu_nn hh {t} ht ht1 x hx ↦ ?_⟩
  -- For every shift `δ > 0`, apply `parabolic_neumann_min_principle` to the Bernstein barrier.
  have hshift : ∀ δ : ℝ, 0 < δ →
      ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ≤ C_B * t ^ (-(1 : ℝ) / 2) * M_u := by
    intro δ hδ
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ neumannHeatSemigroup S h (s + δ) y
    let V : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
      fun y s ↦ gradient (neumannHeatSemigroup S h (s + δ)) y
    let H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y s ↦ (M_ψ / 2) * (M_u ^ 2 - (u y s) ^ 2) - s * Real.exp (-α * s) * ψ y * ‖V y s‖ ^ 2
    have hH_nn : ∀ y ∈ closure (Ω : Set _), ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ H y s := by
      refine parabolic_neumann_min_principle hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
        hρ_neg hρ_norm ht ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · -- Joint continuity on `closure Ω × [0, t]`.
        have hu_cont :
            ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc (0 : ℝ) t) := by
          intro p hp
          have hps : 0 < p.2 + δ := by linarith [hp.2.1]
          have h1 := (contDiffAt_neumannHeatSemigroup_uncurry S h hps p.1).continuousAt
          have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (q.1, q.2 + δ)) p :=
            continuousAt_fst.prodMk (continuousAt_snd.add continuousAt_const)
          exact (ContinuousAt.comp
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h z.2 z.1)
            (f := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (q.1, q.2 + δ)) h1 h2).continuousWithinAt
        have hV_cont :
            ContinuousOn (Function.uncurry V) (closure (Ω : Set _) ×ˢ Icc (0 : ℝ) t) := by
          intro p hp
          have hps : 0 < p.2 + δ := by linarith [hp.2.1]
          have h1 := (contDiffAt_gradient_neumannHeatSemigroup_uncurry S h hps p.1).continuousAt
          have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (q.1, q.2 + δ)) p :=
            continuousAt_fst.prodMk (continuousAt_snd.add continuousAt_const)
          exact (ContinuousAt.comp
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              gradient (neumannHeatSemigroup S h z.2) z.1)
            (f := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (q.1, q.2 + δ)) h1 h2).continuousWithinAt
        exact (continuousOn_const.mul (continuousOn_const.sub (hu_cont.pow 2))).sub
          (((continuous_snd.continuousOn.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
              (hψ_cd.continuous.comp continuous_fst).continuousOn).mul (hV_cont.norm.pow 2))
      · -- Differentiability in `s` on `Ω × (0, t]`.
        intro y _ s hs
        have hsδ : 0 < s + δ := by linarith [hs.1]
        have hdu : DifferentiableAt ℝ (u y) s :=
          DifferentiableAt.comp (f := fun r : ℝ ↦ (y, r + δ))
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h z.2 z.1) s
            ((contDiffAt_neumannHeatSemigroup_uncurry S h hsδ y).differentiableAt (by simp))
            ((differentiableAt_const y).prodMk (differentiableAt_id.add (differentiableAt_const δ)))
        have hdV : DifferentiableAt ℝ (V y) s :=
          DifferentiableAt.comp (f := fun r : ℝ ↦ (y, r + δ))
            (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
              gradient (neumannHeatSemigroup S h z.2) z.1) s
            ((contDiffAt_gradient_neumannHeatSemigroup_uncurry S h hsδ y).differentiableAt
              (by simp))
            ((differentiableAt_const y).prodMk (differentiableAt_id.add (differentiableAt_const δ)))
        have hsqV : DifferentiableAt ℝ (fun r ↦ ‖V y r‖ ^ 2) s := by
          have heq : (fun r ↦ ‖V y r‖ ^ 2) = fun r ↦ ⟪V y r, V y r⟫_ℝ :=
            funext fun r ↦ (real_inner_self_eq_norm_sq _).symm
          rw [heq]; exact hdV.inner ℝ hdV
        exact (differentiableAt_const _ |>.mul (differentiableAt_const _ |>.sub (hdu.pow 2))).sub
          (((differentiableAt_id.mul
            (Real.differentiable_exp.differentiableAt.comp s
              (differentiableAt_id.const_mul (-α)))).mul_const (ψ y)).mul hsqV)
      · -- `C²` in `y` on `Ω`.
        intro s hs y _
        have hsδ : 0 < s + δ := by linarith [hs.1]
        have hu_cd : ContDiffAt ℝ 2 (fun z ↦ u z s) y :=
          (contDiff_neumannHeatSemigroup_space S h hsδ).contDiffAt.of_le (by simp)
        have hV_cd : ContDiffAt ℝ 2 (fun z ↦ V z s) y :=
          ((contDiff_neumannHeatSemigroup_space S h hsδ).fderiv_right (m := ∞) (by simp)
            |> (InnerProductSpace.toDual ℝ _).symm.contDiff.comp).contDiffAt.of_le (by simp)
        have hrew : (fun z ↦ H z s) = fun z ↦
            (M_ψ / 2) * (M_u ^ 2 - (u z s) ^ 2) -
              (s * Real.exp (-α * s)) * (ψ z * ‖V z s‖ ^ 2) := funext fun z ↦ by
          dsimp only [H]; ring
        rw [hrew]
        exact (contDiffAt_const.mul (contDiffAt_const.sub (hu_cd.pow 2))).sub
          (contDiffAt_const.mul ((hψ_cd.contDiffAt.of_le (by simp)).mul (hV_cd.norm_sq ℝ)))
      · -- Differentiability in `y` on `frontier Ω`.
        intro s hs y _
        have hsδ : 0 < s + δ := by linarith [hs.1]
        have hu_d : DifferentiableAt ℝ (fun z ↦ u z s) y :=
          (contDiff_neumannHeatSemigroup_space S h hsδ).differentiable (by simp) y
        have hV_d : DifferentiableAt ℝ (fun z ↦ V z s) y :=
          (((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
            ((contDiff_neumannHeatSemigroup_space S h hsδ).fderiv_right (m := ∞)
              (by simp))).differentiable (by simp)) y
        have hsqV : DifferentiableAt ℝ (fun z ↦ ‖V z s‖ ^ 2) y := by
          have heq : (fun z ↦ ‖V z s‖ ^ 2) = fun z ↦ ⟪V z s, V z s⟫_ℝ :=
            funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
          rw [heq]; exact hV_d.inner ℝ hV_d
        exact (differentiableAt_const _ |>.mul (differentiableAt_const _ |>.sub (hu_d.pow 2))).sub
          (((differentiableAt_const _).mul (hψ_cd.differentiable (by simp) y)).mul hsqV)
      · -- Parabolic PDE inequality `Δ H ≤ ∂_s H` in `Ω × (0, t]`.
        intro y hy s hs
        have hsδ : 0 < s + δ := by linarith [hs.1]
        have hu_cd : ContDiffAt ℝ 2 (fun z ↦ u z s) y :=
          (contDiff_neumannHeatSemigroup_space S h hsδ).contDiffAt.of_le (by simp)
        have hV_cd : ContDiffAt ℝ 2 (fun z ↦ V z s) y :=
          (((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
            ((contDiff_neumannHeatSemigroup_space S h hsδ).fderiv_right (m := ∞)
              (by simp))).contDiffAt).of_le (by simp)
        have hdu_at : HasDerivAt (u y) (Laplacian.laplacian (fun z ↦ u z s) y) s := by
          have hd1 := ((hasDerivAt_neumannHeatSemigroup S h hsδ y).comp s
            ((hasDerivAt_id s).add_const δ))
          have heq : deriv (fun r ↦ neumannHeatSemigroup S h r y) (s + δ) =
              Laplacian.laplacian (fun z ↦ u z s) y :=
            deriv_neumannHeatSemigroup_eq_laplacian S h hsδ (subset_closure hy)
          have hval : (∑' i, (-(S.eigval i) * Real.exp (-(S.eigval i) * (s + δ))) *
              S.basis.repr h i * S.eigfun i y) = Laplacian.laplacian (fun z ↦ u z s) y := by
            rw [← (hasDerivAt_neumannHeatSemigroup S h hsδ y).deriv, heq]
          simpa only [Function.comp_def, id_eq, mul_one, hval] using hd1
        have hdV_at : HasDerivAt (V y) (Laplacian.laplacian (fun z ↦ V z s) y) s := by
          have hd0 : DifferentiableAt ℝ (fun r ↦ gradient (neumannHeatSemigroup S h r) y)
              (s + δ) :=
            DifferentiableAt.comp (f := fun r : ℝ ↦ (y, r))
              (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
                gradient (neumannHeatSemigroup S h z.2) z.1) (s + δ)
              ((contDiffAt_gradient_neumannHeatSemigroup_uncurry S h hsδ y).differentiableAt
                (by simp))
              ((differentiableAt_const y).prodMk differentiableAt_id)
          have hshift_d : HasDerivAt (fun r : ℝ ↦ r + δ) 1 s := by
            simpa only [id_eq] using (hasDerivAt_id s).add_const δ
          have hd1 := hd0.hasDerivAt.scomp s hshift_d
          have heq := deriv_gradient_neumannHeatSemigroup_eq_laplacian S h hsδ hy
          simpa only [Function.comp_def, one_smul, heq] using hd1
        have hd_f : HasDerivAt (fun r ↦ (M_ψ / 2) * (M_u ^ 2 - (u y r) ^ 2))
            (-M_ψ * u y s * Laplacian.laplacian (fun z ↦ u z s) y) s := by
          have h1 := ((hdu_at.pow 2).const_sub (M_u ^ 2)).const_mul (M_ψ / 2)
          refine h1.congr_deriv ?_; ring
        have hd_g : HasDerivAt (fun r ↦ r * Real.exp (-α * r) * ψ y * ‖V y r‖ ^ 2)
            ((1 - α * s) * Real.exp (-α * s) * ψ y * ‖V y s‖ ^ 2 +
              s * Real.exp (-α * s) * ψ y *
                (2 * ⟪V y s, Laplacian.laplacian (fun z ↦ V z s) y⟫_ℝ)) s := by
          have hd_se : HasDerivAt (fun r ↦ r * Real.exp (-α * r))
              ((1 - α * s) * Real.exp (-α * s)) s := by
            have he := (Real.hasDerivAt_exp (-α * s)).comp s ((hasDerivAt_id s).const_mul (-α))
            refine ((hasDerivAt_id s).mul he).congr_deriv ?_
            simp only [id_eq, Function.comp_def]; ring
          have hd_vsq : HasDerivAt (fun r ↦ ‖V y r‖ ^ 2)
              (2 * ⟪V y s, Laplacian.laplacian (fun z ↦ V z s) y⟫_ℝ) s := by
            have heq : (fun r ↦ ‖V y r‖ ^ 2) = fun r ↦ ⟪V y r, V y r⟫_ℝ :=
              funext fun r ↦ (real_inner_self_eq_norm_sq _).symm
            rw [heq]
            refine (hdV_at.inner ℝ hdV_at).congr_deriv ?_
            rw [real_inner_comm (Laplacian.laplacian (fun z ↦ V z s) y)]; ring
          exact ((hd_se.mul_const (ψ y)).mul hd_vsq)
        have hdt_H : deriv (H y) s =
            -M_ψ * u y s * Laplacian.laplacian (fun z ↦ u z s) y -
              ((1 - α * s) * Real.exp (-α * s) * ψ y * ‖V y s‖ ^ 2 +
                s * Real.exp (-α * s) * ψ y *
                  (2 * ⟪V y s, Laplacian.laplacian (fun z ↦ V z s) y⟫_ℝ)) :=
          (hd_f.sub hd_g).deriv
        -- Compute `Δ_y H(y, s)`.
        let f_s : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (M_ψ / 2) * (M_u ^ 2 - (u z s) ^ 2)
        have hcd_f : ContDiffAt ℝ 2 f_s y :=
          contDiffAt_const.mul (contDiffAt_const.sub (hu_cd.pow 2))
        have hcd_p : ContDiffAt ℝ 2 (fun z ↦ ψ z * ‖V z s‖ ^ 2) y :=
          (hψ_cd.contDiffAt.of_le (by simp)).mul (hV_cd.norm_sq ℝ)
        have hlap_f : Laplacian.laplacian f_s y =
            -M_ψ * u y s * Laplacian.laplacian (fun z ↦ u z s) y - M_ψ * ‖V y s‖ ^ 2 := by
          let g_s : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ M_u ^ 2 - u z s * u z s
          have hrew1 : f_s = (M_ψ / 2) • g_s := funext fun z ↦ by
            dsimp only [f_s, g_s]; simp [smul_eq_mul, sq]
          have hlap_c : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ M_u ^ 2) y = 0 := by
            simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
              iteratedFDeriv_const_of_ne]
          have hlap_usq : Laplacian.laplacian (fun z ↦ u z s * u z s) y =
              2 * u y s * Laplacian.laplacian (fun z ↦ u z s) y + 2 * ‖V y s‖ ^ 2 := by
            rw [hu_cd.laplacian_fun_mul hu_cd, real_inner_self_eq_norm_sq]
            change _ = 2 * u y s * Laplacian.laplacian (fun z ↦ u z s) y +
              2 * ‖gradient (fun z ↦ u z s) y‖ ^ 2
            ring
          have hgs_cd : ContDiffAt ℝ 2 g_s y := contDiffAt_const.sub (hu_cd.mul hu_cd)
          have hlap_gs : Laplacian.laplacian g_s y =
              -(2 * u y s * Laplacian.laplacian (fun z ↦ u z s) y + 2 * ‖V y s‖ ^ 2) := by
            have h1 := (contDiffAt_const (c := M_u ^ 2) (x := y)).laplacian_sub (hu_cd.mul hu_cd)
            change Laplacian.laplacian g_s y = _ at h1
            rw [h1, hlap_c, hlap_usq]; ring
          rw [hrew1, InnerProductSpace.laplacian_smul (M_ψ / 2) hgs_cd, hlap_gs, smul_eq_mul]
          ring
        have hlap_H : Laplacian.laplacian (fun z ↦ H z s) y =
            (-M_ψ * u y s * Laplacian.laplacian (fun z ↦ u z s) y - M_ψ * ‖V y s‖ ^ 2) -
              (s * Real.exp (-α * s)) * Laplacian.laplacian (fun z ↦ ψ z * ‖V z s‖ ^ 2) y := by
          have hrew : (fun z ↦ H z s) =
              f_s - fun z ↦ (s * Real.exp (-α * s)) • (ψ z * ‖V z s‖ ^ 2) := funext fun z ↦ by
            dsimp only [H, f_s]; simp [Pi.sub_apply, smul_eq_mul]; ring
          have hlap_smul :
              Laplacian.laplacian (fun z ↦ (s * Real.exp (-α * s)) • (ψ z * ‖V z s‖ ^ 2)) y =
                (s * Real.exp (-α * s)) * Laplacian.laplacian (fun z ↦ ψ z * ‖V z s‖ ^ 2) y := by
            change Laplacian.laplacian
              ((s * Real.exp (-α * s)) • fun z ↦ ψ z * ‖V z s‖ ^ 2) y = _
            rw [InnerProductSpace.laplacian_smul _ hcd_p, smul_eq_mul]
          rw [hrew, hcd_f.laplacian_sub (hcd_p.const_smul _), hlap_f, hlap_smul]
        have hψ_y := hψ_bd y (subset_closure hy)
        have hψ_pos : 0 < ψ y := by linarith [hψ_y.1]
        have hboch := laplacian_mul_norm_sq_ge (hψ_cd.contDiffAt.of_le (by simp)) hV_cd hψ_pos
        have hcoeff_le : |Laplacian.laplacian ψ y| + (2 / ψ y) * ‖gradient ψ y‖ ^ 2 ≤ α * ψ y := by
          have hdiv : 2 / ψ y ≤ 2 := by rw [div_le_iff₀ hψ_pos]; linarith [hψ_y.1]
          have h1 : |Laplacian.laplacian ψ y| + (2 / ψ y) * ‖gradient ψ y‖ ^ 2 ≤ α := by
            have h2 : (2 / ψ y) * ‖gradient ψ y‖ ^ 2 ≤ 2 * ‖gradient ψ y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
            linarith [hα_bd y (subset_closure hy)]
          nlinarith [hψ_y.1]
        have hboch2 : 2 * ψ y * ⟪V y s, Laplacian.laplacian (fun z ↦ V z s) y⟫_ℝ -
            α * ψ y * ‖V y s‖ ^ 2 ≤ Laplacian.laplacian (fun z ↦ ψ z * ‖V z s‖ ^ 2) y := by
          nlinarith [sq_nonneg ‖V y s‖]
        have hexp_le1 : Real.exp (-α * s) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
        have hse_nn : 0 ≤ s * Real.exp (-α * s) := mul_nonneg hs.1.le (Real.exp_pos _).le
        have hboch_mul :
            (s * Real.exp (-α * s)) *
                (2 * ψ y * ⟪V y s, Laplacian.laplacian (fun z ↦ V z s) y⟫_ℝ -
                  α * ψ y * ‖V y s‖ ^ 2) ≤
              (s * Real.exp (-α * s)) * Laplacian.laplacian (fun z ↦ ψ z * ‖V z s‖ ^ 2) y :=
          mul_le_mul_of_nonneg_left hboch2 hse_nn
        have hexp_ψ_le : Real.exp (-α * s) * ψ y * ‖V y s‖ ^ 2 ≤ M_ψ * ‖V y s‖ ^ 2 := by
          have h1 : Real.exp (-α * s) * ψ y ≤ M_ψ := by
            calc Real.exp (-α * s) * ψ y ≤ 1 * M_ψ :=
                  mul_le_mul hexp_le1 hψ_y.2 hψ_pos.le zero_le_one
              _ = M_ψ := one_mul _
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        rw [hdt_H, hlap_H]
        linarith
      · -- Boundary condition `⟪∇(H · s) y, ∇ρ y⟫ ≤ 0` on `frontier Ω × (0, t]`.
        intro y hy s hs
        have hsδ : 0 < s + δ := by linarith [hs.1]
        have hu_cd : ContDiffAt ℝ 2 (fun z ↦ u z s) y :=
          (contDiff_neumannHeatSemigroup_space S h hsδ).contDiffAt.of_le (by simp)
        have hu_d : DifferentiableAt ℝ (fun z ↦ u z s) y := hu_cd.differentiableAt (by norm_num)
        have hV_d : DifferentiableAt ℝ (fun z ↦ V z s) y :=
          (((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
            ((contDiff_neumannHeatSemigroup_space S h hsδ).fderiv_right (m := ∞)
              (by simp))).differentiable (by simp)) y
        have hsq_d : DifferentiableAt ℝ (fun z ↦ ‖V z s‖ ^ 2) y := by
          have heq : (fun z ↦ ‖V z s‖ ^ 2) = fun z ↦ ⟪V z s, V z s⟫_ℝ :=
            funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
          rw [heq]; exact hV_d.inner ℝ hV_d
        have hψ_d : DifferentiableAt ℝ ψ y := hψ_cd.differentiable (by simp) y
        have hrew : (fun z ↦ H z s) = fun z ↦
            (M_ψ / 2) * (M_u ^ 2 - (u z s) ^ 2) -
              (s * Real.exp (-α * s)) * (ψ z * ‖V z s‖ ^ 2) := funext fun z ↦ by
          dsimp only [H]; ring
        have hH_d : DifferentiableAt ℝ (fun z ↦ H z s) y := by
          rw [hrew]
          exact ((differentiableAt_const _).sub (hu_d.pow 2)).const_mul (M_ψ / 2) |>.sub
            ((hψ_d.mul hsq_d).const_mul (s * Real.exp (-α * s)))
        rw [← fderiv_apply_eq_inner_gradient hH_d]
        have hfd_H : fderiv ℝ (fun z ↦ H z s) y (gradient ρ y) =
            -M_ψ * u y s * fderiv ℝ (fun z ↦ u z s) y (gradient ρ y) -
              (s * Real.exp (-α * s)) *
                (ψ y * fderiv ℝ (fun z ↦ ‖V z s‖ ^ 2) y (gradient ρ y) +
                  ‖V y s‖ ^ 2 * fderiv ℝ ψ y (gradient ρ y)) := by
          have hf1 : HasFDerivAt (fun z ↦ (M_ψ / 2) * (M_u ^ 2 - (u z s) ^ 2))
              ((-M_ψ * u y s) • fderiv ℝ (fun z ↦ u z s) y) y := by
            have h1 := ((hu_d.hasFDerivAt.pow 2).const_sub (M_u ^ 2)).const_mul (M_ψ / 2)
            refine h1.congr_fderiv ?_
            ext w; simp [smul_eq_mul]; ring
          have hf2 := (hψ_d.hasFDerivAt.mul hsq_d.hasFDerivAt).const_mul (s * Real.exp (-α * s))
          have hsub : HasFDerivAt (fun z ↦ H z s)
              (((-M_ψ * u y s) • fderiv ℝ (fun z ↦ u z s) y) -
                (s * Real.exp (-α * s)) •
                  (ψ y • fderiv ℝ (fun z ↦ ‖V z s‖ ^ 2) y +
                    ‖V y s‖ ^ 2 • fderiv ℝ ψ y)) y := by
            have hsub0 := hf1.sub hf2
            exact hsub0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
              dsimp only [H, Pi.sub_apply, Pi.mul_apply]; ring)
          rw [hsub.fderiv]
          simp [smul_eq_mul]; ring
        rw [hfd_H, fderiv_apply_eq_inner_gradient hu_d, fderiv_apply_eq_inner_gradient hsq_d,
          fderiv_apply_eq_inner_gradient hψ_d]
        have hu_bc : ⟪gradient (fun z ↦ u z s) y, gradient ρ y⟫_ℝ = 0 :=
          neumann_neumannHeatSemigroup S h hsδ hy
        have hgrad_ge := inner_gradient_norm_sq_gradient_ge hn hΩ.isSmoothBoundedDomain hρ_cd
          hρ_pos hρ_zero hρ_neg hρ_norm hy hu_cd
          (fun z hz ↦ neumann_neumannHeatSemigroup S h hsδ hz)
        change -(2 * ‖fderiv ℝ (gradient ρ) y‖ * ‖V y s‖ ^ 2) ≤
          ⟪gradient (fun z ↦ ‖V z s‖ ^ 2) y, gradient ρ y⟫_ℝ at hgrad_ge
        have hκ_y := hκ_bd y (frontier_subset_closure hy)
        have hψ_y := hψ_bd y (frontier_subset_closure hy)
        have hψ_b := hψ_bc y hy
        have hse_nn : 0 ≤ s * Real.exp (-α * s) := mul_nonneg hs.1.le (Real.exp_pos _).le
        have hgrad_ge2 : -(2 * κ * ‖V y s‖ ^ 2) ≤
            ⟪gradient (fun z ↦ ‖V z s‖ ^ 2) y, gradient ρ y⟫_ℝ := by
          have h1 : 2 * ‖fderiv ℝ (gradient ρ) y‖ * ‖V y s‖ ^ 2 ≤ 2 * κ * ‖V y s‖ ^ 2 := by
            nlinarith [hκ_y, sq_nonneg ‖V y s‖]
          linarith
        have hinner_nn : 0 ≤ ψ y * ⟪gradient (fun z ↦ ‖V z s‖ ^ 2) y, gradient ρ y⟫_ℝ +
            ‖V y s‖ ^ 2 * ⟪gradient ψ y, gradient ρ y⟫_ℝ := by
          rw [hψ_b]; nlinarith [hgrad_ge2, sq_nonneg ‖V y s‖, hψ_y.1]
        rw [hu_bc]; nlinarith
      · -- Initial condition `0 ≤ H y 0` on `closure Ω`.
        intro y hy
        dsimp only [H, u]
        have hu0 : |neumannHeatSemigroup S h (0 + δ) y| ≤ M_u :=
          abs_neumannHeatSemigroup_le_of_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hh
            (by linarith) hy
        have hsq : (neumannHeatSemigroup S h (0 + δ) y) ^ 2 ≤ M_u ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
        have hMψ_pos : 0 < M_ψ := by linarith
        nlinarith
    have hxt := hH_nn x hx t ⟨ht.le, le_rfl⟩
    dsimp only [H, u, V] at hxt
    have hψ_x := (hψ_bd x hx).1
    have hVsq_le : ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 ≤
        (C_B * t ^ (-(1 : ℝ) / 2) * M_u) ^ 2 := by
      have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
      have h1 : t * Real.exp (-α * t) * ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 ≤
          (M_ψ / 2) * M_u ^ 2 := by
        have hsq_nn : 0 ≤ (neumannHeatSemigroup S h (t + δ) x) ^ 2 := sq_nonneg _
        have h2 : t * Real.exp (-α * t) * ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 ≤
            t * Real.exp (-α * t) * ψ x * ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 := by
          have hfac_nn :
              0 ≤ t * Real.exp (-α * t) * ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 := by
            positivity
          calc t * Real.exp (-α * t) * ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2
              = (t * Real.exp (-α * t) *
                  ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2) * 1 := (mul_one _).symm
            _ ≤ (t * Real.exp (-α * t) *
                  ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2) * ψ x :=
                mul_le_mul_of_nonneg_left hψ_x hfac_nn
            _ = t * Real.exp (-α * t) * ψ x *
                  ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 := by ring
        nlinarith
      have h3 : ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 ≤
          (M_ψ * Real.exp (α * t) / 2) * t⁻¹ * M_u ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ Real.exp (α * t) * t⁻¹ by positivity)
        have hl : Real.exp (α * t) * t⁻¹ *
            (t * Real.exp (-α * t) * ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2) =
            ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 := by
          have he : Real.exp (α * t) * Real.exp (-α * t) = 1 := by
            rw [← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero]
          calc Real.exp (α * t) * t⁻¹ *
                (t * Real.exp (-α * t) * ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2)
              = (Real.exp (α * t) * Real.exp (-α * t)) * (t⁻¹ * t) *
                  ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 := by ring
            _ = ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ ^ 2 := by
                rw [he, inv_mul_cancel₀ ht.ne', one_mul, one_mul]
        rw [hl] at hmul
        exact hmul.trans_eq (by ring)
      have hexp_α : Real.exp (α * t) ≤ Real.exp α := Real.exp_le_exp.mpr (by nlinarith)
      have hrhs :
          (C_B * t ^ (-(1 : ℝ) / 2) * M_u) ^ 2 = (M_ψ * Real.exp α / 2) * t⁻¹ * M_u ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (t ^ _),
          ← Real.rpow_mul ht.le]
        have he : -(1 : ℝ) / 2 * (2 : ℕ) = -1 := by push_cast; ring
        rw [he, Real.rpow_neg_one]
      rw [hrhs]
      exact h3.trans (by gcongr)
    have hrhs_nn : 0 ≤ C_B * t ^ (-(1 : ℝ) / 2) * M_u := by positivity
    nlinarith [sq_nonneg (‖gradient (neumannHeatSemigroup S h (t + δ)) x‖ -
      C_B * t ^ (-(1 : ℝ) / 2) * M_u)]
  -- Send `δ → 0⁺`.
  have hc_t : ContinuousAt (fun δ : ℝ ↦ ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖) 0 := by
    have h1 := (contDiffAt_gradient_neumannHeatSemigroup_uncurry S h ht x).continuousAt.norm
    have h2 : ContinuousAt (fun δ : ℝ ↦ (x, t + δ)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
    have h3 : (x, t + (0 : ℝ)) = (x, t) := by simp
    exact ContinuousAt.comp
      (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖gradient (neumannHeatSemigroup S h z.2) z.1‖)
      (f := fun δ : ℝ ↦ (x, t + δ)) (h3 ▸ h1) h2
  have htend : Tendsto (fun δ : ℝ ↦ ‖gradient (neumannHeatSemigroup S h (t + δ)) x‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖gradient (neumannHeatSemigroup S h t) x‖) := by
    simpa using hc_t.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact le_of_tendsto htend
    (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ hshift δ hδ)

/-- **Small-time `L¹` row bound for `∇_x p(t, x, y)`** (`0 < t ≤ 1`):
`∫_Ω ‖∇_x p(t, x, y)‖ dy ≤ C_row t^{-1/2}` uniformly for `x ∈ closure Ω`. -/
theorem exists_integral_norm_gradient_neumannHeatKernel_row_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_row : ℝ, 0 < C_row ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ ≤
          C_row * t ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_B, hCB_pos, hB⟩ := exists_norm_gradient_semigroup_Linf_bound S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨(n : ℝ) * C_B, mul_pos hn_pos hCB_pos, fun {t} ht ht1 x hx ↦ ?_⟩
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hgk_cont : Continuous (fun y ↦ gradient (fun z ↦ neumannHeatKernel S t z y) x) :=
    (contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hcoord : ∀ i : Fin n,
      ∫ y in (Ω : Set _), |⟪gradient (fun z ↦ neumannHeatKernel S t z y) x, b i⟫_ℝ| ≤
        C_B * t ^ (-(1 : ℝ) / 2) := fun i ↦ by
    let g : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ ⟪gradient (fun z ↦ neumannHeatKernel S t z y) x, b i⟫_ℝ
    have hg_cont : Continuous g := hgk_cont.inner continuous_const
    have hg_int : IntegrableOn (fun y ↦ |g y|) (Ω : Set _) :=
      (hg_cont.abs.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
        subset_closure
    have h_eps : ∀ ε : ℝ, 0 < ε →
        (∫ y in (Ω : Set _), |g y|) - ε * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤
          C_B * t ^ (-(1 : ℝ) / 2) := fun ε hε ↦ by
      let f_ε : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g y / Real.sqrt ((g y) ^ 2 + ε ^ 2)
      have hden_pos : ∀ y, 0 < Real.sqrt ((g y) ^ 2 + ε ^ 2) := fun y ↦
        Real.sqrt_pos.mpr (by positivity)
      have hfε_cont : Continuous f_ε :=
        hg_cont.div ((hg_cont.pow 2).add continuous_const).sqrt fun y ↦ (hden_pos y).ne'
      have hfε_bd : ∀ y, |f_ε y| ≤ 1 := fun y ↦ by
        dsimp only [f_ε]
        rw [abs_div, abs_of_pos (hden_pos y), div_le_one (hden_pos y)]
        calc |g y| = Real.sqrt ((g y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((g y) ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
      have hfε_mem : MemLp f_ε 2 (volume.restrict (Ω : Set _)) :=
        MemLp.of_bound hfε_cont.aestronglyMeasurable 1
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hfε_bd y)
      let h_ε : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hfε_mem.toLp f_ε
      have hhε_ae : (h_ε : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f_ε :=
        hfε_mem.coeFn_toLp
      have hhε_bd : ∀ᵐ y ∂(volume.restrict (Ω : Set _)), |h_ε y| ≤ 1 :=
        hhε_ae.mono fun y hy ↦ by rw [hy]; exact hfε_bd y
      have hB_est := hB zero_le_one hhε_bd ht ht1 x hx
      rw [mul_one] at hB_est
      have hinner_le : ⟪gradient (neumannHeatSemigroup S h_ε t) x, b i⟫_ℝ ≤
          C_B * t ^ (-(1 : ℝ) / 2) := by
        calc ⟪gradient (neumannHeatSemigroup S h_ε t) x, b i⟫_ℝ
            ≤ |⟪gradient (neumannHeatSemigroup S h_ε t) x, b i⟫_ℝ| := le_abs_self _
          _ ≤ ‖gradient (neumannHeatSemigroup S h_ε t) x‖ * ‖b i‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient (neumannHeatSemigroup S h_ε t) x‖ := by rw [b.orthonormal.1 i, mul_one]
          _ ≤ C_B * t ^ (-(1 : ℝ) / 2) := hB_est
      have hker_int : Integrable (fun y ↦ h_ε y • gradient (fun z ↦ neumannHeatKernel S t z y) x)
          (volume.restrict (Ω : Set _)) := by
        have h1 : Integrable (fun y ↦ f_ε y • gradient (fun z ↦ neumannHeatKernel S t z y) x)
            (volume.restrict (Ω : Set _)) :=
          ((hfε_cont.smul hgk_cont).continuousOn.integrableOn_compact
            hΩ.isBounded.isCompact_closure).mono_set subset_closure
        exact h1.congr (hhε_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      have hinner_eq : ⟪gradient (neumannHeatSemigroup S h_ε t) x, b i⟫_ℝ =
          ∫ y in (Ω : Set _), (g y) ^ 2 / Real.sqrt ((g y) ^ 2 + ε ^ 2) := by
        rw [gradient_neumannHeatSemigroup_eq_integral S h_ε ht x, real_inner_comm,
          ← innerSL_apply_apply ℝ (b i), ← (innerSL ℝ (b i)).integral_comp_comm hker_int]
        refine integral_congr_ae (hhε_ae.mono fun y hy ↦ ?_)
        dsimp only
        rw [hy]
        dsimp only [f_ε, g]
        rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (b i)]
        ring
      have hsub_le : ∀ y ∈ (Ω : Set _),
          |g y| - ε ≤ (g y) ^ 2 / Real.sqrt ((g y) ^ 2 + ε ^ 2) := fun y _ ↦ by
        by_cases hgy : |g y| ≤ ε
        · have h1 : |g y| - ε ≤ 0 := by linarith
          exact h1.trans (by positivity)
        · push Not at hgy
          rw [le_div_iff₀ (hden_pos y)]
          have hsr_le : Real.sqrt ((g y) ^ 2 + ε ^ 2) ≤ |g y| + ε := by
            have h1 : (g y) ^ 2 + ε ^ 2 ≤ (|g y| + ε) ^ 2 := by
              rw [add_sq, sq_abs]; nlinarith [abs_nonneg (g y)]
            exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
          calc (|g y| - ε) * Real.sqrt ((g y) ^ 2 + ε ^ 2)
              ≤ (|g y| - ε) * (|g y| + ε) :=
                mul_le_mul_of_nonneg_left hsr_le (by linarith)
            _ = |g y| ^ 2 - ε ^ 2 := by ring
            _ ≤ (g y) ^ 2 := by rw [sq_abs]; linarith [sq_nonneg ε]
      have hrhs_int :
          IntegrableOn (fun y ↦ (g y) ^ 2 / Real.sqrt ((g y) ^ 2 + ε ^ 2)) (Ω : Set _) :=
        (((hg_cont.pow 2).div ((hg_cont.pow 2).add continuous_const).sqrt
          fun y ↦ (hden_pos y).ne').continuousOn.integrableOn_compact
            hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hint_sub : (∫ y in (Ω : Set _), |g y|) -
            ε * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) =
          ∫ y in (Ω : Set _), (|g y| - ε) := by
        rw [integral_sub hg_int (integrableOn_const hΩ.isBounded.measure_lt_top.ne)]
        simp [Measure.real, mul_comm]
      rw [hint_sub]
      calc ∫ y in (Ω : Set _), (|g y| - ε)
          ≤ ∫ y in (Ω : Set _), (g y) ^ 2 / Real.sqrt ((g y) ^ 2 + ε ^ 2) :=
            setIntegral_mono_on
              (hg_int.sub (integrableOn_const hΩ.isBounded.measure_lt_top.ne))
              hrhs_int Ω.isOpen.measurableSet hsub_le
        _ = ⟪gradient (neumannHeatSemigroup S h_ε t) x, b i⟫_ℝ := hinner_eq.symm
        _ ≤ C_B * t ^ (-(1 : ℝ) / 2) := hinner_le
    by_contra hgt
    push Not at hgt
    let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    let ε : ℝ := ((∫ y in (Ω : Set _), |g y|) - C_B * t ^ (-(1 : ℝ) / 2)) / (2 * (V + 1))
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have h1 := h_eps ε hε_pos
    have h2 : ε * V < (∫ y in (Ω : Set _), |g y|) - C_B * t ^ (-(1 : ℝ) / 2) := by
      have h3 : ε * (V + 1) = ((∫ y in (Ω : Set _), |g y|) - C_B * t ^ (-(1 : ℝ) / 2)) / 2 := by
        dsimp only [ε]; field_simp [show V + 1 ≠ 0 by linarith]
      nlinarith
    linarith
  have hnorm_le_sum : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ ≤
        ∑ i : Fin n, |⟪gradient (fun z ↦ neumannHeatKernel S t z y) x, b i⟫_ℝ| := fun y ↦ by
    let w := gradient (fun z ↦ neumannHeatKernel S t z y) x
    change ‖w‖ ≤ ∑ i : Fin n, |⟪w, b i⟫_ℝ|
    conv_lhs => rw [← b.sum_repr' w]
    calc ‖∑ i : Fin n, ⟪b i, w⟫_ℝ • b i‖
        ≤ ∑ i : Fin n, ‖⟪b i, w⟫_ℝ • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |⟪w, b i⟫_ℝ| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, real_inner_comm]
  have hnorm_int : IntegrableOn (fun y ↦ ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖)
      (Ω : Set _) :=
    (hgk_cont.norm.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
      subset_closure
  have hsum_int : ∀ i : Fin n, IntegrableOn
      (fun y ↦ |⟪gradient (fun z ↦ neumannHeatKernel S t z y) x, b i⟫_ℝ|) (Ω : Set _) := fun i ↦
    ((hgk_cont.inner continuous_const).abs.continuousOn.integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  calc ∫ y in (Ω : Set _), ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖
      ≤ ∫ y in (Ω : Set _), ∑ i : Fin n,
          |⟪gradient (fun z ↦ neumannHeatKernel S t z y) x, b i⟫_ℝ| :=
        setIntegral_mono_on hnorm_int (integrable_finsetSum _ fun i _ ↦ hsum_int i)
          Ω.isOpen.measurableSet fun y _ ↦ hnorm_le_sum y
    _ = ∑ i : Fin n, ∫ y in (Ω : Set _),
          |⟪gradient (fun z ↦ neumannHeatKernel S t z y) x, b i⟫_ℝ| :=
        integral_finsetSum _ fun i _ ↦ hsum_int i
    _ ≤ ∑ _ : Fin n, C_B * t ^ (-(1 : ℝ) / 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) * C_B * t ^ (-(1 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- **Small-time pointwise gradient bound for `∇_x p(t, x, y)`** (`0 < t ≤ 1`):
`‖∇_x p(t, x, y)‖ ≤ C_pt t^{-1/2 - n/2}` for all `x, y ∈ closure Ω`. -/
theorem exists_norm_gradient_neumannHeatKernel_pointwise_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_pt : ℝ, 0 < C_pt ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ ≤
            C_pt * t ^ (-(1 : ℝ) / 2 - (n : ℝ) / 2) := by
  obtain ⟨C_B, hCB_pos, hB⟩ := exists_norm_gradient_semigroup_Linf_bound S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm
  obtain ⟨C_G, hCG_pos, hG⟩ := exists_neumannHeatKernel_gaussian_bound S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm
  let C_pt : ℝ := C_B * C_G * (2 : ℝ) ^ ((1 + (n : ℝ)) / 2)
  refine ⟨C_pt, by positivity, fun {t} ht ht1 x hx y hy ↦ ?_⟩
  let T : ℝ := t / 2
  have hT_pos : 0 < T := by positivity
  have hT_le1 : T ≤ 1 := by dsimp only [T]; linarith
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ neumannHeatKernel S T z y
  have hq_cont : Continuous q := contDiff_neumannHeatKernel_left S hT_pos y |>.continuous
  have hq_bd : ∀ z ∈ closure (Ω : Set _), |q z| ≤ C_G * T ^ (-(n : ℝ) / 2) := fun z hz ↦ by
    have hnn := neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hT_pos hz hy
    rw [abs_of_nonneg hnn]
    have h1 := hG hT_pos hT_le1 z hz y hy
    have hexp : Real.exp (-‖z - y‖ ^ 2 / (16 * T)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc neumannHeatKernel S T z y
        ≤ C_G * T ^ (-(n : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (16 * T)) := h1
      _ ≤ C_G * T ^ (-(n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C_G * T ^ (-(n : ℝ) / 2) := mul_one _
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hq_mem : MemLp q 2 (volume.restrict (Ω : Set _)) :=
    MemLp.of_bound hq_cont.aestronglyMeasurable (C_G * T ^ (-(n : ℝ) / 2))
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ by
        simpa [Real.norm_eq_abs] using hq_bd z (subset_closure hz))
  let h_q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hq_mem.toLp q
  have hhq_ae : (h_q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] q :=
    hq_mem.coeFn_toLp
  have hsemi_eq : neumannHeatSemigroup S h_q T = fun z ↦ neumannHeatKernel S t z y :=
    funext fun z ↦ by
      rw [neumannHeatSemigroup_eq_integral S h_q hT_pos z]
      have h1 : ∫ w in (Ω : Set _), neumannHeatKernel S T z w * h_q w =
          ∫ w in (Ω : Set _), neumannHeatKernel S T z w * q w :=
        integral_congr_ae (hhq_ae.mono fun w hw ↦ by dsimp only; rw [hw])
      rw [h1]
      have hsum : T + T = t := by dsimp only [T]; ring
      simpa only [q, hsum] using chapmanKolmogorov_neumannHeatKernel S hT_pos hT_pos z y
  rw [← hsemi_eq]
  have hh_bd : ∀ᵐ z ∂(volume.restrict (Ω : Set _)), |h_q z| ≤ C_G * T ^ (-(n : ℝ) / 2) := by
    filter_upwards [hhq_ae, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzm
    rw [hz]; exact hq_bd z (subset_closure hzm)
  refine (hB (by positivity) hh_bd hT_pos hT_le1 x hx).trans_eq ?_
  have hT_comb : T ^ (-(1 : ℝ) / 2) * T ^ (-(n : ℝ) / 2) =
      (2 : ℝ) ^ ((1 + (n : ℝ)) / 2) * t ^ (-(1 : ℝ) / 2 - (n : ℝ) / 2) := by
    rw [← Real.rpow_add hT_pos]
    have he : -(1 : ℝ) / 2 + -(n : ℝ) / 2 = -(1 : ℝ) / 2 - (n : ℝ) / 2 := by ring
    rw [he]
    dsimp only [T]
    rw [Real.div_rpow ht.le zero_le_two, div_eq_mul_inv,
      show (2 : ℝ) ^ (-(1 : ℝ) / 2 - (n : ℝ) / 2) = (2 : ℝ) ^ (-((1 + (n : ℝ)) / 2)) by
        congr 1; ring,
      Real.rpow_neg zero_le_two, inv_inv, mul_comm]
  dsimp only [C_pt]
  calc C_B * T ^ (-(1 : ℝ) / 2) * (C_G * T ^ (-(n : ℝ) / 2))
      = C_B * C_G * (T ^ (-(1 : ℝ) / 2) * T ^ (-(n : ℝ) / 2)) := by ring
    _ = C_B * C_G * ((2 : ℝ) ^ ((1 + (n : ℝ)) / 2) * t ^ (-(1 : ℝ) / 2 - (n : ℝ) / 2)) := by
        rw [hT_comb]
    _ = C_B * C_G * (2 : ℝ) ^ ((1 + (n : ℝ)) / 2) * t ^ (-(1 : ℝ) / 2 - (n : ℝ) / 2) := by ring

end BernsteinRowPointwise

end TauCeti.PDE
end
end
