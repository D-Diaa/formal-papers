module

public import PaperLib.NumericalAnalysis.ModelReduction.GridDiff

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Semilinear Parabolic Galerkin–POD Grönwall Stability

Reusable numerical analysis infrastructure for Proper Orthogonal Decomposition (POD) reduced-order
modeling of semilinear parabolic evolution equations:

1. **POD subspace orthogonality and calculus**: `inner_sub_podProject_mem_podSubspace`,
   `podProject_eq_self_of_mem_podSubspace`, and `hasDerivWithinAt_podProject`.
2. **Abstract semilinear parabolic Galerkin–POD Grönwall stability**:
   `pod_galerkin_gronwall_stability` and `pod_galerkin_gronwall_stability_of_hasDerivWithinAt`,
   comparing a reduced-order POD-Galerkin trajectory `u_r` in `podSubspace ϕ ≤ Vh` to a
   full-order Galerkin trajectory `u_h` on `[0, T₀]` with diffusion coefficient `ν ≥ 0`,
   continuous embedding `ι : V →L[ℝ] H`, and `L_g`-Lipschitz nonlinearity `g : H → H` via
   `TauCeti.le_mul_exp_of_le_add_mul_integral`.
3. **Splitting and abstract error combinations**: quadratic triangle-splitting bounds
   (`norm_sub_sq_le_two_mul_add`, `norm_map_sub_sq_le_two_mul_add_podProject`), residual-integral
   interval monotonicity (`integral_norm_map_sub_podProject_sq_mono`), and combined pointwise /
   energy bounds parameterized by abstract upper bounds on the derivative, state, and endpoint
   projection residuals (`pod_galerkin_error_le_of_bounds`,
   `pod_galerkin_pointwise_error_le_of_bounds`, `pod_galerkin_pointwise_error_le_of_bounds_init`).
4. **Domain-authentic witnesses on `EuclideanSpace ℝ (Fin 2)`**: constructive non-vacuity and
   hypothesis-sharpness witnesses verifying that all hypotheses are jointly satisfiable with
   strictly positive residuals and that dropping subspace inclusion `podSubspace ϕ ≤ Vh` breaks the
   Grönwall stability estimate.

## Main declarations

- `PaperLib.ReducedOrder.inner_sub_podProject_mem_podSubspace`,
  `PaperLib.ReducedOrder.podProject_eq_self_of_mem_podSubspace`,
  `PaperLib.ReducedOrder.hasDerivWithinAt_podProject`,
  `PaperLib.ReducedOrder.pod_galerkin_gronwall_stability`,
  `PaperLib.ReducedOrder.pod_galerkin_gronwall_stability_of_hasDerivWithinAt`.
- `PaperLib.ReducedOrder.norm_sub_sq_le_two_mul_add`,
  `PaperLib.ReducedOrder.norm_map_sub_sq_le_two_mul_add_podProject`,
  `PaperLib.ReducedOrder.integral_norm_map_sub_podProject_sq_mono`,
  `PaperLib.ReducedOrder.pod_galerkin_error_le_of_bounds`,
  `PaperLib.ReducedOrder.pod_galerkin_pointwise_error_le_of_bounds`,
  `PaperLib.ReducedOrder.pod_galerkin_pointwise_error_le_of_bounds_init`.
- `PaperLib.ReducedOrder.exists_grid_projection_witness_euclideanSpace_fin_two`,
  `PaperLib.ReducedOrder.exists_pod_galerkin_gronwall_witness_euclideanSpace_fin_two`,
  `PaperLib.ReducedOrder.pod_galerkin_subspace_sharpness_euclideanSpace_fin_two`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ReducedOrder

/-! ### 1. POD subspace orthogonality and semilinear parabolic Grönwall stability -/

section ParabolicGronwall

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under an orthonormal mode family `ϕ`, the POD projection residual `v - podProject ϕ v` is
orthogonal to every vector `w ∈ podSubspace ϕ`. -/
theorem inner_sub_podProject_mem_podSubspace {d : ℕ} {ϕ : Fin d → V} (hϕ : Orthonormal ℝ ϕ)
    (v : V) {w : V} (hw : w ∈ podSubspace ϕ) :
    ⟪v - podProject ϕ v, w⟫_ℝ = 0 := by
  rw [podSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [inner_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [real_inner_smul_right, inner_sub_podProject_basis hϕ v j, mul_zero]

/-- Under an orthonormal mode family `ϕ`, `podProject ϕ` fixes every vector `w ∈ podSubspace ϕ`. -/
theorem podProject_eq_self_of_mem_podSubspace {d : ℕ} {ϕ : Fin d → V} (hϕ : Orthonormal ℝ ϕ)
    {w : V} (hw : w ∈ podSubspace ϕ) :
    podProject ϕ w = w := by
  rw [podSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  exact podProject_sum_smul hϕ c

/-- Within-set derivative of a POD-projected trajectory `s ↦ podProject ϕ (u s)`. -/
theorem hasDerivWithinAt_podProject {d : ℕ} (ϕ : Fin d → V) {u : ℝ → V} {u' : V}
    {S : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' S t) :
    HasDerivWithinAt (fun s ↦ podProject ϕ (u s)) (podProject ϕ u') S t := by
  have h_fn : (fun s ↦ podProject ϕ (u s)) = fun s ↦ podProjectCLM ϕ (u s) := by
    ext s; exact (podProjectCLM_apply ϕ (u s)).symm
  rw [h_fn, ← podProjectCLM_apply ϕ u']
  exact (podProjectCLM ϕ).hasFDerivAt.comp_hasDerivWithinAt t hu

/-- **Abstract semilinear parabolic Galerkin–POD Grönwall stability.** Comparing a reduced-order
POD-Galerkin trajectory `u_r` in `podSubspace ϕ ≤ Vh` with a full-order Galerkin trajectory `u_h`
satisfying the weak equations on `[0, T₀]` with diffusion coefficient `ν ≥ 0`, continuous embedding
`ι : V →L[ℝ] H`, and `L_g`-Lipschitz nonlinearity `g : H → H`, the projected error
`e s := u_r s - podProject ϕ (u_h s)` satisfies for every `t ∈ [0, T₀]`
(with `K = 2 / T₀ + 2 * L_g`):
`‖ι (e t)‖ ^ 2 + 2 * ν * ∫ s in 0..t, ‖e s‖ ^ 2 ≤ exp (K * t) * (‖ι (e 0)‖ ^ 2 + T₀ * (∫ ...))`. -/
theorem pod_galerkin_gronwall_stability {r : ℕ} (ι : V →L[ℝ] H) {ϕ : Fin r → V}
    (hϕ : Orthonormal ℝ ϕ) {Vh : Submodule ℝ V} (hsub : podSubspace ϕ ≤ Vh)
    {ν T₀ L_g : ℝ} (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hL_g : 0 ≤ L_g)
    {g : H → H} (hg : ∀ x y : H, ‖g x - g y‖ ≤ L_g * ‖x - y‖) (f : ℝ → H)
    {u_h u_h' u_r u_r' : ℝ → V}
    (hu_h_cont : ContinuousOn u_h (Set.Icc 0 T₀))
    (hu_r_cont : ContinuousOn u_r (Set.Icc 0 T₀))
    (hu_h'_cont : ContinuousOn u_h' (Set.Icc 0 T₀))
    (hu_r'_cont : ContinuousOn u_r' (Set.Icc 0 T₀))
    (hu_h_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_h (u_h' t) t)
    (hu_r_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_r (u_r' t) t)
    (hu_r_mem : ∀ t ∈ Set.Icc 0 T₀, u_r t ∈ podSubspace ϕ)
    (hu_h_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ v ∈ Vh,
      ⟪ι (u_h' t), ι v⟫_ℝ + ν * ⟪u_h t, v⟫_ℝ + ⟪g (ι (u_h t)), ι v⟫_ℝ = ⟪f t, ι v⟫_ℝ)
    (hu_r_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ w ∈ podSubspace ϕ,
      ⟪ι (u_r' t), ι w⟫_ℝ + ν * ⟪u_r t, w⟫_ℝ + ⟪g (ι (u_r t)), ι w⟫_ℝ = ⟪f t, ι w⟫_ℝ) :
    ∀ t ∈ Set.Icc 0 T₀,
      ‖ι (u_r t - podProject ϕ (u_h t))‖ ^ 2 +
        2 * ν * ∫ s in (0 : ℝ)..t, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ≤
        Real.exp ((2 / T₀ + 2 * L_g) * t) *
          (‖ι (u_r 0 - podProject ϕ (u_h 0))‖ ^ 2 +
            T₀ * ((∫ s in (0 : ℝ)..t, ‖ι (u_h' s - podProject ϕ (u_h' s))‖ ^ 2) +
              L_g ^ 2 * ∫ s in (0 : ℝ)..t, ‖ι (u_h s - podProject ϕ (u_h s))‖ ^ 2)) := by
  intro t ht
  let e : ℝ → V := fun s ↦ u_r s - podProject ϕ (u_h s)
  let e' : ℝ → V := fun s ↦ u_r' s - podProject ϕ (u_h' s)
  let η : ℝ → V := fun s ↦ u_h s - podProject ϕ (u_h s)
  let η' : ℝ → V := fun s ↦ u_h' s - podProject ϕ (u_h' s)
  let φ : ℝ → ℝ := fun τ ↦ ‖ι (e τ)‖ ^ 2 + 2 * ν * ∫ s in (0 : ℝ)..τ, ‖e s‖ ^ 2
  let K : ℝ := 2 / T₀ + 2 * L_g
  let c : ℝ := ‖ι (e 0)‖ ^ 2 +
    T₀ * ((∫ s in (0 : ℝ)..t, ‖ι (η' s)‖ ^ 2) + L_g ^ 2 * ∫ s in (0 : ℝ)..t, ‖ι (η s)‖ ^ 2)
  have hK : 0 ≤ K := add_nonneg (div_nonneg (by norm_num) hT₀.le) (mul_nonneg (by norm_num) hL_g)
  have he_cont : ContinuousOn e (Set.Icc 0 T₀) :=
    hu_r_cont.sub ((continuous_podProject ϕ).comp_continuousOn hu_h_cont)
  have he'_cont : ContinuousOn e' (Set.Icc 0 T₀) :=
    hu_r'_cont.sub ((continuous_podProject ϕ).comp_continuousOn hu_h'_cont)
  have hη_cont : ContinuousOn η (Set.Icc 0 T₀) :=
    hu_h_cont.sub ((continuous_podProject ϕ).comp_continuousOn hu_h_cont)
  have hη'_cont : ContinuousOn η' (Set.Icc 0 T₀) :=
    hu_h'_cont.sub ((continuous_podProject ϕ).comp_continuousOn hu_h'_cont)
  have h_e_sq_cont : ContinuousOn (fun s ↦ ‖e s‖ ^ 2) (Set.Icc 0 T₀) := (he_cont.norm).pow 2
  have h_ιe_sq_cont : ContinuousOn (fun s ↦ ‖ι (e s)‖ ^ 2) (Set.Icc 0 T₀) :=
    ((ι.continuous.comp_continuousOn he_cont).norm).pow 2
  have h_η_sq_cont : ContinuousOn (fun s ↦ ‖ι (η s)‖ ^ 2) (Set.Icc 0 T₀) :=
    ((ι.continuous.comp_continuousOn hη_cont).norm).pow 2
  have h_η'_sq_cont : ContinuousOn (fun s ↦ ‖ι (η' s)‖ ^ 2) (Set.Icc 0 T₀) :=
    ((ι.continuous.comp_continuousOn hη'_cont).norm).pow 2
  have h_prim_cont : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, ‖e s‖ ^ 2) (Set.Icc 0 t) := by
    have hint_t : MeasureTheory.IntegrableOn (fun s ↦ ‖e s‖ ^ 2) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      exact (h_e_sq_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc
    have hcp := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume) hint_t
    rwa [Set.uIcc_of_le ht.1] at hcp
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    (h_ιe_sq_cont.mono (Set.Icc_subset_Icc_right ht.2)).add (continuousOn_const.mul h_prim_cont)
  have hφ_gronwall : ∀ τ ∈ Set.Icc 0 t, φ τ ≤ c + K * ∫ s in (0 : ℝ)..τ, φ s := by
    intro τ hτ
    have hτT₀ : τ ≤ T₀ := hτ.2.trans ht.2
    have h_deriv_norm : ∀ s ∈ Set.Ioo 0 τ,
        HasDerivAt (fun r ↦ ‖ι (e r)‖ ^ 2) (2 * ⟪ι (e s), ι (e' s)⟫_ℝ) s := by
      intro s hs
      have hs0 : s ∈ Set.Ioo 0 T₀ := ⟨hs.1, hs.2.trans_le hτT₀⟩
      have he_d : HasDerivAt e (e' s) s :=
        (hu_r_deriv s hs0).sub (hasDerivAt_podProject ϕ (hu_h_deriv s hs0))
      exact (ι.hasFDerivAt.comp_hasDerivAt s he_d).norm_sq
    have h_d_cont : ContinuousOn (fun s ↦ 2 * ⟪ι (e s), ι (e' s)⟫_ℝ) (Set.Icc 0 τ) :=
      continuousOn_const.mul ((ι.continuous.comp_continuousOn (he_cont.mono
        (Set.Icc_subset_Icc_right hτT₀))).inner (ι.continuous.comp_continuousOn
          (he'_cont.mono (Set.Icc_subset_Icc_right hτT₀))))
    have h_d_int : IntervalIntegrable (fun s ↦ 2 * ⟪ι (e s), ι (e' s)⟫_ℝ)
        MeasureTheory.volume 0 τ :=
      h_d_cont.intervalIntegrable_of_Icc hτ.1
    have h_e_int : IntervalIntegrable (fun s ↦ ‖e s‖ ^ 2) MeasureTheory.volume 0 τ :=
      (h_e_sq_cont.mono (Set.Icc_subset_Icc_right hτT₀)).intervalIntegrable_of_Icc hτ.1
    have h_ftc : ∫ s in (0 : ℝ)..τ, (2 * ⟪ι (e s), ι (e' s)⟫_ℝ) = ‖ι (e τ)‖ ^ 2 - ‖ι (e 0)‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
        (h_ιe_sq_cont.mono (Set.Icc_subset_Icc_right hτT₀)) h_deriv_norm h_d_int
    have h_φ_sub :
        φ τ - ‖ι (e 0)‖ ^ 2 =
          ∫ s in (0 : ℝ)..τ, (2 * ⟪ι (e s), ι (e' s)⟫_ℝ + 2 * ν * ‖e s‖ ^ 2) := by
      rw [intervalIntegral.integral_add h_d_int (h_e_int.const_mul (2 * ν)), h_ftc,
        intervalIntegral.integral_const_mul]
      simp only [φ]; ring
    have h_pt : ∀ s ∈ Set.Icc 0 τ,
        2 * ⟪ι (e s), ι (e' s)⟫_ℝ + 2 * ν * ‖e s‖ ^ 2 ≤
          T₀ * (‖ι (η' s)‖ ^ 2 + L_g ^ 2 * ‖ι (η s)‖ ^ 2) + K * φ s := by
      intro s hs
      have hsT₀ : s ∈ Set.Icc 0 T₀ := ⟨hs.1, hs.2.trans hτT₀⟩
      have he_sub : e s ∈ podSubspace ϕ :=
        (podSubspace ϕ).sub_mem (hu_r_mem s hsT₀) (podProject_mem_podSubspace ϕ (u_h s))
      have heq_h := hu_h_eq s hsT₀ (e s) (hsub he_sub)
      have heq_r := hu_r_eq s hsT₀ (e s) he_sub
      have h_sub_eq :
          ⟪ι (u_r' s - u_h' s), ι (e s)⟫_ℝ + ν * ⟪u_r s - u_h s, e s⟫_ℝ +
            ⟪g (ι (u_r s)) - g (ι (u_h s)), ι (e s)⟫_ℝ = 0 := by
        rw [ι.map_sub, inner_sub_left, inner_sub_left, inner_sub_left]; linarith
      have h_deriv_split : u_r' s - u_h' s = e' s - η' s := by simp only [e', η']; abel
      have h_state_split : u_r s - u_h s = e s - η s := by simp only [e, η]; abel
      have h_orth : ⟪η s, e s⟫_ℝ = 0 := inner_sub_podProject_mem_podSubspace hϕ (u_h s) he_sub
      have h_energy_id :
          ⟪ι (e s), ι (e' s)⟫_ℝ + ν * ‖e s‖ ^ 2 =
            ⟪ι (η' s), ι (e s)⟫_ℝ - ⟪g (ι (u_r s)) - g (ι (u_h s)), ι (e s)⟫_ℝ := by
        rw [h_deriv_split, h_state_split, ι.map_sub, inner_sub_left, inner_sub_left, h_orth,
          sub_zero, real_inner_self_eq_norm_sq] at h_sub_eq
        rw [real_inner_comm]
        linarith
      have h_young1 :
          2 * ⟪ι (η' s), ι (e s)⟫_ℝ ≤ T₀ * ‖ι (η' s)‖ ^ 2 + T₀⁻¹ * ‖ι (e s)‖ ^ 2 := by
        have hcs : 2 * ⟪ι (η' s), ι (e s)⟫_ℝ ≤ 2 * ‖ι (η' s)‖ * ‖ι (e s)‖ := by
          linarith [(le_abs_self _).trans (abs_real_inner_le_norm (ι (η' s)) (ι (e s)))]
        have hy : 0 ≤ (T₀ * ‖ι (η' s)‖ - ‖ι (e s)‖) ^ 2 / T₀ :=
          div_nonneg (sq_nonneg _) hT₀.le
        have hsq_id :
            (T₀ * ‖ι (η' s)‖ - ‖ι (e s)‖) ^ 2 / T₀ =
              T₀ * ‖ι (η' s)‖ ^ 2 - 2 * ‖ι (η' s)‖ * ‖ι (e s)‖ + T₀⁻¹ * ‖ι (e s)‖ ^ 2 := by
          field_simp [hT₀.ne']; ring
        linarith
      have h_lip_cs :
          -2 * ⟪g (ι (u_r s)) - g (ι (u_h s)), ι (e s)⟫_ℝ ≤
            2 * L_g * (‖ι (e s)‖ + ‖ι (η s)‖) * ‖ι (e s)‖ := by
        have hcs : -⟪g (ι (u_r s)) - g (ι (u_h s)), ι (e s)⟫_ℝ ≤
            ‖g (ι (u_r s)) - g (ι (u_h s))‖ * ‖ι (e s)‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hnorm_diff : ‖ι (u_r s) - ι (u_h s)‖ ≤ ‖ι (e s)‖ + ‖ι (η s)‖ := by
          rw [← ι.map_sub, h_state_split, ι.map_sub]; exact norm_sub_le _ _
        have hlg := (hg (ι (u_r s)) (ι (u_h s))).trans (mul_le_mul_of_nonneg_left hnorm_diff hL_g)
        have hmul := mul_le_mul_of_nonneg_right hlg (norm_nonneg (ι (e s)))
        linarith
      have h_young2 :
          2 * L_g * (‖ι (e s)‖ + ‖ι (η s)‖) * ‖ι (e s)‖ ≤
            2 * L_g * ‖ι (e s)‖ ^ 2 + T₀ * (L_g ^ 2 * ‖ι (η s)‖ ^ 2) +
              T₀⁻¹ * ‖ι (e s)‖ ^ 2 := by
        have hy : 0 ≤ (T₀ * (L_g * ‖ι (η s)‖) - ‖ι (e s)‖) ^ 2 / T₀ :=
          div_nonneg (sq_nonneg _) hT₀.le
        have hsq_id :
            (T₀ * (L_g * ‖ι (η s)‖) - ‖ι (e s)‖) ^ 2 / T₀ =
              T₀ * (L_g ^ 2 * ‖ι (η s)‖ ^ 2) - 2 * (L_g * ‖ι (η s)‖) * ‖ι (e s)‖ +
                T₀⁻¹ * ‖ι (e s)‖ ^ 2 := by
          field_simp [hT₀.ne']; ring
        linarith
      have h_φ_ge : ‖ι (e s)‖ ^ 2 ≤ φ s := by
        have hν_nonneg : 0 ≤ 2 * ν * ∫ r in (0 : ℝ)..s, ‖e r‖ ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) hν)
            (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _)
        simp only [φ]; linarith
      have hK_le : (T₀⁻¹ + T₀⁻¹ + 2 * L_g) * ‖ι (e s)‖ ^ 2 ≤ K * φ s := by
        rw [show T₀⁻¹ + T₀⁻¹ + 2 * L_g = K by simp only [K, div_eq_mul_inv]; ring]
        exact mul_le_mul_of_nonneg_left h_φ_ge hK
      linarith
    have h_η'_t : IntervalIntegrable (fun s ↦ ‖ι (η' s)‖ ^ 2) MeasureTheory.volume 0 t :=
      (h_η'_sq_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h_η_t : IntervalIntegrable (fun s ↦ ‖ι (η s)‖ ^ 2) MeasureTheory.volume 0 t :=
      (h_η_sq_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h_η'_τ : IntervalIntegrable (fun s ↦ ‖ι (η' s)‖ ^ 2) MeasureTheory.volume 0 τ :=
      (h_η'_sq_cont.mono (Set.Icc_subset_Icc_right hτT₀)).intervalIntegrable_of_Icc hτ.1
    have h_η_τ : IntervalIntegrable (fun s ↦ ‖ι (η s)‖ ^ 2) MeasureTheory.volume 0 τ :=
      (h_η_sq_cont.mono (Set.Icc_subset_Icc_right hτT₀)).intervalIntegrable_of_Icc hτ.1
    have h_φ_int : IntervalIntegrable φ MeasureTheory.volume 0 τ :=
      (hφ_cont.mono (Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
    have h_int_mono := intervalIntegral.integral_mono_on hτ.1
      (h_d_int.add (h_e_int.const_mul (2 * ν)))
      (((h_η'_τ.add (h_η_τ.const_mul (L_g ^ 2))).const_mul T₀).add (h_φ_int.const_mul K)) h_pt
    have h_η'_mono : ∫ s in (0 : ℝ)..τ, ‖ι (η' s)‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, ‖ι (η' s)‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) h_η'_t
    have h_η_mono : ∫ s in (0 : ℝ)..τ, ‖ι (η s)‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, ‖ι (η s)‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) h_η_t
    have h_rhs_split :
        ∫ s in (0 : ℝ)..τ, (T₀ * (‖ι (η' s)‖ ^ 2 + L_g ^ 2 * ‖ι (η s)‖ ^ 2) + K * φ s) =
          T₀ * ((∫ s in (0 : ℝ)..τ, ‖ι (η' s)‖ ^ 2) +
              L_g ^ 2 * ∫ s in (0 : ℝ)..τ, ‖ι (η s)‖ ^ 2) +
            K * ∫ s in (0 : ℝ)..τ, φ s := by
      rw [intervalIntegral.integral_add ((h_η'_τ.add (h_η_τ.const_mul (L_g ^ 2))).const_mul T₀)
          (h_φ_int.const_mul K),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add h_η'_τ (h_η_τ.const_mul (L_g ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← h_φ_sub, h_rhs_split] at h_int_mono
    have h_bound_T :
        T₀ * ((∫ s in (0 : ℝ)..τ, ‖ι (η' s)‖ ^ 2) +
            L_g ^ 2 * ∫ s in (0 : ℝ)..τ, ‖ι (η s)‖ ^ 2) ≤
          T₀ * ((∫ s in (0 : ℝ)..t, ‖ι (η' s)‖ ^ 2) +
            L_g ^ 2 * ∫ s in (0 : ℝ)..t, ‖ι (η s)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add h_η'_mono (mul_le_mul_of_nonneg_left h_η_mono (sq_nonneg L_g))) hT₀.le
    simp only [c]
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK hφ_gronwall t ⟨ht.1, le_rfl⟩
  rw [sub_zero, mul_comm c] at hgron
  exact hgron

/-- Corollary of `pod_galerkin_gronwall_stability` accepting `HasDerivWithinAt` on `[0, T₀]`
directly instead of separate `ContinuousOn` and `HasDerivAt` hypotheses. -/
theorem pod_galerkin_gronwall_stability_of_hasDerivWithinAt {r : ℕ} (ι : V →L[ℝ] H)
    {ϕ : Fin r → V} (hϕ : Orthonormal ℝ ϕ) {Vh : Submodule ℝ V} (hsub : podSubspace ϕ ≤ Vh)
    {ν T₀ L_g : ℝ} (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hL_g : 0 ≤ L_g)
    {g : H → H} (hg : ∀ x y : H, ‖g x - g y‖ ≤ L_g * ‖x - y‖) (f : ℝ → H)
    {u_h u_h' u_r u_r' : ℝ → V}
    (hu_h'_cont : ContinuousOn u_h' (Set.Icc 0 T₀))
    (hu_r'_cont : ContinuousOn u_r' (Set.Icc 0 T₀))
    (hu_h_deriv : ∀ t ∈ Set.Icc 0 T₀, HasDerivWithinAt u_h (u_h' t) (Set.Icc 0 T₀) t)
    (hu_r_deriv : ∀ t ∈ Set.Icc 0 T₀, HasDerivWithinAt u_r (u_r' t) (Set.Icc 0 T₀) t)
    (hu_r_mem : ∀ t ∈ Set.Icc 0 T₀, u_r t ∈ podSubspace ϕ)
    (hu_h_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ v ∈ Vh,
      ⟪ι (u_h' t), ι v⟫_ℝ + ν * ⟪u_h t, v⟫_ℝ + ⟪g (ι (u_h t)), ι v⟫_ℝ = ⟪f t, ι v⟫_ℝ)
    (hu_r_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ w ∈ podSubspace ϕ,
      ⟪ι (u_r' t), ι w⟫_ℝ + ν * ⟪u_r t, w⟫_ℝ + ⟪g (ι (u_r t)), ι w⟫_ℝ = ⟪f t, ι w⟫_ℝ) :
    ∀ t ∈ Set.Icc 0 T₀,
      ‖ι (u_r t - podProject ϕ (u_h t))‖ ^ 2 +
        2 * ν * ∫ s in (0 : ℝ)..t, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ≤
        Real.exp ((2 / T₀ + 2 * L_g) * t) *
          (‖ι (u_r 0 - podProject ϕ (u_h 0))‖ ^ 2 +
            T₀ * ((∫ s in (0 : ℝ)..t, ‖ι (u_h' s - podProject ϕ (u_h' s))‖ ^ 2) +
              L_g ^ 2 * ∫ s in (0 : ℝ)..t, ‖ι (u_h s - podProject ϕ (u_h s))‖ ^ 2)) :=
  pod_galerkin_gronwall_stability ι hϕ hsub hν hT₀ hL_g hg f
    (fun t ht ↦ (hu_h_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hu_r_deriv t ht).continuousWithinAt)
    hu_h'_cont hu_r'_cont
    (fun t ht ↦ (hu_h_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ (hu_r_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    hu_r_mem hu_h_eq hu_r_eq

end ParabolicGronwall

/-! ### 2. Splitting bound and abstract error combinations -/

section SplittingAndCombination

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic triangle splitting bound `‖x - y‖ ^ 2 ≤ 2 * ‖x - p‖ ^ 2 + 2 * ‖y - p‖ ^ 2` in any
seminormed group. -/
theorem norm_sub_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E] (x y p : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x - p‖ ^ 2 + 2 * ‖y - p‖ ^ 2 := by
  have htri : ‖x - y‖ ≤ ‖x - p‖ + ‖y - p‖ := by
    calc ‖x - y‖ = ‖(x - p) - (y - p)‖ := by abel_nf
      _ ≤ ‖x - p‖ + ‖y - p‖ := norm_sub_le _ _
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x - p‖ + ‖y - p‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x - p‖ - ‖y - p‖)]

/-- Quadratic POD splitting bound pushed through a linear map `ι : V →ₗ[ℝ] H`, splitting
`‖ι (x - y)‖ ^ 2` into `2 * ‖ι (x - podProject ϕ y)‖ ^ 2 + 2 * ‖ι (y - podProject ϕ y)‖ ^ 2`. -/
theorem norm_map_sub_sq_le_two_mul_add_podProject {r : ℕ} (ι : V →ₗ[ℝ] H) (ϕ : Fin r → V)
    (x y : V) :
    ‖ι (x - y)‖ ^ 2 ≤
      2 * ‖ι (x - podProject ϕ y)‖ ^ 2 + 2 * ‖ι (y - podProject ϕ y)‖ ^ 2 := by
  rw [map_sub, map_sub, map_sub]
  exact norm_sub_sq_le_two_mul_add (ι x) (ι y) (ι (podProject ϕ y))

/-- Monotonicity of the integrated squared projection residual from `[0, t]` to `[0, T₀]` for
`t ∈ [0, T₀]`. -/
theorem integral_norm_map_sub_podProject_sq_mono {r : ℕ} (ι : V →L[ℝ] H) (ϕ : Fin r → V)
    {v : ℝ → V} {T₀ t : ℝ} (ht : t ∈ Set.Icc 0 T₀) (hv : ContinuousOn v (Set.Icc 0 T₀)) :
    ∫ s in (0 : ℝ)..t, ‖ι (v s - podProject ϕ (v s))‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..T₀, ‖ι (v s - podProject ϕ (v s))‖ ^ 2 := by
  have hcont : ContinuousOn (fun s ↦ ‖ι (v s - podProject ϕ (v s))‖ ^ 2) (Set.Icc 0 T₀) :=
    ((ι.continuous.comp_continuousOn
      (hv.sub ((continuous_podProject ϕ).comp_continuousOn hv))).norm).pow 2
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hcont.intervalIntegrable_of_Icc (ht.1.trans ht.2))

/-- Combined energy and pointwise POD-ROM error bound parameterized by abstract upper bounds
`B_deriv`, `B_state`, `B_point` on the time-derivative integral, state integral, and endpoint
projection residuals, combining Grönwall stability with quadratic POD splitting. -/
theorem pod_galerkin_error_le_of_bounds {r : ℕ} (ι : V →L[ℝ] H) {ϕ : Fin r → V}
    (hϕ : Orthonormal ℝ ϕ) {Vh : Submodule ℝ V} (hsub : podSubspace ϕ ≤ Vh)
    {ν T₀ L_g B_deriv B_state B_point : ℝ} (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hL_g : 0 ≤ L_g)
    {g : H → H} (hg : ∀ x y : H, ‖g x - g y‖ ≤ L_g * ‖x - y‖) (f : ℝ → H)
    {u_h u_h' u_r u_r' : ℝ → V}
    (hu_h_cont : ContinuousOn u_h (Set.Icc 0 T₀))
    (hu_r_cont : ContinuousOn u_r (Set.Icc 0 T₀))
    (hu_h'_cont : ContinuousOn u_h' (Set.Icc 0 T₀))
    (hu_r'_cont : ContinuousOn u_r' (Set.Icc 0 T₀))
    (hu_h_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_h (u_h' t) t)
    (hu_r_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_r (u_r' t) t)
    (hu_r_mem : ∀ t ∈ Set.Icc 0 T₀, u_r t ∈ podSubspace ϕ)
    (hu_h_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ v ∈ Vh,
      ⟪ι (u_h' t), ι v⟫_ℝ + ν * ⟪u_h t, v⟫_ℝ + ⟪g (ι (u_h t)), ι v⟫_ℝ = ⟪f t, ι v⟫_ℝ)
    (hu_r_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ w ∈ podSubspace ϕ,
      ⟪ι (u_r' t), ι w⟫_ℝ + ν * ⟪u_r t, w⟫_ℝ + ⟪g (ι (u_r t)), ι w⟫_ℝ = ⟪f t, ι w⟫_ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀)
    (hB_deriv : ∫ s in (0 : ℝ)..t, ‖ι (u_h' s - podProject ϕ (u_h' s))‖ ^ 2 ≤ B_deriv)
    (hB_state : ∫ s in (0 : ℝ)..t, ‖ι (u_h s - podProject ϕ (u_h s))‖ ^ 2 ≤ B_state)
    (hB_point : ‖ι (u_h t - podProject ϕ (u_h t))‖ ^ 2 ≤ B_point) :
    ‖ι (u_r t - u_h t)‖ ^ 2 + 4 * ν * ∫ s in (0 : ℝ)..t, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ≤
      2 * Real.exp ((2 / T₀ + 2 * L_g) * t) *
        (‖ι (u_r 0 - podProject ϕ (u_h 0))‖ ^ 2 + T₀ * (B_deriv + L_g ^ 2 * B_state)) +
        2 * B_point := by
  have hgr := pod_galerkin_gronwall_stability ι hϕ hsub hν hT₀ hL_g hg f hu_h_cont hu_r_cont
    hu_h'_cont hu_r'_cont hu_h_deriv hu_r_deriv hu_r_mem hu_h_eq hu_r_eq t ht
  have hsplit := norm_map_sub_sq_le_two_mul_add_podProject ι.toLinearMap ϕ (u_r t) (u_h t)
  have h_rhs :
      Real.exp ((2 / T₀ + 2 * L_g) * t) *
          (‖ι (u_r 0 - podProject ϕ (u_h 0))‖ ^ 2 +
            T₀ * ((∫ s in (0 : ℝ)..t, ‖ι (u_h' s - podProject ϕ (u_h' s))‖ ^ 2) +
              L_g ^ 2 * ∫ s in (0 : ℝ)..t, ‖ι (u_h s - podProject ϕ (u_h s))‖ ^ 2)) ≤
        Real.exp ((2 / T₀ + 2 * L_g) * t) *
          (‖ι (u_r 0 - podProject ϕ (u_h 0))‖ ^ 2 + T₀ * (B_deriv + L_g ^ 2 * B_state)) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hB_deriv (mul_le_mul_of_nonneg_left hB_state (sq_nonneg L_g))) hT₀.le))
      (Real.exp_pos _).le
  have hgr2 :
      2 * ‖ι (u_r t - podProject ϕ (u_h t))‖ ^ 2 +
          4 * ν * ∫ s in (0 : ℝ)..t, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ≤
        2 * Real.exp ((2 / T₀ + 2 * L_g) * t) *
          (‖ι (u_r 0 - podProject ϕ (u_h 0))‖ ^ 2 + T₀ * (B_deriv + L_g ^ 2 * B_state)) := by
    linarith [hgr, h_rhs]
  dsimp only [ContinuousLinearMap.coe_coe] at hsplit
  linarith [hsplit, hB_point, hgr2]

/-- Pointwise POD-ROM error bound obtained from `pod_galerkin_error_le_of_bounds` by dropping the
nonnegative `H¹`-energy integral term. -/
theorem pod_galerkin_pointwise_error_le_of_bounds {r : ℕ} (ι : V →L[ℝ] H) {ϕ : Fin r → V}
    (hϕ : Orthonormal ℝ ϕ) {Vh : Submodule ℝ V} (hsub : podSubspace ϕ ≤ Vh)
    {ν T₀ L_g B_deriv B_state B_point : ℝ} (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hL_g : 0 ≤ L_g)
    {g : H → H} (hg : ∀ x y : H, ‖g x - g y‖ ≤ L_g * ‖x - y‖) (f : ℝ → H)
    {u_h u_h' u_r u_r' : ℝ → V}
    (hu_h_cont : ContinuousOn u_h (Set.Icc 0 T₀))
    (hu_r_cont : ContinuousOn u_r (Set.Icc 0 T₀))
    (hu_h'_cont : ContinuousOn u_h' (Set.Icc 0 T₀))
    (hu_r'_cont : ContinuousOn u_r' (Set.Icc 0 T₀))
    (hu_h_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_h (u_h' t) t)
    (hu_r_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_r (u_r' t) t)
    (hu_r_mem : ∀ t ∈ Set.Icc 0 T₀, u_r t ∈ podSubspace ϕ)
    (hu_h_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ v ∈ Vh,
      ⟪ι (u_h' t), ι v⟫_ℝ + ν * ⟪u_h t, v⟫_ℝ + ⟪g (ι (u_h t)), ι v⟫_ℝ = ⟪f t, ι v⟫_ℝ)
    (hu_r_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ w ∈ podSubspace ϕ,
      ⟪ι (u_r' t), ι w⟫_ℝ + ν * ⟪u_r t, w⟫_ℝ + ⟪g (ι (u_r t)), ι w⟫_ℝ = ⟪f t, ι w⟫_ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀)
    (hB_deriv : ∫ s in (0 : ℝ)..t, ‖ι (u_h' s - podProject ϕ (u_h' s))‖ ^ 2 ≤ B_deriv)
    (hB_state : ∫ s in (0 : ℝ)..t, ‖ι (u_h s - podProject ϕ (u_h s))‖ ^ 2 ≤ B_state)
    (hB_point : ‖ι (u_h t - podProject ϕ (u_h t))‖ ^ 2 ≤ B_point) :
    ‖ι (u_r t - u_h t)‖ ^ 2 ≤
      2 * Real.exp ((2 / T₀ + 2 * L_g) * t) *
        (‖ι (u_r 0 - podProject ϕ (u_h 0))‖ ^ 2 + T₀ * (B_deriv + L_g ^ 2 * B_state)) +
        2 * B_point := by
  have herr := pod_galerkin_error_le_of_bounds ι hϕ hsub hν hT₀ hL_g hg f hu_h_cont hu_r_cont
    hu_h'_cont hu_r'_cont hu_h_deriv hu_r_deriv hu_r_mem hu_h_eq hu_r_eq ht
    hB_deriv hB_state hB_point
  have h_int_nonneg : 0 ≤ 4 * ν * ∫ s in (0 : ℝ)..t, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hν)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  linarith

/-- Pointwise POD-ROM error bound when the initial POD state is the projected full-order initial
datum `u_r 0 = podProject ϕ (u_h 0)`. -/
theorem pod_galerkin_pointwise_error_le_of_bounds_init {r : ℕ} (ι : V →L[ℝ] H) {ϕ : Fin r → V}
    (hϕ : Orthonormal ℝ ϕ) {Vh : Submodule ℝ V} (hsub : podSubspace ϕ ≤ Vh)
    {ν T₀ L_g B_deriv B_state B_point : ℝ} (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hL_g : 0 ≤ L_g)
    {g : H → H} (hg : ∀ x y : H, ‖g x - g y‖ ≤ L_g * ‖x - y‖) (f : ℝ → H)
    {u_h u_h' u_r u_r' : ℝ → V}
    (hu_h_cont : ContinuousOn u_h (Set.Icc 0 T₀))
    (hu_r_cont : ContinuousOn u_r (Set.Icc 0 T₀))
    (hu_h'_cont : ContinuousOn u_h' (Set.Icc 0 T₀))
    (hu_r'_cont : ContinuousOn u_r' (Set.Icc 0 T₀))
    (hu_h_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_h (u_h' t) t)
    (hu_r_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt u_r (u_r' t) t)
    (hu_r_mem : ∀ t ∈ Set.Icc 0 T₀, u_r t ∈ podSubspace ϕ)
    (hu_r_init : u_r 0 = podProject ϕ (u_h 0))
    (hu_h_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ v ∈ Vh,
      ⟪ι (u_h' t), ι v⟫_ℝ + ν * ⟪u_h t, v⟫_ℝ + ⟪g (ι (u_h t)), ι v⟫_ℝ = ⟪f t, ι v⟫_ℝ)
    (hu_r_eq : ∀ t ∈ Set.Icc 0 T₀, ∀ w ∈ podSubspace ϕ,
      ⟪ι (u_r' t), ι w⟫_ℝ + ν * ⟪u_r t, w⟫_ℝ + ⟪g (ι (u_r t)), ι w⟫_ℝ = ⟪f t, ι w⟫_ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₀)
    (hB_deriv : ∫ s in (0 : ℝ)..t, ‖ι (u_h' s - podProject ϕ (u_h' s))‖ ^ 2 ≤ B_deriv)
    (hB_state : ∫ s in (0 : ℝ)..t, ‖ι (u_h s - podProject ϕ (u_h s))‖ ^ 2 ≤ B_state)
    (hB_point : ‖ι (u_h t - podProject ϕ (u_h t))‖ ^ 2 ≤ B_point) :
    ‖ι (u_r t - u_h t)‖ ^ 2 ≤
      2 * Real.exp ((2 / T₀ + 2 * L_g) * t) * T₀ * (B_deriv + L_g ^ 2 * B_state) +
        2 * B_point := by
  have h := pod_galerkin_pointwise_error_le_of_bounds ι hϕ hsub hν hT₀ hL_g hg f hu_h_cont
    hu_r_cont hu_h'_cont hu_r'_cont hu_h_deriv hu_r_deriv hu_r_mem hu_h_eq hu_r_eq ht
    hB_deriv hB_state hB_point
  rw [hu_r_init, sub_self, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    ← mul_assoc] at h
  exact h

end SplittingAndCombination

/-! ### 3. Domain-authentic non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the 2D and 3D grid projection bounds
(`norm_sq_map_sub_podProject_grid_le_two_param` and
`norm_sq_map_sub_podProject_grid_le_three_param`) with `ι = 2 • id`, `C_p = 2`, strictly positive
projection residuals, and explicit evaluation of the geometric constants. -/
theorem exists_grid_projection_witness_euclideanSpace_fin_two :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (ϕ : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (z2 : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (z3 : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ ϕ ∧
      (∀ v, ‖ι v‖ ≤ 2 * ‖v‖) ∧
      0 < ‖ι (z2 1 1 - podProject ϕ (z2 1 1))‖ ^ 2 ∧
      ‖ι (z2 1 1 - podProject ϕ (z2 1 1))‖ ^ 2 ≤
        2 ^ 2 * (3 * max 1 (max (2 * (1 : ℝ) ^ 2) (4 * (1 : ℝ) ^ 2 * ((1 : ℝ) * 1) ^ 2)) * 5) ∧
      0 < ‖ι (z3 1 1 1 - podProject ϕ (z3 1 1 1))‖ ^ 2 ∧
      ‖ι (z3 1 1 1 - podProject ϕ (z3 1 1 1))‖ ^ 2 ≤
        2 ^ 2 * (4 * max 1 (max (2 * (1 : ℝ) ^ 2) (max (4 * (1 : ℝ) ^ 2 * ((1 : ℝ) * 1) ^ 2)
          (8 * (1 : ℝ) ^ 2 * ((1 : ℝ) * 1) ^ 2 * ((1 : ℝ) * 1) ^ 2))) * 18) := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ _
  let ϕ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  have hϕ : Orthonormal ℝ ϕ := ⟨fun _ ↦ he.1 0, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
  have hι : ∀ v, ‖ι v‖ ≤ 2 * ‖v‖ := fun v ↦ by
    simp only [ι, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_ofNat, le_rfl]
  let z2 : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun s l ↦ (s : ℝ) • e 0 + (1 + (l : ℝ)) • e 1
  let z3 : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun s l k ↦ (s : ℝ) • e 0 + (1 + (l : ℝ) + (k : ℝ)) • e 1
  have h01 : ⟪e 1, e 0⟫_ℝ = 0 := he.2 (by decide : (1 : Fin 2) ≠ 0)
  have hproj2 : ∀ s l, z2 s l - podProject ϕ (z2 s l) = (1 + (l : ℝ)) • e 1 := fun s l ↦ by
    simp only [z2, podProject_def, Fin.sum_univ_one, ϕ, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he.1 0, one_pow, mul_one, h01, mul_zero, add_zero]
    abel
  have hproj3 : ∀ s l k, z3 s l k - podProject ϕ (z3 s l k) = (1 + (l : ℝ) + (k : ℝ)) • e 1 :=
    fun s l k ↦ by
      simp only [z3, podProject_def, Fin.sum_univ_one, ϕ, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he.1 0, one_pow, mul_one, h01, mul_zero, add_zero]
      abel
  have hpos2 : 0 < ‖ι (z2 1 1 - podProject ϕ (z2 1 1))‖ ^ 2 := by
    rw [hproj2 1 1]
    simp only [ι, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_ofNat, he.1 1, mul_one]
    norm_num
  have hpos3 : 0 < ‖ι (z3 1 1 1 - podProject ϕ (z3 1 1 1))‖ ^ 2 := by
    rw [hproj3 1 1 1]
    simp only [ι, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_ofNat, he.1 1, mul_one]
    norm_num
  have hIcc01 : Finset.Icc (0 : ℕ) 1 = {0, 1} := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have htail2 :
      ∑ l' ∈ Finset.Icc 0 1, ‖z2 0 l' - podProject ϕ (z2 0 l')‖ ^ 2 +
        ((1 : ℕ) + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 1,
          ‖gridTimeDiff (fun _ ↦ 1) z2 s 0 -
            podProject ϕ (gridTimeDiff (fun _ ↦ 1) z2 s 0)‖ ^ 2 +
        (((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 1 : ℝ))⁻¹ *
          ∑ s ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc 1 1,
            ‖gridParamDiff 1 (gridTimeDiff (fun _ ↦ 1) z2 s) n -
              podProject ϕ (gridParamDiff 1 (gridTimeDiff (fun _ ↦ 1) z2 s) n)‖ ^ 2 ≤ 5 := by
    have hsum0 : ∑ l' ∈ Finset.Icc 0 1, ‖z2 0 l' - podProject ϕ (z2 0 l')‖ ^ 2 = 5 := by
      rw [hIcc01, Finset.sum_pair Nat.zero_ne_one, hproj2 0 0, hproj2 0 1]
      simp only [Nat.cast_zero, add_zero, one_smul, he.1 1, one_pow, Nat.cast_one, norm_smul,
        mul_one]
      norm_num
    have hdiff_s : ∀ b, gridTimeDiff (fun _ ↦ 1) z2 1 b -
        podProject ϕ (gridTimeDiff (fun _ ↦ 1) z2 1 b) = 0 := fun b ↦ by
      rw [sub_podProject_gridTimeDiff, gridTimeDiff_def, hproj2 1 b, hproj2 0 b, sub_self,
        smul_zero]
    have hdiff2 : gridParamDiff 1 (gridTimeDiff (fun _ ↦ 1) z2 1) 1 -
        podProject ϕ (gridParamDiff 1 (gridTimeDiff (fun _ ↦ 1) z2 1) 1) = 0 := by
      rw [sub_podProject_gridParamDiff]
      simp only [gridParamDiff_def, hdiff_s 1, hdiff_s 0, sub_self, smul_zero]
    rw [hsum0]
    simp only [Finset.Icc_self, Finset.sum_singleton, hdiff_s 0, hdiff2, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, le_rfl]
  have hbd2 := norm_sq_map_sub_podProject_grid_le_two_param (M := 1) (L := 1) (j := 1) (l := 1)
    (T_max := 1) (Δα := 1) (C_p := 2) (tail := 5) (Δt := fun _ ↦ 1)
    le_rfl le_rfl one_pos (by norm_num) one_pos le_rfl le_rfl ι hι ϕ z2 htail2
  rw [Nat.cast_one] at hbd2
  have htail3 :
      ∑ l' ∈ Finset.Icc 0 1, ∑ k' ∈ Finset.Icc 0 1, ‖z3 0 l' k' - podProject ϕ (z3 0 l' k')‖ ^ 2 +
      ((1 : ℕ) + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 1, ∑ k' ∈ Finset.Icc 0 1,
        ‖gridTimeDiff3 1 z3 s 0 k' - podProject ϕ (gridTimeDiff3 1 z3 s 0 k')‖ ^ 2 +
      (((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 1 : ℝ))⁻¹ * ∑ s ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc 1 1,
        ‖gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 s a 0) n -
          podProject ϕ (gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 s a 0) n)‖ ^ 2 +
      (((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 1 : ℝ))⁻¹ *
        ∑ s ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc 1 1, ∑ r' ∈ Finset.Icc 1 1,
          ‖gridParamDiff 1 (fun b ↦ gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 s a b) n) r' -
            podProject ϕ
              (gridParamDiff 1
                (fun b ↦ gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 s a b) n) r')‖ ^ 2 ≤ 18 := by
    have hsum0 : ∑ l' ∈ Finset.Icc 0 1, ∑ k' ∈ Finset.Icc 0 1,
        ‖z3 0 l' k' - podProject ϕ (z3 0 l' k')‖ ^ 2 = 18 := by
      simp only [hIcc01, Finset.sum_pair Nat.zero_ne_one, hproj3, Nat.cast_zero, Nat.cast_one,
        add_zero, norm_smul, he.1 1, mul_one]
      norm_num
    have hdiff_all : ∀ a b, gridTimeDiff3 1 z3 1 a b -
        podProject ϕ (gridTimeDiff3 1 z3 1 a b) = 0 := fun a b ↦ by
      rw [sub_podProject_gridTimeDiff3, gridTimeDiff3_def, hproj3 1 a b, hproj3 0 a b,
        sub_self, smul_zero]
    have hdiff2 : ∀ b, gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 1 a b) 1 -
        podProject ϕ (gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 1 a b) 1) = 0 := fun b ↦ by
      rw [sub_podProject_gridParamDiff]
      simp only [gridParamDiff_def, hdiff_all, sub_self, smul_zero]
    have hdiff3 :
        gridParamDiff 1 (fun b ↦ gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 1 a b) 1) 1 -
          podProject ϕ
            (gridParamDiff 1 (fun b ↦ gridParamDiff 1 (fun a ↦ gridTimeDiff3 1 z3 1 a b) 1) 1) =
          0 := by
      rw [sub_podProject_gridParamDiff, gridParamDiff_def, hdiff2 1, hdiff2 0, sub_self, smul_zero]
    rw [hsum0]
    simp only [Finset.Icc_self, Finset.sum_singleton, hIcc01, Finset.sum_pair Nat.zero_ne_one,
      hdiff_all 0 0, hdiff_all 0 1, hdiff2 0, hdiff3, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_zero, le_rfl]
  have hbd3 := norm_sq_map_sub_podProject_grid_le_three_param (M := 1) (L := 1) (S := 1)
    (j := 1) (l := 1) (k := 1) (T_max := 1) (Δt := 1) (Δα := 1) (Δβ := 1) (C_p := 2) (tail := 18)
    le_rfl le_rfl le_rfl one_pos (by norm_num) one_pos one_pos le_rfl le_rfl le_rfl ι hι ϕ z3 htail3
  rw [Nat.cast_one] at hbd3
  exact ⟨ι, ϕ, z2, z3, hϕ, hι, hpos2, hbd2, hpos3, hbd3⟩

/-- Non-vacuity witness for `pod_galerkin_gronwall_stability` on `EuclideanSpace ℝ (Fin 2)` with
nonzero `u_h`, nonzero `u_r`, nonzero initial projected error, and nonzero projection residuals
where both sides of the Grönwall energy estimate are strictly positive. -/
theorem exists_pod_galerkin_gronwall_witness_euclideanSpace_fin_two :
    ∃ (ϕ : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f u_h u_h' u_r u_r' : ℝ → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ ϕ ∧ podSubspace ϕ ≤ Vh ∧
      (∀ x y, ‖g x - g y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u_h (u_h' t) t ∧ HasDerivAt u_r (u_r' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Vh,
        ⟪u_h' t, v⟫_ℝ + 1 * ⟪u_h t, v⟫_ℝ + ⟪g (u_h t), v⟫_ℝ = ⟪f t, v⟫_ℝ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ podSubspace ϕ,
        ⟪u_r' t, w⟫_ℝ + 1 * ⟪u_r t, w⟫_ℝ + ⟪g (u_r t), w⟫_ℝ = ⟪f t, w⟫_ℝ) ∧
      0 < ‖u_r 1 - podProject ϕ (u_h 1)‖ ^ 2 +
        2 * 1 * ∫ s in (0 : ℝ)..1, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ∧
      ‖u_r 1 - podProject ϕ (u_h 1)‖ ^ 2 +
        2 * 1 * ∫ s in (0 : ℝ)..1, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ≤
        Real.exp ((2 / 1 + 2 * 1) * 1) *
          (‖u_r 0 - podProject ϕ (u_h 0)‖ ^ 2 +
            1 * ((∫ s in (0 : ℝ)..1, ‖u_h' s - podProject ϕ (u_h' s)‖ ^ 2) +
              1 ^ 2 * ∫ s in (0 : ℝ)..1, ‖u_h s - podProject ϕ (u_h s)‖ ^ 2)) := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  let ϕ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  have hϕ : Orthonormal ℝ ϕ := ⟨fun _ ↦ he.1 0, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
  let Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  have hsub : podSubspace ϕ ≤ Vh := le_top
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hg : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖g x - g y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by simp [g]
  let u_h : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t + 1) • e 0 + t • e 1
  let u_h' : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0 + e 1
  let u_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t + 1 - Real.exp (-2 * t)) • e 0
  let u_r' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 + 2 * Real.exp (-2 * t)) • e 0
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u_h' t + 1 • u_h t + g (u_h t)
  have hu_h_d : ∀ t : ℝ, HasDerivAt u_h (u_h' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1) • e 0) ((1 : ℝ) • e 0) t :=
      ((hasDerivAt_id t).add_const 1).smul_const (e 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • e 1) ((1 : ℝ) • e 1) t :=
      (hasDerivAt_id t).smul_const (e 1)
    have h12 : HasDerivAt (fun s : ℝ ↦ (s + 1) • e 0 + s • e 1)
        ((1 : ℝ) • e 0 + (1 : ℝ) • e 1) t := h1.add h2
    simpa only [u_h, u_h', one_smul] using h12
  have hu_r_d : ∀ t : ℝ, HasDerivAt u_r (u_r' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
      hlin.exp
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hc : HasDerivAt (fun s : ℝ ↦ s + 1 - Real.exp (-2 * s))
        (1 + 2 * Real.exp (-2 * t)) t :=
      (h1.sub hexp).congr_deriv (by ring)
    exact hc.smul_const (e 0)
  have hu_h'_c : ContinuousOn u_h' (Set.Icc 0 1) := continuousOn_const
  have hu_r'_c : ContinuousOn u_r' (Set.Icc 0 1) :=
    ((continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).smul
      continuous_const).continuousOn
  have hu_h_c : ContinuousOn u_h (Set.Icc 0 1) :=
    fun t _ ↦ (hu_h_d t).continuousAt.continuousWithinAt
  have hu_r_c : ContinuousOn u_r (Set.Icc 0 1) :=
    fun t _ ↦ (hu_r_d t).continuousAt.continuousWithinAt
  have hu_r_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, u_r t ∈ podSubspace ϕ := fun t _ ↦ by
    rw [podSubspace_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hu_h_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Vh,
      ⟪u_h' t, v⟫_ℝ + 1 * ⟪u_h t, v⟫_ℝ + ⟪g (u_h t), v⟫_ℝ = ⟪f t, v⟫_ℝ := fun t _ v _ ↦ by
    simp only [f, g, id_eq, one_smul, one_mul, inner_add_left, add_assoc]
  have hu_r_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ podSubspace ϕ,
      ⟪u_r' t, w⟫_ℝ + 1 * ⟪u_r t, w⟫_ℝ + ⟪g (u_r t), w⟫_ℝ = ⟪f t, w⟫_ℝ := by
    intro t _ w hw
    rw [podSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    have h01 : ⟪e 1, e 0⟫_ℝ = 0 := he.2 (by decide : (1 : Fin 2) ≠ 0)
    have h00 : ⟪e 0, e 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he.1 0, one_pow]
    simp only [Fin.sum_univ_one, ϕ, g, id_eq, f, u_r, u_r', u_h, u_h', one_smul, one_mul,
      inner_add_left, real_inner_smul_left, real_inner_smul_right, h01, h00]
    ring
  have hgr := pod_galerkin_gronwall_stability (ContinuousLinearMap.id ℝ _) hϕ hsub zero_le_one
    one_pos zero_le_one hg f hu_h_c hu_r_c hu_h'_c hu_r'_c (fun t _ ↦ hu_h_d t)
    (fun t _ ↦ hu_r_d t) hu_r_mem hu_h_eq hu_r_eq 1 ⟨zero_le_one, le_rfl⟩
  dsimp only [ContinuousLinearMap.id_apply] at hgr
  have he1_proj : u_r 1 - podProject ϕ (u_h 1) = (-Real.exp (-2)) • e 0 := by
    have h01 : ⟪e 1, e 0⟫_ℝ = 0 := he.2 (by decide : (1 : Fin 2) ≠ 0)
    simp only [u_r, u_h, podProject_def, Fin.sum_univ_one, ϕ, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he.1 0, one_pow, mul_one, h01, add_zero, one_smul]
    rw [← sub_smul]; congr 1; ring
  have hpos : 0 < ‖u_r 1 - podProject ϕ (u_h 1)‖ ^ 2 +
      2 * 1 * ∫ s in (0 : ℝ)..1, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 := by
    have h1 : 0 < ‖u_r 1 - podProject ϕ (u_h 1)‖ ^ 2 := by
      rw [he1_proj, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), he.1 0,
        mul_one]
      exact pow_pos (Real.exp_pos _) 2
    have h2 : 0 ≤ 2 * 1 * ∫ s in (0 : ℝ)..1, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    linarith
  exact ⟨ϕ, Vh, g, f, u_h, u_h', u_r, u_r', hϕ, hsub, hg,
    fun t _ ↦ ⟨hu_h_d t, hu_r_d t⟩, hu_h_eq, hu_r_eq, hpos, hgr⟩

/-- Sharpness / negative witness on `EuclideanSpace ℝ (Fin 2)` showing that dropping the subspace
inclusion `podSubspace ϕ ≤ Vh` breaks `pod_galerkin_gronwall_stability`: every other hypothesis
holds with `u_h = 0`, `ϕ = ![e₀]`, `Vh = span {e₁}`, `u_r t = t • e₀`, `f t = (1 + t) • e₀`,
yet the Grönwall right-hand side vanishes while the left-hand side at `t = 1` is at least `1`. -/
theorem pod_galerkin_subspace_sharpness_euclideanSpace_fin_two :
    ∃ (ϕ : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f u_h u_h' u_r u_r' : ℝ → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ ϕ ∧ ¬ podSubspace ϕ ≤ Vh ∧
      (∀ x y, ‖g x - g y‖ ≤ 0 * ‖x - y‖) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Vh,
        ⟪u_h' t, v⟫_ℝ + 1 * ⟪u_h t, v⟫_ℝ + ⟪g (u_h t), v⟫_ℝ = ⟪f t, v⟫_ℝ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ podSubspace ϕ,
        ⟪u_r' t, w⟫_ℝ + 1 * ⟪u_r t, w⟫_ℝ + ⟪g (u_r t), w⟫_ℝ = ⟪f t, w⟫_ℝ) ∧
      ¬ (‖u_r 1 - podProject ϕ (u_h 1)‖ ^ 2 +
          2 * 1 * ∫ s in (0 : ℝ)..1, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ≤
        Real.exp ((2 / 1 + 2 * 0) * 1) *
          (‖u_r 0 - podProject ϕ (u_h 0)‖ ^ 2 +
            1 * ((∫ s in (0 : ℝ)..1, ‖u_h' s - podProject ϕ (u_h' s)‖ ^ 2) +
              0 ^ 2 * ∫ s in (0 : ℝ)..1, ‖u_h s - podProject ϕ (u_h s)‖ ^ 2))) := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  let ϕ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  have hϕ : Orthonormal ℝ ϕ := ⟨fun _ ↦ he.1 0, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
  let Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e 1}
  have hnot_sub : ¬ podSubspace ϕ ≤ Vh := by
    intro hle
    have hmem : e 0 ∈ Vh := hle (by rw [podSubspace_def]; exact Submodule.subset_span ⟨0, rfl⟩)
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    simp [e] at h0
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  have hg : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖g x - g y‖ ≤ 0 * ‖x - y‖ := fun x y ↦ by simp [g]
  let u_h : ℝ → EuclideanSpace ℝ (Fin 2) := 0
  let u_h' : ℝ → EuclideanSpace ℝ (Fin 2) := 0
  let u_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e 0
  let u_r' : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 + t) • e 0
  have hu_h_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Vh,
      ⟪u_h' t, v⟫_ℝ + 1 * ⟪u_h t, v⟫_ℝ + ⟪g (u_h t), v⟫_ℝ = ⟪f t, v⟫_ℝ := by
    intro t _ v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have h01 : ⟪e 0, e 1⟫_ℝ = 0 := he.2 (by decide : (0 : Fin 2) ≠ 1)
    simp [u_h, u_h', g, f, real_inner_smul_left, real_inner_smul_right, h01]
  have hu_r_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ podSubspace ϕ,
      ⟪u_r' t, w⟫_ℝ + 1 * ⟪u_r t, w⟫_ℝ + ⟪g (u_r t), w⟫_ℝ = ⟪f t, w⟫_ℝ := by
    intro t _ w hw
    rw [podSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    simp only [Fin.sum_univ_one, ϕ, u_r, u_r', g, Pi.zero_apply, f, one_mul, inner_zero_left,
      add_zero, real_inner_smul_left, real_inner_smul_right]
    ring
  have hfail : ¬ (‖u_r 1 - podProject ϕ (u_h 1)‖ ^ 2 +
      2 * 1 * ∫ s in (0 : ℝ)..1, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 ≤
    Real.exp ((2 / 1 + 2 * 0) * 1) *
      (‖u_r 0 - podProject ϕ (u_h 0)‖ ^ 2 +
        1 * ((∫ s in (0 : ℝ)..1, ‖u_h' s - podProject ϕ (u_h' s)‖ ^ 2) +
          0 ^ 2 * ∫ s in (0 : ℝ)..1, ‖u_h s - podProject ϕ (u_h s)‖ ^ 2))) := by
    intro hle
    have hrhs :
        Real.exp ((2 / 1 + 2 * 0) * 1) *
          (‖u_r 0 - podProject ϕ (u_h 0)‖ ^ 2 +
            1 * ((∫ s in (0 : ℝ)..1, ‖u_h' s - podProject ϕ (u_h' s)‖ ^ 2) +
              0 ^ 2 * ∫ s in (0 : ℝ)..1, ‖u_h s - podProject ϕ (u_h s)‖ ^ 2)) = 0 := by
      simp [u_r, u_h, u_h']
    have h1 : ‖u_r 1 - podProject ϕ (u_h 1)‖ ^ 2 = 1 := by simp [u_r, u_h, he.1 0]
    have h2 : 0 ≤ 2 * 1 * ∫ s in (0 : ℝ)..1, ‖u_r s - podProject ϕ (u_h s)‖ ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    linarith
  exact ⟨ϕ, Vh, g, f, u_h, u_h', u_r, u_r', hϕ, hnot_sub, hg, hu_h_eq, hu_r_eq, hfail⟩

end Witnesses

end PaperLib.ReducedOrder
