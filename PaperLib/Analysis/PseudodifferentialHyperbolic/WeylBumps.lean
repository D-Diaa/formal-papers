module

public import PaperLib.Analysis.Pseudodifferential.WeylIdentities
public import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylProduct
public import TauCeti.Analysis.Calculus.Hadamard

/-!
# Weyl Sandwich Localization and Fourier Decay of Rescaled Bumps

This module provides analytic tools, Fourier decay estimates for rescaled bumps, and integral
representations for Weyl sandwiches used in phase-space localization:

1. **Local differentiation under Bochner integrals**: `iteratedFDeriv_integral_ball` and
   `contDiffOn_integral_ball` differentiate parametric Bochner integrals on open balls under
   local dominating bounds, accompanied by `continuous_iteratedFDeriv_param`.
2. **Compactly supported bumps and rescaled Fourier moments**: `compactSupportToSchwartz`,
   `exists_fourier_deriv_decay_of_support_subset`,
   `exists_integral_fourier_moment_of_support_subset`, `schwartzRescaleBump`,
   `fourier_schwartzRescaleBump`, and exact Fourier moment scaling
   (`integral_norm_pow_mul_fourier_schwartzRescaleBump`).
3. **Scale-`ρ₀` Taylor growth and 1D order-2 Taylor formula**:
   `norm_iteratedFDeriv_le_of_base_and_top` and `taylor_order_two_Icc`.
4. **Weyl sandwich integral representations and moment bounds**:
   `weylSandwich_sub_mul_sq_eq_integral` (order-2 Fourier Taylor remainder with antisymmetry
   cancellation), `weylSandwich_schwartzRescaleBump_eq_pos` (position-space rescaled
   change-of-variables formula), and auxiliary scaling and domination lemmas
   (`integral_monom_fourier_rescale_le`, `integral_sum_pow_monom_fourier_rescale_le`,
   `norm_iteratedFDeriv_apply_const_le_normed`, `sum_choose_taylor_bracket_le`).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace TauCeti.Symbol

/-! ### Section 1: Local Differentiation Under Dominated Bochner Integrals -/

section LocalIntegralDerivs

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {u : α → E → F}

theorem hasFDerivAt_integral_iteratedFDeriv_ball {m : ℕ} {z₀ : E} {R : ℝ}
    (hu : ∀ᵐ s ∂μ, ContDiff ℝ (m + 1) (u s))
    (hmeas₀ : ∀ x ∈ ball z₀ R, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ m (u s) x) μ)
    (hmeas : ∀ x ∈ ball z₀ R, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ (m + 1) (u s) x) μ)
    {bound₀ bound : α → ℝ} (hb₀ : Integrable bound₀ μ) (hb : Integrable bound μ)
    (hub₀ : ∀ᵐ s ∂μ, ∀ x ∈ ball z₀ R, ‖iteratedFDeriv ℝ m (u s) x‖ ≤ bound₀ s)
    (hub : ∀ᵐ s ∂μ, ∀ x ∈ ball z₀ R, ‖iteratedFDeriv ℝ (m + 1) (u s) x‖ ≤ bound s)
    {x : E} (hx : x ∈ ball z₀ R) :
    HasFDerivAt (fun y ↦ ∫ s, iteratedFDeriv ℝ m (u s) y ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
        (∫ s, iteratedFDeriv ℝ (m + 1) (u s) x ∂μ)) x := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
  have hcomm : e (∫ s, iteratedFDeriv ℝ (m + 1) (u s) x ∂μ) =
      ∫ s, e (iteratedFDeriv ℝ (m + 1) (u s) x) ∂μ :=
    (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
      e.toLinearIsometry fun s ↦ iteratedFDeriv ℝ (m + 1) (u s) x).symm
  rw [hcomm]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z₀ R)
    (F' := fun y s ↦ e (iteratedFDeriv ℝ (m + 1) (u s) y)) (isOpen_ball.mem_nhds hx)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hmeas₀)
    (hb₀.mono' (hmeas₀ x hx) (hub₀.mono fun s hs ↦ hs x hx))
    (e.continuous.comp_aestronglyMeasurable (hmeas x hx)) ?_ hb ?_
  · filter_upwards [hub] with s hs y hy
    rw [LinearIsometryEquiv.norm_map]
    exact hs y hy
  · filter_upwards [hu] with s hs y _
    exact (hs.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m) y).hasFDerivAt

theorem iteratedFDeriv_integral_ball {N : ℕ} {z₀ : E} {R : ℝ}
    (hu : ∀ᵐ s ∂μ, ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ x ∈ ball z₀ R, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) μ)
    {bound : ℕ → α → ℝ} (hb : ∀ k ≤ N, Integrable (bound k) μ)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ, ∀ x ∈ ball z₀ R, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound k s)
    {k : ℕ} (hk : k ≤ N) {x : E} (hx : x ∈ ball z₀ R) :
    iteratedFDeriv ℝ k (fun y ↦ ∫ s, u s y ∂μ) x =
      ∫ s, iteratedFDeriv ℝ k (u s) x ∂μ := by
  induction k generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.integral_comp_comm _).symm
  | succ k ih =>
    have hu' : ∀ᵐ s ∂μ, ContDiff ℝ (k + 1) (u s) :=
      hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk)
    have heq : iteratedFDeriv ℝ k (fun y ↦ ∫ s, u s y ∂μ) =ᶠ[𝓝 x]
        fun y ↦ ∫ s, iteratedFDeriv ℝ k (u s) y ∂μ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ ih (by omega) hy
    have hfd := (hasFDerivAt_integral_iteratedFDeriv_ball hu' (hmeas k (by omega))
      (hmeas (k + 1) hk) (hb k (by omega)) (hb (k + 1) hk) (hub k (by omega))
      (hub (k + 1) hk) hx).congr_of_eventuallyEq heq
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd.fderiv,
      LinearIsometryEquiv.symm_apply_apply]

theorem contDiffOn_integral_ball {N : ℕ} {z₀ : E} {R : ℝ}
    (hu : ∀ᵐ s ∂μ, ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ x ∈ ball z₀ R, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) μ)
    {bound : ℕ → α → ℝ} (hb : ∀ k ≤ N, Integrable (bound k) μ)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ, ∀ x ∈ ball z₀ R, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound k s) :
    ContDiffOn ℝ N (fun y ↦ ∫ s, u s y ∂μ) (ball z₀ R) := by
  refine contDiffOn_iff_continuousOn_differentiableOn isOpen_ball.uniqueDiffOn |>.2
    ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : k ≤ N := by exact_mod_cast hk
    have hcongr : Set.EqOn (iteratedFDerivWithin ℝ k (fun y ↦ ∫ s, u s y ∂μ) (ball z₀ R))
        (fun y ↦ ∫ s, iteratedFDeriv ℝ k (u s) y ∂μ) (ball z₀ R) := fun x hx ↦ by
      rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hx,
        iteratedFDeriv_integral_ball hu hmeas hb hub hk' hx]
    refine ContinuousOn.congr (fun x hx ↦ ?_) hcongr
    refine (continuousAt_of_dominated
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (hmeas k hk'))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
        (hub k hk').mono fun s hs ↦ hs y hy)
      (hb k hk')
      (hu.mono fun s hs ↦
        (hs.continuous_iteratedFDeriv (by exact_mod_cast hk')).continuousAt)).continuousWithinAt
  · have hk' : k + 1 ≤ N := by exact_mod_cast Order.add_one_le_of_lt hk
    intro x hx
    have hu' : ∀ᵐ s ∂μ, ContDiff ℝ (k + 1) (u s) :=
      hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk')
    have heq : iteratedFDerivWithin ℝ k (fun y ↦ ∫ s, u s y ∂μ) (ball z₀ R) =ᶠ[𝓝 x]
        fun y ↦ ∫ s, iteratedFDeriv ℝ k (u s) y ∂μ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
        rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hy,
          iteratedFDeriv_integral_ball hu hmeas hb hub (by omega) hy]
    exact ((hasFDerivAt_integral_iteratedFDeriv_ball hu' (hmeas k (by omega))
      (hmeas (k + 1) hk') (hb k (by omega)) (hb (k + 1) hk') (hub k (by omega))
      (hub (k + 1) hk') hx).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt

omit [CompleteSpace F] in
/-- If `(p, x) ↦ u p x` is jointly `C^N`, then for every `k ≤ N` and fixed `x`,
`p ↦ iteratedFDeriv ℝ k (u p) x` is continuous. -/
theorem continuous_iteratedFDeriv_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N : ℕ} {v : P → E → F} (hv : ContDiff ℝ N (fun q : P × E ↦ v q.1 q.2))
    {k : ℕ} (hk : k ≤ N) (x : E) :
    Continuous (fun p : P ↦ iteratedFDeriv ℝ k (v p) x) := by
  let inr := ContinuousLinearMap.inr ℝ P E
  have heq : (fun p : P ↦ iteratedFDeriv ℝ k (v p) x) =
      fun p ↦ (iteratedFDeriv ℝ k (fun q : P × E ↦ v q.1 q.2) (p, x)).compContinuousLinearMap
        (fun _ ↦ inr) := by
    funext p
    let g : P × E → F := fun q' ↦ v q'.1 q'.2
    have hcomp : v p = (fun q : P × E ↦ g (q + (p, (0 : E)))) ∘ inr := by
      funext y; simp [g, inr]
    have hcd : ContDiff ℝ N (fun q : P × E ↦ g (q + (p, (0 : E)))) :=
      hv.comp (contDiff_id.add contDiff_const)
    rw [hcomp, inr.iteratedFDeriv_comp_right hcd x (by exact_mod_cast hk),
      iteratedFDeriv_comp_add_right (f := g)]
    simp [g, inr]
  rw [heq]
  have hcont_fd : Continuous (fun p : P ↦
      iteratedFDeriv ℝ k (fun q : P × E ↦ v q.1 q.2) (p, x)) :=
    (hv.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  have hclm : Continuous (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ P × E) F ↦
      M.compContinuousLinearMap (fun _ ↦ inr)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k ↦ inr)).continuous
  exact hclm.comp hcont_fd

end LocalIntegralDerivs

/-! ### Section 2: Compactly Supported Bumps, Uniform Fourier Decay, and Rescaling -/

section RescaledBumps

/-- Convert a smooth compactly supported complex function into a Schwartz function. -/
def compactSupportToSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) : 𝓢(E, ℂ) :=
  ⟨f, hf, fun k m ↦ by
    have hcs : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖) :=
      ((hsupp.iteratedFDeriv m).norm).mul_left
    have hcont : Continuous (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖) :=
      (continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (m := m) (mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨C, fun x ↦ by
      have hnn : 0 ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖ := by positivity
      simpa [Real.norm_of_nonneg hnn] using hC x⟩⟩

@[simp] theorem compactSupportToSchwartz_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (x : E) :
    compactSupportToSchwartz f hf hsupp x = f x := by
  rfl

/-- Generalization of `SchwartzMap.exists_seminorm_fourier_le_sum_seminorm` to arbitrary
derivative order `j` of the Fourier transform. -/
theorem exists_seminorm_fourier_le_sum_seminorm_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    (k j : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c ∧ ∀ g : 𝓢(E, ℂ),
      SchwartzMap.seminorm ℂ k j (𝓕 g) ≤ c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 g := by
  have hq : Continuous ((SchwartzMap.seminorm ℂ k j).comp (fourierCLM ℂ 𝓢(E, ℂ)).toLinearMap) :=
    ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, j)).comp (fourierCLM ℂ _).continuous
  obtain ⟨s, c, -, hc⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ E ℂ) _ hq
  refine ⟨s, c, c.2, fun g ↦ (hc g).trans_eq ?_⟩
  simp [schwartzSeminormFamily, NNReal.smul_def]

/-- Uniform weighted derivative decay of `𝓕 φ` for any Schwartz function `φ` supported in
`closedBall 0 c` with `C^K` norm bounded by `B`. -/
theorem exists_fourier_deriv_decay_of_support_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    {c : ℝ} (hc : 0 < c) (m j : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : 𝓢(E, ℂ)) (B : ℝ),
      0 ≤ B → (∀ z, c < ‖z‖ → φ z = 0) →
      (∀ r ≤ K, ∀ z, ‖iteratedFDeriv ℝ r φ z‖ ≤ B) →
      ∀ ξ, (1 + ‖ξ‖) ^ m * ‖iteratedFDeriv ℝ j (𝓕 φ : 𝓢(E, ℂ)) ξ‖ ≤ C * B := by
  obtain ⟨s₀, c₀, hc₀, h₀⟩ := exists_seminorm_fourier_le_sum_seminorm_deriv (E := E) 0 j
  obtain ⟨sₘ, cₘ, hcₘ, hₘ⟩ := exists_seminorm_fourier_le_sum_seminorm_deriv (E := E) m j
  let K := max (s₀.sup Prod.snd) (sₘ.sup Prod.snd)
  let C := (2 : ℝ) ^ m * (c₀ * (∑ i ∈ s₀, c ^ i.1) + cₘ * (∑ i ∈ sₘ, c ^ i.1))
  refine ⟨K, C, by positivity, fun φ B hB0 hsupp hderiv ξ ↦ ?_⟩
  have hsem : ∀ i : ℕ × ℕ, i.2 ≤ K → SchwartzMap.seminorm ℂ i.1 i.2 φ ≤ c ^ i.1 * B := by
    intro i hi
    refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 φ (by positivity) fun z ↦ ?_
    by_cases hz : ‖z‖ ≤ c
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz i.1) (hderiv i.2 hi z)
        (norm_nonneg _) (by positivity)
    · push Not at hz
      have hev : (φ : E → ℂ) =ᶠ[𝓝 z] 0 := by
        have hopen : IsOpen {w : E | c < ‖w‖} := isOpen_lt continuous_const continuous_norm
        refine Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ hsupp w hw
      have hfd : iteratedFDeriv ℝ i.2 (φ : E → ℂ) z = 0 := by
        rw [(hev.iteratedFDeriv ℝ i.2).eq_of_nhds]; simp
      rw [hfd, norm_zero, mul_zero]; positivity
  have hs₀_le : SchwartzMap.seminorm ℂ 0 j (𝓕 φ) ≤ (c₀ * ∑ i ∈ s₀, c ^ i.1) * B := by
    calc SchwartzMap.seminorm ℂ 0 j (𝓕 φ)
        ≤ c₀ * ∑ i ∈ s₀, SchwartzMap.seminorm ℂ i.1 i.2 φ := h₀ φ
      _ ≤ c₀ * ∑ i ∈ s₀, (c ^ i.1 * B) := by
          gcongr with i hi
          exact hsem i ((Finset.le_sup hi).trans (le_max_left _ _))
      _ = (c₀ * ∑ i ∈ s₀, c ^ i.1) * B := by rw [← Finset.sum_mul, mul_assoc]
  have hsₘ_le : SchwartzMap.seminorm ℂ m j (𝓕 φ) ≤ (cₘ * ∑ i ∈ sₘ, c ^ i.1) * B := by
    calc SchwartzMap.seminorm ℂ m j (𝓕 φ)
        ≤ cₘ * ∑ i ∈ sₘ, SchwartzMap.seminorm ℂ i.1 i.2 φ := hₘ φ
      _ ≤ cₘ * ∑ i ∈ sₘ, (c ^ i.1 * B) := by
          gcongr with i hi
          exact hsem i ((Finset.le_sup hi).trans (le_max_right _ _))
      _ = (cₘ * ∑ i ∈ sₘ, c ^ i.1) * B := by rw [← Finset.sum_mul, mul_assoc]
  have h1pow : (1 + ‖ξ‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖ξ‖ ^ m) := by
    rcases le_total ‖ξ‖ 1 with h | h
    · calc (1 + ‖ξ‖) ^ m ≤ (1 + 1 : ℝ) ^ m := by gcongr
        _ = (2 : ℝ) ^ m * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ m * (1 + ‖ξ‖ ^ m) := by gcongr; linarith [pow_nonneg (norm_nonneg ξ) m]
    · calc (1 + ‖ξ‖) ^ m ≤ (‖ξ‖ + ‖ξ‖) ^ m := by gcongr
        _ = (2 : ℝ) ^ m * ‖ξ‖ ^ m := by rw [← two_mul, mul_pow]
        _ ≤ (2 : ℝ) ^ m * (1 + ‖ξ‖ ^ m) := by gcongr; linarith
  have h0ξ : ‖iteratedFDeriv ℝ j (𝓕 φ : 𝓢(E, ℂ)) ξ‖ ≤ SchwartzMap.seminorm ℂ 0 j (𝓕 φ) := by
    simpa using SchwartzMap.le_seminorm ℂ 0 j (𝓕 φ) ξ
  have hmξ : ‖ξ‖ ^ m * ‖iteratedFDeriv ℝ j (𝓕 φ : 𝓢(E, ℂ)) ξ‖ ≤
      SchwartzMap.seminorm ℂ m j (𝓕 φ) :=
    SchwartzMap.le_seminorm ℂ m j (𝓕 φ) ξ
  calc (1 + ‖ξ‖) ^ m * ‖iteratedFDeriv ℝ j (𝓕 φ : 𝓢(E, ℂ)) ξ‖
      ≤ (2 : ℝ) ^ m * (1 + ‖ξ‖ ^ m) * ‖iteratedFDeriv ℝ j (𝓕 φ : 𝓢(E, ℂ)) ξ‖ := by gcongr
    _ = (2 : ℝ) ^ m *
          (‖iteratedFDeriv ℝ j (𝓕 φ : 𝓢(E, ℂ)) ξ‖ +
            ‖ξ‖ ^ m * ‖iteratedFDeriv ℝ j (𝓕 φ : 𝓢(E, ℂ)) ξ‖) := by
        ring
    _ ≤ (2 : ℝ) ^ m * (SchwartzMap.seminorm ℂ 0 j (𝓕 φ) + SchwartzMap.seminorm ℂ m j (𝓕 φ)) := by
        gcongr
    _ ≤ (2 : ℝ) ^ m * ((c₀ * ∑ i ∈ s₀, c ^ i.1) * B + (cₘ * ∑ i ∈ sₘ, c ^ i.1) * B) := by
        gcongr
    _ = C * B := by dsimp only [C]; ring

/-- Uniform integral Fourier moment bound for compactly supported bumps on
`CoordinateSpace (n + n)`. -/
theorem exists_integral_fourier_moment_of_support_subset (n : ℕ) {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : 𝓢(CoordinateSpace (n + n), ℂ)) (B : ℝ),
      0 ≤ B → (∀ z, c < ‖z‖ → φ z = 0) →
      (∀ r ≤ K, ∀ z, ‖iteratedFDeriv ℝ r φ z‖ ≤ B) →
      ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ p * ‖𝓕 φ ξ‖ ≤ C * B := by
  let q : ℕ := Module.finrank ℝ (CoordinateSpace (n + n)) + 1
  obtain ⟨K, C₀, hC₀, hdecay⟩ :=
    exists_fourier_deriv_decay_of_support_subset (E := CoordinateSpace (n + n)) hc (p + q) 0
  have hint_q : Integrable (fun ξ : CoordinateSpace (n + n) ↦ (1 + ‖ξ‖) ^ (-(q : ℝ))) volume :=
    integrable_one_add_norm (E := CoordinateSpace (n + n)) (r := (q : ℝ))
      (by exact_mod_cast Nat.lt_succ_self _)
  let Iq : ℝ := ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ (-(q : ℝ))
  have hIq0 : 0 ≤ Iq := integral_nonneg fun _ ↦ by positivity
  refine ⟨K, C₀ * Iq, mul_nonneg hC₀ hIq0, fun φ B hB0 hsupp hderiv ↦ ?_⟩
  have hpt : ∀ ξ : CoordinateSpace (n + n),
      (1 + ‖ξ‖) ^ p * ‖𝓕 φ ξ‖ ≤ (C₀ * B) * (1 + ‖ξ‖) ^ (-(q : ℝ)) := fun ξ ↦ by
    have hpos : (0 : ℝ) < (1 + ‖ξ‖) ^ (q : ℝ) := by positivity
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
    have h1 := hdecay φ B hB0 hsupp hderiv ξ
    rw [norm_iteratedFDeriv_zero] at h1
    calc (1 + ‖ξ‖) ^ p * ‖𝓕 φ ξ‖ * (1 + ‖ξ‖) ^ q
        = (1 + ‖ξ‖) ^ (p + q) * ‖𝓕 φ ξ‖ := by rw [pow_add]; ring
      _ ≤ C₀ * B := h1
  calc ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ p * ‖𝓕 φ ξ‖
      ≤ ∫ ξ : CoordinateSpace (n + n), (C₀ * B) * (1 + ‖ξ‖) ^ (-(q : ℝ)) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          (hint_q.const_mul (C₀ * B)) (.of_forall hpt)
    _ = C₀ * Iq * B := by rw [integral_const_mul]; ring

/-- Rescaled and translated Schwartz bump `z ↦ φ (ρ₀⁻¹ • (z - z₀))`. -/
def schwartzRescaleBump {n : ℕ} (z₀ : CoordinateSpace (n + n)) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (φ : 𝓢(CoordinateSpace (n + n), ℂ)) : 𝓢(CoordinateSpace (n + n), ℂ) :=
  ⟨fun z ↦ φ (ρ₀⁻¹ • (z - z₀)),
    φ.smooth'.comp (contDiff_const_smul ρ₀⁻¹ |>.comp (contDiff_id.sub contDiff_const)),
    fun k m ↦ by
      let Cφ := SchwartzMap.seminorm ℂ k m φ
      let C₀ := SchwartzMap.seminorm ℂ 0 m φ
      refine ⟨(2 : ℝ) ^ k * ρ₀⁻¹ ^ m * (ρ₀ ^ k * Cφ + ‖z₀‖ ^ k * C₀), fun z ↦ ?_⟩
      set y := ρ₀⁻¹ • (z - z₀)
      have hz_eq : z = ρ₀ • y + z₀ := by
        simp only [y, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, sub_add_cancel]
      have hfd : iteratedFDeriv ℝ m (fun w ↦ φ (ρ₀⁻¹ • (w - z₀))) z =
          (ρ₀⁻¹ ^ m) • iteratedFDeriv ℝ m (φ : _ → ℂ) y := by
        let g : CoordinateSpace (n + n) → ℂ := fun u ↦ φ (ρ₀⁻¹ • u)
        have hcomp : (fun w ↦ φ (ρ₀⁻¹ • (w - z₀))) = fun w ↦ g (w - z₀) := by
          funext w; rfl
        rw [hcomp, iteratedFDeriv_comp_sub (f := g),
          iteratedFDeriv_comp_const_smul ρ₀⁻¹ (φ.smooth m)]
      rw [hfd, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hzk : ‖z‖ ^ k ≤ (2 : ℝ) ^ k * (ρ₀ ^ k * ‖y‖ ^ k + ‖z₀‖ ^ k) := by
        have htri : ‖z‖ ≤ ρ₀ * ‖y‖ + ‖z₀‖ := by
          rw [hz_eq]
          calc ‖ρ₀ • y + z₀‖ ≤ ‖ρ₀ • y‖ + ‖z₀‖ := norm_add_le _ _
            _ = ρ₀ * ‖y‖ + ‖z₀‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
        have hpow : (ρ₀ * ‖y‖ + ‖z₀‖) ^ k ≤ (2 : ℝ) ^ k * ((ρ₀ * ‖y‖) ^ k + ‖z₀‖ ^ k) := by
          rcases le_total (ρ₀ * ‖y‖) ‖z₀‖ with h | h
          · calc (ρ₀ * ‖y‖ + ‖z₀‖) ^ k ≤ (‖z₀‖ + ‖z₀‖) ^ k := by gcongr
              _ = (2 : ℝ) ^ k * ‖z₀‖ ^ k := by rw [← two_mul, mul_pow]
              _ ≤ (2 : ℝ) ^ k * ((ρ₀ * ‖y‖) ^ k + ‖z₀‖ ^ k) := by
                gcongr; linarith [pow_nonneg (by positivity : 0 ≤ ρ₀ * ‖y‖) k]
          · calc (ρ₀ * ‖y‖ + ‖z₀‖) ^ k ≤ (ρ₀ * ‖y‖ + ρ₀ * ‖y‖) ^ k := by gcongr
              _ = (2 : ℝ) ^ k * (ρ₀ * ‖y‖) ^ k := by rw [← two_mul, mul_pow]
              _ ≤ (2 : ℝ) ^ k * ((ρ₀ * ‖y‖) ^ k + ‖z₀‖ ^ k) := by
                gcongr; linarith [pow_nonneg (norm_nonneg z₀) k]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri k).trans (by simpa [mul_pow] using hpow)
      have hy_bd := SchwartzMap.le_seminorm ℂ k m φ y
      have h0_bd : ‖iteratedFDeriv ℝ m (φ : _ → ℂ) y‖ ≤ C₀ := by
        simpa [C₀] using SchwartzMap.le_seminorm ℂ 0 m φ y
      calc ‖z‖ ^ k * (ρ₀⁻¹ ^ m * ‖iteratedFDeriv ℝ m (φ : _ → ℂ) y‖)
          ≤ ((2 : ℝ) ^ k * (ρ₀ ^ k * ‖y‖ ^ k + ‖z₀‖ ^ k)) *
              (ρ₀⁻¹ ^ m * ‖iteratedFDeriv ℝ m (φ : _ → ℂ) y‖) := by gcongr
        _ = (2 : ℝ) ^ k * ρ₀⁻¹ ^ m *
              (ρ₀ ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m (φ : _ → ℂ) y‖) +
                ‖z₀‖ ^ k * ‖iteratedFDeriv ℝ m (φ : _ → ℂ) y‖) := by ring
        _ ≤ (2 : ℝ) ^ k * ρ₀⁻¹ ^ m * (ρ₀ ^ k * Cφ + ‖z₀‖ ^ k * C₀) := by gcongr⟩

@[simp] theorem schwartzRescaleBump_apply {n : ℕ} (z₀ : CoordinateSpace (n + n)) {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (φ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    schwartzRescaleBump z₀ hρ φ z = φ (ρ₀⁻¹ • (z - z₀)) := by
  rfl

/-- Fourier transform of a rescaled translated bump. -/
theorem fourier_schwartzRescaleBump {n : ℕ} (z₀ : CoordinateSpace (n + n)) {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (φ : 𝓢(CoordinateSpace (n + n), ℂ)) (w : CoordinateSpace (n + n)) :
    𝓕 (schwartzRescaleBump z₀ hρ φ) w =
      ((ρ₀ ^ (2 * n) : ℝ) : ℂ) * (𝐞 (-⟪z₀, w⟫) : ℂ) * 𝓕 φ (ρ₀ • w) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h1 := integral_add_left_eq_self (μ := (volume : Measure (CoordinateSpace (n + n))))
    (fun z : CoordinateSpace (n + n) ↦
      (𝐞 (-⟪z, w⟫) : ℂ) * φ (ρ₀⁻¹ • (z - z₀))) z₀
  simp only [schwartzRescaleBump_apply, Circle.smul_def, smul_eq_mul]
  rw [← h1]
  have h2 : (fun x : CoordinateSpace (n + n) ↦
      (𝐞 (-⟪z₀ + x, w⟫) : ℂ) * φ (ρ₀⁻¹ • (z₀ + x - z₀))) =
      fun x ↦ (𝐞 (-⟪z₀, w⟫) : ℂ) * ((𝐞 (-⟪x, w⟫) : ℂ) * φ (ρ₀⁻¹ • x)) := by
    funext x
    rw [add_sub_cancel_left, inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  rw [h2, integral_const_mul]
  have hsc := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace (n + n))))
    (fun y : CoordinateSpace (n + n) ↦ (𝐞 (-⟪y, ρ₀ • w⟫) : ℂ) * φ y) ρ₀⁻¹
  have hfin : Module.finrank ℝ (CoordinateSpace (n + n)) = 2 * n := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [hfin, abs_of_pos (by positivity : 0 < (ρ₀⁻¹ ^ (2 * n))⁻¹), inv_pow, inv_inv] at hsc
  have heq : (fun x : CoordinateSpace (n + n) ↦ (𝐞 (-⟪x, w⟫) : ℂ) * φ (ρ₀⁻¹ • x)) =
      fun x ↦ (𝐞 (-⟪ρ₀⁻¹ • x, ρ₀ • w⟫) : ℂ) * φ (ρ₀⁻¹ • x) := by
    funext x
    rw [inner_smul_left, inner_smul_right]
    simp [inv_mul_cancel_left₀ hρ.ne']
  rw [heq, hsc, Complex.real_smul]
  ring

/-- Exact scaling of Fourier moments of `schwartzRescaleBump`. -/
theorem integral_norm_pow_mul_fourier_schwartzRescaleBump {n : ℕ}
    (z₀ : CoordinateSpace (n + n)) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (φ : 𝓢(CoordinateSpace (n + n), ℂ)) (p : ℕ) :
    ∫ w : CoordinateSpace (n + n), ‖w‖ ^ p * ‖𝓕 (schwartzRescaleBump z₀ hρ φ) w‖ =
      ρ₀⁻¹ ^ p * ∫ ξ : CoordinateSpace (n + n), ‖ξ‖ ^ p * ‖𝓕 φ ξ‖ := by
  have hfun : (fun w : CoordinateSpace (n + n) ↦
      ‖w‖ ^ p * ‖𝓕 (schwartzRescaleBump z₀ hρ φ) w‖) =
      fun w ↦ (ρ₀ ^ (2 * n) * ρ₀⁻¹ ^ p) * (‖ρ₀ • w‖ ^ p * ‖𝓕 φ (ρ₀ • w)‖) := by
    funext w
    rw [fourier_schwartzRescaleBump, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Circle.norm_coe, mul_one, norm_smul,
      Real.norm_of_nonneg hρ.le, mul_pow, inv_pow]
    field_simp [hρ.ne']
  rw [hfun, integral_const_mul]
  have hsc := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace (n + n))))
    (fun ξ : CoordinateSpace (n + n) ↦ ‖ξ‖ ^ p * ‖𝓕 φ ξ‖) ρ₀
  have hfin : Module.finrank ℝ (CoordinateSpace (n + n)) = 2 * n := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [hfin, abs_of_pos (by positivity : 0 < (ρ₀ ^ (2 * n))⁻¹), smul_eq_mul] at hsc
  rw [hsc]
  field_simp [hρ.ne']

end RescaledBumps

/-! ### Section 3: Scale-`ρ₀` Taylor Growth and 1D Order-2 Taylor Formula -/

section TaylorBounds

/-- Scale-`ρ₀` growth of derivatives `D^m a` (`m ≤ 3`) given bounds at `z₀` and global `D⁴ a`. -/
theorem norm_iteratedFDeriv_le_of_base_and_top {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a : E → F} {z₀ : E} {ρ₀ M_a : ℝ} {N : ℕ}
    (hρ : 1 ≤ ρ₀) (hM : 0 ≤ M_a)
    (ha : ContDiff ℝ (N + 4 : ℕ∞) a)
    (hbase : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j a z₀‖ ≤ M_a * ρ₀ ^ (4 - j))
    (htop : ∀ j, 4 ≤ j → j ≤ N + 4 → ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M_a)
    {m : ℕ} (hm : m ≤ 3) (y : E) :
    ‖iteratedFDeriv ℝ m a y‖ ≤ 8 * M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by
  have hcd_m : ContDiff ℝ ((3 - m + 1 : ℕ) : ℕ∞) (iteratedFDeriv ℝ m a) := by
    refine ha.iteratedFDeriv_right ?_
    norm_cast; omega
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := 3 - m) (x := z₀) (y := y - z₀)
    (fun _ _ ↦ hcd_m.contDiffAt)
  rw [add_sub_cancel] at htay
  rw [htay]
  have hsum_le : ‖∑ r ∈ Finset.range (3 - m + 1),
      (Nat.factorial r : ℝ)⁻¹ • iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀)‖ ≤
      4 * M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by
    have hcard : ((Finset.range (3 - m + 1)).card : ℝ) ≤ 4 := by
      rw [Finset.card_range]; exact_mod_cast (by omega : 3 - m + 1 ≤ 4)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.range (3 - m + 1),
            ‖(Nat.factorial r : ℝ)⁻¹ •
              iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀)‖
        ≤ ∑ _r ∈ Finset.range (3 - m + 1), M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hfac : (Nat.factorial r : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos r)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (Nat.factorial r : ℝ)⁻¹ *
                  ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀)‖
              ≤ 1 * (‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀‖ * ‖y - z₀‖ ^ r) := by
                refine mul_le_mul hfac ?_ (norm_nonneg _) zero_le_one
                simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
                  (iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀).le_opNorm (fun _ ↦ y - z₀)
            _ = ‖iteratedFDeriv ℝ (r + m) a z₀‖ * ‖y - z₀‖ ^ r := by
                rw [one_mul, norm_iteratedFDeriv_iteratedFDeriv]
            _ ≤ (M_a * ρ₀ ^ (4 - (r + m))) * ‖y - z₀‖ ^ r := by
                gcongr; exact hbase (r + m) (by omega)
            _ ≤ M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - (r + m)) * (ρ₀ + ‖y - z₀‖) ^ r := by
                have hρ_le : ρ₀ ≤ ρ₀ + ‖y - z₀‖ := le_add_of_nonneg_right (norm_nonneg _)
                have hy_le : ‖y - z₀‖ ≤ ρ₀ + ‖y - z₀‖ := le_add_of_nonneg_left (by linarith)
                gcongr
            _ = M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by
                rw [mul_assoc, ← pow_add, show 4 - (r + m) + r = 4 - m by omega]
      _ = ((Finset.range (3 - m + 1)).card : ℝ) * (M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m)) := by
          refine mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by ring
  have hrem_le : ‖(Nat.factorial (3 - m) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ (3 - m) • iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
        (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖ ≤ M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hfac1 : (Nat.factorial (3 - m) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (3 - m))
    have hpow : ‖y - z₀‖ ^ (3 - m + 1) = ‖y - z₀‖ ^ (4 - m) := by
      congr 1; omega
    have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (3 - m) •
        iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
          (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖ ≤ M_a * ‖y - z₀‖ ^ (4 - m) := by
      calc ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (3 - m) •
              iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
                (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖
          ≤ ∫ t in (0 : ℝ)..1, ‖(1 - t) ^ (3 - m) •
              iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
                (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _t in (0 : ℝ)..1, M_a * ‖y - z₀‖ ^ (4 - m) := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
              fun t ht ↦ ?_
            · have hc : Continuous fun t : ℝ ↦
                  iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
                    (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀) :=
                continuous_eval.comp (((hcd_m.continuous_iteratedFDeriv le_rfl).comp
                  (by fun_prop)).prodMk continuous_const)
              exact (((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (3 - m)).smul
                hc).norm).intervalIntegrable 0 1
            · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
              have h1t : (1 - t) ^ (3 - m) ≤ 1 :=
                pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
              have hop := (iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
                (z₀ + t • (y - z₀))).le_opNorm (fun _ ↦ y - z₀)
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
              rw [norm_iteratedFDeriv_iteratedFDeriv, hpow] at hop
              have h4 : 3 - m + 1 + m = 4 := by omega
              rw [h4] at hop
              calc (1 - t) ^ (3 - m) *
                      ‖iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
                        (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖
                  ≤ 1 * (M_a * ‖y - z₀‖ ^ (4 - m)) := by
                    refine mul_le_mul h1t (hop.trans ?_) (norm_nonneg _) zero_le_one
                    gcongr
                    exact htop 4 le_rfl (by omega) _
                _ = M_a * ‖y - z₀‖ ^ (4 - m) := one_mul _
        _ = M_a * ‖y - z₀‖ ^ (4 - m) := by simp
    calc (Nat.factorial (3 - m) : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (3 - m) •
            iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
              (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖
        ≤ 1 * (M_a * ‖y - z₀‖ ^ (4 - m)) :=
          mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one
      _ = M_a * ‖y - z₀‖ ^ (4 - m) := one_mul _
      _ ≤ M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by gcongr; linarith
  calc ‖∑ r ∈ Finset.range (3 - m + 1),
          (Nat.factorial r : ℝ)⁻¹ •
            iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀) +
          (Nat.factorial (3 - m) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ (3 - m) •
            iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
              (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖
      ≤ ‖∑ r ∈ Finset.range (3 - m + 1),
          (Nat.factorial r : ℝ)⁻¹ •
            iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀)‖ +
          ‖(Nat.factorial (3 - m) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ (3 - m) •
            iteratedFDeriv ℝ (3 - m + 1) (iteratedFDeriv ℝ m a)
              (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖ :=
        norm_add_le _ _
    _ ≤ 4 * M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) + M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) :=
        add_le_add hsum_le hrem_le
    _ ≤ 8 * M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by
        have : 0 ≤ M_a * (ρ₀ + ‖y - z₀‖) ^ (4 - m) := by positivity
        linarith

/-- One-dimensional order-2 Taylor formula with explicit integral remainder on `Icc 0 1`. -/
theorem taylor_order_two_Icc {g g' g'' : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hg'_cont : Continuous g') (hg''_cont : Continuous g'') :
    g 1 - g 0 - g' 0 = ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * g'' t := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (u' := fun _ : ℝ ↦ (-1 : ℂ))
    (v := g') (v' := g'') (a := 0) (b := 1)
    (by fun_prop : Continuous fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)).continuousOn hg'_cont.continuousOn
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg,
        Complex.ofReal_one] using h2)
    (fun t _ ↦ hg' t)
    intervalIntegrable_const (hg''_cont.intervalIntegrable 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g) (f' := g') (a := 0) (b := 1) (fun t _ ↦ hg t) (hg'_cont.intervalIntegrable 0 1)
  have h1 : ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * g'' t =
      (((1 - (1 : ℝ) : ℝ) : ℂ) * g' 1 - ((1 - (0 : ℝ) : ℝ) : ℂ) * g' 0) -
        ∫ t in (0 : ℝ)..1, (-1 : ℂ) * g' t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hibp
  rw [h1]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, one_mul,
    zero_sub, neg_one_mul, intervalIntegral.integral_neg, sub_neg_eq_add, hftc]
  ring

end TaylorBounds

/-! ### Section 4: Scale-`ρ₀` Weyl Sandwich Localization -/

section WeylSandwichLocalization

/-- For a smooth symbol `a` and shift direction `v`, `t ↦ exp(t α) a(z + t v)` has explicit
first and second derivatives. -/
private lemma hasDerivAt_phase_mul_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℂ} (ha : ContDiff ℝ 2 a) (α : ℂ) (z v : E) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (s * α) * a (z + s • v))
      (Complex.exp (t * α) * (α * a (z + t • v) + fderiv ℝ a (z + t • v) v)) t) ∧
    (∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ Complex.exp (s * α) * (α * a (z + s • v) + fderiv ℝ a (z + s • v) v))
      (Complex.exp (t * α) * (α ^ 2 * a (z + t • v) + 2 * α * fderiv ℝ a (z + t • v) v +
        iteratedFDeriv ℝ 2 a (z + t • v) ![v, v])) t) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * α))
      (Complex.exp ((t : ℂ) * α) * α) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * α) α t := by
      have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
      simpa using hid.mul_const α
    simpa [mul_comm] using h1.cexp
  have ha1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a (z + s • v)) (fderiv ℝ a (z + t • v) v) t :=
    fun t ↦ ((ha.differentiable (by norm_num) (z + t • v)).hasFDerivAt).comp_hasDerivAt t (hlin t)
  have ha2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ fderiv ℝ a (z + s • v) v)
      (iteratedFDeriv ℝ 2 a (z + t • v) ![v, v]) t := fun t ↦ by
    have hfd : HasFDerivAt (fun y ↦ fderiv ℝ a y v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ a) (z + t • v)))
        (z + t • v) :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (z + t • v)
        (((ha.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
          (z + t • v)).hasFDerivAt)
    have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ a (z + s • v) v)
        (((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ a) (z + t • v))) v) t := by
      simpa only [Function.comp_def] using hfd.comp_hasDerivAt t (hlin t)
    convert hcomp using 1
    rw [iteratedFDeriv_two_apply]
    rfl
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · convert (hexp t).mul (ha1 t) using 1; ring
  · convert (hexp t).mul (((ha1 t).const_mul α).add (ha2 t)) using 1
    dsimp only [Pi.add_apply]; ring

/-- Exact Fourier integral remainder representation of `weylSandwich ψ a ψ z - ψ z * ψ z * a z`,
using antisymmetry of the first-order term in `(w₁, w₂)`. -/
theorem weylSandwich_sub_mul_sq_eq_integral {n : ℕ}
    {a : CoordinateSpace (n + n) → ℂ} {Ca : ℝ} {Ma : ℕ}
    (ha : ContDiff ℝ 2 a)
    (ha0 : ∀ y, ‖a y‖ ≤ Ca * (1 + ‖y‖) ^ Ma)
    (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Ca * (1 + ‖y‖) ^ Ma)
    (ha2 : ∀ y, ‖iteratedFDeriv ℝ 2 a y‖ ≤ Ca * (1 + ‖y‖) ^ Ma)
    (ψ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    weylSandwich ψ a ψ z - ψ z * ψ z * a z =
      ∫ p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ,
        ((1 - p.2 : ℝ) : ℂ) *
          ((𝐞 (⟪z, p.1.1 + p.1.2⟫ - (p.2 / 2 : ℝ) * ⟪sympJ n p.1.1, p.1.2⟫) : ℂ) *
            𝓕 ψ p.1.1 * 𝓕 ψ p.1.2 *
            ((-(π : ℂ) * Complex.I * (⟪sympJ n p.1.1, p.1.2⟫ : ℂ)) ^ 2 *
                a (z + (p.2 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)) +
              2 * (-(π : ℂ) * Complex.I * (⟪sympJ n p.1.1, p.1.2⟫ : ℂ)) *
                fderiv ℝ a (z + (p.2 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))
                  ((1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)) +
              iteratedFDeriv ℝ 2 a (z + (p.2 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))
                ![(1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1),
                  (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)]))
        ∂((volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hCa0 : 0 ≤ Ca := by
    have h0 := ha0 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let α : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℂ :=
    fun w₁ w₂ ↦ -(π : ℂ) * Complex.I * (⟪sympJ n w₁, w₂⟫ : ℂ)
  let v : CoordinateSpace (n + n) → CoordinateSpace (n + n) → CoordinateSpace (n + n) :=
    fun w₁ w₂ ↦ (1 / 2 : ℝ) • sympJ n (w₂ - w₁)
  let G₂ : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℝ → ℂ := fun w₁ w₂ t ↦
    ((1 - t : ℝ) : ℂ) *
      ((𝐞 (⟪z, w₁ + w₂⟫ - (t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ *
        (α w₁ w₂ ^ 2 * a (z + t • v w₁ w₂) +
          2 * α w₁ w₂ * fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂) +
          iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂]))
  have hnorm_α : ∀ w₁ w₂, ‖α w₁ w₂‖ ≤ π * (‖w₁‖ * ‖w₂‖) := fun w₁ w₂ ↦ by
    dsimp only [α]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc π * |⟪sympJ n w₁, w₂⟫| ≤ π * (‖sympJ n w₁‖ * ‖w₂‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = π * (‖w₁‖ * ‖w₂‖) := by rw [LinearIsometryEquiv.norm_map]
  have hnorm_v : ∀ w₁ w₂, ‖v w₁ w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := fun w₁ w₂ ↦ by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
    have htri : ‖w₂ - w₁‖ ≤ ‖w₁‖ + ‖w₂‖ := by
      calc ‖w₂ - w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_sub_le _ _
        _ = ‖w₁‖ + ‖w₂‖ := add_comm _ _
    linarith [norm_nonneg w₁, norm_nonneg w₂]
  have hexp_eq : ∀ w₁ w₂ (t : ℝ),
      (𝐞 (⟪z, w₁ + w₂⟫ - (t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) =
      (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * Complex.exp ((t : ℂ) * α w₁ w₂) := fun w₁ w₂ t ↦ by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
    congr 1
    rw [Real.fourierChar_apply]
    congr 1
    dsimp only [α]; push_cast; ring
  have hG₂_int : Integrable (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
      G₂ p.1.1 p.1.2 p.2)
      ((volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    let D₁ : CoordinateSpace (n + n) → ℝ := fun w ↦ (1 + ‖w‖) ^ (Ma + 2) * ‖𝓕 ψ w‖
    have hD₁ : Integrable D₁ volume := integrable_one_add_norm_pow_mul_schwartz (𝓕 ψ) (Ma + 2)
    have hIcc : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      integrable_const (1 : ℝ)
    let K := Ca * (1 + ‖z‖) ^ Ma * (π ^ 2 + 2 * π + 1) * 4
    have hdom : Integrable (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
        K * ((D₁ p.1.1 * D₁ p.1.2) * (1 : ℝ)))
        ((volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      ((hD₁.mul_prod hD₁).mul_prod hIcc).const_mul K
    have hcont : Continuous (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
        G₂ p.1.1 p.1.2 p.2) := by
      dsimp only [G₂, α, v]
      have hc_v : Continuous fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1) := by
        fun_prop
      have hc_a : Continuous (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          a (z + p.2 • (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))) :=
        ha.continuous.comp (by fun_prop)
      have hc_da : Continuous (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          fderiv ℝ a (z + p.2 • (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))
            ((1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))) :=
        ((ha.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply hc_v
      have hc_vec : Continuous (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          (![(1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1),
            (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)] : Fin 2 → CoordinateSpace (n + n))) :=
        continuous_pi fun i ↦ by fin_cases i <;> exact hc_v
      have hc_d2a : Continuous (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          iteratedFDeriv ℝ 2 a (z + p.2 • (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))
            ![(1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1),
              (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)]) :=
        continuous_eval.comp (((ha.continuous_iteratedFDeriv le_rfl).comp
          (by fun_prop)).prodMk hc_vec)
      have hc_pre : Continuous fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          (𝐞 (⟪z, p.1.1 + p.1.2⟫ - (p.2 / 2 : ℝ) * ⟪sympJ n p.1.1, p.1.2⟫) : ℂ) *
            𝓕 ψ p.1.1 * 𝓕 ψ p.1.2 := by
        fun_prop
      have hc_1t : Continuous fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          ((1 - p.2 : ℝ) : ℂ) := by
        fun_prop
      have hc_c1 : Continuous fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          (-(π : ℂ) * Complex.I * (⟪sympJ n p.1.1, p.1.2⟫ : ℂ)) ^ 2 := by
        fun_prop
      have hc_c2 : Continuous fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          2 * (-(π : ℂ) * Complex.I * (⟪sympJ n p.1.1, p.1.2⟫ : ℂ)) := by
        fun_prop
      have hc_inner : Continuous fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
          (-(π : ℂ) * Complex.I * (⟪sympJ n p.1.1, p.1.2⟫ : ℂ)) ^ 2 *
            a (z + p.2 • (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)) +
          2 * (-(π : ℂ) * Complex.I * (⟪sympJ n p.1.1, p.1.2⟫ : ℂ)) *
            fderiv ℝ a (z + p.2 • (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))
              ((1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)) +
          iteratedFDeriv ℝ 2 a (z + p.2 • (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1))
            ![(1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1),
              (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)] :=
        ((hc_c1.mul hc_a).add (hc_c2.mul hc_da)).add hc_d2a
      exact hc_1t.mul (hc_pre.mul hc_inner)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    · rw [Measure.ae_prod_iff_ae_ae (by
        have hdom_c : Continuous fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
            K * (D₁ p.1.1 * D₁ p.1.2 * 1) := by
          dsimp only [D₁]; fun_prop
        exact measurableSet_le hcont.norm.measurable hdom_c.measurable)]
      refine .of_forall fun ⟨w₁, w₂⟩ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h1t : ‖((1 - t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
      have htv : ‖t • v w₁ w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖v w₁ w₂‖ ≤ 1 * (‖w₁‖ + ‖w₂‖) :=
              mul_le_mul ht.2 (hnorm_v w₁ w₂) (norm_nonneg _) zero_le_one
          _ = ‖w₁‖ + ‖w₂‖ := one_mul _
      have hpeet : (1 + ‖z + t • v w₁ w₂‖) ^ Ma ≤
          (1 + ‖z‖) ^ Ma * ((1 + ‖w₁‖) ^ Ma * (1 + ‖w₂‖) ^ Ma) := by
        refine (one_add_norm_add_pow_le z (t • v w₁ w₂) Ma).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ Ma
        nlinarith [norm_nonneg w₁, norm_nonneg w₂]
      have hP_le : ‖w₁‖ * ‖w₂‖ ≤ (1 + ‖w₁‖) * (1 + ‖w₂‖) := by
        nlinarith [norm_nonneg w₁, norm_nonneg w₂]
      have hS_le : ‖v w₁ w₂‖ ≤ (1 + ‖w₁‖) * (1 + ‖w₂‖) := by
        have := hnorm_v w₁ w₂; nlinarith [norm_nonneg w₁, norm_nonneg w₂]
      have ht1 : ‖α w₁ w₂ ^ 2 * a (z + t • v w₁ w₂)‖ ≤
          π ^ 2 * Ca * (1 + ‖z‖) ^ Ma *
            ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)) := by
        rw [norm_mul, norm_pow]
        calc ‖α w₁ w₂‖ ^ 2 * ‖a (z + t • v w₁ w₂)‖
            ≤ (π * ((1 + ‖w₁‖) * (1 + ‖w₂‖))) ^ 2 *
                (Ca * ((1 + ‖z‖) ^ Ma * ((1 + ‖w₁‖) ^ Ma * (1 + ‖w₂‖) ^ Ma))) := by
              gcongr
              · exact (hnorm_α w₁ w₂).trans (mul_le_mul_of_nonneg_left hP_le Real.pi_pos.le)
              · exact (ha0 _).trans (mul_le_mul_of_nonneg_left hpeet hCa0)
          _ = π ^ 2 * Ca * (1 + ‖z‖) ^ Ma *
                ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)) := by
              rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      have ht2 : ‖2 * α w₁ w₂ * fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂)‖ ≤
          2 * π * Ca * (1 + ‖z‖) ^ Ma *
            ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc 2 * ‖α w₁ w₂‖ * ‖fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂)‖
            ≤ 2 * (π * ((1 + ‖w₁‖) * (1 + ‖w₂‖))) *
                ((Ca * ((1 + ‖z‖) ^ Ma * ((1 + ‖w₁‖) ^ Ma * (1 + ‖w₂‖) ^ Ma))) *
                  ((1 + ‖w₁‖) * (1 + ‖w₂‖))) := by
              gcongr
              · exact (hnorm_α w₁ w₂).trans (mul_le_mul_of_nonneg_left hP_le Real.pi_pos.le)
              · exact ((fderiv ℝ a _).le_opNorm _).trans
                  (mul_le_mul ((ha1 _).trans (mul_le_mul_of_nonneg_left hpeet hCa0))
                    hS_le (norm_nonneg _) (by positivity))
          _ = 2 * π * Ca * (1 + ‖z‖) ^ Ma *
                ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)) := by
              rw [pow_add, pow_add]; ring
      have ht3 : ‖iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂]‖ ≤
          Ca * (1 + ‖z‖) ^ Ma *
            ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)) := by
        have hle := (iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂)).le_opNorm ![v w₁ w₂, v w₁ w₂]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hle
        calc ‖iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂]‖
            ≤ ‖iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂)‖ * (‖v w₁ w₂‖ * ‖v w₁ w₂‖) := hle
          _ ≤ (Ca * ((1 + ‖z‖) ^ Ma * ((1 + ‖w₁‖) ^ Ma * (1 + ‖w₂‖) ^ Ma))) *
                (((1 + ‖w₁‖) * (1 + ‖w₂‖)) * ((1 + ‖w₁‖) * (1 + ‖w₂‖))) := by
              gcongr
              exact (ha2 _).trans (mul_le_mul_of_nonneg_left hpeet hCa0)
          _ = Ca * (1 + ‖z‖) ^ Ma *
                ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)) := by
              rw [pow_add, pow_add]; ring
      dsimp only [G₂, D₁, K]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul]
      have hsum3 : ‖α w₁ w₂ ^ 2 * a (z + t • v w₁ w₂) +
            2 * α w₁ w₂ * fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂) +
            iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂]‖ ≤
          Ca * (1 + ‖z‖) ^ Ma * (π ^ 2 + 2 * π + 1) *
            ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)) := by
        have htri1 := norm_add_le
          (α w₁ w₂ ^ 2 * a (z + t • v w₁ w₂) +
            2 * α w₁ w₂ * fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂))
          (iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂])
        have htri2 := norm_add_le
          (α w₁ w₂ ^ 2 * a (z + t • v w₁ w₂))
          (2 * α w₁ w₂ * fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂))
        linarith
      calc ‖((1 - t : ℝ) : ℂ)‖ * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖ *
              ‖α w₁ w₂ ^ 2 * a (z + t • v w₁ w₂) +
                2 * α w₁ w₂ * fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂) +
                iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂]‖)
          ≤ 1 * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖ *
              (Ca * (1 + ‖z‖) ^ Ma * (π ^ 2 + 2 * π + 1) *
                ((1 + ‖w₁‖) ^ (Ma + 2) * (1 + ‖w₂‖) ^ (Ma + 2)))) := by gcongr
        _ ≤ Ca * (1 + ‖z‖) ^ Ma * (π ^ 2 + 2 * π + 1) * 4 *
              ((1 + ‖w₁‖) ^ (Ma + 2) * ‖𝓕 ψ w₁‖ * ((1 + ‖w₂‖) ^ (Ma + 2) * ‖𝓕 ψ w₂‖) * 1) := by
            have hnn : 0 ≤ Ca * (1 + ‖z‖) ^ Ma * (π ^ 2 + 2 * π + 1) *
                ((1 + ‖w₁‖) ^ (Ma + 2) * ‖𝓕 ψ w₁‖ * ((1 + ‖w₂‖) ^ (Ma + 2) * ‖𝓕 ψ w₂‖)) := by
              positivity
            linarith
  -- Step 1: Rewrite the RHS as a triple integral via Fubini.
  have hrhs_eq : ∫ p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ,
        G₂ p.1.1 p.1.2 p.2
        ∂((volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) =
      ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
        ∫ t in Set.Icc (0 : ℝ) 1, G₂ w₁ w₂ t := by
    rw [integral_prod _ hG₂_int, integral_prod _ hG₂_int.integral_prod_left]
  -- Step 2: Pointwise Taylor formula in `t` for fixed `(w₁, w₂)`.
  have hpt_tay : ∀ w₁ w₂ : CoordinateSpace (n + n),
      ∫ t in Set.Icc (0 : ℝ) 1, G₂ w₁ w₂ t =
        (𝐞 (⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) *
          𝓕 ψ w₁ * 𝓕 ψ w₂ * a (z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁)) -
        (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ * a z -
        (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ * (α w₁ w₂ * a z + fderiv ℝ a z (v w₁ w₂)) := by
    intro w₁ w₂
    obtain ⟨hd1, hd2⟩ := hasDerivAt_phase_mul_shift ha (α w₁ w₂) z (v w₁ w₂)
    have h1d := taylor_order_two_Icc hd1 hd2
      (by
        have hc1 : Continuous fun s : ℝ ↦ fderiv ℝ a (z + s • v w₁ w₂) (v w₁ w₂) :=
          ((ha.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
        refine (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp ((s : ℂ) * α w₁ w₂)).mul
          ((continuous_const.mul (ha.continuous.comp (by fun_prop))).add hc1))
      (by
        have hc2 : Continuous fun s : ℝ ↦
            iteratedFDeriv ℝ 2 a (z + s • v w₁ w₂) ![v w₁ w₂, v w₁ w₂] :=
          continuous_eval.comp (((ha.continuous_iteratedFDeriv le_rfl).comp
            (by fun_prop)).prodMk continuous_const)
        refine ((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp ((s : ℂ) * α w₁ w₂)).mul
          (((continuous_const.mul (ha.continuous.comp (by fun_prop))).add
            (continuous_const.mul (((ha.continuous_fderiv (by norm_num)).comp
              (by fun_prop)).clm_apply continuous_const))).add hc2)))
    have hmul : ∫ t in Set.Icc (0 : ℝ) 1, G₂ w₁ w₂ t =
        ((𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂) *
          ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) *
            (Complex.exp ((t : ℂ) * α w₁ w₂) *
              (α w₁ w₂ ^ 2 * a (z + t • v w₁ w₂) +
                2 * α w₁ w₂ * fderiv ℝ a (z + t • v w₁ w₂) (v w₁ w₂) +
                iteratedFDeriv ℝ 2 a (z + t • v w₁ w₂) ![v w₁ w₂, v w₁ w₂])) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [G₂]; rw [hexp_eq]; ring
    rw [hmul, ← h1d]
    simp only [Complex.ofReal_one, one_mul, one_smul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, zero_smul, add_zero]
    rw [show (𝐞 (⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) =
        (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * Complex.exp (α w₁ w₂) by simpa using hexp_eq w₁ w₂ 1]
    dsimp only [v]; ring
  -- Step 3: Integrability of each of the 3 terms on `ℝ^{2n} × ℝ^{2n}`, and antisymmetry of term 3.
  have hT0_int : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 * a z) (volume.prod volume) := by
    refine (((𝓕 ψ).integrable.norm.mul_prod (𝓕 ψ).integrable.norm).const_mul ‖a z‖).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun ⟨w₁, w₂⟩ ↦ ?_)
    simp only [norm_mul, Circle.norm_coe, one_mul]; ring_nf; rfl
  have hT1_int : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 * (α q.1 q.2 * a z + fderiv ℝ a z (v q.1 q.2)))
      (volume.prod volume) := by
    let D := fun w : CoordinateSpace (n + n) ↦ (1 + ‖w‖) ^ 1 * ‖𝓕 ψ w‖
    have hD : Integrable D volume := integrable_one_add_norm_pow_mul_schwartz (𝓕 ψ) 1
    refine ((hD.mul_prod hD).const_mul (π * ‖a z‖ + ‖fderiv ℝ a z‖)).mono'
      (by
        have hc : Continuous fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            (𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 *
              (α q.1 q.2 * a z + fderiv ℝ a z (v q.1 q.2)) := by
          dsimp only [α, v]; fun_prop
        exact hc.aestronglyMeasurable)
      (.of_forall fun ⟨w₁, w₂⟩ ↦ ?_)
    simp only [D, pow_one, norm_mul, Circle.norm_coe, one_mul]
    have hbound : ‖α w₁ w₂ * a z + fderiv ℝ a z (v w₁ w₂)‖ ≤
        (π * ‖a z‖ + ‖fderiv ℝ a z‖) * ((1 + ‖w₁‖) * (1 + ‖w₂‖)) := by
      have h1 : ‖α w₁ w₂ * a z‖ ≤ π * ‖a z‖ * ((1 + ‖w₁‖) * (1 + ‖w₂‖)) := by
        rw [norm_mul]
        calc ‖α w₁ w₂‖ * ‖a z‖ ≤ (π * (‖w₁‖ * ‖w₂‖)) * ‖a z‖ := by gcongr; exact hnorm_α w₁ w₂
          _ ≤ (π * ((1 + ‖w₁‖) * (1 + ‖w₂‖))) * ‖a z‖ := by
              gcongr <;> linarith [norm_nonneg w₁, norm_nonneg w₂]
          _ = π * ‖a z‖ * ((1 + ‖w₁‖) * (1 + ‖w₂‖)) := by ring
      have h2 : ‖fderiv ℝ a z (v w₁ w₂)‖ ≤ ‖fderiv ℝ a z‖ * ((1 + ‖w₁‖) * (1 + ‖w₂‖)) := by
        calc ‖fderiv ℝ a z (v w₁ w₂)‖ ≤ ‖fderiv ℝ a z‖ * ‖v w₁ w₂‖ := (fderiv ℝ a z).le_opNorm _
          _ ≤ ‖fderiv ℝ a z‖ * ((1 + ‖w₁‖) * (1 + ‖w₂‖)) := by
              gcongr; have := hnorm_v w₁ w₂; nlinarith [norm_nonneg w₁, norm_nonneg w₂]
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖ * ‖α w₁ w₂ * a z + fderiv ℝ a z (v w₁ w₂)‖
        ≤ ‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖ * ((π * ‖a z‖ + ‖fderiv ℝ a z‖) * ((1 + ‖w₁‖) * (1 + ‖w₂‖))) := by
          gcongr
      _ = (π * ‖a z‖ + ‖fderiv ℝ a z‖) * ((1 + ‖w₁‖) * ‖𝓕 ψ w₁‖ * ((1 + ‖w₂‖) * ‖𝓕 ψ w₂‖)) := by
          ring
  have hT1_zero : ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
      (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ *
        (α w₁ w₂ * a z + fderiv ℝ a z (v w₁ w₂)) = 0 := by
    set I := ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
      (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ * (α w₁ w₂ * a z + fderiv ℝ a z (v w₁ w₂))
    have hneg : I = -I := by
      dsimp only [I]
      conv_lhs =>
        rw [integral_integral_swap (hT1_int.congr (.of_forall fun ⟨_, _⟩ ↦ rfl))]
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun w₁ ↦ ?_)
      dsimp only
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun w₂ ↦ ?_)
      dsimp only
      have hα : α w₂ w₁ = -α w₁ w₂ := by
        dsimp only [α]
        rw [inner_sympJ_left, real_inner_comm w₂ (sympJ n w₁)]
        push_cast; ring
      have hv : v w₂ w₁ = -v w₁ w₂ := by
        dsimp only [v]; rw [← neg_sub w₂ w₁, map_neg, smul_neg]
      rw [add_comm w₂ w₁, hα, hv, map_neg]; ring
    have h2 : (2 : ℂ) * I = 0 := by
      calc (2 : ℂ) * I = I + I := by ring
        _ = -I + I := by nth_rw 1 [hneg]
        _ = 0 := neg_add_cancel I
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hT0_val : ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
      (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ * a z = ψ z * ψ z * a z := by
    have hinv : ∫ w : CoordinateSpace (n + n), (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 ψ w = ψ z := by
      simpa [weylProdLeft_eq, mul_one] using weylProdLeft_one ψ z
    have hsplit : ∀ w₁ : CoordinateSpace (n + n),
        (∫ w₂ : CoordinateSpace (n + n), (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ * a z) =
        ((𝐞 (⟪z, w₁⟫) : ℂ) * 𝓕 ψ w₁ * a z) * ψ z := fun w₁ ↦ by
      rw [← hinv, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w₂ ↦ ?_)
      dsimp only
      rw [inner_add_right, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
    have h1 : (∫ w₁ : CoordinateSpace (n + n),
          ∫ w₂ : CoordinateSpace (n + n), (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ * a z) =
        ∫ w₁ : CoordinateSpace (n + n), ((𝐞 (⟪z, w₁⟫) : ℂ) * 𝓕 ψ w₁ * a z) * ψ z :=
      integral_congr_ae (.of_forall hsplit)
    rw [h1, integral_mul_const, integral_mul_const, hinv]
    ring
  have hW_int : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (𝐞 (⟪z, q.1 + q.2⟫ - (1 / 2 : ℝ) * ⟪sympJ n q.1, q.2⟫) : ℂ) *
        𝓕 ψ q.1 * 𝓕 ψ q.2 * a (z + (1 / 2 : ℝ) • sympJ n (q.2 - q.1))) (volume.prod volume) := by
    have hG := hG₂_int.integral_prod_left
    have heq : (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        (𝐞 (⟪z, q.1 + q.2⟫ - (1 / 2 : ℝ) * ⟪sympJ n q.1, q.2⟫) : ℂ) *
          𝓕 ψ q.1 * 𝓕 ψ q.2 * a (z + (1 / 2 : ℝ) • sympJ n (q.2 - q.1))) =
        fun q ↦ (∫ t in Set.Icc (0 : ℝ) 1, G₂ q.1 q.2 t) +
          ((𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 * a z) +
          ((𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 *
            (α q.1 q.2 * a z + fderiv ℝ a z (v q.1 q.2))) := by
      funext ⟨w₁, w₂⟩; rw [hpt_tay w₁ w₂]; ring
    rw [heq]
    exact (hG.add hT0_int).add hT1_int
  have hRHS_val : (∫ p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ,
        G₂ p.1.1 p.1.2 p.2
        ∂((volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) =
      weylSandwich ψ a ψ z - ψ z * ψ z * a z := by
    rw [hrhs_eq]
    have hsplit2 : (∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
        ∫ t in Set.Icc (0 : ℝ) 1, G₂ w₁ w₂ t) =
        (∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
          (𝐞 (⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) *
            𝓕 ψ w₁ * 𝓕 ψ w₂ * a (z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁))) -
        (∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
          (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ * a z) -
        (∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
          (𝐞 (⟪z, w₁ + w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂ *
            (α w₁ w₂ * a z + fderiv ℝ a z (v w₁ w₂))) := by
      rw [← integral_prod _ hW_int, ← integral_prod _ hT0_int, ← integral_prod _ hT1_int,
        ← integral_prod _ hG₂_int.integral_prod_left]
      have hsub1 : (∫ q, (𝐞 (⟪z, q.1 + q.2⟫ - (1 / 2 : ℝ) * ⟪sympJ n q.1, q.2⟫) : ℂ) *
            𝓕 ψ q.1 * 𝓕 ψ q.2 * a (z + (1 / 2 : ℝ) • sympJ n (q.2 - q.1))
            ∂(volume.prod volume)) -
          (∫ q, (𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 * a z
            ∂(volume.prod volume)) =
          ∫ q, ((𝐞 (⟪z, q.1 + q.2⟫ - (1 / 2 : ℝ) * ⟪sympJ n q.1, q.2⟫) : ℂ) *
              𝓕 ψ q.1 * 𝓕 ψ q.2 * a (z + (1 / 2 : ℝ) • sympJ n (q.2 - q.1)) -
            (𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 * a z) ∂(volume.prod volume) :=
        (integral_sub hW_int hT0_int).symm
      have hWT0_int : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
          (𝐞 (⟪z, q.1 + q.2⟫ - (1 / 2 : ℝ) * ⟪sympJ n q.1, q.2⟫) : ℂ) *
            𝓕 ψ q.1 * 𝓕 ψ q.2 * a (z + (1 / 2 : ℝ) • sympJ n (q.2 - q.1)) -
          (𝐞 (⟪z, q.1 + q.2⟫) : ℂ) * 𝓕 ψ q.1 * 𝓕 ψ q.2 * a z) (volume.prod volume) :=
        hW_int.sub hT0_int
      rw [hsub1, ← integral_sub hWT0_int hT1_int]
      refine integral_congr_ae (.of_forall fun ⟨w₁, w₂⟩ ↦ ?_)
      exact hpt_tay w₁ w₂
    rw [hsplit2, hT0_val, hT1_zero, sub_zero, ← weylSandwich_eq]
  convert hRHS_val.symm using 2
  ext ⟨⟨w₁, w₂⟩, t⟩
  simp only [G₂, α, v, smul_smul]
  congr 4 <;> ring_nf

/-- Position-space rescaled change-of-variables representation of `weylSandwich ψ a ψ z` for
`ψ = schwartzRescaleBump z₀ hρ φ`:
`weylSandwich ψ a ψ z = (2 ρ₀²)^(2n) ∫ P, a(2 z₀ + 2 ρ₀ P - z) * 𝓕 (H P) (2 ρ₀ J (ρ₀ P - (z - z₀)))`
where `H P Q = φ (P + (1/2) Q) * φ (P - (1/2) Q)`. -/
theorem weylSandwich_schwartzRescaleBump_eq_pos {n : ℕ}
    {a : CoordinateSpace (n + n) → ℂ} {Ca : ℝ} {Ma : ℕ}
    (ha_meas : AEStronglyMeasurable a volume)
    (ha_bd : ∀ y, ‖a y‖ ≤ Ca * (1 + ‖y‖) ^ Ma)
    (z₀ : CoordinateSpace (n + n)) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (φ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    weylSandwich (schwartzRescaleBump z₀ hρ φ) a (schwartzRescaleBump z₀ hρ φ) z =
      (((2 * ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) *
        ∫ P : CoordinateSpace (n + n),
          a ((2 : ℝ) • z₀ + (2 * ρ₀) • P - z) *
            ∫ Q : CoordinateSpace (n + n),
              (𝐞 (-⟪Q, (2 * ρ₀) • sympJ n (ρ₀ • P - (z - z₀))⟫) : ℂ) *
                (φ (P + (1 / 2 : ℝ) • Q) * φ (P - (1 / 2 : ℝ) • Q)) := by
  let ψ := schwartzRescaleBump z₀ hρ φ
  rw [weylSandwich_eq_pos ha_meas ha_bd ψ ψ z]
  -- Shift `y₁ = z₀ + u`, `y₂ = z₀ + v`
  have hshift : (∫ y₁ : CoordinateSpace (n + n), ∫ y₂ : CoordinateSpace (n + n),
        ψ y₁ * ψ y₂ * a (y₁ + y₂ - z) * (𝐞 (2 * sympForm (y₁ - z) (y₂ - z)) : ℂ)) =
      ∫ u : CoordinateSpace (n + n), ∫ v : CoordinateSpace (n + n),
        φ (ρ₀⁻¹ • u) * φ (ρ₀⁻¹ • v) * a ((2 : ℝ) • z₀ + u + v - z) *
          (𝐞 (2 * sympForm (u - (z - z₀)) (v - (z - z₀))) : ℂ) := by
    rw [← integral_add_left_eq_self (μ := (volume : Measure (CoordinateSpace (n + n)))) _ z₀]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [← integral_add_left_eq_self (μ := (volume : Measure (CoordinateSpace (n + n)))) _ z₀]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [ψ, schwartzRescaleBump_apply]
    have h1 : z₀ + u - z₀ = u := by module
    have h2 : z₀ + v - z₀ = v := by module
    have h3 : z₀ + u + (z₀ + v) - z = (2 : ℝ) • z₀ + u + v - z := by module
    have h4 : z₀ + u - z = u - (z - z₀) := by module
    have h5 : z₀ + v - z = v - (z - z₀) := by module
    rw [h1, h2, h3, h4, h5]
  rw [hshift]
  -- Rescale `u = ρ₀ • U`, `v = ρ₀ • V`
  have hfin : Module.finrank ℝ (CoordinateSpace (n + n)) = 2 * n := by
    rw [finrank_euclideanSpace_fin]; omega
  have hscale : (∫ u : CoordinateSpace (n + n), ∫ v : CoordinateSpace (n + n),
        φ (ρ₀⁻¹ • u) * φ (ρ₀⁻¹ • v) * a ((2 : ℝ) • z₀ + u + v - z) *
          (𝐞 (2 * sympForm (u - (z - z₀)) (v - (z - z₀))) : ℂ)) =
      (((ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) *
        ∫ U : CoordinateSpace (n + n), ∫ V : CoordinateSpace (n + n),
          φ U * φ V * a ((2 : ℝ) • z₀ + ρ₀ • (U + V) - z) *
            (𝐞 (2 * sympForm (ρ₀ • U - (z - z₀)) (ρ₀ • V - (z - z₀))) : ℂ) := by
    have hsc1 := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace (n + n))))
      (fun u : CoordinateSpace (n + n) ↦ ∫ v : CoordinateSpace (n + n),
        φ (ρ₀⁻¹ • u) * φ (ρ₀⁻¹ • v) * a ((2 : ℝ) • z₀ + u + v - z) *
          (𝐞 (2 * sympForm (u - (z - z₀)) (v - (z - z₀))) : ℂ)) ρ₀
    rw [hfin, abs_of_pos (by positivity : 0 < (ρ₀ ^ (2 * n))⁻¹)] at hsc1
    have hinner : ∀ U : CoordinateSpace (n + n),
        (∫ v : CoordinateSpace (n + n),
          φ (ρ₀⁻¹ • (ρ₀ • U)) * φ (ρ₀⁻¹ • v) * a ((2 : ℝ) • z₀ + ρ₀ • U + v - z) *
            (𝐞 (2 * sympForm (ρ₀ • U - (z - z₀)) (v - (z - z₀))) : ℂ)) =
        ((ρ₀ ^ (2 * n) : ℝ) : ℂ) * ∫ V : CoordinateSpace (n + n),
          φ U * φ V * a ((2 : ℝ) • z₀ + ρ₀ • (U + V) - z) *
            (𝐞 (2 * sympForm (ρ₀ • U - (z - z₀)) (ρ₀ • V - (z - z₀))) : ℂ) := fun U ↦ by
      have hsc2 := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace (n + n))))
        (fun v : CoordinateSpace (n + n) ↦
          φ (ρ₀⁻¹ • (ρ₀ • U)) * φ (ρ₀⁻¹ • v) * a ((2 : ℝ) • z₀ + ρ₀ • U + v - z) *
            (𝐞 (2 * sympForm (ρ₀ • U - (z - z₀)) (v - (z - z₀))) : ℂ)) ρ₀
      rw [hfin, abs_of_pos (by positivity : 0 < (ρ₀ ^ (2 * n))⁻¹)] at hsc2
      have hmul2 := congrArg (fun x : ℂ ↦ ((ρ₀ ^ (2 * n) : ℝ) : ℂ) * x) hsc2
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul] at hmul2
      rw [← hmul2]
      congr 1
      refine integral_congr_ae (.of_forall fun V ↦ ?_)
      simp only [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, smul_add, add_assoc]
    have hmul1 := congrArg (fun x : ℂ ↦ ((ρ₀ ^ (2 * n) : ℝ) : ℂ) * x) hsc1
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul] at hmul1
    rw [← hmul1]
    simp_rw [hinner, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, sq]
  rw [hscale, ← mul_assoc]
  have hpref : ((2 : ℝ) ^ (2 * n) : ℂ) * (((ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) =
      (((2 * ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow]
  rw [hpref]
  congr 1
  -- Change `(U, V) ↦ (P, Q)` with `U = P + (1/2) Q`, `V = P - (1/2) Q` (measure-preserving!).
  have hCa0 : 0 ≤ Ca := by
    have h0 := ha_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let F : CoordinateSpace (n + n) × CoordinateSpace (n + n) → ℂ := fun q ↦
    φ q.1 * φ q.2 * a ((2 : ℝ) • z₀ + ρ₀ • (q.1 + q.2) - z) *
      (𝐞 (2 * sympForm (ρ₀ • q.1 - (z - z₀)) (ρ₀ • q.2 - (z - z₀))) : ℂ)
  have hF_int : Integrable F (volume.prod volume) := by
    let D := fun u : CoordinateSpace (n + n) ↦ (1 + ‖u‖) ^ Ma * ‖φ u‖
    have hD : Integrable D volume := integrable_one_add_norm_pow_mul_schwartz φ Ma
    let K := Ca * (1 + ‖(2 : ℝ) • z₀ - z‖) ^ Ma * (1 + ρ₀) ^ Ma
    refine ((hD.mul_prod hD).const_mul K).mono' ?_ (.of_forall fun ⟨U, V⟩ ↦ ?_)
    · have ha_UV : AEStronglyMeasurable
          (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            a ((2 : ℝ) • z₀ + ρ₀ • (q.1 + q.2) - z)) (volume.prod volume) := by
        have h1 := ha_meas.comp_measurePreserving
          (measurePreserving_add_left volume ((2 : ℝ) • z₀ - z))
        have h2 : AEStronglyMeasurable (fun x : CoordinateSpace (n + n) ↦
            a ((2 : ℝ) • z₀ - z + ρ₀ • x)) volume :=
          h1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hρ.ne')
        have hsh := measurePreserving_prod_add_left (E := CoordinateSpace (n + n))
          (F := CoordinateSpace (n + n)) (g := fun y : CoordinateSpace (n + n) ↦ y) continuous_id
        exact (h2.comp_fst.comp_measurePreserving hsh).congr (.of_forall fun ⟨U, V⟩ ↦ by
          simp only [Function.comp_apply]; congr 1; module)
      have hcont : Continuous fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
          φ q.1 * φ q.2 * (𝐞 (2 * sympForm (ρ₀ • q.1 - (z - z₀)) (ρ₀ • q.2 - (z - z₀))) : ℂ) := by
        have hsf : Continuous fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            sympForm (ρ₀ • q.1 - (z - z₀)) (ρ₀ • q.2 - (z - z₀)) := by
          simp_rw [sympForm_eq]; fun_prop
        exact (((φ.continuous.comp continuous_fst).mul (φ.continuous.comp continuous_snd)).mul
          (Real.continuous_fourierChar.comp (continuous_const.mul hsf) |>.subtype_val))
      exact (ha_UV.mul hcont.aestronglyMeasurable).congr (.of_forall fun q ↦ by
        dsimp only [F, Pi.mul_apply]; ring)
    · simp only [F, D, K, norm_mul, Circle.norm_coe, mul_one]
      have harg : (2 : ℝ) • z₀ + ρ₀ • (U + V) - z = ((2 : ℝ) • z₀ - z) + ρ₀ • (U + V) := by
        module
      have hpeet : (1 + ‖(2 : ℝ) • z₀ + ρ₀ • (U + V) - z‖) ^ Ma ≤
          (1 + ‖(2 : ℝ) • z₀ - z‖) ^ Ma * (1 + ρ₀) ^ Ma *
            ((1 + ‖U‖) ^ Ma * (1 + ‖V‖) ^ Ma) := by
        rw [harg]
        refine (one_add_norm_add_pow_le _ _ Ma).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← mul_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖ρ₀ • (U + V)‖) ?_ Ma
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        have htri := mul_le_mul_of_nonneg_left (norm_add_le U V) hρ.le
        nlinarith [norm_nonneg U, norm_nonneg V, mul_nonneg (norm_nonneg U) (norm_nonneg V),
          mul_nonneg hρ.le (mul_nonneg (norm_nonneg U) (norm_nonneg V))]
      calc ‖φ U‖ * ‖φ V‖ * ‖a ((2 : ℝ) • z₀ + ρ₀ • (U + V) - z)‖
          ≤ ‖φ U‖ * ‖φ V‖ * (Ca * ((1 + ‖(2 : ℝ) • z₀ - z‖) ^ Ma * (1 + ρ₀) ^ Ma *
              ((1 + ‖U‖) ^ Ma * (1 + ‖V‖) ^ Ma))) := by
            gcongr; exact (ha_bd _).trans (mul_le_mul_of_nonneg_left hpeet hCa0)
        _ = Ca * (1 + ‖(2 : ℝ) • z₀ - z‖) ^ Ma * (1 + ρ₀) ^ Ma *
              ((1 + ‖U‖) ^ Ma * ‖φ U‖ * ((1 + ‖V‖) ^ Ma * ‖φ V‖)) := by ring
  let L : CoordinateSpace (n + n) × CoordinateSpace (n + n) →L[ℝ]
      CoordinateSpace (n + n) × CoordinateSpace (n + n) :=
    { toFun := fun q ↦ (q.1 + (1 / 2 : ℝ) • q.2, q.1 - (1 / 2 : ℝ) • q.2)
      map_add' := fun a b ↦ by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
      map_smul' := fun r a ↦ by
        apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module
      cont := by fun_prop }
  let Linv : CoordinateSpace (n + n) × CoordinateSpace (n + n) →L[ℝ]
      CoordinateSpace (n + n) × CoordinateSpace (n + n) :=
    { toFun := fun q ↦ ((1 / 2 : ℝ) • (q.1 + q.2), q.1 - q.2)
      map_add' := fun a b ↦ by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
      map_smul' := fun r a ↦ by
        apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module
      cont := by fun_prop }
  have hL_mp : MeasurePreserving L (volume.prod volume) (volume.prod volume) := by
    let T₁ : CoordinateSpace (n + n) × CoordinateSpace (n + n) →
        CoordinateSpace (n + n) × CoordinateSpace (n + n) := fun q ↦ (q.1 + (1 / 2 : ℝ) • q.2, q.2)
    let T₂ : CoordinateSpace (n + n) × CoordinateSpace (n + n) →
        CoordinateSpace (n + n) × CoordinateSpace (n + n) := fun q ↦ (q.1, -q.2 + q.1)
    have hT₁ := measurePreserving_prod_add_left (E := CoordinateSpace (n + n))
      (F := CoordinateSpace (n + n)) (g := fun s : CoordinateSpace (n + n) ↦ (1 / 2 : ℝ) • s)
      (by fun_prop)
    have hT₂ : MeasurePreserving T₂ (volume.prod volume) (volume.prod volume) := by
      have hneg := (MeasurePreserving.id (volume : Measure (CoordinateSpace (n + n)))).prod
        (Measure.measurePreserving_neg (volume : Measure (CoordinateSpace (n + n))))
      have hsh : MeasurePreserving
          (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦ (q.1, q.2 + q.1))
          (volume.prod volume) (volume.prod volume) := by
        have h1 := measurePreserving_prod_add_left (E := CoordinateSpace (n + n))
          (F := CoordinateSpace (n + n)) (g := fun y : CoordinateSpace (n + n) ↦ y) continuous_id
        have hsw := Measure.measurePreserving_swap
          (μ := (volume : Measure (CoordinateSpace (n + n))))
          (ν := (volume : Measure (CoordinateSpace (n + n))))
        exact (hsw.comp h1).comp hsw
      exact hsh.comp hneg
    have hcomp : (L : CoordinateSpace (n + n) × CoordinateSpace (n + n) → _) = T₂ ∘ T₁ := by
      funext ⟨P, Q⟩
      apply Prod.ext
      · simp only [L, T₁, T₂, Function.comp_apply, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk]
      · simp only [L, T₁, T₂, Function.comp_apply, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk]
        module
    rw [hcomp]; exact hT₂.comp hT₁
  have hL_emb : MeasurableEmbedding L := by
    refine Homeomorph.measurableEmbedding
      { toFun := L, invFun := Linv
        left_inv := fun ⟨P, Q⟩ ↦ by
          apply Prod.ext <;>
            simp only [L, Linv, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
              AddHom.coe_mk] <;>
            module
        right_inv := fun ⟨U, V⟩ ↦ by
          apply Prod.ext <;>
            simp only [L, Linv, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
              AddHom.coe_mk] <;>
            module
        continuous_toFun := L.continuous, continuous_invFun := Linv.continuous }
  have hFL_int : Integrable (fun q ↦ F (L q)) (volume.prod volume) :=
    hL_mp.integrable_comp_of_integrable hF_int
  rw [← integral_prod _ hF_int, ← hL_mp.integral_comp hL_emb F, integral_prod _ hFL_int]
  refine integral_congr_ae (.of_forall fun P ↦ ?_)
  dsimp only [F, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun Q ↦ ?_)
  dsimp only
  have hsum_PQ : (P + (1 / 2 : ℝ) • Q) + (P - (1 / 2 : ℝ) • Q) = (2 : ℝ) • P := by module
  have harg_P : (2 : ℝ) • z₀ + ρ₀ • ((P + (1 / 2 : ℝ) • Q) + (P - (1 / 2 : ℝ) • Q)) - z =
      (2 : ℝ) • z₀ + (2 * ρ₀) • P - z := by rw [hsum_PQ]; module
  have hsf_PQ : 2 * sympForm (ρ₀ • (P + (1 / 2 : ℝ) • Q) - (z - z₀))
      (ρ₀ • (P - (1 / 2 : ℝ) • Q) - (z - z₀)) =
      -⟪Q, (2 * ρ₀) • sympJ n (ρ₀ • P - (z - z₀))⟫ := by
    have hsf_eq : ∀ u v : CoordinateSpace (n + n), sympForm u v = ⟪sympJ n u, v⟫ := fun u v ↦ by
      rw [sympForm_eq, phaseJoin_inner (sympJ n u) v, phaseFst_sympJ, phaseSnd_sympJ,
        inner_neg_left]; ring
    have h1 : ρ₀ • (P + (1 / 2 : ℝ) • Q) - (z - z₀) =
        (ρ₀ • P - (z - z₀)) + (ρ₀ / 2 : ℝ) • Q := by module
    have h2 : ρ₀ • (P - (1 / 2 : ℝ) • Q) - (z - z₀) =
        (ρ₀ • P - (z - z₀)) - (ρ₀ / 2 : ℝ) • Q := by module
    rw [h1, h2]
    generalize (ρ₀ • P - (z - z₀)) = A
    have hgen : ∀ B : CoordinateSpace (n + n),
        2 * sympForm (A + B) (A - B) = -4 * ⟪B, sympJ n A⟫ := fun B ↦ by
      rw [hsf_eq, map_add, inner_add_left, inner_sub_right, inner_sub_right, inner_sympJ_self,
        inner_sympJ_self, zero_sub, sub_zero, inner_sympJ_left B A, real_inner_comm B (sympJ n A)]
      ring
    rw [hgen, inner_smul_left, inner_smul_right, real_inner_comm (sympJ n A) Q]
    simp only [conj_trivial]
    ring
  rw [harg_P, hsf_PQ]; ring

/-- Elementary convexity power bound `(A + B) ^ d ≤ 2 ^ d * (A ^ d + B ^ d)` for `A, B ≥ 0`. -/
theorem add_pow_le_two_pow_mul {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (d : ℕ) :
    (A + B) ^ d ≤ (2 : ℝ) ^ d * (A ^ d + B ^ d) := by
  rcases le_total A B with h | h
  · calc (A + B) ^ d ≤ (B + B) ^ d := by gcongr
      _ = (2 : ℝ) ^ d * B ^ d := by rw [← two_mul, mul_pow]
      _ ≤ (2 : ℝ) ^ d * (A ^ d + B ^ d) := by gcongr; linarith [pow_nonneg hA d]
  · calc (A + B) ^ d ≤ (A + A) ^ d := by gcongr
      _ = (2 : ℝ) ^ d * A ^ d := by rw [← two_mul, mul_pow]
      _ ≤ (2 : ℝ) ^ d * (A ^ d + B ^ d) := by gcongr; linarith [pow_nonneg hB d]

/-- Monomial Fourier moment scaling for `schwartzRescaleBump`. -/
theorem integral_monom_fourier_rescale_le {n : ℕ}
    (z₀ : CoordinateSpace (n + n)) {ρ₀ C_F B_φ : ℝ} (hρ : 0 < ρ₀)
    (hCF0 : 0 ≤ C_F) (hB0 : 0 ≤ B_φ)
    (φ : 𝓢(CoordinateSpace (n + n), ℂ)) {P : ℕ}
    (hCF : ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ P * ‖𝓕 φ ξ‖ ≤ C_F * B_φ)
    {a b : ℕ} (ha : a ≤ P) (hb : b ≤ P) :
    ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
      (‖w₁‖ ^ a * ‖w₂‖ ^ b) *
        (‖𝓕 (schwartzRescaleBump z₀ hρ φ) w₁‖ * ‖𝓕 (schwartzRescaleBump z₀ hρ φ) w₂‖) ≤
      ρ₀⁻¹ ^ (a + b) * (C_F * B_φ) ^ 2 := by
  let ψ := schwartzRescaleBump z₀ hρ φ
  change ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
      (‖w₁‖ ^ a * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖) ≤ _
  have h1 : ∀ m ≤ P, ∫ ξ : CoordinateSpace (n + n), ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤ C_F * B_φ := fun m hm ↦ by
    have hpt : ∀ ξ : CoordinateSpace (n + n),
        ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤ (1 + ‖ξ‖) ^ P * ‖𝓕 φ ξ‖ := fun ξ ↦ by
      gcongr
      calc ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ m := by gcongr; linarith
        _ ≤ (1 + ‖ξ‖) ^ P := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hm
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      (integrable_one_add_norm_pow_mul_schwartz (𝓕 φ) P) (.of_forall hpt)).trans hCF
  have hsplit : ∀ w₁ : CoordinateSpace (n + n),
      (∫ w₂ : CoordinateSpace (n + n),
        (‖w₁‖ ^ a * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)) =
      (‖w₁‖ ^ a * ‖𝓕 ψ w₁‖) * ∫ w₂ : CoordinateSpace (n + n), ‖w₂‖ ^ b * ‖𝓕 ψ w₂‖ := fun w₁ ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w₂ ↦ ?_)
    ring
  simp_rw [hsplit, integral_mul_const]
  rw [integral_norm_pow_mul_fourier_schwartzRescaleBump z₀ hρ φ a,
    integral_norm_pow_mul_fourier_schwartzRescaleBump z₀ hρ φ b]
  have hIa0 : 0 ≤ ∫ ξ : CoordinateSpace (n + n), ‖ξ‖ ^ a * ‖𝓕 φ ξ‖ :=
    integral_nonneg fun _ ↦ by positivity
  have hIb0 : 0 ≤ ∫ ξ : CoordinateSpace (n + n), ‖ξ‖ ^ b * ‖𝓕 φ ξ‖ :=
    integral_nonneg fun _ ↦ by positivity
  calc (ρ₀⁻¹ ^ a * ∫ ξ, ‖ξ‖ ^ a * ‖𝓕 φ ξ‖) * (ρ₀⁻¹ ^ b * ∫ ξ, ‖ξ‖ ^ b * ‖𝓕 φ ξ‖)
      = ρ₀⁻¹ ^ (a + b) * ((∫ ξ, ‖ξ‖ ^ a * ‖𝓕 φ ξ‖) * (∫ ξ, ‖ξ‖ ^ b * ‖𝓕 φ ξ‖)) := by
        rw [pow_add]; ring
    _ ≤ ρ₀⁻¹ ^ (a + b) * ((C_F * B_φ) * (C_F * B_φ)) := by
        gcongr
        · exact h1 a ha
        · exact h1 b hb
    _ = ρ₀⁻¹ ^ (a + b) * (C_F * B_φ) ^ 2 := by ring

/-- Sum-power monomial Fourier moment scaling for `schwartzRescaleBump`. -/
theorem integral_sum_pow_monom_fourier_rescale_le {n : ℕ}
    (z₀ : CoordinateSpace (n + n)) {ρ₀ C_F B_φ : ℝ} (hρ : 0 < ρ₀)
    (hCF0 : 0 ≤ C_F) (hB0 : 0 ≤ B_φ)
    (φ : 𝓢(CoordinateSpace (n + n), ℂ)) {P : ℕ}
    (hCF : ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ P * ‖𝓕 φ ξ‖ ≤ C_F * B_φ)
    {r a b : ℕ} (hra : r + a ≤ P) (hrb : r + b ≤ P) :
    ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
      ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ b) *
        (‖𝓕 (schwartzRescaleBump z₀ hρ φ) w₁‖ * ‖𝓕 (schwartzRescaleBump z₀ hρ φ) w₂‖) ≤
      (2 : ℝ) ^ (r + 1) * ρ₀⁻¹ ^ (r + a + b) * (C_F * B_φ) ^ 2 := by
  let ψ := schwartzRescaleBump z₀ hρ φ
  have hint_m : ∀ p q : ℕ, Integrable (fun z : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (‖z.1‖ ^ p * ‖z.2‖ ^ q) * (‖𝓕 ψ z.1‖ * ‖𝓕 ψ z.2‖)) (volume.prod volume) := fun p q ↦ by
    have h1 : Integrable (fun w : CoordinateSpace (n + n) ↦ ‖w‖ ^ p * ‖𝓕 ψ w‖) volume := by
      refine (integrable_one_add_norm_pow_mul_schwartz (𝓕 ψ) p).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr; linarith
    have h2 : Integrable (fun w : CoordinateSpace (n + n) ↦ ‖w‖ ^ q * ‖𝓕 ψ w‖) volume := by
      refine (integrable_one_add_norm_pow_mul_schwartz (𝓕 ψ) q).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr; linarith
    exact (h1.mul_prod h2).congr (.of_forall fun ⟨w₁, w₂⟩ ↦ by ring)
  have hint_rhs := ((hint_m (r + a) b).add (hint_m a (r + b))).const_mul ((2 : ℝ) ^ r)
  have hle_pt : ∀ w₁ w₂ : CoordinateSpace (n + n),
      ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖) ≤
      (2 : ℝ) ^ r * ((‖w₁‖ ^ (r + a) * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖) +
        (‖w₁‖ ^ a * ‖w₂‖ ^ (r + b)) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)) := fun w₁ w₂ ↦ by
    have hpow := add_pow_le_two_pow_mul (norm_nonneg w₁) (norm_nonneg w₂) r
    calc ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)
        ≤ ((2 : ℝ) ^ r * (‖w₁‖ ^ r + ‖w₂‖ ^ r) * ‖w₁‖ ^ a * ‖w₂‖ ^ b) *
            (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖) := by gcongr
      _ = (2 : ℝ) ^ r * ((‖w₁‖ ^ (r + a) * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖) +
            (‖w₁‖ ^ a * ‖w₂‖ ^ (r + b)) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)) := by
          rw [pow_add, pow_add]; ring
  have hdom_lhs : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a * ‖q.2‖ ^ b) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖))
      (volume.prod volume) :=
    hint_rhs.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (.of_forall fun ⟨w₁, w₂⟩ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle_pt w₁ w₂)
  calc ∫ w₁, ∫ w₂, ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)
      = ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
          ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a * ‖q.2‖ ^ b) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)
          ∂(volume.prod volume) :=
        (integral_prod _ hdom_lhs).symm
    _ ≤ ∫ q : CoordinateSpace (n + n) × CoordinateSpace (n + n),
          (2 : ℝ) ^ r * ((‖q.1‖ ^ (r + a) * ‖q.2‖ ^ b) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖) +
            (‖q.1‖ ^ a * ‖q.2‖ ^ (r + b)) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖))
          ∂(volume.prod volume) :=
        integral_mono hdom_lhs hint_rhs fun ⟨w₁, w₂⟩ ↦ hle_pt w₁ w₂
    _ = (2 : ℝ) ^ r * ((∫ w₁, ∫ w₂, (‖w₁‖ ^ (r + a) * ‖w₂‖ ^ b) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)) +
          (∫ w₁, ∫ w₂, (‖w₁‖ ^ a * ‖w₂‖ ^ (r + b)) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖))) := by
        rw [integral_const_mul, integral_add (hint_m (r + a) b) (hint_m a (r + b)),
          integral_prod _ (hint_m (r + a) b), integral_prod _ (hint_m a (r + b))]
    _ ≤ (2 : ℝ) ^ r * (ρ₀⁻¹ ^ (r + a + b) * (C_F * B_φ) ^ 2 +
          ρ₀⁻¹ ^ (a + (r + b)) * (C_F * B_φ) ^ 2) := by
        gcongr
        · exact integral_monom_fourier_rescale_le z₀ hρ hCF0 hB0 φ hCF hra (by omega)
        · exact integral_monom_fourier_rescale_le z₀ hρ hCF0 hB0 φ hCF (by omega) hrb
    _ = (2 : ℝ) ^ (r + 1) * ρ₀⁻¹ ^ (r + a + b) * (C_F * B_φ) ^ 2 := by
        rw [show a + (r + b) = r + a + b by omega, pow_succ]; ring

/-- Pointwise derivative bound for `z ↦ D^m f (z + w) (v, ..., v)` for any real normed codomain
`F` (including `ℂ`). -/
theorem norm_iteratedFDeriv_apply_const_le_normed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {m j : ℕ} (hf : ContDiff ℝ ((j + m : ℕ) : ℕ∞) f) (v w x : E) :
    ‖iteratedFDeriv ℝ j (fun z ↦ iteratedFDeriv ℝ m f (z + w) (fun _ ↦ v)) x‖ ≤
      ‖v‖ ^ m * ‖iteratedFDeriv ℝ (j + m) f (x + w)‖ := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F (fun _ ↦ v)
  have hL : ‖L‖ ≤ ‖v‖ ^ m := by
    refine L.opNorm_le_bound (pow_nonneg (norm_nonneg v) m) fun M ↦ ?_
    simpa [L, mul_comm] using M.le_opNorm (fun _ : Fin m ↦ v)
  have hshift : ContDiff ℝ (j : ℕ∞) (fun z ↦ iteratedFDeriv ℝ m f (z + w)) := by
    have hdm : ContDiff ℝ (j : ℕ∞) (iteratedFDeriv ℝ m f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast le_rfl)
    exact hdm.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun z ↦ iteratedFDeriv ℝ m f (z + w) (fun _ ↦ v)) =
      L ∘ (fun z ↦ iteratedFDeriv ℝ m f (z + w)) := rfl
  rw [hcomp]
  calc ‖iteratedFDeriv ℝ j (L ∘ fun z ↦ iteratedFDeriv ℝ m f (z + w)) x‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (fun z ↦ iteratedFDeriv ℝ m f (z + w)) x‖ :=
        L.norm_iteratedFDeriv_comp_left hshift.contDiffAt le_rfl
    _ = ‖L‖ * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ m f) (x + w)‖ := by
        rw [iteratedFDeriv_comp_add_right]
    _ = ‖L‖ * ‖iteratedFDeriv ℝ (j + m) f (x + w)‖ := by
        rw [norm_iteratedFDeriv_iteratedFDeriv]
    _ ≤ ‖v‖ ^ m * ‖iteratedFDeriv ℝ (j + m) f (x + w)‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- Elementary binomial-sum domination used for both local ball domination and integrability of the
on-support Weyl sandwich remainder. -/
theorem sum_choose_taylor_bracket_le {k N : ℕ} (hk : k ≤ N) {x y A : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (d₀ d₁ d₂ : ℕ → ℝ)
    (hd₀ : ∀ i ∈ Finset.range (k + 1), 0 ≤ d₀ i ∧ d₀ i ≤ A * ((1 + x) ^ 4 * (1 + y) ^ 4))
    (hd₁ : ∀ i ∈ Finset.range (k + 1), 0 ≤ d₁ i ∧ d₁ i ≤ A * ((1 + x) ^ 4 * (1 + y) ^ 4))
    (hd₂ : ∀ i ∈ Finset.range (k + 1), 0 ≤ d₂ i ∧ d₂ i ≤ A * ((1 + x) ^ 4 * (1 + y) ^ 4)) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π * (x + y)) ^ i *
        ((π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i + (x + y) ^ 2 * d₂ i) ≤
      (2 : ℝ) ^ N * (2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
        ((1 + x) ^ (N + 8) * (1 + y) ^ (N + 8)) := by
  have hS : x + y ≤ (1 + x) * (1 + y) := by nlinarith
  have hP : x * y ≤ (1 + x) * (1 + y) := by nlinarith
  have hπxy : π * x * y ≤ π * ((1 + x) * (1 + y)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP Real.pi_pos.le
  have h1xy : (1 : ℝ) ≤ (1 + x) * (1 + y) := by nlinarith
  have h46 : ((1 + x) * (1 + y)) ^ 2 * ((1 + x) ^ 4 * (1 + y) ^ 4) ≤
      (1 + x) ^ 8 * (1 + y) ^ 8 := by
    rw [mul_pow]
    have hx6 : (1 + x) ^ 2 * (1 + x) ^ 4 ≤ (1 + x) ^ 8 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have hy6 : (1 + y) ^ 2 * (1 + y) ^ 4 ≤ (1 + y) ^ 8 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (1 + x) ^ 2 * (1 + y) ^ 2 * ((1 + x) ^ 4 * (1 + y) ^ 4)
        = ((1 + x) ^ 2 * (1 + x) ^ 4) * ((1 + y) ^ 2 * (1 + y) ^ 4) := by ring
      _ ≤ (1 + x) ^ 8 * (1 + y) ^ 8 := by gcongr
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (2 * π * (x + y)) ^ i *
        ((π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i + (x + y) ^ 2 * d₂ i) ≤
      (k.choose i : ℝ) * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
        ((1 + x) ^ (N + 8) * (1 + y) ^ (N + 8))) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hiN : i ≤ N := by omega
    have h2pi : (2 * π * (x + y)) ^ i ≤
        (2 * π + 1) ^ N * ((1 + x) ^ N * (1 + y) ^ N) := by
      rw [mul_pow (2 * π), ← mul_pow (1 + x)]
      have h1 : (2 * π) ^ i ≤ (2 * π + 1) ^ N :=
        (pow_le_pow_left₀ (by positivity) (by linarith) i).trans
          (pow_le_pow_right₀ (by linarith [Real.pi_pos]) hiN)
      have h2 : (x + y) ^ i ≤ ((1 + x) * (1 + y)) ^ N :=
        (pow_le_pow_left₀ (by positivity) hS i).trans (pow_le_pow_right₀ h1xy hiN)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have h0 : (π * x * y) ^ 2 * d₀ i ≤ π ^ 2 * A * ((1 + x) ^ 8 * (1 + y) ^ 8) := by
      have hd := (hd₀ i (Finset.mem_range.2 hi)).2
      have h0nn := (hd₀ i (Finset.mem_range.2 hi)).1
      calc (π * x * y) ^ 2 * d₀ i
          ≤ (π * ((1 + x) * (1 + y))) ^ 2 * (A * ((1 + x) ^ 4 * (1 + y) ^ 4)) := by gcongr
        _ = π ^ 2 * A * (((1 + x) * (1 + y)) ^ 2 * ((1 + x) ^ 4 * (1 + y) ^ 4)) := by
            rw [mul_pow]; ring
        _ ≤ π ^ 2 * A * ((1 + x) ^ 8 * (1 + y) ^ 8) := by gcongr
    have h1 : 2 * (π * x * y) * (x + y) * d₁ i ≤
        2 * π * A * ((1 + x) ^ 8 * (1 + y) ^ 8) := by
      have hd := (hd₁ i (Finset.mem_range.2 hi)).2
      have h1nn := (hd₁ i (Finset.mem_range.2 hi)).1
      calc 2 * (π * x * y) * (x + y) * d₁ i
          ≤ 2 * (π * ((1 + x) * (1 + y))) * ((1 + x) * (1 + y)) *
              (A * ((1 + x) ^ 4 * (1 + y) ^ 4)) := by gcongr
        _ = 2 * π * A * (((1 + x) * (1 + y)) ^ 2 * ((1 + x) ^ 4 * (1 + y) ^ 4)) := by ring
        _ ≤ 2 * π * A * ((1 + x) ^ 8 * (1 + y) ^ 8) := by gcongr
    have h2 : (x + y) ^ 2 * d₂ i ≤ A * ((1 + x) ^ 8 * (1 + y) ^ 8) := by
      have hd := (hd₂ i (Finset.mem_range.2 hi)).2
      have h2nn := (hd₂ i (Finset.mem_range.2 hi)).1
      calc (x + y) ^ 2 * d₂ i
          ≤ ((1 + x) * (1 + y)) ^ 2 * (A * ((1 + x) ^ 4 * (1 + y) ^ 4)) := by gcongr
        _ = A * (((1 + x) * (1 + y)) ^ 2 * ((1 + x) ^ 4 * (1 + y) ^ 4)) := by ring
        _ ≤ A * ((1 + x) ^ 8 * (1 + y) ^ 8) := by gcongr
    have hbr : (π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i +
          (x + y) ^ 2 * d₂ i ≤ A * (π ^ 2 + 2 * π + 1) * ((1 + x) ^ 8 * (1 + y) ^ 8) := by
      linarith
    have hbr_nn : 0 ≤ (π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i +
        (x + y) ^ 2 * d₂ i := by
      have h0nn := (hd₀ i (Finset.mem_range.2 hi)).1
      have h1nn := (hd₁ i (Finset.mem_range.2 hi)).1
      have h2nn := (hd₂ i (Finset.mem_range.2 hi)).1
      positivity
    calc (k.choose i : ℝ) * (2 * π * (x + y)) ^ i *
            ((π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i + (x + y) ^ 2 * d₂ i)
        ≤ (k.choose i : ℝ) * ((2 * π + 1) ^ N * ((1 + x) ^ N * (1 + y) ^ N)) *
            (A * (π ^ 2 + 2 * π + 1) * ((1 + x) ^ 8 * (1 + y) ^ 8)) := by gcongr
      _ = (k.choose i : ℝ) * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
            ((1 + x) ^ (N + 8) * (1 + y) ^ (N + 8))) := by
          rw [pow_add, pow_add]; ring
  calc ∑ i ∈ Finset.range (k + 1), _
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
            ((1 + x) ^ (N + 8) * (1 + y) ^ (N + 8))) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
          ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
            ((1 + x) ^ (N + 8) * (1 + y) ^ (N + 8))) := by
        rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ k * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
          ((1 + x) ^ (N + 8) * (1 + y) ^ (N + 8))) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_cast
    _ ≤ (2 : ℝ) ^ N * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
          ((1 + x) ^ (N + 8) * (1 + y) ^ (N + 8))) := by
        gcongr; exact one_le_two
    _ = _ := by ring

end WeylSandwichLocalization

end TauCeti.Symbol
