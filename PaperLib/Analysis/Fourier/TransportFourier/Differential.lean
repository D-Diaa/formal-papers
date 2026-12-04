module

public import PaperLib.Analysis.Fourier.TransportFourier.Transform

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Differentiation Quasi-Multiplier Identity for the Transport Fourier Transform

For an increasing $C^2$ diffeomorphism $\rho : \mathbb{R} \to (0, \infty)$ with inverse
$\rho^{-1}$, differentiating under the weighted transport Fourier integral
$$(\mathcal{F}_{\rho, s} S)(\xi)
  = \int_0^\infty e^{(-2\xi i + s)\pi \rho^{-1}(x)} (\rho^{-1})'(x)\,S(x)\,dx$$
and integrating by parts on $(0, \infty)$ yields the quasi-multiplier identity
$$(\mathcal{F}_{\rho, s} S')(\xi)
  = (2\xi i - s)\pi \, \mathcal{F}_{\rho, s}\bigl((\rho^{-1})' S\bigr)(\xi)
    - \mathcal{F}_{\rho, s}\bigl(\ell_\rho S\bigr)(\xi),$$
where $\ell_\rho(x) \coloneqq (\rho^{-1})''(x) / (\rho^{-1})'(x)$ is the logarithmic derivative
of $(\rho^{-1})'$. In the exponential specialization $\rho(t) = e^t$, $\ell_{\exp}(x) = -x^{-1}$
and the identity simplifies to
$$(\mathcal{F}_{\exp, s} S')(\xi)
  = \bigl((2\xi i - s)\pi + 1\bigr)\,\mathcal{F}_{\exp, s}(x^{-1} S)(\xi).$$

## Main declarations

- `PaperLib.MeasureTheory.transportLogDeriv`: the logarithmic derivative
  $\ell_\rho(x) = (\rho^{-1})''(x) \cdot ((\rho^{-1})'(x))^{-1}$ of $(\rho^{-1})'$, with
  continuity on `(0, ∞)` and specialization $\ell_{\exp}(x) = -x^{-1}$.
- `PaperLib.MeasureTheory.IsTransportDiffRegular`: boundary-decaying differentiable regularity
  predicate on `(0, ∞)` ensuring validity of integration by parts against the transport Fourier
  kernel.
- `PaperLib.MeasureTheory.transportFourier_deriv_eq`: the general transport Fourier differentiation
  quasi-multiplier formula.
- `PaperLib.MeasureTheory.transportFourier_deriv_exp_eq`: specialization at $\rho = \exp$.
- `PaperLib.MeasureTheory.transportFourierₗᵢ_deriv_eq`: almost-everywhere $L^2$ Plancherel
  version.
- `PaperLib.MeasureTheory.exists_isTransportDiffRegular_ne_zero`,
  `PaperLib.MeasureTheory.not_isTransportDiffRegular_zero_const_one`,
  `PaperLib.MeasureTheory.not_isTransportDiffRegular_exp_const_one`: examples and non-examples of
  `IsTransportDiffRegular`.
-/

public section

open Filter MeasureTheory Set Real Complex
open scoped Topology ENNReal Interval

namespace PaperLib.MeasureTheory

/-! ### Logarithmic derivative of $(\rho^{-1})'$ -/

section LogDeriv

/-- Logarithmic derivative $\ell_\rho(x) = (\rho^{-1})''(x) \cdot ((\rho^{-1})'(x))^{-1}$ of
`deriv ρ.invFun` on `(0, ∞)`. -/
noncomputable def transportLogDeriv (ρ : TransportOrderIso) (x : ℝ) : ℝ :=
  deriv (deriv ρ.invFun) x * (deriv ρ.invFun x)⁻¹

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportLogDeriv`. -/
theorem transportLogDeriv_def (ρ : TransportOrderIso) (x : ℝ) :
    transportLogDeriv ρ x = deriv (deriv ρ.invFun) x * (deriv ρ.invFun x)⁻¹ :=
  by rfl

/-- `transportLogDeriv ρ` is continuous on `(0, ∞)`. -/
theorem continuousOn_transportLogDeriv (ρ : TransportOrderIso) :
    ContinuousOn (transportLogDeriv ρ) (Set.Ioi 0) := by
  have h2 : ContinuousOn (deriv (deriv ρ.invFun)) (Set.Ioi 0) :=
    (ρ.contDiffOn_deriv_invFun.deriv_of_isOpen isOpen_Ioi
      (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hinv : ContinuousOn (fun x : ℝ ↦ (deriv ρ.invFun x)⁻¹) (Set.Ioi 0) :=
    ρ.continuousOn_deriv_invFun.inv₀ fun _ hx ↦ ρ.deriv_invFun_ne_zero hx
  exact h2.mul hinv

/-- At $\rho = \exp$, `transportLogDeriv TransportOrderIso.exp x = -x⁻¹` for all `x > 0`. -/
@[simp]
theorem transportLogDeriv_exp {x : ℝ} (hx : 0 < x) :
    transportLogDeriv TransportOrderIso.exp x = -x⁻¹ := by
  have heq : deriv TransportOrderIso.exp.invFun =ᶠ[𝓝 x] fun y : ℝ ↦ y⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y _
    rw [TransportOrderIso.exp_invFun_eq, Real.deriv_log]
  have hd2 : deriv (deriv TransportOrderIso.exp.invFun) x = -(x ^ 2)⁻¹ := by
    rw [heq.deriv_eq, (hasDerivAt_inv hx.ne').deriv]
  rw [transportLogDeriv_def, hd2, TransportOrderIso.exp_invFun_eq, Real.deriv_log, inv_inv]
  field_simp [hx.ne']

end LogDeriv

/-! ### Boundary-decaying differentiable regularity on `(0, ∞)` -/

section Regularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Boundary-decaying differentiable regularity on `(0, ∞)` for a function `S : ℝ → F` with
respect to `(ρ, s)`, ensuring integrability and vanishing boundary terms in the transport
Fourier integration-by-parts formula. -/
structure IsTransportDiffRegular (ρ : TransportOrderIso) (s : ℝ) (S : ℝ → F) : Prop where
  /-- `S` is differentiable everywhere on `(0, ∞)`. -/
  differentiableOn : DifferentiableOn ℝ S (Set.Ioi 0)
  /-- Weighted boundary decay `e^{π s ρ⁻¹(x)} (ρ⁻¹)'(x) • S(x) → 0` as `x → 0⁺`. -/
  tendsto_zero :
    Tendsto (fun x : ℝ ↦ (Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) • S x)
      (𝓝[>] 0) (𝓝 0)
  /-- Weighted boundary decay `e^{π s ρ⁻¹(x)} (ρ⁻¹)'(x) • S(x) → 0` as `x → +∞`. -/
  tendsto_atTop :
    Tendsto (fun x : ℝ ↦ (Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) • S x)
      atTop (𝓝 0)
  /-- Weighted pullback integrability of `deriv S`. -/
  integrable_deriv : Integrable (transportWeightedPullback ρ s (deriv S)) volume
  /-- Weighted pullback integrability of `(ρ⁻¹)' • S`. -/
  integrable_mul_deriv :
    Integrable (transportWeightedPullback ρ s (fun x : ℝ ↦ deriv ρ.invFun x • S x)) volume
  /-- Weighted pullback integrability of `transportLogDeriv ρ • S`. -/
  integrable_mul_logDeriv :
    Integrable (transportWeightedPullback ρ s (fun x : ℝ ↦ transportLogDeriv ρ x • S x)) volume

namespace IsTransportDiffRegular

/-- A function satisfying `IsTransportDiffRegular ρ s S` is continuous on `(0, ∞)`. -/
theorem continuousOn {ρ : TransportOrderIso} {s : ℝ} {S : ℝ → F}
    (hS : IsTransportDiffRegular ρ s S) : ContinuousOn S (Set.Ioi 0) :=
  hS.differentiableOn.continuousOn

/-- A function satisfying `IsTransportDiffRegular ρ s S` is differentiable at every `x > 0`. -/
theorem differentiableAt {ρ : TransportOrderIso} {s : ℝ} {S : ℝ → F}
    (hS : IsTransportDiffRegular ρ s S) {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ S x :=
  (hS.differentiableOn x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)

/-- At every `x > 0`, `S` has derivative `deriv S x`. -/
theorem hasDerivAt {ρ : TransportOrderIso} {s : ℝ} {S : ℝ → F}
    (hS : IsTransportDiffRegular ρ s S) {x : ℝ} (hx : 0 < x) : HasDerivAt S (deriv S x) x :=
  (hS.differentiableAt hx).hasDerivAt

/-- The zero function satisfies `IsTransportDiffRegular ρ s 0`. -/
theorem zero (ρ : TransportOrderIso) (s : ℝ) :
    IsTransportDiffRegular ρ s (0 : ℝ → F) where
  differentiableOn := differentiableOn_const 0
  tendsto_zero := by simpa only [Pi.zero_apply, smul_zero] using tendsto_const_nhds
  tendsto_atTop := by simpa only [Pi.zero_apply, smul_zero] using tendsto_const_nhds
  integrable_deriv := by
    rw [deriv_zero, transportWeightedPullback_zero]
    exact integrable_zero ℝ F volume
  integrable_mul_deriv := by
    have h : (fun x : ℝ ↦ deriv ρ.invFun x • (0 : ℝ → F) x) = 0 := by ext x; simp
    rw [h, transportWeightedPullback_zero]
    exact integrable_zero ℝ F volume
  integrable_mul_logDeriv := by
    have h : (fun x : ℝ ↦ transportLogDeriv ρ x • (0 : ℝ → F) x) = 0 := by ext x; simp
    rw [h, transportWeightedPullback_zero]
    exact integrable_zero ℝ F volume

/-- Sum of two functions in `IsTransportDiffRegular ρ s` belongs to `IsTransportDiffRegular ρ s`. -/
theorem add {ρ : TransportOrderIso} {s : ℝ} {S₁ S₂ : ℝ → F}
    (h₁ : IsTransportDiffRegular ρ s S₁) (h₂ : IsTransportDiffRegular ρ s S₂) :
    IsTransportDiffRegular ρ s (S₁ + S₂) where
  differentiableOn := h₁.differentiableOn.add h₂.differentiableOn
  tendsto_zero := by
    simpa only [Pi.add_apply, smul_add, add_zero] using h₁.tendsto_zero.add h₂.tendsto_zero
  tendsto_atTop := by
    simpa only [Pi.add_apply, smul_add, add_zero] using h₁.tendsto_atTop.add h₂.tendsto_atTop
  integrable_deriv := by
    refine (h₁.integrable_deriv.add h₂.integrable_deriv).congr (ae_of_all _ fun t ↦ ?_)
    have ht := ρ.toFun_pos t
    rw [Pi.add_apply, transportWeightedPullback_apply, transportWeightedPullback_apply,
      transportWeightedPullback_apply, ← smul_add,
      deriv_add (h₁.differentiableAt ht) (h₂.differentiableAt ht)]
  integrable_mul_deriv := by
    have h : (fun x : ℝ ↦ deriv ρ.invFun x • (S₁ + S₂) x) =
        (fun x : ℝ ↦ deriv ρ.invFun x • S₁ x) + (fun x : ℝ ↦ deriv ρ.invFun x • S₂ x) := by
      ext x; simp [smul_add]
    rw [h, transportWeightedPullback_add]
    exact h₁.integrable_mul_deriv.add h₂.integrable_mul_deriv
  integrable_mul_logDeriv := by
    have h : (fun x : ℝ ↦ transportLogDeriv ρ x • (S₁ + S₂) x) =
        (fun x : ℝ ↦ transportLogDeriv ρ x • S₁ x) +
          (fun x : ℝ ↦ transportLogDeriv ρ x • S₂ x) := by
      ext x; simp [smul_add]
    rw [h, transportWeightedPullback_add]
    exact h₁.integrable_mul_logDeriv.add h₂.integrable_mul_logDeriv

/-- Difference of two functions in `IsTransportDiffRegular ρ s` belongs to
`IsTransportDiffRegular ρ s`. -/
theorem sub {ρ : TransportOrderIso} {s : ℝ} {S₁ S₂ : ℝ → F}
    (h₁ : IsTransportDiffRegular ρ s S₁) (h₂ : IsTransportDiffRegular ρ s S₂) :
    IsTransportDiffRegular ρ s (S₁ - S₂) where
  differentiableOn := h₁.differentiableOn.sub h₂.differentiableOn
  tendsto_zero := by
    simpa only [Pi.sub_apply, smul_sub, sub_zero] using h₁.tendsto_zero.sub h₂.tendsto_zero
  tendsto_atTop := by
    simpa only [Pi.sub_apply, smul_sub, sub_zero] using h₁.tendsto_atTop.sub h₂.tendsto_atTop
  integrable_deriv := by
    refine (h₁.integrable_deriv.sub h₂.integrable_deriv).congr (ae_of_all _ fun t ↦ ?_)
    have ht := ρ.toFun_pos t
    rw [Pi.sub_apply, transportWeightedPullback_apply, transportWeightedPullback_apply,
      transportWeightedPullback_apply, ← smul_sub,
      deriv_sub (h₁.differentiableAt ht) (h₂.differentiableAt ht)]
  integrable_mul_deriv := by
    have h : (fun x : ℝ ↦ deriv ρ.invFun x • (S₁ - S₂) x) =
        (fun x : ℝ ↦ deriv ρ.invFun x • S₁ x) - (fun x : ℝ ↦ deriv ρ.invFun x • S₂ x) := by
      ext x; simp [smul_sub]
    rw [h, transportWeightedPullback_sub]
    exact h₁.integrable_mul_deriv.sub h₂.integrable_mul_deriv
  integrable_mul_logDeriv := by
    have h : (fun x : ℝ ↦ transportLogDeriv ρ x • (S₁ - S₂) x) =
        (fun x : ℝ ↦ transportLogDeriv ρ x • S₁ x) -
          (fun x : ℝ ↦ transportLogDeriv ρ x • S₂ x) := by
      ext x; simp [smul_sub]
    rw [h, transportWeightedPullback_sub]
    exact h₁.integrable_mul_logDeriv.sub h₂.integrable_mul_logDeriv

/-- Scalar multiple of a function in `IsTransportDiffRegular ρ s` belongs to
`IsTransportDiffRegular ρ s`. -/
theorem smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {ρ : TransportOrderIso} {s : ℝ} (c : 𝕜) {S : ℝ → F} (hS : IsTransportDiffRegular ρ s S) :
    IsTransportDiffRegular ρ s (c • S) where
  differentiableOn := hS.differentiableOn.const_smul c
  tendsto_zero := by
    have h := (continuous_const_smul c).continuousAt.tendsto.comp hS.tendsto_zero
    simpa only [Function.comp_def, Pi.smul_apply, smul_comm, smul_zero] using h
  tendsto_atTop := by
    have h := (continuous_const_smul c).continuousAt.tendsto.comp hS.tendsto_atTop
    simpa only [Function.comp_def, Pi.smul_apply, smul_comm, smul_zero] using h
  integrable_deriv := by
    have : SMulCommClass 𝕜 ℝ F := SMulCommClass.symm ℝ 𝕜 F
    refine (hS.integrable_deriv.smul c).congr (ae_of_all _ fun t ↦ ?_)
    rw [Pi.smul_apply, transportWeightedPullback_apply, transportWeightedPullback_apply,
      deriv_const_smul _ (hS.differentiableAt (ρ.toFun_pos t)), smul_comm]
  integrable_mul_deriv := by
    have : SMulCommClass 𝕜 ℝ F := SMulCommClass.symm ℝ 𝕜 F
    have h : (fun x : ℝ ↦ deriv ρ.invFun x • (c • S) x) =
        c • fun x : ℝ ↦ deriv ρ.invFun x • S x := by
      ext x
      simp only [Pi.smul_apply]
      exact smul_comm (deriv ρ.invFun x) c (S x)
    rw [h, transportWeightedPullback_smul]
    exact hS.integrable_mul_deriv.smul c
  integrable_mul_logDeriv := by
    have : SMulCommClass 𝕜 ℝ F := SMulCommClass.symm ℝ 𝕜 F
    have h : (fun x : ℝ ↦ transportLogDeriv ρ x • (c • S) x) =
        c • fun x : ℝ ↦ transportLogDeriv ρ x • S x := by
      ext x
      simp only [Pi.smul_apply]
      exact smul_comm (transportLogDeriv ρ x) c (S x)
    rw [h, transportWeightedPullback_smul]
    exact hS.integrable_mul_logDeriv.smul c

private lemma integrable_pullback_of_support_subset_Icc {ρ : TransportOrderIso} {s a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {g : ℝ → F} (hcont : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → g x = 0) :
    Integrable (transportWeightedPullback ρ s g) volume := by
  let ta : ℝ := ρ.invFun a
  let tb : ℝ := ρ.invFun b
  have hmaps : MapsTo ρ.toFun (Set.Icc ta tb) (Set.Icc a b) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · calc
        a = ρ.toFun ta := (ρ.right_inv ha).symm
        _ ≤ ρ.toFun t := ρ.strictMono_toFun.monotone ht.1
    · calc
        ρ.toFun t ≤ ρ.toFun tb := ρ.strictMono_toFun.monotone ht.2
        _ = b := ρ.right_inv (ha.trans_le hab)
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (Real.pi * s * t)) (Set.Icc ta tb) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have heq_pull : ((fun t : ℝ ↦ Real.exp (Real.pi * s * t)) • (g ∘ ρ.toFun)) =
      transportWeightedPullback ρ s g := by
    ext t
    rw [Pi.smul_apply', Function.comp_apply, transportWeightedPullback_apply]
  have hint_on : IntegrableOn (transportWeightedPullback ρ s g) (Set.Icc ta tb) volume := by
    rw [← heq_pull]
    exact (hexp.smul (hcont.comp ρ.continuous_toFun.continuousOn hmaps)).integrableOn_Icc
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc ta tb)]
  refine hint_on.union (integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Icc.compl)
  have hx : ρ.toFun t ∉ Set.Icc a b := by
    intro hmem
    apply ht
    have hlt : ta ≤ t := by
      have := ρ.strictMonoOn_invFun.monotoneOn ha (ha.trans_le hmem.1) hmem.1
      rwa [ρ.left_inv] at this
    have hgt : t ≤ tb := by
      have := ρ.strictMonoOn_invFun.monotoneOn (ha.trans_le hmem.1) (ha.trans_le hab) hmem.2
      rwa [ρ.left_inv] at this
    exact ⟨hlt, hgt⟩
  rw [transportWeightedPullback_apply, hsupp _ hx, smul_zero]

/-- Any function differentiable on `(0, ∞)` with continuous derivative on `(0, ∞)` and supported
in a compact subinterval `[a, b] ⊂ (0, ∞)` satisfies `IsTransportDiffRegular ρ s S`. -/
theorem of_support_subset_Icc {ρ : TransportOrderIso} {s a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {S : ℝ → F} (hdiff : DifferentiableOn ℝ S (Set.Ioi 0))
    (hcont_deriv : ContinuousOn (deriv S) (Set.Ioi 0))
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → S x = 0) :
    IsTransportDiffRegular ρ s S where
  differentiableOn := hdiff
  tendsto_zero := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with x hx
    rw [hsupp x (fun hmem ↦ not_lt_of_ge hmem.1 hx.2), smul_zero]
  tendsto_atTop := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop b] with x hx
    rw [hsupp x (fun hmem ↦ not_lt_of_ge hmem.2 hx), smul_zero]
  integrable_deriv := by
    have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
    refine integrable_pullback_of_support_subset_Icc ha hab (hcont_deriv.mono hsub) fun x hx ↦ ?_
    have heq : S =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact hsupp y hy
    rw [heq.deriv_eq, deriv_zero, Pi.zero_apply]
  integrable_mul_deriv := by
    have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
    refine integrable_pullback_of_support_subset_Icc ha hab
      ((ρ.continuousOn_deriv_invFun.smul hdiff.continuousOn).mono hsub) fun x hx ↦ ?_
    rw [hsupp x hx, smul_zero]
  integrable_mul_logDeriv := by
    have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
    refine integrable_pullback_of_support_subset_Icc ha hab
      (((continuousOn_transportLogDeriv ρ).smul hdiff.continuousOn).mono hsub) fun x hx ↦ ?_
    rw [hsupp x hx, smul_zero]

end IsTransportDiffRegular

end Regularity

/-! ### Transport Fourier differentiation quasi-multiplier theorems -/

section Differentiation

private noncomputable def transportOscWeight (ρ : TransportOrderIso) (s ξ x : ℝ) : ℂ :=
  Complex.exp ((-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi * (ρ.invFun x : ℂ)) *
    ((deriv ρ.invFun x : ℝ) : ℂ)

private noncomputable def transportOscWeightDeriv (ρ : TransportOrderIso) (s ξ x : ℝ) : ℂ :=
  ((-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi * ((deriv ρ.invFun x : ℝ) : ℂ) +
    (transportLogDeriv ρ x : ℂ)) * transportOscWeight ρ s ξ x

private lemma hasDerivAt_transportOscWeight {ρ : TransportOrderIso} {s ξ x : ℝ} (hx : 0 < x) :
    HasDerivAt (transportOscWeight ρ s ξ) (transportOscWeightDeriv ρ s ξ x) x := by
  let c : ℂ := (-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi
  have hinv : HasDerivAt (fun y : ℝ ↦ (ρ.invFun y : ℂ)) ((deriv ρ.invFun x : ℝ) : ℂ) x :=
    (ρ.hasDerivAt_invFun hx).ofReal_comp
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (ρ.invFun y : ℂ)))
      (Complex.exp (c * (ρ.invFun x : ℂ)) * (c * ((deriv ρ.invFun x : ℝ) : ℂ))) x :=
    (Complex.hasDerivAt_exp _).comp x (hinv.const_mul c)
  have hd_diff : DifferentiableAt ℝ (deriv ρ.invFun) x :=
    (ρ.differentiableOn_deriv_invFun x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hd2 : HasDerivAt (fun y : ℝ ↦ ((deriv ρ.invFun y : ℝ) : ℂ))
      ((deriv (deriv ρ.invFun) x : ℝ) : ℂ) x :=
    hd_diff.hasDerivAt.ofReal_comp
  have hmul := hexp.mul hd2
  have hlog : ((deriv (deriv ρ.invFun) x : ℝ) : ℂ) =
      (transportLogDeriv ρ x : ℂ) * ((deriv ρ.invFun x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, transportLogDeriv_def,
      inv_mul_cancel_right₀ (ρ.deriv_invFun_ne_zero hx)]
  have hEq : Complex.exp (c * (ρ.invFun x : ℂ)) * (c * ((deriv ρ.invFun x : ℝ) : ℂ)) *
      ((deriv ρ.invFun x : ℝ) : ℂ) +
      Complex.exp (c * (ρ.invFun x : ℂ)) * ((deriv (deriv ρ.invFun) x : ℝ) : ℂ) =
      transportOscWeightDeriv ρ s ξ x := by
    rw [hlog]
    dsimp only [transportOscWeightDeriv, transportOscWeight, c]
    ring
  rwa [hEq] at hmul

private lemma continuousOn_transportOscWeightDeriv (ρ : TransportOrderIso) (s ξ : ℝ) :
    ContinuousOn (transportOscWeightDeriv ρ s ξ) (Set.Ioi 0) := by
  have hinv : ContinuousOn (fun x : ℝ ↦ (ρ.invFun x : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn ρ.continuousOn_invFun
  have hd : ContinuousOn (fun x : ℝ ↦ ((deriv ρ.invFun x : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn ρ.continuousOn_deriv_invFun
  have hl : ContinuousOn (fun x : ℝ ↦ (transportLogDeriv ρ x : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_transportLogDeriv ρ)
  have hexp : ContinuousOn
      (fun x : ℝ ↦ Complex.exp
        (((-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi) * (ρ.invFun x : ℂ)))
      (Set.Ioi 0) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hinv)
  exact ((continuousOn_const.mul hd).add hl).mul (hexp.mul hd)

private lemma norm_transportOscWeight {ρ : TransportOrderIso} {s ξ x : ℝ} (hx : 0 < x) :
    ‖transportOscWeight ρ s ξ x‖ = Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x := by
  rw [transportOscWeight, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (ρ.deriv_invFun_pos hx).le]
  congr 2
  have hsplit : (-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi * (ρ.invFun x : ℂ) =
      ((Real.pi * s * ρ.invFun x : ℝ) : ℂ) +
        ((-2 * ξ * Real.pi * ρ.invFun x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

private lemma tendsto_transportOscWeight_smul_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {ρ : TransportOrderIso} {s : ℝ} {S : ℝ → F}
    (hS : IsTransportDiffRegular ρ s S) (ξ : ℝ) :
    Tendsto (fun x : ℝ ↦ transportOscWeight ρ s ξ x • S x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm := (tendsto_zero_iff_norm_tendsto_zero).1 hS.tendsto_zero
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [norm_smul, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (ρ.deriv_invFun_pos hx).le), norm_transportOscWeight hx]

private lemma tendsto_transportOscWeight_smul_atTop {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {ρ : TransportOrderIso} {s : ℝ} {S : ℝ → F}
    (hS : IsTransportDiffRegular ρ s S) (ξ : ℝ) :
    Tendsto (fun x : ℝ ↦ transportOscWeight ρ s ξ x • S x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm := (tendsto_zero_iff_norm_tendsto_zero).1 hS.tendsto_atTop
  refine hnorm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [norm_smul, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (ρ.deriv_invFun_pos hx).le), norm_transportOscWeight hx]

private lemma integrableOn_Ioi_weighted_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume) :
    IntegrableOn
      (fun x : ℝ ↦ (Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) • f x)
      (Set.Ioi 0) volume := by
  have hemb : MeasurableEmbedding ρ.toFun :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp ρ.homeomorph.measurableEmbedding
  have hcomp : (fun x : ℝ ↦ Real.exp (Real.pi * s * ρ.invFun x) • f x) ∘ ρ.toFun =
      transportWeightedPullback ρ s f := by
    ext t
    rw [Function.comp_apply, ρ.left_inv, transportWeightedPullback_apply]
  have hf_haar : Integrable (fun x : ℝ ↦ Real.exp (Real.pi * s * ρ.invFun x) • f x)
      (transportHaarMeasure ρ) := by
    rw [← (measurePreserving_toFun ρ).integrable_comp_emb hemb, hcomp]
    exact hf
  let d : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (deriv ρ.invFun)
  have hd_meas : Measurable d := by
    classical
    simpa only [d, ← Set.piecewise_eq_indicator] using
      ρ.continuousOn_deriv_invFun.measurable_piecewise
        continuous_zero.continuousOn measurableSet_Ioi
  have hhaar_eq : transportHaarMeasure ρ =
      (volume.restrict (Set.Ioi 0)).withDensity fun x : ℝ ↦ ENNReal.ofReal (d x) := by
    rw [transportHaarMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [d, Set.indicator_of_mem hx]
  rw [hhaar_eq,
    integrable_withDensity_iff_integrable_smul' hd_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hf_haar
  refine hf_haar.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [d, Set.indicator_of_mem hx, ENNReal.toReal_ofReal (ρ.deriv_invFun_pos hx).le]
  rw [smul_smul, mul_comm]

private lemma integrableOn_Ioi_oscWeight_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ transportOscWeight ρ s ξ x • f x) (Set.Ioi 0) volume := by
  have hbase : Integrable
      (fun x : ℝ ↦ (Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) • f x)
      (volume.restrict (Set.Ioi 0)) :=
    integrableOn_Ioi_weighted_smul hf
  let φ : ℝ → ℂ := fun x ↦
    Complex.exp (-2 * (ξ : ℂ) * Complex.I * Real.pi * (ρ.invFun x : ℂ))
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ρ.continuousOn_invFun)))
      |>.aestronglyMeasurable measurableSet_Ioi
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ transportOscWeight ρ s ξ x • f x)
      (volume.restrict (Set.Ioi 0)) := by
    refine (hφ_meas.smul hbase.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [Pi.smul_apply', φ, transportOscWeight]
    rw [← Complex.coe_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    calc
      Complex.exp (-2 * (ξ : ℂ) * Complex.I * Real.pi * (ρ.invFun x : ℂ)) *
          (Complex.exp ((Real.pi * s * ρ.invFun x : ℝ) : ℂ) * ((deriv ρ.invFun x : ℝ) : ℂ))
        = (Complex.exp (-2 * (ξ : ℂ) * Complex.I * Real.pi * (ρ.invFun x : ℂ)) *
            Complex.exp ((Real.pi * s * ρ.invFun x : ℝ) : ℂ)) *
              ((deriv ρ.invFun x : ℝ) : ℂ) := by ring
      _ = Complex.exp ((-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi * (ρ.invFun x : ℂ)) *
            ((deriv ρ.invFun x : ℝ) : ℂ) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  refine hbase.norm.mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_smul, norm_smul, norm_transportOscWeight hx,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (ρ.deriv_invFun_pos hx).le)]

private lemma intervalIntegrable_of_integrable_pullback {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ : TransportOrderIso} {s a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume) :
    IntervalIntegrable f volume a b := by
  have hIcc : IntegrableOn
      (fun x : ℝ ↦ (Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) • f x)
      (Set.Icc a b) volume :=
    (integrableOn_Ioi_weighted_smul hf).mono_set fun _ hx ↦ ha.trans_le hx.1
  let c : ℝ → ℝ := fun x ↦ (Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x)⁻¹
  have hc_cont : ContinuousOn c (Set.Icc a b) := by
    have hnum : ContinuousOn
        (fun x : ℝ ↦ Real.exp (Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) (Set.Icc a b) :=
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ρ.continuousOn_invFun)).mul ρ.continuousOn_deriv_invFun).mono
        fun _ hx ↦ ha.trans_le hx.1
    refine hnum.inv₀ fun x hx ↦ ?_
    exact (mul_pos (Real.exp_pos _) (ρ.deriv_invFun_pos (ha.trans_le hx.1))).ne'
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (hIcc.continuousOn_smul hc_cont isCompact_Icc).congr_fun (fun x hx ↦ ?_) measurableSet_Icc
  dsimp only [c]
  rw [smul_smul, inv_mul_cancel₀
    (mul_pos (Real.exp_pos _) (ρ.deriv_invFun_pos (ha.trans_le hx.1))).ne', one_smul]

/-- **Transport Fourier differentiation quasi-multiplier identity**: for `S : ℝ → F` satisfying
`IsTransportDiffRegular ρ s S`,
$$\mathcal{F}_{\rho, s}(S')(\xi)
  = (2\xi i - s)\pi \, \mathcal{F}_{\rho, s}\bigl((\rho^{-1})' S\bigr)(\xi)
    - \mathcal{F}_{\rho, s}\bigl(\ell_\rho S\bigr)(\xi).$$ -/
theorem transportFourier_deriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ρ : TransportOrderIso} {s : ℝ} {S : ℝ → F} (hS : IsTransportDiffRegular ρ s S) (ξ : ℝ) :
    transportFourier ρ s (deriv S) ξ =
      ((2 * (ξ : ℂ) * Complex.I - (s : ℂ)) * Real.pi) •
        transportFourier ρ s (fun x : ℝ ↦ deriv ρ.invFun x • S x) ξ -
      transportFourier ρ s (fun x : ℝ ↦ transportLogDeriv ρ x • S x) ξ := by
  by_cases hF : CompleteSpace F; swap
  · simp [transportFourier_eq_integral_Ioi, integral_of_not_completeSpace hF]
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    dsimp only [a]
    exact one_div_pos.2 (by positivity)
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    dsimp only [a, b]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdiv : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
      (div_le_one (by linarith : (0 : ℝ) < (n : ℝ) + 2)).2 (by linarith)
    calc
      1 / ((n : ℝ) + 2) ≤ 1 := hdiv
      _ ≤ (n : ℝ) + 2 := by linarith [hn]
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have hcomp :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, a]
    push_cast
    ring
  have hb_tendsto : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hcov : AECover (volume.restrict (Set.Ioi 0)) atTop (fun n : ℕ ↦ Set.Ioc (a n) (b n)) :=
    ((aecover_Ioi_of_Ioi (A := 0) ha_tendsto).inter (aecover_Iio hb_tendsto)).superset
      (fun _ ↦ Set.Ioo_subset_Ioc_self) (fun _ ↦ measurableSet_Ioc)
  let g₁ : ℝ → F := fun x ↦ transportOscWeight ρ s ξ x • deriv S x
  let g₂ : ℝ → F := fun x ↦ transportOscWeightDeriv ρ s ξ x • S x
  have hg₁_int : IntegrableOn g₁ (Set.Ioi 0) volume :=
    integrableOn_Ioi_oscWeight_smul hS.integrable_deriv ξ
  have hg₂_eq : g₂ = fun x : ℝ ↦
      ((-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi) •
        (transportOscWeight ρ s ξ x • (deriv ρ.invFun x • S x)) +
      transportOscWeight ρ s ξ x • (transportLogDeriv ρ x • S x) := by
    ext x
    dsimp only [g₂, transportOscWeightDeriv]
    rw [mul_smul, add_smul, mul_smul, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_comm (transportOscWeight ρ s ξ x) ((deriv ρ.invFun x : ℝ) : ℂ),
      smul_comm (transportOscWeight ρ s ξ x) (transportLogDeriv ρ x : ℂ)]
  have hg₂_int : IntegrableOn g₂ (Set.Ioi 0) volume := by
    rw [hg₂_eq]
    exact ((integrableOn_Ioi_oscWeight_smul hS.integrable_mul_deriv ξ).smul _).add
      (integrableOn_Ioi_oscWeight_smul hS.integrable_mul_logDeriv ξ)
  have hIoc_eq : ∀ (n : ℕ) (g : ℝ → F),
      (∫ x in Set.Ioc (a n) (b n), g x ∂volume.restrict (Set.Ioi 0)) =
        ∫ x in Set.Ioc (a n) (b n), g x := by
    intro n g
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 fun _ (hx : _ ∈ Set.Ioc (a n) (b n)) ↦ (ha_pos n).trans hx.1]
  have hlim₁ : Tendsto (fun n : ℕ ↦ ∫ x in a n..b n, g₁ x) atTop (𝓝 (∫ x in Set.Ioi 0, g₁ x)) := by
    have h := hcov.integral_tendsto_of_countably_generated hg₁_int
    simpa only [hIoc_eq, ← intervalIntegral.integral_of_le (hab _)] using h
  have hlim₂ : Tendsto (fun n : ℕ ↦ ∫ x in a n..b n, g₂ x) atTop (𝓝 (∫ x in Set.Ioi 0, g₂ x)) := by
    have h := hcov.integral_tendsto_of_countably_generated hg₂_int
    simpa only [hIoc_eq, ← intervalIntegral.integral_of_le (hab _)] using h
  have hibp : ∀ n : ℕ, ∫ x in a n..b n, g₁ x =
      transportOscWeight ρ s ξ (b n) • S (b n) - transportOscWeight ρ s ξ (a n) • S (a n) -
        ∫ x in a n..b n, g₂ x := by
    intro n
    have hsub : [[a n, b n]] ⊆ Set.Ioi 0 := by
      rw [uIcc_of_le (hab n)]
      exact fun _ hx ↦ (ha_pos n).trans_le hx.1
    exact intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (fun x hx ↦ hasDerivAt_transportOscWeight (hsub hx))
      (fun x hx ↦ hS.hasDerivAt (hsub hx))
      ((continuousOn_transportOscWeightDeriv ρ s ξ).mono hsub).intervalIntegrable
      (intervalIntegrable_of_integrable_pullback (ha_pos n) (hab n) hS.integrable_deriv)
  have hb_lim : Tendsto (fun n : ℕ ↦ transportOscWeight ρ s ξ (b n) • S (b n)) atTop (𝓝 0) :=
    (tendsto_transportOscWeight_smul_atTop hS ξ).comp hb_tendsto
  have ha_tendsto_gt : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto
      (Eventually.of_forall fun n ↦ ha_pos n)
  have ha_lim : Tendsto (fun n : ℕ ↦ transportOscWeight ρ s ξ (a n) • S (a n)) atTop (𝓝 0) :=
    (tendsto_transportOscWeight_smul_zero hS ξ).comp ha_tendsto_gt
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ x in a n..b n, g₁ x) atTop
      (𝓝 (0 - 0 - ∫ x in Set.Ioi 0, g₂ x)) := by
    simp_rw [hibp]
    exact (hb_lim.sub ha_lim).sub hlim₂
  have heq_int : (∫ x in Set.Ioi 0, g₁ x) = -(∫ x in Set.Ioi 0, g₂ x) := by
    simpa only [sub_zero, zero_sub] using tendsto_nhds_unique hlim₁ hlim_rhs
  have hg₂_int_eval : (∫ x in Set.Ioi 0, g₂ x) =
      ((-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi) •
        transportFourier ρ s (fun x : ℝ ↦ deriv ρ.invFun x • S x) ξ +
      transportFourier ρ s (fun x : ℝ ↦ transportLogDeriv ρ x • S x) ξ := by
    let c : ℂ := (-2 * (ξ : ℂ) * Complex.I + (s : ℂ)) * Real.pi
    let h1 : ℝ → F := fun x ↦ transportOscWeight ρ s ξ x • (deriv ρ.invFun x • S x)
    let h2 : ℝ → F := fun x ↦ transportOscWeight ρ s ξ x • (transportLogDeriv ρ x • S x)
    have hint1 : IntegrableOn (fun x : ℝ ↦ c • h1 x) (Set.Ioi 0) volume :=
      (integrableOn_Ioi_oscWeight_smul hS.integrable_mul_deriv ξ).smul c
    have hint2 : IntegrableOn h2 (Set.Ioi 0) volume :=
      integrableOn_Ioi_oscWeight_smul hS.integrable_mul_logDeriv ξ
    rw [hg₂_eq, integral_add hint1 hint2, integral_smul c h1,
      transportFourier_eq_integral_Ioi, transportFourier_eq_integral_Ioi]
    rfl
  rw [transportFourier_eq_integral_Ioi]
  change (∫ x in Set.Ioi 0, g₁ x) = _
  rw [heq_int, hg₂_int_eval, neg_add, ← neg_smul, ← sub_eq_add_neg]
  congr 2
  ring

/-- Specialization of `transportFourier_deriv_eq` at $\rho = \exp$, where
$(\rho^{-1})'(x) = x^{-1}$ and $\ell_{\exp}(x) = -x^{-1}$. -/
theorem transportFourier_deriv_exp_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : ℝ} {S : ℝ → F} (hS : IsTransportDiffRegular TransportOrderIso.exp s S) (ξ : ℝ) :
    transportFourier TransportOrderIso.exp s (deriv S) ξ =
      (((2 * (ξ : ℂ) * Complex.I - (s : ℂ)) * Real.pi) + 1) •
        transportFourier TransportOrderIso.exp s (fun x : ℝ ↦ x⁻¹ • S x) ξ := by
  have hd : transportFourier TransportOrderIso.exp s
      (fun x : ℝ ↦ deriv TransportOrderIso.exp.invFun x • S x) ξ =
      transportFourier TransportOrderIso.exp s (fun x : ℝ ↦ x⁻¹ • S x) ξ := by
    rw [transportFourier_eq_integral_Ioi, transportFourier_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [TransportOrderIso.exp_invFun_eq, Real.deriv_log]
  have hl : transportFourier TransportOrderIso.exp s
      (fun x : ℝ ↦ transportLogDeriv TransportOrderIso.exp x • S x) ξ =
      -transportFourier TransportOrderIso.exp s (fun x : ℝ ↦ x⁻¹ • S x) ξ := by
    rw [← Pi.neg_apply, ← transportFourier_neg, transportFourier_eq_integral_Ioi,
      transportFourier_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Pi.neg_apply, transportLogDeriv_exp hx, neg_smul, smul_neg]
  rw [transportFourier_deriv_eq hS ξ, hd, hl, sub_neg_eq_add, add_smul, one_smul]

/-- Unitary $L^2$ Plancherel version of `transportFourier_deriv_eq`: when `S'`, `(ρ⁻¹)' • S`, and
`transportLogDeriv ρ • S` also lie in `L²(transportWeightedMeasure ρ s)`, the Plancherel
transforms satisfy the same quasi-multiplier identity Lebesgue-almost everywhere on `ℝ`. -/
theorem transportFourierₗᵢ_deriv_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {ρ : TransportOrderIso} {s : ℝ} {S : ℝ → F}
    (hS : IsTransportDiffRegular ρ s S)
    (hS'_mem : MemLp (deriv S) 2 (transportWeightedMeasure ρ s))
    (hSd_mem : MemLp (fun x : ℝ ↦ deriv ρ.invFun x • S x) 2 (transportWeightedMeasure ρ s))
    (hSl_mem : MemLp (fun x : ℝ ↦ transportLogDeriv ρ x • S x) 2 (transportWeightedMeasure ρ s)) :
    (transportFourierₗᵢ F ρ s (hS'_mem.toLp (deriv S)) : ℝ → F) =ᵐ[volume]
      fun ξ : ℝ ↦
        ((2 * (ξ : ℂ) * Complex.I - (s : ℂ)) * Real.pi) •
          (transportFourierₗᵢ F ρ s
            (hSd_mem.toLp (fun x : ℝ ↦ deriv ρ.invFun x • S x)) : ℝ → F) ξ -
        (transportFourierₗᵢ F ρ s
          (hSl_mem.toLp (fun x : ℝ ↦ transportLogDeriv ρ x • S x)) : ℝ → F) ξ := by
  have h1 := coeFn_transportFourierₗᵢ_toLp hS.integrable_deriv hS'_mem
  have h2 := coeFn_transportFourierₗᵢ_toLp hS.integrable_mul_deriv hSd_mem
  have h3 := coeFn_transportFourierₗᵢ_toLp hS.integrable_mul_logDeriv hSl_mem
  filter_upwards [h1, h2, h3] with ξ hξ₁ hξ₂ hξ₃
  rw [hξ₁, hξ₂, hξ₃, transportFourier_deriv_eq hS ξ]

end Differentiation

/-! ### Examples and non-examples of `IsTransportDiffRegular` -/

section Examples

private noncomputable def compactBump (t : ℝ) : ℝ :=
  if |t| < 1 then (1 - t ^ 2) ^ 2 else 0

private noncomputable def compactBumpDeriv (t : ℝ) : ℝ :=
  if |t| < 1 then -4 * t * (1 - t ^ 2) else 0

private lemma hasDerivAt_compactBump (t : ℝ) :
    HasDerivAt compactBump (compactBumpDeriv t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {u : ℝ | |u| < 1} := isOpen_lt continuous_abs continuous_const
    have hpoly : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - 2 * t) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (by simpa using (hasDerivAt_pow 2 t))
      have h2 := h1.pow 2
      convert h2 using 1
      ring
    have hev : compactBump =ᶠ[𝓝 t] fun u : ℝ ↦ (1 - u ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with u hu
      simp [compactBump, hu]
    simpa [compactBumpDeriv, hlt] using hpoly.congr_of_eventuallyEq hev
  · have hval : compactBump t = 0 := by simp [compactBump, heq]
    have hdval : compactBumpDeriv t = 0 := by simp [compactBumpDeriv, heq]
    rw [hdval, hasDerivAt_iff_tendsto_slope_zero, hval]
    have hlim0 : Tendsto (fun u : ℝ ↦ (2 + |u|) ^ 2 * |u|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ (2 + |u|) ^ 2 * |u|) :=
        ((continuous_const.add continuous_abs).pow 2).mul continuous_abs
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rcases abs_eq (zero_le_one' ℝ) |>.1 heq with ht1 | htm1
    · subst ht1
      have hbound : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
          ‖u⁻¹ • (compactBump (1 + u) - 0)‖ ≤ (2 + |u|) ^ 2 * |u| := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [sub_zero]
        dsimp only [compactBump]
        split_ifs with h1
        · rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          have hfac : (1 - (1 + u) ^ 2) ^ 2 = (2 + u) ^ 2 * u ^ 2 := by ring
          have habs : |(2 + u) ^ 2 * u ^ 2| = (2 + u) ^ 2 * u ^ 2 :=
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have hrew : |u|⁻¹ * ((2 + u) ^ 2 * u ^ 2) = (2 + u) ^ 2 * |u| := by
            rw [← sq_abs u, sq |u|]
            calc
              |u|⁻¹ * ((2 + u) ^ 2 * (|u| * |u|)) =
                  (2 + u) ^ 2 * (|u|⁻¹ * |u| * |u|) := by ring
              _ = (2 + u) ^ 2 * |u| := by
                  rw [inv_mul_cancel₀ (abs_ne_zero.2 hu), one_mul]
          rw [hfac, habs, hrew]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg u)
          have htri : |2 + u| ≤ 2 + |u| := by
            simpa using abs_add_le (2 : ℝ) u
          exact sq_le_sq' (abs_le.1 htri).1 (abs_le.1 htri).2
        · simp only [smul_zero, norm_zero]
          positivity
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0)
    · subst htm1
      have hbound : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
          ‖u⁻¹ • (compactBump (-1 + u) - 0)‖ ≤ (2 + |u|) ^ 2 * |u| := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [sub_zero]
        dsimp only [compactBump]
        split_ifs with h1
        · rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          have hfac : (1 - (-1 + u) ^ 2) ^ 2 = (2 - u) ^ 2 * u ^ 2 := by ring
          have habs : |(2 - u) ^ 2 * u ^ 2| = (2 - u) ^ 2 * u ^ 2 :=
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have hrew : |u|⁻¹ * ((2 - u) ^ 2 * u ^ 2) = (2 - u) ^ 2 * |u| := by
            rw [← sq_abs u, sq |u|]
            calc
              |u|⁻¹ * ((2 - u) ^ 2 * (|u| * |u|)) =
                  (2 - u) ^ 2 * (|u|⁻¹ * |u| * |u|) := by ring
              _ = (2 - u) ^ 2 * |u| := by
                  rw [inv_mul_cancel₀ (abs_ne_zero.2 hu), one_mul]
          rw [hfac, habs, hrew]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg u)
          have htri : |2 - u| ≤ 2 + |u| := by
            simpa [sub_eq_add_neg] using abs_add_le (2 : ℝ) (-u)
          exact sq_le_sq' (abs_le.1 htri).1 (abs_le.1 htri).2
        · simp only [smul_zero, norm_zero]
          positivity
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0)
  · have hopen : IsOpen {u : ℝ | 1 < |u|} := isOpen_lt continuous_const continuous_abs
    have hev : compactBump =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds hgt] with u hu
      simp [compactBump, not_lt_of_gt hu]
    simpa [compactBumpDeriv, not_lt_of_gt hgt] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_compactBumpDeriv : Continuous compactBumpDeriv := by
  have heq : compactBumpDeriv = fun t : ℝ ↦ if |t| ≤ 1 then -4 * t * (1 - t ^ 2) else 0 := by
    ext t
    dsimp only [compactBumpDeriv]
    rcases lt_trichotomy |t| 1 with hlt | h1 | hgt
    · simp [hlt, hlt.le]
    · have ht2 : t ^ 2 = 1 := by
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with rfl | rfl <;> norm_num
      simp [h1, ht2]
    · simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  rw [heq]
  refine Continuous.if (fun t ht ↦ ?_)
    ((continuous_const.mul continuous_id).mul (continuous_const.sub (continuous_pow 2)))
    continuous_const
  replace ht := frontier_le_subset_eq continuous_abs continuous_const ht
  change |t| = 1 at ht
  have ht2 : t ^ 2 = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 ht with rfl | rfl <;> norm_num
  simp [ht2]

/-- For any `ρ : TransportOrderIso` and `s : ℝ`, pulling back a $C^1$ compactly supported bump
function on `(-1, 1)` produces a nonzero function `S : ℝ → ℂ` satisfying
`IsTransportDiffRegular ρ s S`. -/
theorem exists_isTransportDiffRegular_ne_zero (ρ : TransportOrderIso) (s : ℝ) :
    ∃ S : ℝ → ℂ, IsTransportDiffRegular ρ s S ∧ ∃ x > 0, S x ≠ 0 := by
  let S : ℝ → ℂ := fun x ↦ if 0 < x then ((compactBump (ρ.invFun x) : ℝ) : ℂ) else 0
  have hS_Ioi : EqOn S (fun x : ℝ ↦ ((compactBump (ρ.invFun x) : ℝ) : ℂ)) (Set.Ioi 0) :=
    fun _ hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt S (((compactBumpDeriv (ρ.invFun x) * deriv ρ.invFun x : ℝ) : ℂ)) x := by
    intro x hx
    have hcomp : HasDerivAt (fun y : ℝ ↦ ((compactBump (ρ.invFun y) : ℝ) : ℂ))
        (((compactBumpDeriv (ρ.invFun x) * deriv ρ.invFun x : ℝ) : ℂ)) x :=
      ((hasDerivAt_compactBump (ρ.invFun x)).comp x (ρ.hasDerivAt_invFun hx)).ofReal_comp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact hS_Ioi hy
  have hdiff : DifferentiableOn ℝ S (Set.Ioi 0) :=
    fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hcont_deriv : ContinuousOn (deriv S) (Set.Ioi 0) := by
    have heq : EqOn (deriv S)
        (fun x : ℝ ↦ ((compactBumpDeriv (ρ.invFun x) * deriv ρ.invFun x : ℝ) : ℂ))
        (Set.Ioi 0) :=
      fun x hx ↦ (hderiv x hx).deriv
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_compactBumpDeriv.comp_continuousOn ρ.continuousOn_invFun).mul
        ρ.continuousOn_deriv_invFun)).congr heq
  have ha : 0 < ρ.toFun (-1) := ρ.toFun_pos (-1)
  have hab : ρ.toFun (-1) ≤ ρ.toFun 1 := ρ.strictMono_toFun.monotone (by norm_num)
  have hsupp : ∀ x : ℝ, x ∉ Set.Icc (ρ.toFun (-1)) (ρ.toFun 1) → S x = 0 := by
    intro x hx
    by_cases hx0 : 0 < x
    · dsimp only [S]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
      have habs : 1 ≤ |ρ.invFun x| := by
        by_cases hlt : x < ρ.toFun (-1)
        · have hinv : ρ.invFun x < -1 := by
            simpa only [ρ.left_inv] using ρ.strictMonoOn_invFun hx0 ha hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hgt : ρ.toFun 1 < x := by
            by_contra hle
            exact hx ⟨not_lt.1 hlt, not_lt.1 hle⟩
          have hinv : 1 < ρ.invFun x := by
            simpa only [ρ.left_inv] using ρ.strictMonoOn_invFun (ha.trans_le hab) hx0 hgt
          rw [abs_of_pos (by linarith)]
          linarith
      simp [compactBump, not_lt_of_ge habs]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0
  refine ⟨S, IsTransportDiffRegular.of_support_subset_Icc ha hab hdiff hcont_deriv hsupp,
    ρ.idPt, ρ.idPt_pos, ?_⟩
  simp [S, ρ.idPt_pos, ρ.invFun_idPt, compactBump]

/-- For every `ρ : TransportOrderIso`, the constant function `1 : ℝ → ℂ` does not satisfy
`IsTransportDiffRegular ρ 0 (1 : ℝ → ℂ)` because $(\rho'(t))^{-1}$ is not integrable on `ℝ`. -/
theorem not_isTransportDiffRegular_zero_const_one (ρ : TransportOrderIso) :
    ¬ IsTransportDiffRegular ρ 0 (1 : ℝ → ℂ) := by
  intro h
  have hint : Integrable (fun t : ℝ ↦ (deriv ρ.toFun t)⁻¹) volume := by
    refine h.integrable_mul_deriv.norm.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [norm_transportWeightedPullback]
    simp only [Pi.one_apply, mul_zero, zero_mul, Real.exp_zero, one_mul, norm_smul,
      Real.norm_eq_abs, norm_one, mul_one, ρ.deriv_invFun_eq_inv (ρ.toFun_pos t),
      ρ.left_inv]
    exact abs_of_pos (inv_pos.2 (ρ.deriv_toFun_pos t))
  let M : ℝ := ρ.toFun 0 + ∫ t : ℝ, (deriv ρ.toFun t)⁻¹
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg (ρ.toFun_pos 0)
      (integral_nonneg fun t ↦ inv_nonneg.2 (ρ.deriv_toFun_pos t).le)
  let a : ℝ := -(M + 1)
  have ha_neg : a < 0 := by dsimp only [a]; linarith
  have hcont_d : Continuous (deriv ρ.toFun) :=
    ρ.contDiff_toFun.continuous_deriv (by norm_num)
  have hftc : ∫ t in a..0, deriv ρ.toFun t = ρ.toFun 0 - ρ.toFun a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ρ.hasDerivAt_toFun t) (hcont_d.intervalIntegrable a 0)
  have hmono : ∫ t in a..0, (deriv ρ.toFun t)⁻¹ ≤ ∫ t : ℝ, (deriv ρ.toFun t)⁻¹ := by
    rw [intervalIntegral.integral_of_le ha_neg.le]
    exact setIntegral_le_integral hint (ae_of_all _ fun t ↦ inv_nonneg.2 (ρ.deriv_toFun_pos t).le)
  have h2_le : ∫ _ in a..0, (2 : ℝ) ≤
      ∫ t in a..0, (deriv ρ.toFun t + (deriv ρ.toFun t)⁻¹) := by
    refine intervalIntegral.integral_mono_on ha_neg.le intervalIntegrable_const
      ((hcont_d.intervalIntegrable a 0).add hint.intervalIntegrable) fun t _ ↦ ?_
    have hd : 0 < deriv ρ.toFun t := ρ.deriv_toFun_pos t
    have h2 : 2 ≤ deriv ρ.toFun t + (deriv ρ.toFun t)⁻¹ := by
      rw [← mul_le_mul_iff_of_pos_right hd, add_mul, inv_mul_cancel₀ hd.ne']
      nlinarith [sq_nonneg (deriv ρ.toFun t - 1)]
    exact h2
  rw [intervalIntegral.integral_add (hcont_d.intervalIntegrable a 0) hint.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, hftc] at h2_le
  have hpos_a : 0 < ρ.toFun a := ρ.toFun_pos a
  dsimp only [a, M] at h2_le
  linarith

/-- For every `s : ℝ`, the constant function `1 : ℝ → ℂ` does not satisfy
`IsTransportDiffRegular TransportOrderIso.exp s (1 : ℝ → ℂ)` because $e^{(\pi s - 1)t}$ cannot
vanish at both $-\infty$ and $+\infty$. -/
theorem not_isTransportDiffRegular_exp_const_one (s : ℝ) :
    ¬ IsTransportDiffRegular TransportOrderIso.exp s (1 : ℝ → ℂ) := by
  intro h
  by_cases hs : Real.pi * s - 1 ≤ 0
  · have hexp_gt : Tendsto Real.exp atBot (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.exp Real.tendsto_exp_atBot
        (Eventually.of_forall fun t ↦ Real.exp_pos t)
    have hlim : Tendsto
        (fun t : ℝ ↦
          (Real.exp (Real.pi * s * TransportOrderIso.exp.invFun (Real.exp t)) *
            deriv TransportOrderIso.exp.invFun (Real.exp t)) • (1 : ℂ))
        atBot (𝓝 0) :=
      h.tendsto_zero.comp hexp_gt
    have hnorm := (tendsto_zero_iff_norm_tendsto_zero).1 hlim
    have hge : ∀ᶠ t in atBot, (1 : ℝ) ≤
        ‖(Real.exp (Real.pi * s * TransportOrderIso.exp.invFun (Real.exp t)) *
          deriv TransportOrderIso.exp.invFun (Real.exp t)) • (1 : ℂ)‖ := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      rw [TransportOrderIso.exp_invFun_eq, Real.log_exp, Real.deriv_log,
        ← Real.exp_neg, ← Real.exp_add, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_le_exp_iff]
      have : Real.pi * s * t + -t = (Real.pi * s - 1) * t := by ring
      rw [this]
      exact mul_nonneg_of_nonpos_of_nonpos hs ht
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm hge
    linarith
  · push Not at hs
    have hlim : Tendsto
        (fun t : ℝ ↦
          (Real.exp (Real.pi * s * TransportOrderIso.exp.invFun (Real.exp t)) *
            deriv TransportOrderIso.exp.invFun (Real.exp t)) • (1 : ℂ))
        atTop (𝓝 0) :=
      h.tendsto_atTop.comp Real.tendsto_exp_atTop
    have hnorm := (tendsto_zero_iff_norm_tendsto_zero).1 hlim
    have hge : ∀ᶠ t in atTop, (1 : ℝ) ≤
        ‖(Real.exp (Real.pi * s * TransportOrderIso.exp.invFun (Real.exp t)) *
          deriv TransportOrderIso.exp.invFun (Real.exp t)) • (1 : ℂ)‖ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [TransportOrderIso.exp_invFun_eq, Real.log_exp, Real.deriv_log,
        ← Real.exp_neg, ← Real.exp_add, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_le_exp_iff]
      have : Real.pi * s * t + -t = (Real.pi * s - 1) * t := by ring
      rw [this]
      exact mul_nonneg hs.le ht
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm hge
    linarith

end Examples

end PaperLib.MeasureTheory
