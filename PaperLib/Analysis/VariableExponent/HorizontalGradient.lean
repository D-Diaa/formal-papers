module

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Horizontal Gradients, Formal Adjoints, Sub-Laplacians, and Weak Horizontal Derivatives

On an arbitrary smooth manifold `M` equipped with a finite family of tangent vector fields
`{X_k}_{k ∈ κ}` and a measure `μ`, this module develops:

1. **Horizontal directional derivatives and horizontal gradients**:
   `horizDeriv I X k u x := mvfderiv I u x (X k x)` and
   `horizGrad I X u x : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun k ↦ mvfderiv I u x (X k x))`,
   with inner-product and Euclidean-norm identities.
2. **Pointwise horizontal differential calculus**:
   linearity, Leibniz product rule, 1D chain rule, quotient rule with exact zero characterization,
   logarithmic derivative, and variable-exponent power rules (`horizGrad_rpow_of_pos` and the
   unified nonnegative case `horizGrad_rpow_of_nonneg` including `u x = 0` when `1 < q x`).
3. **Formal adjoints, canonical and `p(x)`-sub-Laplacians, and weak horizontal derivatives**:
   the formal adjoint predicate `IsFormalAdjointField`, its canonical Riemannian divergence
   instantiation `riemannianFormalAdjoint` and Euclidean coordinate instantiation
   `euclideanFormalAdjoint`, genuine sub-Riemannian frame instantiations on the Heisenberg group
   (`ℝ × ℝ × ℝ`, `N = 2 < 3`) and Grushin plane (`EuclideanSpace ℝ (Fin 2)`), classical
   `canonicalSubLaplacian`, `horizAdjointDiv`, and `pSubLaplacian` with classical-to-weak
   integration by parts, and the distributional weak horizontal gradient `HasWeakHorizGrad` with
   `C¹` consistency, linearity, a.e. congruence, and a.e. uniqueness.

## Main declarations

* `Manifold.horizDeriv`, `Manifold.horizDeriv_def`,
  `Manifold.horizDeriv_apply`, `Manifold.horizGrad`,
  `Manifold.horizGrad_def`, `Manifold.horizGrad_apply`,
  `Manifold.inner_horizGrad_eq_sum`, `Manifold.norm_sq_horizGrad_eq_sum`,
  `Manifold.norm_horizGrad_eq_sqrt_sum`
* `Manifold.horizGrad_const`, `Manifold.horizGrad_zero`,
  `Manifold.horizGrad_add`, `Manifold.horizGrad_sub`,
  `Manifold.horizGrad_neg`, `Manifold.horizGrad_const_smul`,
  `Manifold.horizGrad_mul`, `Manifold.horizGrad_comp_hasDerivAt`,
  `Manifold.horizGrad_div`, `Manifold.horizGrad_div_eq_zero_iff`,
  `Manifold.horizGrad_log`, `Manifold.mdifferentiableAt_rpow_of_pos`,
  `Manifold.horizGrad_rpow_of_pos`, `Manifold.mdifferentiableAt_rpow_of_nonneg`,
  `Manifold.horizGrad_rpow_of_nonneg`
* `Manifold.IsFormalAdjointField`, `Manifold.isFormalAdjointField_def`,
  `Manifold.riemannianFormalAdjoint`, `Manifold.riemannianFormalAdjoint_def`,
  `Manifold.riemannianFormalAdjoint_eq_sub`,
  `Manifold.isFormalAdjointField_riemannianFormalAdjoint`,
  `Manifold.euclideanFormalAdjoint`, `Manifold.euclideanFormalAdjoint_def`,
  `Manifold.isFormalAdjointField_euclideanFormalAdjoint`
* `Manifold.heisenbergHorizFrame`, `Manifold.heisenbergHorizFrame_def`,
  `Manifold.isFormalAdjointField_heisenbergHorizFrame`,
  `Manifold.grushinHorizFrame`, `Manifold.grushinHorizFrame_def`,
  `Manifold.isFormalAdjointField_grushinHorizFrame`
* `Manifold.canonicalSubLaplacian`, `Manifold.canonicalSubLaplacian_def`,
  `Manifold.horizAdjointDiv`, `Manifold.horizAdjointDiv_def`,
  `Manifold.pSubLaplacian`, `Manifold.pSubLaplacian_def`,
  `Manifold.integral_neg_pSubLaplacian_mul_eq`,
  `Manifold.integral_neg_pSubLaplacian_mul_eq_riemannian`,
  `Manifold.integral_neg_pSubLaplacian_mul_eq_euclidean`
* `Manifold.HasWeakHorizGrad`, `Manifold.hasWeakHorizGrad_def`,
  `Manifold.HasWeakHorizGrad.of_contMDiffOn_one`,
  `Manifold.HasWeakHorizGrad.zero`, `Manifold.HasWeakHorizGrad.add`,
  `Manifold.HasWeakHorizGrad.sub`, `Manifold.HasWeakHorizGrad.neg`,
  `Manifold.HasWeakHorizGrad.const_smul`, `Manifold.HasWeakHorizGrad.congr_ae`,
  `Manifold.HasWeakHorizGrad.ae_eq`,
  `Manifold.HasWeakHorizGrad.ae_eq_riemannianVolume`,
  `Manifold.HasWeakHorizGrad.ae_eq_euclidean`
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace Topology
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Manifold

/-! ### Section 1: Horizontal Directional Derivatives and Horizontal Gradients -/

section HorizontalGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {κ : Type*}

/-- Horizontal directional derivative `X_k u(x) = d u_x (X_k(x))` of a real function `u : M → ℝ`
along the `k`-th vector field of a family `X`. -/
def horizDeriv (X : κ → (x : M) → TangentSpace I x) (k : κ) (u : M → ℝ) (x : M) : ℝ :=
  mvfderiv I u x (X k x)

/-- Definitional unfolding of `Manifold.horizDeriv`. -/
theorem horizDeriv_def (X : κ → (x : M) → TangentSpace I x) (k : κ) (u : M → ℝ) (x : M) :
    horizDeriv I X k u x = mvfderiv I u x (X k x) := rfl

/-- Evaluation of `Manifold.horizDeriv`. -/
@[simp, grind =]
theorem horizDeriv_apply (X : κ → (x : M) → TangentSpace I x) (k : κ) (u : M → ℝ) (x : M) :
    horizDeriv I X k u x = mvfderiv I u x (X k x) := rfl

/-- Horizontal gradient `∇_X u(x) = (X_k u(x))_{k ∈ κ}` valued in the Euclidean Hilbert space
`EuclideanSpace ℝ κ`, so `‖∇_X u(x)‖ = (∑ k, (X_k u(x))²)^(1/2)`. -/
def horizGrad (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun k ↦ mvfderiv I u x (X k x))

/-- Definitional unfolding of `Manifold.horizGrad`. -/
theorem horizGrad_def (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) :
    horizGrad I X u x = WithLp.toLp 2 (fun k ↦ mvfderiv I u x (X k x)) := rfl

/-- Coordinate evaluation of `Manifold.horizGrad`. -/
@[simp, grind =]
theorem horizGrad_apply (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) (k : κ) :
    horizGrad I X u x k = horizDeriv I X k u x := rfl

section FiniteIndex

variable [Fintype κ]

/-- Inner product of two horizontal gradients as the finite sum of coordinate products. -/
theorem inner_horizGrad_eq_sum (X : κ → (x : M) → TangentSpace I x) (u v : M → ℝ) (x : M) :
    ⟪horizGrad I X u x, horizGrad I X v x⟫_ℝ =
      ∑ k : κ, horizDeriv I X k u x * horizDeriv I X k v x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, horizGrad_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Squared Euclidean norm of the horizontal gradient as the sum of squares of directional
derivatives. -/
theorem norm_sq_horizGrad_eq_sum (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) :
    ‖horizGrad I X u x‖ ^ 2 = ∑ k : κ, (horizDeriv I X k u x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, horizGrad_apply]

/-- Euclidean norm of the horizontal gradient as the square root of the sum of squares of
directional derivatives. -/
theorem norm_horizGrad_eq_sqrt_sum (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) :
    ‖horizGrad I X u x‖ = Real.sqrt (∑ k : κ, (horizDeriv I X k u x) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs, horizGrad_apply]

end FiniteIndex

end HorizontalGrad

/-! ### Section 2: Pointwise Horizontal Differential Calculus -/

section HorizontalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {κ : Type*}

/-- The horizontal gradient of a constant function vanishes everywhere. -/
@[simp]
theorem horizGrad_const (X : κ → (x : M) → TangentSpace I x) (c : ℝ) (x : M) :
    horizGrad I X (fun _ ↦ c) x = 0 := by ext k; simp [horizGrad, mvfderiv_const]

/-- The horizontal gradient of the zero function vanishes everywhere. -/
@[simp]
theorem horizGrad_zero (X : κ → (x : M) → TangentSpace I x) (x : M) :
    horizGrad I X 0 x = 0 := by ext k; simp [horizGrad]

/-- Additivity of the horizontal gradient at a point where both functions are differentiable. -/
theorem horizGrad_add (X : κ → (x : M) → TangentSpace I x) {u v : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ) v x) :
    horizGrad I X (u + v) x = horizGrad I X u x + horizGrad I X v x := by
  ext k; simp [horizGrad, mvfderiv_add hu hv]

/-- Subtractivity of the horizontal gradient at a point where both functions are differentiable. -/
theorem horizGrad_sub (X : κ → (x : M) → TangentSpace I x) {u v : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ) v x) :
    horizGrad I X (u - v) x = horizGrad I X u x - horizGrad I X v x := by
  ext k; simp [horizGrad, mvfderiv_sub hu hv]

/-- Negation commutes with the horizontal gradient without differentiability assumptions. -/
@[simp]
theorem horizGrad_neg (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) :
    horizGrad I X (-u) x = -horizGrad I X u x := by ext k; simp [horizGrad, mvfderiv_neg]

/-- Constant scalar multiplication commutes with the horizontal gradient. -/
@[simp]
theorem horizGrad_const_smul (X : κ → (x : M) → TangentSpace I x) (c : ℝ) (u : M → ℝ) (x : M) :
    horizGrad I X (c • u) x = c • horizGrad I X u x := by
  ext k; simp [horizGrad, TauCeti.mvfderiv_const_smul_field]

/-- Leibniz product rule for the horizontal gradient. -/
theorem horizGrad_mul (X : κ → (x : M) → TangentSpace I x) {u v : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ) v x) :
    horizGrad I X (u * v) x = u x • horizGrad I X v x + v x • horizGrad I X u x := by
  ext k; simp [horizGrad, mvfderiv_mul hu hv]

/-- One-dimensional chain rule for the horizontal gradient:
`∇_X (f ∘ v)(x) = f'(v x) • ∇_X v(x)`. -/
theorem horizGrad_comp_hasDerivAt (X : κ → (x : M) → TangentSpace I x)
    {f : ℝ → ℝ} {f' : ℝ} {v : M → ℝ} {x : M}
    (hf : HasDerivAt f f' (v x)) (hv : MDifferentiableAt I 𝓘(ℝ) v x) :
    horizGrad I X (f ∘ v) x = f' • horizGrad I X v x := by
  ext k; simp [horizGrad, TauCeti.mvfderiv_scalar_comp hv hf.differentiableAt, hf.deriv]

/-- Quotient rule for the horizontal gradient where the denominator is nonzero. -/
theorem horizGrad_div (X : κ → (x : M) → TangentSpace I x) {u v : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ) v x) (hv0 : v x ≠ 0) :
    horizGrad I X (fun y ↦ u y / v y) x =
      (v x)⁻¹ • horizGrad I X u x - (u x / v x ^ 2) • horizGrad I X v x := by
  have hinv_diff : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (v y)⁻¹) x :=
    (hasDerivAt_inv hv0).differentiableAt.comp_mdifferentiableAt hv
  have hinv_grad : horizGrad I X (fun y ↦ (v y)⁻¹) x = -(v x ^ 2)⁻¹ • horizGrad I X v x := by
    simpa [Function.comp_def] using horizGrad_comp_hasDerivAt I X (hasDerivAt_inv hv0) hv
  have hdiv_eq : (fun y ↦ u y / v y) = u * fun y ↦ (v y)⁻¹ := by
    funext y; simp [div_eq_mul_inv]
  rw [hdiv_eq, horizGrad_mul I X hu hinv_diff, hinv_grad]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Vanishing characterization of the horizontal gradient of a quotient `u / v` at a point where
`v x ≠ 0`: `∇_X (u / v)(x) = 0 ↔ v(x) ∇_X u(x) = u(x) ∇_X v(x)`. -/
theorem horizGrad_div_eq_zero_iff (X : κ → (x : M) → TangentSpace I x) {u v : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ) v x) (hv0 : v x ≠ 0) :
    horizGrad I X (fun y ↦ u y / v y) x = 0 ↔
      v x • horizGrad I X u x = u x • horizGrad I X v x := by
  rw [horizGrad_div I X hu hv hv0, sub_eq_zero]
  constructor
  · intro h
    have h2 := congrArg (fun w : EuclideanSpace ℝ κ ↦ v x ^ 2 • w) h
    simp only [smul_smul] at h2
    have hsq1 : v x ^ 2 * (v x)⁻¹ = v x := by field_simp [hv0]
    have hsq2 : v x ^ 2 * (u x / v x ^ 2) = u x := by field_simp [hv0]
    simpa [hsq1, hsq2] using h2
  · intro h
    have h2 := congrArg (fun w : EuclideanSpace ℝ κ ↦ (v x ^ 2)⁻¹ • w) h
    simp only [smul_smul] at h2
    have hsq1 : (v x ^ 2)⁻¹ * v x = (v x)⁻¹ := by field_simp [hv0]
    have hsq2 : (v x ^ 2)⁻¹ * u x = u x / v x ^ 2 := by ring
    simpa [hsq1, hsq2] using h2

/-- Logarithmic horizontal gradient rule: `∇_X (log v)(x) = (v x)⁻¹ • ∇_X v(x)` when `0 < v x`. -/
theorem horizGrad_log (X : κ → (x : M) → TangentSpace I x) {v : M → ℝ} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ) v x) (hvpos : 0 < v x) :
    horizGrad I X (fun y ↦ Real.log (v y)) x = (v x)⁻¹ • horizGrad I X v x := by
  simpa [Function.comp_def] using
    horizGrad_comp_hasDerivAt I X (Real.hasDerivAt_log hvpos.ne') hv

/-- Manifold differentiability of a variable real power `y ↦ u y ^ q y` at a point where
`0 < u x`. -/
theorem mdifferentiableAt_rpow_of_pos {u q : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hq : MDifferentiableAt I 𝓘(ℝ) q x) (hpos : 0 < u x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ u y ^ q y) x := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 ^ p.2) ((fun y ↦ (u y, q y)) x) :=
    (Real.hasStrictFDerivAt_rpow_of_pos (u x, q x) hpos).differentiableAt
  exact h1.comp_mdifferentiableAt (f := fun y ↦ (u y, q y)) (hu.prodMk_space hq)

/-- Variable-exponent power rule for the horizontal gradient at a point where `0 < u x`:
`∇_X (u^q)(x) = (u(x)^q(x) log u(x)) ∇_X q(x) + (q(x) u(x)^{q(x)-1}) ∇_X u(x)`. -/
theorem horizGrad_rpow_of_pos (X : κ → (x : M) → TangentSpace I x) {u q : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hq : MDifferentiableAt I 𝓘(ℝ) q x) (hpos : 0 < u x) :
    horizGrad I X (fun y ↦ u y ^ q y) x =
      (u x ^ q x * Real.log (u x)) • horizGrad I X q x +
        (q x * u x ^ (q x - 1)) • horizGrad I X u x := by
  let g : M → ℝ × ℝ := fun y ↦ (u y, q y)
  have hpair : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) g x := hu.prodMk_space hq
  have hrpow_fderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ p.2)
      ((q x * u x ^ (q x - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (u x ^ q x * Real.log (u x)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (g x) :=
    (Real.hasStrictFDerivAt_rpow_of_pos (u x, q x) hpos).hasFDerivAt
  ext k
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    hrpow_fderiv.differentiableAt hpair (X k x)
  have hpair_apply : mvfderiv I g x (X k x) = (mvfderiv I u x (X k x), mvfderiv I q x (X k x)) :=
    Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).mvfderiv_comp_apply hpair (X k x)).symm
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).mvfderiv_comp_apply hpair (X k x)).symm
  simp only [horizGrad_apply, horizDeriv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change mvfderiv I ((fun p : ℝ × ℝ ↦ p.1 ^ p.2) ∘ g) x (X k x) = _
  rw [hcomp, hrpow_fderiv.fderiv, hpair_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private lemma hasFDerivWithinAt_rpow_zero_of_nonneg {f g : E → ℝ} {s : Set E} {z₀ : E}
    (hf_nonneg : ∀ᶠ z in 𝓝[s] z₀, 0 ≤ f z) (hf0 : f z₀ = 0) (hg1 : 1 < g z₀)
    (hf : DifferentiableWithinAt ℝ f s z₀) (hg : DifferentiableWithinAt ℝ g s z₀) :
    HasFDerivWithinAt (fun z ↦ f z ^ g z) (0 : E →L[ℝ] ℝ) s z₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  obtain ⟨C, hC_bound⟩ := (show (fun z ↦ f z) =O[𝓝[s] z₀] (fun z ↦ z - z₀) by
    simpa [hf0] using hf.isBigO_sub).bound
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let δ : ℝ := (g z₀ - 1) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hg_ev : ∀ᶠ z in 𝓝[s] z₀, 1 + δ ≤ g z :=
    hg.continuousWithinAt.eventually (Ici_mem_nhds (by dsimp [δ]; linarith))
  have hf_small : ∀ᶠ z in 𝓝[s] z₀, f z ≤ 1 :=
    hf.continuousWithinAt.eventually (Iic_mem_nhds (by linarith : f z₀ < 1))
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun z : E ↦ M ^ (1 + δ) * ‖z - z₀‖ ^ δ) (𝓝[s] z₀) (𝓝 0) := by
    have hsub : ContinuousWithinAt (fun z : E ↦ z - z₀) s z₀ :=
      (continuous_id.sub continuous_const).continuousWithinAt
    have hnorm : Tendsto (fun z : E ↦ ‖z - z₀‖) (𝓝[s] z₀) (𝓝 0) := by
      simpa [sub_self] using hsub.norm.tendsto
    have hrpow := ((Real.continuous_rpow_const hδ_pos.le).tendsto 0).comp hnorm
    rw [Real.zero_rpow hδ_pos.ne'] at hrpow
    simpa using hrpow.const_mul (M ^ (1 + δ))
  filter_upwards [hf_nonneg, hC_bound, hg_ev, hf_small,
    hlim.eventually (Iic_mem_nhds hε)] with z hz_nn hz_C hz_g hz_f1 hz_eps
  have hg0_pos : 0 < g z₀ := by linarith
  simp only [hf0, Real.zero_rpow hg0_pos.ne', sub_zero, zero_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz_nn _)]
  have h1 : f z ^ g z ≤ f z ^ (1 + δ) :=
    Real.rpow_le_rpow_of_exponent_ge' hz_nn hz_f1 h1δ_pos.le hz_g
  have hf_le : f z ≤ M * ‖z - z₀‖ := by
    rw [(Real.norm_of_nonneg hz_nn).symm]
    exact hz_C.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
  have h2 : f z ^ (1 + δ) ≤ (M * ‖z - z₀‖) ^ (1 + δ) :=
    Real.rpow_le_rpow hz_nn hf_le h1δ_pos.le
  have h3 : (M * ‖z - z₀‖) ^ (1 + δ) = (M ^ (1 + δ) * ‖z - z₀‖ ^ δ) * ‖z - z₀‖ := by
    rw [Real.mul_rpow hM_pos.le (norm_nonneg _)]
    rcases eq_or_lt_of_le (norm_nonneg (z - z₀)) with h0 | hpos
    · rw [← h0, Real.zero_rpow h1δ_pos.ne', mul_zero, mul_zero]
    · rw [Real.rpow_add hpos, Real.rpow_one]; ring
  exact h1.trans (h2.trans (by rw [h3]; exact mul_le_mul_of_nonneg_right hz_eps (norm_nonneg _)))

private lemma hasFDerivWithinAt_chart_rpow_zero {u q : M → ℝ} {x : M}
    (hu_nn : ∀ᶠ y in 𝓝 x, 0 ≤ u y) (hu0 : u x = 0) (hq1 : 1 < q x)
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hq : MDifferentiableAt I 𝓘(ℝ) q x) :
    HasFDerivWithinAt (fun z ↦ (u ∘ (extChartAt I x).symm) z ^ (q ∘ (extChartAt I x).symm) z)
      (0 : E →L[ℝ] ℝ) (range I) (extChartAt I x x) := by
  have hchart_nn : ∀ᶠ z in 𝓝[range I] extChartAt I x x, 0 ≤ (u ∘ (extChartAt I x).symm) z := by
    have htend : Tendsto (extChartAt I x).symm (𝓝[range I] extChartAt I x x) (𝓝 x) := by
      simpa [extChartAt_self_eq] using
        (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt.tendsto
    exact htend.eventually hu_nn
  have hcu : DifferentiableWithinAt ℝ (u ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x x) := by
    simpa using (hu.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_comp_extChartAt_symm
  have hcq : DifferentiableWithinAt ℝ (q ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x x) := by
    simpa using (hq.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_comp_extChartAt_symm
  exact hasFDerivWithinAt_rpow_zero_of_nonneg hchart_nn (by simp [hu0]) (by simpa using hq1) hcu hcq

/-- Manifold differentiability of a variable real power `y ↦ u y ^ q y` at any point `x` where `u`
is locally nonnegative and `1 < q x` (including points where `u x = 0`). -/
theorem mdifferentiableAt_rpow_of_nonneg [IsManifold I 1 M] {u q : M → ℝ} {x : M}
    (hu_nn : ∀ᶠ y in 𝓝 x, 0 ≤ u y) (hq1 : 1 < q x)
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hq : MDifferentiableAt I 𝓘(ℝ) q x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ u y ^ q y) x := by
  rcases hu_nn.self_of_nhds.eq_or_lt with hu0 | hupos
  · have hfd := hasFDerivWithinAt_chart_rpow_zero I hu_nn hu0.symm hq1 hu hq
    have hdw : DifferentiableWithinAt ℝ ((fun y ↦ u y ^ q y) ∘ (extChartAt I x).symm)
        ((extChartAt I x).symm ⁻¹' univ ∩ range I) (extChartAt I x x) := by
      simpa [Function.comp_def] using hfd.differentiableWithinAt
    simpa [mdifferentiableWithinAt_univ] using
      hdw.mdifferentiableWithinAt_of_comp_extChartAt_symm (I := I) (s := univ) (x := x)
  · exact mdifferentiableAt_rpow_of_pos I hu hq hupos

/-- Unified variable-exponent power rule for the horizontal gradient of a locally nonnegative
function `u` with exponent `q(x) > 1`, valid at every point `x` including zeros `u(x) = 0`:
`∇_X (u^q)(x) = (u(x)^q(x) log u(x)) ∇_X q(x) + (q(x) u(x)^{q(x)-1}) ∇_X u(x)`. -/
theorem horizGrad_rpow_of_nonneg [IsManifold I 1 M] (X : κ → (x : M) → TangentSpace I x)
    {u q : M → ℝ} {x : M}
    (hu_nn : ∀ᶠ y in 𝓝 x, 0 ≤ u y) (hq1 : 1 < q x)
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hq : MDifferentiableAt I 𝓘(ℝ) q x) :
    horizGrad I X (fun y ↦ u y ^ q y) x =
      (u x ^ q x * Real.log (u x)) • horizGrad I X q x +
        (q x * u x ^ (q x - 1)) • horizGrad I X u x := by
  rcases hu_nn.self_of_nhds.eq_or_lt with hu0 | hupos
  · have hfd := hasFDerivWithinAt_chart_rpow_zero I hu_nn hu0.symm hq1 hu hq
    have hmd := mdifferentiableAt_rpow_of_nonneg I hu_nn hq1 hu hq
    have hmvf : mvfderiv I (fun y ↦ u y ^ q y) x = 0 := by
      rw [hmd.mvfderiv]
      exact hfd.fderivWithin I.uniqueDiffWithinAt_image
    have hq0 : q x ≠ 0 := by linarith
    have hqsub : q x - 1 ≠ 0 := by linarith
    ext k
    simp [horizGrad, hmvf, hu0.symm, Real.zero_rpow hq0, Real.zero_rpow hqsub]
  · exact horizGrad_rpow_of_pos I X hu hq hupos

end HorizontalCalculus

/-! ### Section 3: Formal Adjoints on Riemannian Manifolds and Euclidean Spaces -/

section FormalAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]

/-- Formal adjoint relation for a tangent vector field `Y` and an operator `YStar` on an open
domain `Ω : Opens M` with respect to a measure `μ`: for every `C¹` function `u` on `Ω` and every
smooth compactly supported test function `ψ ∈ C^∞_c(Ω)`, both integrands are integrable on `Ω` and
`∫_Ω u (Y^* ψ) dμ = ∫_Ω (Y u) ψ dμ`. -/
def IsFormalAdjointField (μ : Measure M) (Ω : Opens M)
    (Y : (x : M) → TangentSpace I x) (YStar : (M → ℝ) → (M → ℝ)) : Prop :=
  ∀ (u : M → ℝ), ContMDiffOn I 𝓘(ℝ) 1 u Ω →
    ∀ ψ : SmoothCompactSupport I Ω,
      IntegrableOn (fun x ↦ u x * YStar ψ x) Ω μ ∧
      IntegrableOn (fun x ↦ mvfderiv I u x (Y x) * ψ x) Ω μ ∧
      ∫ x in (Ω : Set M), u x * YStar ψ x ∂μ =
        ∫ x in (Ω : Set M), mvfderiv I u x (Y x) * ψ x ∂μ

/-- Definitional unfolding of `Manifold.IsFormalAdjointField`. -/
theorem isFormalAdjointField_def (μ : Measure M) (Ω : Opens M)
    (Y : (x : M) → TangentSpace I x) (YStar : (M → ℝ) → (M → ℝ)) :
    IsFormalAdjointField I μ Ω Y YStar ↔
      ∀ (u : M → ℝ), ContMDiffOn I 𝓘(ℝ) 1 u Ω →
        ∀ ψ : SmoothCompactSupport I Ω,
          IntegrableOn (fun x ↦ u x * YStar ψ x) Ω μ ∧
          IntegrableOn (fun x ↦ mvfderiv I u x (Y x) * ψ x) Ω μ ∧
          ∫ x in (Ω : Set M), u x * YStar ψ x ∂μ =
            ∫ x in (Ω : Set M), mvfderiv I u x (Y x) * ψ x ∂μ := Iff.rfl

end FormalAdjoint

/-- Extend a `C¹` function on `Ω` to a globally `C¹` function agreeing with it on the support of
`ψ : SmoothCompactSupport I Ω` and in a neighborhood of `{ψ ≠ 0}`. -/
private lemma exists_global_contMDiff_one_of_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    {Ω : Opens M} {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (ψ : SmoothCompactSupport I Ω) :
    ∃ u' : M → ℝ, ContMDiff I 𝓘(ℝ) 1 u' ∧
      (∀ x ∈ tsupport (ψ : M → ℝ), u' x = u x) ∧
      (∀ x, ψ x ≠ 0 → u' =ᶠ[𝓝 x] u) := by
  classical
  obtain ⟨ρ, hρ_cd, -, hρ_supp, hρ_one⟩ :=
    (isClosed_tsupport (ψ : M → ℝ)).exists_contMDiff_tsupport_subset_eq_one_iff (I := I)
      Ω.isOpen ψ.tsupport_subset
  let u' : M → ℝ := Set.indicator (Ω : Set M) (fun x ↦ ρ x * u x)
  have hu'_eq_mul : ∀ x, u' x = ρ x * u x := fun x ↦ by
    dsimp only [u']
    by_cases hx : x ∈ (Ω : Set M)
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρ_supp h), zero_mul]
  have hu'_cd : ContMDiff I 𝓘(ℝ) 1 u' := fun x ↦ by
    by_cases hxρ : x ∈ tsupport ρ
    · exact (((hρ_cd.of_le (by simp)).contMDiffAt.mul
        (hu.contMDiffAt (Ω.isOpen.mem_nhds (hρ_supp hxρ)))).congr_of_eventuallyEq
        (Eventually.of_forall hu'_eq_mul))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hxρ] with y hy
      rw [hu'_eq_mul, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨u', hu'_cd, fun x hx ↦ by rw [hu'_eq_mul, (hρ_one x).mp hx, one_mul], fun x hxψ ↦ ?_⟩
  have hopen : IsOpen {y : M | ψ y ≠ 0} :=
    isOpen_compl_iff.mpr (isClosed_singleton.preimage ψ.continuous)
  filter_upwards [hopen.mem_nhds hxψ] with y hy
  rw [hu'_eq_mul, (hρ_one y).mp (subset_tsupport _ hy), one_mul]

section RiemannianFormalAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Formal adjoint of a vector field `Y` with respect to the Riemannian volume measure:
`Y^* ψ = -div(ψ Y)`. -/
def riemannianFormalAdjoint [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Y : (x : M) → TangentSpace I x) (ψ : M → ℝ) (x : M) : ℝ :=
  -divergence I (fun y ↦ ψ y • Y y) x

/-- Definitional unfolding of `Manifold.riemannianFormalAdjoint`. -/
theorem riemannianFormalAdjoint_def [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Y : (x : M) → TangentSpace I x) (ψ : M → ℝ) (x : M) :
    riemannianFormalAdjoint I Y ψ x = -divergence I (fun y ↦ ψ y • Y y) x := rfl

/-- Expansion of `riemannianFormalAdjoint I Y ψ` via the divergence product rule:
`Y^* ψ(x) = -dψ_x(Y(x)) - ψ(x) div(Y)(x)`. -/
theorem riemannianFormalAdjoint_eq_sub [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {Y : (x : M) → TangentSpace I x} {ψ : M → ℝ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ) ψ x) (hY : MDifferentiableAt I I.tangent (T% Y) x) :
    riemannianFormalAdjoint I Y ψ x = -mvfderiv I ψ x (Y x) - ψ x * divergence I Y x := by
  have h := divergence_smul_function I ψ Y x hψ hY
  change divergence I (fun y ↦ ψ y • Y y) x = _ at h
  rw [riemannianFormalAdjoint_def, h]; ring

private lemma riemannianFormalAdjoint_ibp_on_left [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (Ω : Opens M) {Y : (x : M) → TangentSpace I x} (hY : ContMDiff I I.tangent 1 (T% Y))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f Ω) (ψ : SmoothCompactSupport I Ω) :
    IntegrableOn (fun x ↦ riemannianFormalAdjoint I Y f x * ψ x) Ω
      (TauCeti.riemannianVolume I M) ∧
    IntegrableOn (fun x ↦ f x * mvfderiv I (ψ : M → ℝ) x (Y x)) Ω
      (TauCeti.riemannianVolume I M) ∧
    ∫ x in (Ω : Set M), riemannianFormalAdjoint I Y f x * ψ x ∂TauCeti.riemannianVolume I M =
      ∫ x in (Ω : Set M), f x * mvfderiv I (ψ : M → ℝ) x (Y x) ∂TauCeti.riemannianVolume I M := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  obtain ⟨f', hf'_cd, hf'_ts, hf'_ev⟩ := exists_global_contMDiff_one_of_tsupport I hf ψ
  let f'Y : (x : M) → TangentSpace I x := fun x ↦ f' x • Y x
  have hf'Y_cd : ContMDiff I I.tangent 1 (T% f'Y) := hf'_cd.smul_section hY
  have hψ1 : ContMDiff I 𝓘(ℝ) 1 (ψ : M → ℝ) := ψ.contMDiff.of_le (by simp)
  have hdiv_cont : Continuous (divergence I f'Y) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hf'Y_cd)).continuous
  have hL_int_global : Integrable (fun x ↦ -(ψ x * divergence I f'Y x))
      (TauCeti.riemannianVolume I M) :=
    ((ψ.continuous.mul hdiv_cont).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right).neg
  have hL_eq_pt : ∀ x ∈ (Ω : Set M),
      -(ψ x * divergence I f'Y x) = riemannianFormalAdjoint I Y f x * ψ x := fun x hx ↦ by
    by_cases hxψ : ψ x = 0
    · simp [hxψ]
    · have hev := hf'_ev x hxψ
      have h1 := divergence_smul_function I f' Y x ((hf'_cd x).mdifferentiableAt one_ne_zero)
        ((hY x).mdifferentiableAt one_ne_zero)
      have h2 := divergence_smul_function I f Y x
        ((hf.contMDiffAt (Ω.isOpen.mem_nhds hx)).mdifferentiableAt one_ne_zero)
        ((hY x).mdifferentiableAt one_ne_zero)
      have hdiv_eq : divergence I f'Y x = divergence I (fun y ↦ f y • Y y) x := by
        change divergence I (f' • Y) x = divergence I (f • Y) x
        rw [h1, h2, hev.self_of_nhds, hev.mvfderiv_eq]
      rw [riemannianFormalAdjoint_def, hdiv_eq]; ring
  have hR_cont : Continuous (fun x ↦ mvfderiv I (ψ : M → ℝ) x (f'Y x)) :=
    ((hψ1.contMDiff_mvfderiv_apply (m := 0) (by norm_num)).comp
      (hf'Y_cd.of_le (by simp))).continuous
  have hR_supp : HasCompactSupport (fun x ↦ mvfderiv I (ψ : M → ℝ) x (f'Y x)) :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx ↦ by
      by_contra hnot
      have hmvf : mvfderiv I (ψ : M → ℝ) x = 0 := by
        simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq
      exact hx (by dsimp only; rw [hmvf]; rfl)
  have hR_int_global := hR_cont.integrable_of_hasCompactSupport (μ := TauCeti.riemannianVolume I M)
    hR_supp
  have hR_eq_pt : ∀ x ∈ (Ω : Set M),
      mvfderiv I (ψ : M → ℝ) x (f'Y x) = f x * mvfderiv I (ψ : M → ℝ) x (Y x) := fun x _ ↦ by
    by_cases hxψ : x ∈ tsupport (ψ : M → ℝ)
    · dsimp only [f'Y]; rw [hf'_ts x hxψ, map_smul, smul_eq_mul]
    · have hmvf : mvfderiv I (ψ : M → ℝ) x = 0 := by
        simpa using (notMem_tsupport_iff_eventuallyEq.mp hxψ).mvfderiv_eq
      rw [hmvf]; simp
  have hR_compl : ∀ x ∉ (Ω : Set M), mvfderiv I (ψ : M → ℝ) x (f'Y x) = 0 := fun x hx ↦ by
    have hmvf : mvfderiv I (ψ : M → ℝ) x = 0 := by
      simpa using (notMem_tsupport_iff_eventuallyEq.mp
        (fun h ↦ hx (ψ.tsupport_subset h))).mvfderiv_eq
    rw [hmvf]; rfl
  refine ⟨hL_int_global.integrableOn.congr_fun hL_eq_pt Ω.isOpen.measurableSet,
    hR_int_global.integrableOn.congr_fun hR_eq_pt Ω.isOpen.measurableSet, ?_⟩
  have hibp := TauCeti.Manifold.integral_mul_divergence hψ1 ψ.hasCompactSupport hf'Y_cd
  rw [← setIntegral_congr_fun Ω.isOpen.measurableSet hL_eq_pt,
    ← setIntegral_congr_fun Ω.isOpen.measurableSet hR_eq_pt,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [ψ.eq_zero_of_notMem hx, zero_mul, neg_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero hR_compl, integral_neg, hibp, neg_neg]

/-- On a smooth boundaryless Riemannian manifold `(M, g)`, `riemannianFormalAdjoint I Y` is the
formal adjoint of any `C¹` vector field `Y` with respect to `TauCeti.riemannianVolume I M`. -/
theorem isFormalAdjointField_riemannianFormalAdjoint [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (Ω : Opens M) {Y : (x : M) → TangentSpace I x} (hY : ContMDiff I I.tangent 1 (T% Y)) :
    IsFormalAdjointField I (TauCeti.riemannianVolume I M) Ω Y (riemannianFormalAdjoint I Y) := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  intro u hu ψ
  obtain ⟨u', hu'_cd, hu'_ts, hu'_ev⟩ := exists_global_contMDiff_one_of_tsupport I hu ψ
  let ψY : (x : M) → TangentSpace I x := fun x ↦ ψ x • Y x
  have hψY_cd : ContMDiff I I.tangent 1 (T% ψY) := (ψ.contMDiff.of_le (by simp)).smul_section hY
  have hψY_supp : HasCompactSupport (β := E) ψY :=
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (α := E) ψY)
      (tsupport_smul_subset_left _ _)
  have hψY_tsub : tsupport (α := E) ψY ⊆ (Ω : Set M) :=
    (tsupport_smul_subset_left _ _).trans ψ.tsupport_subset
  have hdiv_cont : Continuous (divergence I ψY) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hψY_cd)).continuous
  have hL_int_global : Integrable (fun x ↦ -(u' x * divergence I ψY x))
      (TauCeti.riemannianVolume I M) :=
    ((hu'_cd.continuous.mul hdiv_cont).integrable_of_hasCompactSupport
      (hψY_supp.divergence I).mul_left).neg
  have hL_eq_pt : ∀ x ∈ (Ω : Set M),
      -(u' x * divergence I ψY x) = u x * riemannianFormalAdjoint I Y ψ x := fun x _ ↦ by
    by_cases hxψ : x ∈ tsupport (ψ : M → ℝ)
    · rw [hu'_ts x hxψ, riemannianFormalAdjoint_def, mul_neg]
    · have hxψY : x ∉ tsupport (α := E) ψY := fun h ↦ hxψ (tsupport_smul_subset_left _ _ h)
      simp [riemannianFormalAdjoint, ψY, divergence_eq_zero_of_notMem_tsupport I hxψY]
  have hR_cont : Continuous (fun x ↦ mvfderiv I u' x (ψY x)) :=
    ((hu'_cd.contMDiff_mvfderiv_apply (m := 0) (by norm_num)).comp
      (hψY_cd.of_le (by simp))).continuous
  have hR_supp : HasCompactSupport (fun x ↦ mvfderiv I u' x (ψY x)) :=
    HasCompactSupport.of_support_subset_isCompact hψY_supp fun x hx ↦ by
      by_contra hnot
      have h0 : ψY x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hnot
      exact hx (by dsimp only; rw [h0, map_zero])
  have hR_int_global := hR_cont.integrable_of_hasCompactSupport (μ := TauCeti.riemannianVolume I M)
    hR_supp
  have hR_eq_pt : ∀ x ∈ (Ω : Set M),
      mvfderiv I u' x (ψY x) = mvfderiv I u x (Y x) * ψ x := fun x _ ↦ by
    by_cases hxψ : ψ x = 0
    · dsimp only [ψY]; rw [hxψ, zero_smul, map_zero, mul_zero]
    · dsimp only [ψY]; rw [(hu'_ev x hxψ).mvfderiv_eq, map_smul, smul_eq_mul, mul_comm]
  have hR_compl : ∀ x ∉ (Ω : Set M), mvfderiv I u' x (ψY x) = 0 := fun x hx ↦ by
    dsimp only [ψY]; rw [ψ.eq_zero_of_notMem hx, zero_smul, map_zero]
  refine ⟨hL_int_global.integrableOn.congr_fun hL_eq_pt Ω.isOpen.measurableSet,
    hR_int_global.integrableOn.congr_fun hR_eq_pt Ω.isOpen.measurableSet, ?_⟩
  have hibp := TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right
    hu'_cd hψY_cd hψY_supp
  rw [← setIntegral_congr_fun Ω.isOpen.measurableSet hL_eq_pt,
    ← setIntegral_congr_fun Ω.isOpen.measurableSet hR_eq_pt,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hψY_tsub h), mul_zero, neg_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero hR_compl, integral_neg, hibp, neg_neg]

end RiemannianFormalAdjoint

section EuclideanFormalAdjoint

/-- Formal adjoint of a coordinate vector field `Y(x) = ∑ j, a_j(x) ∂_{x_j}` on
`EuclideanSpace ℝ (Fin n)` with respect to Lebesgue measure:
`Y^* ψ(x) = -∑ j, ∂_{x_j} (a_j(x) ψ(x))`. -/
def euclideanFormalAdjoint {n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ j : Fin n, fderiv ℝ (fun y ↦ a j y * ψ y) x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `Manifold.euclideanFormalAdjoint`. -/
theorem euclideanFormalAdjoint_def {n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanFormalAdjoint a ψ x =
      -∑ j : Fin n, fderiv ℝ (fun y ↦ a j y * ψ y) x (EuclideanSpace.single j 1) := rfl

private lemma normedSpace_dir_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {F G : E → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (w : E) :
    Integrable (fun x ↦ F x * fderiv ℝ G x w) μ ∧
    Integrable (fun x ↦ fderiv ℝ F x w * G x) μ ∧
    ∫ x, F x * fderiv ℝ G x w ∂μ = -∫ x, fderiv ℝ F x w * G x ∂μ := by
  have h1 : Integrable (fun x ↦ F x * fderiv ℝ G x w) μ := by
    have hcont : Continuous (fun x ↦ F x * fderiv ℝ G x w) :=
      hF.continuous.mul ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hGc fun x hx ↦ by
        by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
  have h2 : Integrable (fun x ↦ fderiv ℝ F x w * G x) μ :=
    (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hG.continuous).integrable_of_hasCompactSupport hGc.mul_left
  refine ⟨h1, h2, ?_⟩
  have h0 := TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable (μ := μ)
    countable_empty (hF.mul hG).continuous hGc.mul_left
    (fun x _ ↦ ((hF.mul hG).differentiable one_ne_zero x).hasFDerivAt) w
  have hleib : ∀ x, fderiv ℝ (fun y ↦ F y * G y) x w =
      F x * fderiv ℝ G x w + fderiv ℝ F x w * G x := fun x ↦ by
    rw [((hF.differentiable one_ne_zero x).hasFDerivAt.fun_mul
      (hG.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  simp_rw [hleib] at h0
  rw [integral_add h1 h2] at h0
  linarith

private lemma mvfderiv_normedSpace_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (f : E → ℝ) (x : E) (a : ι → E → ℝ) (v : ι → E) :
    mvfderiv 𝓘(ℝ, E) f x ((∑ j : ι, a j x • v j : E) : TangentSpace 𝓘(ℝ, E) x) =
      ∑ j : ι, a j x * fderiv ℝ f x (v j) := by
  let w : TangentSpace 𝓘(ℝ, E) x := (∑ j : ι, a j x • v j : E)
  change mvfderiv 𝓘(ℝ, E) f x w = _
  rw [TauCeti.mvfderiv_eq_fderiv_apply f x w]
  change fderiv ℝ f x (∑ j : ι, a j x • v j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

private lemma normedSpace_formalAdjoint_ibp_on_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (v : ι → E) (a : ι → E → ℝ) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (Ω : Opens E) {f : E → ℝ} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 f Ω)
    (ψ : SmoothCompactSupport 𝓘(ℝ, E) Ω) :
    IntegrableOn (fun x ↦ (-∑ j : ι, fderiv ℝ (fun y ↦ a j y * f y) x (v j)) * ψ x) Ω μ ∧
    IntegrableOn (fun x ↦ f x * mvfderiv 𝓘(ℝ, E) (ψ : E → ℝ) x ((∑ j : ι, a j x • v j : E))) Ω μ ∧
    ∫ x in (Ω : Set E), (-∑ j : ι, fderiv ℝ (fun y ↦ a j y * f y) x (v j)) * ψ x ∂μ =
      ∫ x in (Ω : Set E),
        f x * mvfderiv 𝓘(ℝ, E) (ψ : E → ℝ) x ((∑ j : ι, a j x • v j : E)) ∂μ := by
  have hψ_cd : ContDiff ℝ 1 (ψ : E → ℝ) := (contMDiff_iff_contDiff.mp ψ.contMDiff).of_le (by simp)
  obtain ⟨f', hf'_md, hf'_ts, hf'_ev⟩ := exists_global_contMDiff_one_of_tsupport 𝓘(ℝ, E) hf ψ
  have hf'_cd : ContDiff ℝ 1 f' := contMDiff_iff_contDiff.mp hf'_md
  have hibp := fun j ↦ normedSpace_dir_ibp (μ := μ) ((ha j).mul hf'_cd) hψ_cd
    ψ.hasCompactSupport (v j)
  have hL_global : Integrable
      (fun x ↦ -∑ j : ι, fderiv ℝ (fun y ↦ a j y * f' y) x (v j) * ψ x) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hibp j).2.1).neg
  have hR_global : Integrable
      (fun x ↦ ∑ j : ι, (a j x * f' x) * fderiv ℝ (ψ : E → ℝ) x (v j)) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hibp j).1
  have hL_eq_pt : ∀ x ∈ (Ω : Set E),
      (-∑ j : ι, fderiv ℝ (fun y ↦ a j y * f' y) x (v j) * ψ x) =
        (-∑ j : ι, fderiv ℝ (fun y ↦ a j y * f y) x (v j)) * ψ x := fun x _ ↦ by
    by_cases hxψ : ψ x = 0
    · simp [hxψ]
    · rw [neg_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hevj : (fun y ↦ a j y * f' y) =ᶠ[𝓝 x] (fun y ↦ a j y * f y) :=
        (hf'_ev x hxψ).mono fun y hy ↦ by dsimp only; rw [hy]
      rw [hevj.fderiv_eq]
  have hR_eq_pt : ∀ x ∈ (Ω : Set E),
      (∑ j : ι, (a j x * f' x) * fderiv ℝ (ψ : E → ℝ) x (v j)) =
        f x * mvfderiv 𝓘(ℝ, E) (ψ : E → ℝ) x ((∑ j : ι, a j x • v j : E)) := fun x _ ↦ by
    rw [mvfderiv_normedSpace_sum, Finset.mul_sum]
    by_cases hxψ : x ∈ tsupport (ψ : E → ℝ)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hf'_ts x hxψ]; ring
    · simp [fderiv_of_notMem_tsupport ℝ hxψ]
  have hL_compl : ∀ x ∉ (Ω : Set E),
      (-∑ j : ι, fderiv ℝ (fun y ↦ a j y * f' y) x (v j) * ψ x) = 0 := fun x hx ↦ by
    simp [ψ.eq_zero_of_notMem hx]
  have hR_compl : ∀ x ∉ (Ω : Set E),
      (∑ j : ι, (a j x * f' x) * fderiv ℝ (ψ : E → ℝ) x (v j)) = 0 := fun x hx ↦ by
    simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (ψ.tsupport_subset h)]
  refine ⟨hL_global.integrableOn.congr_fun hL_eq_pt Ω.isOpen.measurableSet,
    hR_global.integrableOn.congr_fun hR_eq_pt Ω.isOpen.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun Ω.isOpen.measurableSet hL_eq_pt,
    ← setIntegral_congr_fun Ω.isOpen.measurableSet hR_eq_pt,
    setIntegral_eq_integral_of_forall_compl_eq_zero hL_compl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hR_compl,
    integral_neg, integral_finsetSum Finset.univ fun j _ ↦ (hibp j).2.1,
    integral_finsetSum Finset.univ fun j _ ↦ (hibp j).1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by linarith [(hibp j).2.2]

private lemma isFormalAdjointField_normedSpace_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (v : ι → E) (a : ι → E → ℝ) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (Ω : Opens E) :
    IsFormalAdjointField 𝓘(ℝ, E) μ Ω
      (fun x ↦ ((∑ j : ι, a j x • v j : E) : TangentSpace 𝓘(ℝ, E) x))
      (fun ψ x ↦ -∑ j : ι, fderiv ℝ (fun y ↦ a j y * ψ y) x (v j)) := by
  intro u hu ψ
  have hψ_cd : ContDiff ℝ 1 (ψ : E → ℝ) := (contMDiff_iff_contDiff.mp ψ.contMDiff).of_le (by simp)
  obtain ⟨u', hu'_md, hu'_ts, hu'_ev⟩ := exists_global_contMDiff_one_of_tsupport 𝓘(ℝ, E) hu ψ
  have hu'_cd : ContDiff ℝ 1 u' := contMDiff_iff_contDiff.mp hu'_md
  have hibp := fun j ↦ normedSpace_dir_ibp (μ := μ) hu'_cd ((ha j).mul hψ_cd)
    ψ.hasCompactSupport.mul_left (v j)
  have hL_global : Integrable
      (fun x ↦ -∑ j : ι, u' x * fderiv ℝ (fun y ↦ a j y * ψ y) x (v j)) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hibp j).1).neg
  have hR_global : Integrable
      (fun x ↦ ∑ j : ι, fderiv ℝ u' x (v j) * (a j x * ψ x)) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hibp j).2.1
  have hL_eq_pt : ∀ x ∈ (Ω : Set E),
      (-∑ j : ι, u' x * fderiv ℝ (fun y ↦ a j y * ψ y) x (v j)) =
        u x * -∑ j : ι, fderiv ℝ (fun y ↦ a j y * ψ y) x (v j) := fun x _ ↦ by
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxψ : x ∈ tsupport (ψ : E → ℝ)
    · rw [hu'_ts x hxψ]
    · simp [fderiv_of_notMem_tsupport ℝ fun h ↦
        hxψ (tsupport_mul_subset_right (f := a j) (g := (ψ : E → ℝ)) h)]
  have hR_eq_pt : ∀ x ∈ (Ω : Set E),
      (∑ j : ι, fderiv ℝ u' x (v j) * (a j x * ψ x)) =
        mvfderiv 𝓘(ℝ, E) u x ((∑ j : ι, a j x • v j : E)) * ψ x := fun x _ ↦ by
    by_cases hxψ : ψ x = 0
    · simp [hxψ]
    · rw [mvfderiv_normedSpace_sum, ← (hu'_ev x hxψ).fderiv_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL_compl : ∀ x ∉ (Ω : Set E),
      (-∑ j : ι, u' x * fderiv ℝ (fun y ↦ a j y * ψ y) x (v j)) = 0 := fun x hx ↦ by
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [fderiv_of_notMem_tsupport ℝ fun h ↦
      hx (ψ.tsupport_subset (tsupport_mul_subset_right (f := a j) (g := (ψ : E → ℝ)) h))]
  have hR_compl : ∀ x ∉ (Ω : Set E),
      (∑ j : ι, fderiv ℝ u' x (v j) * (a j x * ψ x)) = 0 := fun x hx ↦ by
    simp [ψ.eq_zero_of_notMem hx]
  refine ⟨hL_global.integrableOn.congr_fun hL_eq_pt Ω.isOpen.measurableSet,
    hR_global.integrableOn.congr_fun hR_eq_pt Ω.isOpen.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun Ω.isOpen.measurableSet hL_eq_pt,
    ← setIntegral_congr_fun Ω.isOpen.measurableSet hR_eq_pt,
    setIntegral_eq_integral_of_forall_compl_eq_zero hL_compl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hR_compl,
    integral_neg, integral_finsetSum Finset.univ fun j _ ↦ (hibp j).1,
    integral_finsetSum Finset.univ fun j _ ↦ (hibp j).2.1]
  simp_rw [(hibp _).2.2, Finset.sum_neg_distrib, neg_neg]

/-- On `EuclideanSpace ℝ (Fin n)` with Lebesgue measure, `euclideanFormalAdjoint a` is the formal
adjoint of the `C¹` coordinate vector field `Y(x) = ∑ j, a_j(x) e_j`. -/
theorem isFormalAdjointField_euclideanFormalAdjoint {n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsFormalAdjointField 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) volume Ω
      (fun x ↦ ((∑ j : Fin n, a j x • EuclideanSpace.single j 1 :
        EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
      (euclideanFormalAdjoint a) :=
  isFormalAdjointField_normedSpace_sum (fun j ↦ EuclideanSpace.single j 1) a ha Ω

end EuclideanFormalAdjoint

/-! ### Section 4: Sub-Riemannian Models (Heisenberg Group and Grushin Plane) -/

section SubRiemannianModels

private lemma isFormalAdjointField_normedSpace_divFree {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (v : ι → E) (a : ι → E → ℝ) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hdiv : ∀ x, ∑ j : ι, fderiv ℝ (a j) x (v j) = 0)
    (Ω : Opens E) (Y : (x : E) → TangentSpace 𝓘(ℝ, E) x)
    (hY : ∀ x, Y x = ((∑ j : ι, a j x • v j : E) : TangentSpace 𝓘(ℝ, E) x)) :
    IsFormalAdjointField 𝓘(ℝ, E) μ Ω Y
      (fun ψ x ↦ -mvfderiv 𝓘(ℝ, E) ψ x (Y x)) := by
  have hbase := isFormalAdjointField_normedSpace_sum (μ := μ) v a ha Ω
  have hYfun : Y = fun x ↦ ((∑ j : ι, a j x • v j : E) : TangentSpace 𝓘(ℝ, E) x) := funext hY
  rw [hYfun]
  intro u hu ψ
  have hψd : ∀ x, DifferentiableAt ℝ (ψ : E → ℝ) x := fun x ↦
    (contMDiff_iff_contDiff.mp ψ.contMDiff).differentiable (by simp) x
  have hstar : ∀ x, -∑ j : ι, fderiv ℝ (fun y ↦ a j y * ψ y) x (v j) =
      -mvfderiv 𝓘(ℝ, E) (ψ : E → ℝ) x ((∑ j : ι, a j x • v j : E)) := fun x ↦ by
    rw [mvfderiv_normedSpace_sum]
    congr 1
    have hleib : ∀ j, fderiv ℝ (fun y ↦ a j y * ψ y) x (v j) =
        a j x * fderiv ℝ (ψ : E → ℝ) x (v j) + fderiv ℝ (a j) x (v j) * ψ x := fun j ↦ by
      rw [(((ha j).differentiable one_ne_zero x).hasFDerivAt.fun_mul (hψd x).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    simp_rw [hleib, Finset.sum_add_distrib, ← Finset.sum_mul, hdiv x, zero_mul, add_zero]
  simpa only [← hstar] using hbase u hu ψ

/-- The two left-invariant horizontal vector fields on the Heisenberg group `ℝ × ℝ × ℝ`
(`N = 2 < 3`): `X_0(x, y, z) = (1, 0, -y/2)` and `X_1(x, y, z) = (0, 1, x/2)`. -/
def heisenbergHorizFrame : Fin 2 → (p : ℝ × ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p
  | 0 => fun p ↦ (1, 0, -p.2.1 / 2)
  | 1 => fun p ↦ (0, 1, p.1 / 2)

/-- Definitional branching formula for `Manifold.heisenbergHorizFrame`. -/
theorem heisenbergHorizFrame_def (k : Fin 2) (p : ℝ × ℝ × ℝ) :
    heisenbergHorizFrame k p =
      if k = 0 then ((1, 0, -p.2.1 / 2) : ℝ × ℝ × ℝ) else ((0, 1, p.1 / 2) : ℝ × ℝ × ℝ) := by
  fin_cases k <;> rfl

/-- The Heisenberg horizontal vector fields are divergence-free, so each `X_k` has formal adjoint
`X_k^* ψ = -X_k ψ` with respect to Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem isFormalAdjointField_heisenbergHorizFrame (Ω : Opens (ℝ × ℝ × ℝ)) (k : Fin 2) :
    IsFormalAdjointField 𝓘(ℝ, ℝ × ℝ × ℝ) volume Ω (heisenbergHorizFrame k)
      (fun ψ p ↦ -horizDeriv 𝓘(ℝ, ℝ × ℝ × ℝ) heisenbergHorizFrame k ψ p) := by
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let v : Fin 3 → ℝ × ℝ × ℝ
    | 0 => (1, 0, 0)
    | 1 => (0, 1, 0)
    | 2 => (0, 0, 1)
  fin_cases k
  · let a : Fin 3 → ℝ × ℝ × ℝ → ℝ
      | 0 => fun _ ↦ 1
      | 1 => fun _ ↦ 0
      | 2 => fun p ↦ -p.2.1 / 2
    refine isFormalAdjointField_normedSpace_divFree v a
      (fun j ↦ by fin_cases j <;> first | exact contDiff_const |
        exact ((contDiff_fst.comp contDiff_snd).neg).div_const 2)
      (fun p ↦ ?_) Ω (heisenbergHorizFrame 0)
      (fun p ↦ by change ((1, 0, -p.2.1 / 2) : ℝ × ℝ × ℝ) = _; simp [Fin.sum_univ_three, a, v])
    have ha2 : HasFDerivAt (a 2) (-(2⁻¹ : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)).const_mul
        (-(2⁻¹ : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [a]; ring)
    rw [Fin.sum_univ_three, ha2.fderiv]
    simp [a, v]
  · let a : Fin 3 → ℝ × ℝ × ℝ → ℝ
      | 0 => fun _ ↦ 0
      | 1 => fun _ ↦ 1
      | 2 => fun p ↦ p.1 / 2
    refine isFormalAdjointField_normedSpace_divFree v a
      (fun j ↦ by fin_cases j <;> first | exact contDiff_const | exact contDiff_fst.div_const 2)
      (fun p ↦ ?_) Ω (heisenbergHorizFrame 1)
      (fun p ↦ by change ((0, 1, p.1 / 2) : ℝ × ℝ × ℝ) = _; simp [Fin.sum_univ_three, a, v])
    have ha2 : HasFDerivAt (a 2) ((2⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)).const_mul
        (2⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [a]; ring)
    rw [Fin.sum_univ_three, ha2.fderiv]
    simp [a, v]

/-- The Grushin frame on `EuclideanSpace ℝ (Fin 2)`:
`X_0(x) = ∂_{x_0}` and `X_1(x) = x_0 ∂_{x_1}` (rank-varying, dropping to rank `1` on
`{x_0 = 0}`). -/
def grushinHorizFrame :
    Fin 2 → (x : EuclideanSpace ℝ (Fin 2)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x
  | 0 => fun _ ↦ EuclideanSpace.single 0 1
  | 1 => fun x ↦ x 0 • EuclideanSpace.single 1 1

/-- Definitional branching formula for `Manifold.grushinHorizFrame`. -/
theorem grushinHorizFrame_def (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    grushinHorizFrame k x =
      if k = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      else x 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  fin_cases k <;> rfl

/-- The Grushin vector fields are divergence-free, so each `X_k` has formal adjoint
`X_k^* ψ = -X_k ψ` with respect to Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFormalAdjointField_grushinHorizFrame (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 2) :
    IsFormalAdjointField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) volume Ω (grushinHorizFrame k)
      (fun ψ x ↦ -horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) grushinHorizFrame k ψ x) := by
  fin_cases k
  · let a : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
      | 0 => fun _ ↦ 1
      | 1 => fun _ ↦ 0
    refine isFormalAdjointField_normedSpace_divFree (fun j ↦ EuclideanSpace.single j 1) a
      (fun j ↦ by fin_cases j <;> exact contDiff_const)
      (fun x ↦ by rw [Fin.sum_univ_two]; simp [a]) Ω (grushinHorizFrame 0)
      (fun x ↦ by
        change EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = _
        simp [Fin.sum_univ_two, a])
  · let a : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
      | 0 => fun _ ↦ 0
      | 1 => fun x ↦ x 0
    refine isFormalAdjointField_normedSpace_divFree (fun j ↦ EuclideanSpace.single j 1) a
      (fun j ↦ by fin_cases j <;> first | exact contDiff_const |
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
      (fun x ↦ ?_) Ω (grushinHorizFrame 1)
      (fun x ↦ by
        change x 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = _
        simp [Fin.sum_univ_two, a])
    have ha1 : HasFDerivAt (a 1) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    rw [Fin.sum_univ_two, ha1.fderiv]
    simp [a]

end SubRiemannianModels

/-! ### Section 5: Canonical Sub-Laplacian and `p(x)`-Sub-Laplacian -/

section SubLaplacians

variable {M : Type*} {κ : Type*} [Fintype κ]

/-- Horizontal formal-adjoint divergence `∇_X^* Φ = -∑ k, X_k^* (Φ_k)` of a `EuclideanSpace ℝ κ`-
valued horizontal vector field `Φ : M → EuclideanSpace ℝ κ`. -/
def horizAdjointDiv (XStar : κ → (M → ℝ) → (M → ℝ))
    (Φ : M → EuclideanSpace ℝ κ) (x : M) : ℝ :=
  -∑ k : κ, XStar k (fun y ↦ Φ y k) x

/-- Definitional unfolding of `Manifold.horizAdjointDiv`. -/
theorem horizAdjointDiv_def (XStar : κ → (M → ℝ) → (M → ℝ))
    (Φ : M → EuclideanSpace ℝ κ) (x : M) :
    horizAdjointDiv XStar Φ x = -∑ k : κ, XStar k (fun y ↦ Φ y k) x := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Classical canonical sub-Laplacian `ℒ_X u = ∑ k, X_k^* (X_k u)`. -/
def canonicalSubLaplacian (XStar : κ → (M → ℝ) → (M → ℝ)) (I : ModelWithCorners ℝ E H)
    (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) : ℝ :=
  ∑ k : κ, XStar k (horizDeriv I X k u) x

/-- Definitional unfolding of `Manifold.canonicalSubLaplacian`. -/
theorem canonicalSubLaplacian_def (XStar : κ → (M → ℝ) → (M → ℝ)) (I : ModelWithCorners ℝ E H)
    (X : κ → (x : M) → TangentSpace I x) (u : M → ℝ) (x : M) :
    canonicalSubLaplacian XStar I X u x = ∑ k : κ, XStar k (horizDeriv I X k u) x := rfl

/-- Classical `p(x)`-sub-Laplacian `ℒ_{p(·)} u = ∇_X^* (‖∇_X u‖^{p(x) - 2} ∇_X u)` for a variable
exponent `p : M → ℝ` and a family of vector fields `X` with formal adjoints `XStar`. -/
def pSubLaplacian (XStar : κ → (M → ℝ) → (M → ℝ)) (I : ModelWithCorners ℝ E H)
    (X : κ → (x : M) → TangentSpace I x) (p : M → ℝ) (u : M → ℝ) (x : M) : ℝ :=
  horizAdjointDiv XStar (fun y ↦ ‖horizGrad I X u y‖ ^ (p y - 2) • horizGrad I X u y) x

/-- Definitional unfolding of `Manifold.pSubLaplacian`. -/
theorem pSubLaplacian_def (XStar : κ → (M → ℝ) → (M → ℝ)) (I : ModelWithCorners ℝ E H)
    (X : κ → (x : M) → TangentSpace I x) (p : M → ℝ) (u : M → ℝ) (x : M) :
    pSubLaplacian XStar I X p u x =
      horizAdjointDiv XStar (fun y ↦ ‖horizGrad I X u y‖ ^ (p y - 2) • horizGrad I X u y) x := rfl

/-- Classical-to-weak integration by parts for the `p(x)`-sub-Laplacian:
for any formal adjoint family `XStar` satisfying integration by parts on `C¹` flux components
against `SmoothCompactSupport I Ω`,
`∫_Ω (-ℒ_{p(·)} u) ψ dμ = ∫_Ω ‖∇_X u‖^{p(x) - 2} ⟪∇_X u, ∇_X ψ⟫ dμ`. -/
theorem integral_neg_pSubLaplacian_mul_eq [MeasurableSpace M]
    (I : ModelWithCorners ℝ E H) {μ : Measure M} {Ω : Opens M}
    {X : κ → (x : M) → TangentSpace I x} {XStar : κ → (M → ℝ) → (M → ℝ)} {p u : M → ℝ}
    (hflux : ∀ k, ContMDiffOn I 𝓘(ℝ) 1
      (fun y ↦ ‖horizGrad I X u y‖ ^ (p y - 2) * horizDeriv I X k u y) Ω)
    (hibp : ∀ (k : κ) (f : M → ℝ), ContMDiffOn I 𝓘(ℝ) 1 f Ω →
      ∀ ψ : SmoothCompactSupport I Ω,
        IntegrableOn (fun x ↦ XStar k f x * ψ x) Ω μ ∧
        IntegrableOn (fun x ↦ f x * mvfderiv I (ψ : M → ℝ) x (X k x)) Ω μ ∧
        ∫ x in (Ω : Set M), XStar k f x * ψ x ∂μ =
          ∫ x in (Ω : Set M), f x * mvfderiv I (ψ : M → ℝ) x (X k x) ∂μ)
    (ψ : SmoothCompactSupport I Ω) :
    ∫ x in (Ω : Set M), (-pSubLaplacian XStar I X p u x) * ψ x ∂μ =
      ∫ x in (Ω : Set M),
        ‖horizGrad I X u x‖ ^ (p x - 2) * ⟪horizGrad I X u x, horizGrad I X ψ x⟫_ℝ ∂μ := by
  let Φ : κ → M → ℝ := fun k y ↦ ‖horizGrad I X u y‖ ^ (p y - 2) * horizDeriv I X k u y
  have hL_pt : ∀ x, (-pSubLaplacian XStar I X p u x) * ψ x =
      ∑ k : κ, XStar k (Φ k) x * ψ x := fun x ↦ by
    simp only [pSubLaplacian, horizAdjointDiv, neg_neg, Finset.sum_mul, Φ, PiLp.smul_apply,
      smul_eq_mul, horizGrad_apply]
  have hR_pt : ∀ x,
      ‖horizGrad I X u x‖ ^ (p x - 2) * ⟪horizGrad I X u x, horizGrad I X ψ x⟫_ℝ =
        ∑ k : κ, Φ k x * mvfderiv I (ψ : M → ℝ) x (X k x) := fun x ↦ by
    rw [inner_horizGrad_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Φ, horizDeriv_apply, mul_assoc]
  simp_rw [hL_pt, hR_pt]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hibp k (Φ k) (hflux k) ψ).1,
    integral_finsetSum Finset.univ fun k _ ↦ (hibp k (Φ k) (hflux k) ψ).2.1]
  exact Finset.sum_congr rfl fun k _ ↦ (hibp k (Φ k) (hflux k) ψ).2.2

/-- Classical-to-weak integration by parts for the Riemannian `p(x)`-sub-Laplacian on a smooth
boundaryless Riemannian manifold `(M, g)` with respect to `TauCeti.riemannianVolume I M`. -/
theorem integral_neg_pSubLaplacian_mul_eq_riemannian [FiniteDimensional ℝ E]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} {X : κ → (x : M) → TangentSpace I x}
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k))) {p u : M → ℝ}
    (hflux : ∀ k, ContMDiffOn I 𝓘(ℝ) 1
      (fun y ↦ ‖horizGrad I X u y‖ ^ (p y - 2) * horizDeriv I X k u y) Ω)
    (ψ : SmoothCompactSupport I Ω) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    ∫ x in (Ω : Set M),
        (-pSubLaplacian (fun k ↦ riemannianFormalAdjoint I (X k)) I X p u x) * ψ x
        ∂TauCeti.riemannianVolume I M =
      ∫ x in (Ω : Set M),
        ‖horizGrad I X u x‖ ^ (p x - 2) * ⟪horizGrad I X u x, horizGrad I X ψ x⟫_ℝ
        ∂TauCeti.riemannianVolume I M := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  exact integral_neg_pSubLaplacian_mul_eq I hflux
    (fun k _ hf φ ↦ riemannianFormalAdjoint_ibp_on_left I Ω (hX k) hf φ) ψ

/-- Classical-to-weak integration by parts for the Euclidean coordinate `p(x)`-sub-Laplacian on
`EuclideanSpace ℝ (Fin n)` with respect to Lebesgue measure `volume`. -/
theorem integral_neg_pSubLaplacian_mul_eq_euclidean {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (a : κ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ k j, ContDiff ℝ 1 (a k j))
    {p u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hflux : ∀ k, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1
      (fun y ↦
        ‖horizGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun k x ↦ ((∑ j : Fin n, a k j x • EuclideanSpace.single j 1 :
            EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
          u y‖ ^ (p y - 2) *
          horizDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            (fun k x ↦ ((∑ j : Fin n, a k j x • EuclideanSpace.single j 1 :
              EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
            k u y) Ω)
    (ψ : SmoothCompactSupport 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (-pSubLaplacian (fun k ↦ euclideanFormalAdjoint (a k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun k x ↦ ((∑ j : Fin n, a k j x • EuclideanSpace.single j 1 :
            EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
          p u x) * ψ x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖horizGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun k x ↦ ((∑ j : Fin n, a k j x • EuclideanSpace.single j 1 :
            EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
          u x‖ ^ (p x - 2) *
        ⟪horizGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun k x ↦ ((∑ j : Fin n, a k j x • EuclideanSpace.single j 1 :
            EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
          u x,
         horizGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun k x ↦ ((∑ j : Fin n, a k j x • EuclideanSpace.single j 1 :
            EuclideanSpace ℝ (Fin n)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
          ψ x⟫_ℝ :=
  integral_neg_pSubLaplacian_mul_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hflux
    (fun k _ hf φ ↦
      normedSpace_formalAdjoint_ibp_on_left (fun j ↦ EuclideanSpace.single j 1) (a k) (ha k)
        Ω hf φ)
    ψ

end SubLaplacians

/-! ### Section 6: Distributional Weak Horizontal Gradient -/

section WeakHorizGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {κ : Type*}

/-- Distributional weak horizontal gradient predicate on an open domain `Ω : Opens M` with respect
to a measure `μ` and formal adjoint operators `XStar`: `u` and `g : M → EuclideanSpace ℝ κ` are
`μ.restrict Ω`-a.e. strongly measurable and locally integrable on `Ω`, and
`∫_Ω u (X_k^* ψ) dμ = ∫_Ω g_k ψ dμ` for every `k : κ` and every `ψ : SmoothCompactSupport I Ω`. -/
def HasWeakHorizGrad (μ : Measure M) (Ω : Opens M)
    (XStar : κ → (M → ℝ) → (M → ℝ)) (u : M → ℝ) (g : M → EuclideanSpace ℝ κ) : Prop :=
  AEStronglyMeasurable u (μ.restrict Ω) ∧
    AEStronglyMeasurable g (μ.restrict Ω) ∧
    LocallyIntegrableOn u Ω μ ∧
    (∀ k : κ, LocallyIntegrableOn (fun x ↦ g x k) Ω μ) ∧
    ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      ∫ x in (Ω : Set M), u x * XStar k ψ x ∂μ =
        ∫ x in (Ω : Set M), g x k * ψ x ∂μ

/-- Definitional unfolding of `Manifold.HasWeakHorizGrad`. -/
theorem hasWeakHorizGrad_def (μ : Measure M) (Ω : Opens M)
    (XStar : κ → (M → ℝ) → (M → ℝ)) (u : M → ℝ) (g : M → EuclideanSpace ℝ κ) :
    HasWeakHorizGrad I μ Ω XStar u g ↔
      AEStronglyMeasurable u (μ.restrict Ω) ∧
        AEStronglyMeasurable g (μ.restrict Ω) ∧
        LocallyIntegrableOn u Ω μ ∧
        (∀ k : κ, LocallyIntegrableOn (fun x ↦ g x k) Ω μ) ∧
        ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
          ∫ x in (Ω : Set M), u x * XStar k ψ x ∂μ =
            ∫ x in (Ω : Set M), g x k * ψ x ∂μ := Iff.rfl

variable {I}

/-- The zero function has zero weak horizontal gradient. -/
@[simp]
theorem HasWeakHorizGrad.zero {μ : Measure M} {Ω : Opens M}
    {XStar : κ → (M → ℝ) → (M → ℝ)} :
    HasWeakHorizGrad I μ Ω XStar 0 0 :=
  ⟨aestronglyMeasurable_const, aestronglyMeasurable_const,
    locallyIntegrableOn_zero, fun _ ↦ locallyIntegrableOn_zero, fun _ _ ↦ by simp⟩

/-- Congruence of `HasWeakHorizGrad` under `μ.restrict Ω`-a.e. equal functions and gradients. -/
theorem HasWeakHorizGrad.congr_ae {μ : Measure M} {Ω : Opens M}
    {XStar : κ → (M → ℝ) → (M → ℝ)} {u u' : M → ℝ} {g g' : M → EuclideanSpace ℝ κ}
    (h : HasWeakHorizGrad I μ Ω XStar u g)
    (hu : u' =ᵐ[μ.restrict Ω] u) (hg : g' =ᵐ[μ.restrict Ω] g) :
    HasWeakHorizGrad I μ Ω XStar u' g' := by
  refine ⟨h.1.congr hu.symm, h.2.1.congr hg.symm,
    LocallyIntegrableOn.congr hu.symm h.2.2.1,
    fun k ↦ LocallyIntegrableOn.congr (hg.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      (h.2.2.2.1 k),
    fun k ψ ↦ ?_⟩
  have hL : ∫ x in (Ω : Set M), u' x * XStar k ψ x ∂μ =
      ∫ x in (Ω : Set M), u x * XStar k ψ x ∂μ :=
    integral_congr_ae (hu.mono fun x hx ↦ by dsimp only; rw [hx])
  have hR : ∫ x in (Ω : Set M), g' x k * ψ x ∂μ =
      ∫ x in (Ω : Set M), g x k * ψ x ∂μ :=
    integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hL, hR, h.2.2.2.2 k ψ]

/-- Constant scalar multiplication preserves `HasWeakHorizGrad`. -/
theorem HasWeakHorizGrad.const_smul [Finite κ] {μ : Measure M} {Ω : Opens M}
    {XStar : κ → (M → ℝ) → (M → ℝ)} {u : M → ℝ} {g : M → EuclideanSpace ℝ κ}
    (h : HasWeakHorizGrad I μ Ω XStar u g) (c : ℝ) :
    HasWeakHorizGrad I μ Ω XStar (c • u) (c • g) := by
  have _ : Fintype κ := Fintype.ofFinite κ
  refine ⟨h.1.const_smul c, h.2.1.const_smul c,
    h.2.2.1.smul c, fun k ↦ (h.2.2.2.1 k).smul c, fun k ψ ↦ ?_⟩
  have hL : ∫ x in (Ω : Set M), (c • u) x * XStar k ψ x ∂μ =
      c * ∫ x in (Ω : Set M), u x * XStar k ψ x ∂μ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _
  have hR : ∫ x in (Ω : Set M), (c • g) x k * ψ x ∂μ =
      c * ∫ x in (Ω : Set M), g x k * ψ x ∂μ := by
    simp_rw [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _
  rw [hL, hR, h.2.2.2.2 k ψ]

/-- Negation preserves `HasWeakHorizGrad`. -/
theorem HasWeakHorizGrad.neg [Finite κ] {μ : Measure M} {Ω : Opens M}
    {XStar : κ → (M → ℝ) → (M → ℝ)} {u : M → ℝ} {g : M → EuclideanSpace ℝ κ}
    (h : HasWeakHorizGrad I μ Ω XStar u g) :
    HasWeakHorizGrad I μ Ω XStar (-u) (-g) := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℝ)

/-- Additivity of `HasWeakHorizGrad`, provided the test pairings `u_i * X_k^* ψ` and `g_i k * ψ` are
integrable on `Ω` (automatic whenever `X_k^* ψ` is continuous with compact support in `Ω`). -/
theorem HasWeakHorizGrad.add [Finite κ] {μ : Measure M} {Ω : Opens M}
    {XStar : κ → (M → ℝ) → (M → ℝ)} {u₁ u₂ : M → ℝ} {g₁ g₂ : M → EuclideanSpace ℝ κ}
    (h₁ : HasWeakHorizGrad I μ Ω XStar u₁ g₁) (h₂ : HasWeakHorizGrad I μ Ω XStar u₂ g₂)
    (hintL₁ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ u₁ x * XStar k ψ x) Ω μ)
    (hintL₂ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ u₂ x * XStar k ψ x) Ω μ)
    (hintR₁ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ g₁ x k * ψ x) Ω μ)
    (hintR₂ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ g₂ x k * ψ x) Ω μ) :
    HasWeakHorizGrad I μ Ω XStar (u₁ + u₂) (g₁ + g₂) := by
  have _ : Fintype κ := Fintype.ofFinite κ
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1,
    h₁.2.2.1.add h₂.2.2.1, fun k ↦ (h₁.2.2.2.1 k).add (h₂.2.2.2.1 k), fun k ψ ↦ ?_⟩
  have hL : ∫ x in (Ω : Set M), (u₁ + u₂) x * XStar k ψ x ∂μ =
      (∫ x in (Ω : Set M), u₁ x * XStar k ψ x ∂μ) +
        ∫ x in (Ω : Set M), u₂ x * XStar k ψ x ∂μ := by
    simp_rw [Pi.add_apply, add_mul]; exact integral_add (hintL₁ k ψ) (hintL₂ k ψ)
  have hR : ∫ x in (Ω : Set M), (g₁ + g₂) x k * ψ x ∂μ =
      (∫ x in (Ω : Set M), g₁ x k * ψ x ∂μ) +
        ∫ x in (Ω : Set M), g₂ x k * ψ x ∂μ := by
    simp_rw [Pi.add_apply, PiLp.add_apply, add_mul]; exact integral_add (hintR₁ k ψ) (hintR₂ k ψ)
  rw [hL, hR, h₁.2.2.2.2 k ψ, h₂.2.2.2.2 k ψ]

/-- Subtractivity of `HasWeakHorizGrad` under integrability of the test pairings. -/
theorem HasWeakHorizGrad.sub [Finite κ] {μ : Measure M} {Ω : Opens M}
    {XStar : κ → (M → ℝ) → (M → ℝ)} {u₁ u₂ : M → ℝ} {g₁ g₂ : M → EuclideanSpace ℝ κ}
    (h₁ : HasWeakHorizGrad I μ Ω XStar u₁ g₁) (h₂ : HasWeakHorizGrad I μ Ω XStar u₂ g₂)
    (hintL₁ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ u₁ x * XStar k ψ x) Ω μ)
    (hintL₂ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ u₂ x * XStar k ψ x) Ω μ)
    (hintR₁ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ g₁ x k * ψ x) Ω μ)
    (hintR₂ : ∀ (k : κ) (ψ : SmoothCompactSupport I Ω),
      IntegrableOn (fun x ↦ g₂ x k * ψ x) Ω μ) :
    HasWeakHorizGrad I μ Ω XStar (u₁ - u₂) (g₁ - g₂) := by
  have hadd := h₁.add h₂.neg hintL₁
    (fun k ψ ↦ by simpa [Pi.neg_apply, neg_mul] using (hintL₂ k ψ).neg)
    hintR₁
    (fun k ψ ↦ by simpa [Pi.neg_apply, PiLp.neg_apply, neg_mul] using (hintR₂ k ψ).neg)
  simpa only [sub_eq_add_neg] using hadd

/-- Every `C¹` function on `Ω` has its classical horizontal gradient `horizGrad I X u` as a weak
horizontal gradient, provided the vector fields `X_k` are continuous on `Ω`, each `XStar k` is a
formal adjoint of `X k`, and `μ` is locally finite on `M`. -/
theorem HasWeakHorizGrad.of_contMDiffOn_one [Finite κ] [IsManifold I 1 M] [BorelSpace M]
    {μ : Measure M} [IsLocallyFiniteMeasure μ]
    {Ω : Opens M} {X : κ → (x : M) → TangentSpace I x}
    {XStar : κ → (M → ℝ) → (M → ℝ)}
    (hX : ∀ k, ContinuousOn (T% (X k)) Ω)
    (hadj : ∀ k, IsFormalAdjointField I μ Ω (X k) (XStar k))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) :
    HasWeakHorizGrad I μ Ω XStar u (horizGrad I X u) := by
  have _ : Fintype κ := Fintype.ofFinite κ
  have hderiv_cont : ∀ k, ContinuousOn (horizDeriv I X k u) Ω := fun k ↦
    (hu.contMDiffOn_mvfderiv_apply Ω.isOpen
      (contMDiffOn_zero_iff.mpr (hX k)) (by norm_num)).continuousOn
  have hgrad_cont : ContinuousOn (horizGrad I X u) Ω :=
    (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hderiv_cont)
  refine ⟨hu.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet,
    hgrad_cont.aestronglyMeasurable Ω.isOpen.measurableSet,
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    fun k ↦ (hderiv_cont k).locallyIntegrableOn Ω.isOpen.measurableSet,
    fun k ψ ↦ (hadj k u hu ψ).2.2⟩

/-- Almost-everywhere uniqueness of weak horizontal gradients on any finite-dimensional smooth
manifold with a Borel measure `μ` and countable index type `κ` (in particular, any finite `κ`). -/
theorem HasWeakHorizGrad.ae_eq [Countable κ] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
    {μ : Measure M} {Ω : Opens M} {XStar : κ → (M → ℝ) → (M → ℝ)}
    {u : M → ℝ} {g₁ g₂ : M → EuclideanSpace ℝ κ}
    (h₁ : HasWeakHorizGrad I μ Ω XStar u g₁)
    (h₂ : HasWeakHorizGrad I μ Ω XStar u g₂) :
    g₁ =ᵐ[μ.restrict Ω] g₂ := by
  have hcoord : ∀ k : κ, ∀ᵐ x ∂μ.restrict Ω, g₁ x k = g₂ x k := fun k ↦ by
    let f : M → ℝ := fun x ↦ g₁ x k - g₂ x k
    have hloc : LocallyIntegrableOn f Ω μ := (h₁.2.2.2.1 k).sub (h₂.2.2.2.1 k)
    have hae0 : ∀ᵐ x ∂μ, x ∈ (Ω : Set M) → f x = 0 :=
      Ω.isOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hloc fun φ hφ hφc hφsub ↦ by
        let ψ : SmoothCompactSupport I Ω := SmoothCompactSupport.mk ⟨φ, hφ⟩ hφc hφsub
        have h_int_eq : ∫ x in (Ω : Set M), g₁ x k * ψ x ∂μ =
            ∫ x in (Ω : Set M), g₂ x k * ψ x ∂μ :=
          (h₁.2.2.2.2 k ψ).symm.trans (h₂.2.2.2.2 k ψ)
        have hint : ∀ g' : M → EuclideanSpace ℝ κ,
            LocallyIntegrableOn (fun x ↦ g' x k) Ω μ →
            IntegrableOn (fun x ↦ g' x k * φ x) Ω μ := fun g' hg' ↦ by
          have hK : IntegrableOn (fun x ↦ g' x k * φ x) (tsupport φ) μ := by
            have h1 := hg'.integrableOn_compact_subset hφsub hφc
            obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hφ.continuous.continuousOn
            exact Integrable.mul_bdd h1 hφ.continuous.aestronglyMeasurable.restrict
              ((ae_restrict_mem hφc.isClosed.measurableSet).mono fun x hx ↦ hC x hx)
          refine (hK.integrable_indicator hφc.isClosed.measurableSet).integrableOn.congr_fun
            (fun x _ ↦ ?_) Ω.isOpen.measurableSet
          by_cases hx : x ∈ tsupport φ
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set M)) fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsub h), zero_smul]]
        have hsub_eq : ∫ x in (Ω : Set M), φ x • f x ∂μ =
            (∫ x in (Ω : Set M), g₁ x k * φ x ∂μ) -
              ∫ x in (Ω : Set M), g₂ x k * φ x ∂μ := by
          rw [← integral_sub (hint g₁ (h₁.2.2.2.1 k)) (hint g₂ (h₂.2.2.2.1 k))]
          exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by
            dsimp only [f, smul_eq_mul]; ring
        have hφψ : (φ : M → ℝ) = (ψ : M → ℝ) :=
          (SmoothCompactSupport.coe_mk (I := I) (Ω := Ω) ⟨φ, hφ⟩ hφc hφsub).symm
        rw [hsub_eq, hφψ, h_int_eq, sub_self]
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    exact hae0.mono fun x hx hΩx ↦ sub_eq_zero.mp (hx hΩx)
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext k; exact hx k

/-- Almost-everywhere uniqueness of weak horizontal gradients with respect to the Riemannian volume
measure `TauCeti.riemannianVolume I M`. -/
theorem HasWeakHorizGrad.ae_eq_riemannianVolume [Countable κ] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} {XStar : κ → (M → ℝ) → (M → ℝ)}
    {u : M → ℝ} {g₁ g₂ : M → EuclideanSpace ℝ κ}
    (h₁ : HasWeakHorizGrad I (TauCeti.riemannianVolume I M) Ω XStar u g₁)
    (h₂ : HasWeakHorizGrad I (TauCeti.riemannianVolume I M) Ω XStar u g₂) :
    g₁ =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] g₂ :=
  h₁.ae_eq h₂

/-- Almost-everywhere uniqueness of weak horizontal gradients on `EuclideanSpace ℝ (Fin n)` with
respect to Lebesgue measure `volume`. -/
theorem HasWeakHorizGrad.ae_eq_euclidean [Countable κ] {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {XStar : κ → (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ}
    (h₁ : HasWeakHorizGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) volume Ω XStar u g₁)
    (h₂ : HasWeakHorizGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) volume Ω XStar u g₂) :
    g₁ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω] g₂ :=
  h₁.ae_eq h₂

end WeakHorizGrad

end Manifold

end
