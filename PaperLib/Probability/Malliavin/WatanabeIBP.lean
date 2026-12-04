module

public import PaperLib.Probability.Malliavin.SobolevLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Skorokhod Multiplier Duality, Watanabe Integration by Parts, and Density Criteria

Integration-by-parts machinery on `ProbabilityTheory.IsMalliavinCalculus` and
`ProbabilityTheory.malliavinSobolevNorm`: Skorokhod multiplier duality, recursive Watanabe weights
$H_r(Z, \xi)$ and the quadratic-scaling variant $H_r^{\mathrm{raw}}(Z, \xi)$ (duplicating a
factor of $Z$ at steps $r + 2 \ge 2$) with 1D Gaussian counterexamples, iterated Watanabe IBP and
Morien's inductive Sobolev bound, scalar reciprocal convexity with segment $L^p$ transfer and
second-order Taylor remainders, and smooth mollifier criteria for uniform joint Hölder regularity
of densities.

## Main declarations

- Skorokhod duality: `integral_div_eq_zero`, `integral_mul_div_eq_integral_inner_deriv`,
  `integral_comp_mul_div_eq_integral_deriv_comp_mul_inner`,
  `integral_deriv_comp_mul_div_eq_integral_iteratedDeriv_two_comp_mul_inner`,
  `integral_deriv_comp_mul_div_of_multiplier`.
- Watanabe weights & Gaussian counterexamples: `watanabeWeight`, `watanabeWeight_const_mul`,
  `watanabeWeightRaw`, `watanabeWeightRaw_const_mul`, `watanabeWeight_gaussian_id_one`,
  `watanabeWeight_gaussian_id_two`, `watanabeWeight_gaussian_id_two_ibp`,
  `watanabeWeightRaw_counterexample_factor_two`, `watanabeWeightRaw_counterexample_ne`,
  `exists_counterexample_watanabeWeightRaw_bounded`.
- Iterated Watanabe IBP & Morien bounds: `watanabe_ibp_step`, `watanabe_ibp_iterated`,
  `watanabe_ibp`, `abs_integral_iteratedDeriv_mul_le_sup_mul_lpNorm`,
  `malliavinSobolevNorm_watanabeWeight_le_of_step`, `abs_integral_iteratedDeriv_mul_le_sobolev`,
  `abs_integral_deriv_mul_le_sobolev`, `abs_integral_iteratedDeriv_two_mul_le_sobolev`.
- Segment transfer & Taylor remainders: `convexOn_inv_Ioi`, `inv_le_convex_of_ge_convex`,
  `not_convexOn_inv_norm_euclidean`, `memMalliavinSobolev_segment`,
  `malliavinSobolevNorm_segment_le`, `memLp_inv_norm_segment_of_le_max`,
  `lpNorm_inv_norm_segment_le_of_le_max`, `lpNorm_inv_norm_segment_convex_le`,
  `taylor_two_integral_remainder`, `exists_taylor_two_segment`, `exists_taylor_two_convex_comb`.
- Mollifier density criteria: `abs_sub_le_of_tendsto_integral_mollifier`,
  `abs_sub_le_of_tendsto_integral_sub_mollifier`, `uniform_holder_density_of_mollifier`,
  `uniform_joint_holder_density_of_time_space_mollifier`.
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

noncomputable section

section SkorokhodMultiplierDuality

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : (Ω → ℝ) → Ω → H} {D_iter : ℕ → (Ω → ℝ) → Ω → H} {δ : (Ω → H) → Ω → ℝ}
variable {P : Measure Ω}

/-- Under `IsMalliavinCalculus`, any divergence satisfying duality against $1$ has zero mean. -/
theorem integral_div_eq_zero [h : IsMalliavinCalculus D D_iter δ] {u : Ω → H}
    (hduality : ∫ ω, (1 : ℝ) * δ u ω ∂P = ∫ ω, ⟪D (fun _ ↦ (1 : ℝ)) ω, u ω⟫_ℝ ∂P) :
    ∫ ω, δ u ω ∂P = 0 := by
  simpa only [one_mul, h.deriv_const 1, Pi.zero_apply, inner_zero_left, integral_zero] using
    hduality

/-- **Skorokhod multiplier duality**: from $\delta(F u) = F\,\delta(u) - \langle D F, u \rangle_H$
a.e. and $\mathbb{E}[\delta(F u)] = 0$, we obtain
$\mathbb{E}[F\,\delta(u)] = \mathbb{E}[\langle D F, u \rangle_H]$. -/
theorem integral_mul_div_eq_integral_inner_deriv {F : Ω → ℝ} {u : Ω → H}
    (hmult : δ (fun ω ↦ F ω • u ω) =ᵐ[P] fun ω ↦ F ω * δ u ω - ⟪D F ω, u ω⟫_ℝ)
    (hzero : ∫ ω, δ (fun ω' ↦ F ω' • u ω') ω ∂P = 0)
    (hint₁ : Integrable (fun ω ↦ F ω * δ u ω) P)
    (hint₂ : Integrable (fun ω ↦ ⟪D F ω, u ω⟫_ℝ) P) :
    ∫ ω, F ω * δ u ω ∂P = ∫ ω, ⟪D F ω, u ω⟫_ℝ ∂P := by
  have hsub : ∫ ω, (F ω * δ u ω - ⟪D F ω, u ω⟫_ℝ) ∂P = 0 := by
    rw [← integral_congr_ae hmult, hzero]
  rw [integral_sub hint₁ hint₂] at hsub; linarith

/-- **Composition–divergence duality**: from $D(\varphi \circ \xi) = (\varphi' \circ \xi)\,D \xi$
a.e. and duality, $\mathbb{E}[\varphi(\xi)\,\delta(u)] = \mathbb{E}[\varphi'(\xi)\,\langle D \xi,
u \rangle_H]$. -/
theorem integral_comp_mul_div_eq_integral_deriv_comp_mul_inner {φ : ℝ → ℝ} {ξ : Ω → ℝ}
    {u : Ω → H} (hchain : D (fun ω ↦ φ (ξ ω)) =ᵐ[P] fun ω ↦ deriv φ (ξ ω) • D ξ ω)
    (hduality : ∫ ω, φ (ξ ω) * δ u ω ∂P = ∫ ω, ⟪D (fun ω' ↦ φ (ξ ω')) ω, u ω⟫_ℝ ∂P) :
    ∫ ω, φ (ξ ω) * δ u ω ∂P = ∫ ω, deriv φ (ξ ω) * ⟪D ξ ω, u ω⟫_ℝ ∂P := by
  rw [hduality]
  exact integral_congr_ae (hchain.mono fun ω hω ↦ by dsimp only; rw [hω, real_inner_smul_left])

/-- **Second-derivative Skorokhod duality**:
$\mathbb{E}[g'(\xi)\,\delta(u)] = \mathbb{E}[g''(\xi)\,\langle D \xi, u \rangle_H]$. -/
theorem integral_deriv_comp_mul_div_eq_integral_iteratedDeriv_two_comp_mul_inner {g : ℝ → ℝ}
    {ξ : Ω → ℝ} {u : Ω → H}
    (hchain : D (fun ω ↦ deriv g (ξ ω)) =ᵐ[P] fun ω ↦ iteratedDeriv 2 g (ξ ω) • D ξ ω)
    (hduality : ∫ ω, deriv g (ξ ω) * δ u ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ deriv g (ξ ω')) ω, u ω⟫_ℝ ∂P) :
    ∫ ω, deriv g (ξ ω) * δ u ω ∂P = ∫ ω, iteratedDeriv 2 g (ξ ω) * ⟪D ξ ω, u ω⟫_ℝ ∂P := by
  have h2 : iteratedDeriv 2 g = deriv (deriv g) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2] at hchain ⊢
  exact integral_comp_mul_div_eq_integral_deriv_comp_mul_inner (D := D) (δ := δ) hchain hduality

/-- Second-derivative Skorokhod duality derived from the Skorokhod multiplier law and
$\mathbb{E}[\delta(g'(\xi) u)] = 0$. -/
theorem integral_deriv_comp_mul_div_of_multiplier {g : ℝ → ℝ} {ξ : Ω → ℝ} {u : Ω → H}
    (hchain : D (fun ω ↦ deriv g (ξ ω)) =ᵐ[P] fun ω ↦ iteratedDeriv 2 g (ξ ω) • D ξ ω)
    (hmult : δ (fun ω ↦ deriv g (ξ ω) • u ω) =ᵐ[P]
      fun ω ↦ deriv g (ξ ω) * δ u ω - ⟪D (fun ω' ↦ deriv g (ξ ω')) ω, u ω⟫_ℝ)
    (hzero : ∫ ω, δ (fun ω' ↦ deriv g (ξ ω') • u ω') ω ∂P = 0)
    (hint₁ : Integrable (fun ω ↦ deriv g (ξ ω) * δ u ω) P)
    (hint₂ : Integrable (fun ω ↦ ⟪D (fun ω' ↦ deriv g (ξ ω')) ω, u ω⟫_ℝ) P) :
    ∫ ω, deriv g (ξ ω) * δ u ω ∂P = ∫ ω, iteratedDeriv 2 g (ξ ω) * ⟪D ξ ω, u ω⟫_ℝ ∂P :=
  integral_deriv_comp_mul_div_eq_integral_iteratedDeriv_two_comp_mul_inner hchain
    (integral_mul_div_eq_integral_inner_deriv hmult hzero hint₁ hint₂)

end SkorokhodMultiplierDuality

section WatanabeWeights

variable {Ω H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : (Ω → ℝ) → Ω → H} {D_iter : ℕ → (Ω → ℝ) → Ω → H} {δ : (Ω → H) → Ω → ℝ}

/-- Recursive Watanabe integration-by-parts weight $H_r(Z, \xi)$:
$H_0(Z, \xi) = Z$ and
$H_{r+1}(Z, \xi) = \delta\bigl((H_r(Z, \xi) / \|D \xi\|_H^2)\,D \xi\bigr)$. -/
def watanabeWeight (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ) (Z ξ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => Z
  | r + 1 => δ (fun ω ↦ (watanabeWeight D δ Z ξ r ω / ‖D ξ ω‖ ^ 2) • D ξ ω)

@[simp, grind =] lemma watanabeWeight_zero (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ)
    (Z ξ : Ω → ℝ) : watanabeWeight D δ Z ξ 0 = Z := rfl

@[simp, grind =] lemma watanabeWeight_succ (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ)
    (Z ξ : Ω → ℝ) (r : ℕ) :
    watanabeWeight D δ Z ξ (r + 1) =
      δ (fun ω ↦ (watanabeWeight D δ Z ξ r ω / ‖D ξ ω‖ ^ 2) • D ξ ω) := rfl

lemma watanabeWeight_one (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ) (Z ξ : Ω → ℝ) :
    watanabeWeight D δ Z ξ 1 = δ (fun ω ↦ (Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω) := rfl

lemma watanabeWeight_succ_eq_one (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ) (Z ξ : Ω → ℝ)
    (r : ℕ) :
    watanabeWeight D δ Z ξ (r + 1) = watanabeWeight D δ (watanabeWeight D δ Z ξ r) ξ 1 := rfl

/-- Additive semigroup law $H_{r + s}(Z, \xi) = H_s(H_r(Z, \xi), \xi)$. -/
theorem watanabeWeight_add (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ) (Z ξ : Ω → ℝ) (r s : ℕ) :
    watanabeWeight D δ Z ξ (r + s) = watanabeWeight D δ (watanabeWeight D δ Z ξ r) ξ s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [← Nat.add_assoc, watanabeWeight_succ, ih]

/-- Vanishing of `watanabeWeight` at $Z = 0$ under `IsMalliavinCalculus`. -/
theorem watanabeWeight_zero_arg [h : IsMalliavinCalculus D D_iter δ] (ξ : Ω → ℝ) (r : ℕ) :
    watanabeWeight D δ 0 ξ r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [watanabeWeight_succ, ih, show (fun ω ↦ ((0 : Ω → ℝ) ω / ‖D ξ ω‖ ^ 2) • D ξ ω) = 0 from
      funext fun ω ↦ by simp, h.div_zero]

/-- **Linear homogeneity of `watanabeWeight` in $Z$**: $H_r(c Z, \xi) = c\,H_r(Z, \xi)$. -/
theorem watanabeWeight_const_mul [h : IsMalliavinCalculus D D_iter δ] (c : ℝ) (Z ξ : Ω → ℝ)
    (r : ℕ) :
    watanabeWeight D δ (fun ω ↦ c * Z ω) ξ r = fun ω ↦ c * watanabeWeight D δ Z ξ r ω := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [watanabeWeight_succ, watanabeWeight_succ, show (fun ω ↦
      (watanabeWeight D δ (fun ω' ↦ c * Z ω') ξ r ω / ‖D ξ ω‖ ^ 2) • D ξ ω) =
        fun ω ↦ c • ((watanabeWeight D δ Z ξ r ω / ‖D ξ ω‖ ^ 2) • D ξ ω) from
      funext fun ω ↦ by rw [ih, mul_div_assoc, smul_smul], h.div_const_smul]

/-- Negation equivariance of `watanabeWeight` in $Z$ under `IsMalliavinCalculus`. -/
theorem watanabeWeight_neg [h : IsMalliavinCalculus D D_iter δ] (Z ξ : Ω → ℝ) (r : ℕ) :
    watanabeWeight D δ (fun ω ↦ -Z ω) ξ r = fun ω ↦ -watanabeWeight D δ Z ξ r ω := by
  simpa only [neg_one_mul] using
    watanabeWeight_const_mul (D := D) (D_iter := D_iter) (δ := δ) (-1 : ℝ) Z ξ r

/-- Quadratic-scaling recursion $H_r^{\mathrm{raw}}(Z, \xi)$ repeating an extra factor of $Z$ at
steps $r + 2 \ge 2$. -/
def watanabeWeightRaw (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ) (Z ξ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => Z
  | 1 => δ (fun ω ↦ (Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω)
  | r + 2 => δ (fun ω ↦ (watanabeWeightRaw D δ Z ξ (r + 1) ω * Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω)

@[simp, grind =] lemma watanabeWeightRaw_zero (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ)
    (Z ξ : Ω → ℝ) : watanabeWeightRaw D δ Z ξ 0 = Z := rfl

@[simp, grind =] lemma watanabeWeightRaw_one (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ)
    (Z ξ : Ω → ℝ) :
    watanabeWeightRaw D δ Z ξ 1 = δ (fun ω ↦ (Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω) := rfl

@[simp, grind =] lemma watanabeWeightRaw_succ_succ (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ)
    (Z ξ : Ω → ℝ) (r : ℕ) :
    watanabeWeightRaw D δ Z ξ (r + 2) =
      δ (fun ω ↦ (watanabeWeightRaw D δ Z ξ (r + 1) ω * Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω) := rfl

lemma watanabeWeightRaw_one_eq_watanabeWeight (D : (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ)
    (Z ξ : Ω → ℝ) : watanabeWeightRaw D δ Z ξ 1 = watanabeWeight D δ Z ξ 1 := rfl

/-- **Degree-$r$ power scaling of `watanabeWeightRaw` in $Z$**: for $r \ge 1$,
$H_r^{\mathrm{raw}}(c Z, \xi) = c^r H_r^{\mathrm{raw}}(Z, \xi)$. -/
theorem watanabeWeightRaw_const_mul [h : IsMalliavinCalculus D D_iter δ] {r : ℕ} (hr : 1 ≤ r)
    (c : ℝ) (Z ξ : Ω → ℝ) :
    watanabeWeightRaw D δ (fun ω ↦ c * Z ω) ξ r =
      fun ω ↦ c ^ r * watanabeWeightRaw D δ Z ξ r ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    rw [zero_add, watanabeWeightRaw_one, watanabeWeightRaw_one, show (fun ω ↦
      (c * Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω) = fun ω ↦ c • ((Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω) from
      funext fun ω ↦ by rw [mul_div_assoc, smul_smul]]
    simp only [h.div_const_smul, pow_one]
  | succ m ih =>
    rw [watanabeWeightRaw_succ_succ, watanabeWeightRaw_succ_succ, show (fun ω ↦
      (watanabeWeightRaw D δ (fun ω' ↦ c * Z ω') ξ (m + 1) ω * (c * Z ω) / ‖D ξ ω‖ ^ 2) • D ξ ω) =
        fun ω ↦ (c ^ (m + 2)) •
          ((watanabeWeightRaw D δ Z ξ (m + 1) ω * Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω) from
      funext fun ω ↦ by rw [ih (by omega), smul_smul]; congr 1; ring, h.div_const_smul]

/-- For a constant weight $Z \equiv c$ and $r \ge 1$, `watanabeWeightRaw` scales as
$c^r H_r(1, \xi)$. -/
theorem watanabeWeightRaw_const_eq [h : IsMalliavinCalculus D D_iter δ] {r : ℕ} (hr : 1 ≤ r)
    (c : ℝ) (ξ : Ω → ℝ) :
    watanabeWeightRaw D δ (fun _ ↦ c) ξ r =
      fun ω ↦ c ^ r * watanabeWeight D δ (fun _ ↦ (1 : ℝ)) ξ r ω := by
  have h1 : ∀ m : ℕ, watanabeWeightRaw D δ (fun _ ↦ (1 : ℝ)) ξ (m + 1) =
      watanabeWeight D δ (fun _ ↦ (1 : ℝ)) ξ (m + 1) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [watanabeWeightRaw_succ_succ, watanabeWeight_succ, ih]; simp only [mul_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa only [mul_one, h1 m] using watanabeWeightRaw_const_mul (D := D) (D_iter := D_iter)
    (δ := δ) (r := m + 1) (by omega) c (fun _ ↦ (1 : ℝ)) ξ

end WatanabeWeights

section WatanabeIBPTheorems

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : (Ω → ℝ) → Ω → H} {D_iter : ℕ → (Ω → ℝ) → Ω → H} {δ : (Ω → H) → Ω → ℝ}
variable {P : Measure Ω}

/-- **Single-step Watanabe integration by parts**:
$\mathbb{E}[\varphi'(\xi) W] = \mathbb{E}[\varphi(\xi)\,H_1(W, \xi)]$. -/
theorem watanabe_ibp_step {φ : ℝ → ℝ} {W ξ : Ω → ℝ} (hξ : ∀ᵐ ω ∂P, ‖D ξ ω‖ ≠ 0)
    (hchain : D (fun ω ↦ φ (ξ ω)) =ᵐ[P] fun ω ↦ deriv φ (ξ ω) • D ξ ω)
    (hduality : ∫ ω, φ (ξ ω) * watanabeWeight D δ W ξ 1 ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ φ (ξ ω')) ω, (W ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P) :
    ∫ ω, deriv φ (ξ ω) * W ω ∂P = ∫ ω, φ (ξ ω) * watanabeWeight D δ W ξ 1 ω ∂P := by
  rw [hduality]
  refine integral_congr_ae ((hξ.and hchain).mono fun ω ⟨hξ0, hω⟩ ↦ ?_)
  dsimp only; rw [hω, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hsq : ‖D ξ ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
  field_simp [hsq]

/-- **Iterated Watanabe integration by parts (order $r$, without antiderivative)**:
$\mathbb{E}[g^{(r)}(\xi) Z] = \mathbb{E}[g(\xi)\,H_r(Z, \xi)]$. -/
theorem watanabe_ibp_iterated (r : ℕ) {g : ℝ → ℝ} {Z ξ : Ω → ℝ} (hξ : ∀ᵐ ω ∂P, ‖D ξ ω‖ ≠ 0)
    (hchain : ∀ m < r,
      D (fun ω ↦ iteratedDeriv m g (ξ ω)) =ᵐ[P] fun ω ↦ deriv (iteratedDeriv m g) (ξ ω) • D ξ ω)
    (hduality : ∀ m < r, ∀ i, m + i = r - 1 →
      ∫ ω, iteratedDeriv m g (ξ ω) * watanabeWeight D δ Z ξ (i + 1) ω ∂P =
        ∫ ω, ⟪D (fun ω' ↦ iteratedDeriv m g (ξ ω')) ω,
          (watanabeWeight D δ Z ξ i ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P) :
    ∫ ω, iteratedDeriv r g (ξ ω) * Z ω ∂P = ∫ ω, g (ξ ω) * watanabeWeight D δ Z ξ r ω ∂P := by
  suffices h : ∀ k ≤ r, ∫ ω, iteratedDeriv r g (ξ ω) * Z ω ∂P =
      ∫ ω, iteratedDeriv (r - k) g (ξ ω) * watanabeWeight D δ Z ξ k ω ∂P by
    simpa only [Nat.sub_self, iteratedDeriv_zero] using h r le_rfl
  intro k hk
  induction k with
  | zero => simp only [Nat.sub_zero, watanabeWeight_zero]
  | succ k ih =>
    have hm_lt : r - (k + 1) < r := by omega
    have hm_succ : r - (k + 1) + 1 = r - k := by omega
    rw [ih (Nat.le_of_succ_le hk)]
    have hstep := watanabe_ibp_step (D := D) (δ := δ) (P := P)
      (φ := iteratedDeriv (r - (k + 1)) g) (W := watanabeWeight D δ Z ξ k) (ξ := ξ)
      hξ (hchain _ hm_lt) (hduality _ hm_lt k (by omega))
    simpa only [← iteratedDeriv_succ, hm_succ, ← watanabeWeight_succ_eq_one] using hstep

/-- **Watanabe's one-dimensional integration-by-parts formula** with antiderivative $\tilde{g}$
($\tilde{g}' = g$): $\mathbb{E}[g^{(r)}(\xi) Z] = \mathbb{E}[\tilde{g}(\xi)\,H_{r+1}(Z, \xi)]$. -/
theorem watanabe_ibp (r : ℕ) {g g_tilde : ℝ → ℝ} (hg_tilde : ∀ x, deriv g_tilde x = g x)
    {Z ξ : Ω → ℝ} (hξ : ∀ᵐ ω ∂P, ‖D ξ ω‖ ≠ 0)
    (hchain : ∀ m < r,
      D (fun ω ↦ iteratedDeriv m g (ξ ω)) =ᵐ[P] fun ω ↦ deriv (iteratedDeriv m g) (ξ ω) • D ξ ω)
    (hchain_tilde : D (fun ω ↦ g_tilde (ξ ω)) =ᵐ[P] fun ω ↦ deriv g_tilde (ξ ω) • D ξ ω)
    (hduality : ∀ m < r, ∀ i, m + i = r - 1 →
      ∫ ω, iteratedDeriv m g (ξ ω) * watanabeWeight D δ Z ξ (i + 1) ω ∂P =
        ∫ ω, ⟪D (fun ω' ↦ iteratedDeriv m g (ξ ω')) ω,
          (watanabeWeight D δ Z ξ i ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hduality_tilde : ∫ ω, g_tilde (ξ ω) * watanabeWeight D δ Z ξ (r + 1) ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ g_tilde (ξ ω')) ω,
        (watanabeWeight D δ Z ξ r ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P) :
    ∫ ω, iteratedDeriv r g (ξ ω) * Z ω ∂P =
      ∫ ω, g_tilde (ξ ω) * watanabeWeight D δ Z ξ (r + 1) ω ∂P := by
  rw [watanabe_ibp_iterated (D := D) (δ := δ) r hξ hchain hduality]
  have hstep := watanabe_ibp_step (D := D) (δ := δ) (P := P)
    (φ := g_tilde) (W := watanabeWeight D δ Z ξ r) (ξ := ξ) hξ hchain_tilde hduality_tilde
  simpa only [hg_tilde, ← watanabeWeight_succ_eq_one] using hstep

private lemma lpNorm_one_eq_integral_abs {f : Ω → ℝ} (hf : Integrable f P) :
    lpNorm f 1 P = ∫ ω, |f ω| ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal one_ne_zero ENNReal.one_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, Real.norm_eq_abs]

/-- **$L^\infty$–$L^1$ Watanabe expectation bound**:
$|\mathbb{E}[g^{(r)}(\xi) Z]| \le M\,\|H_{r+1}(Z, \xi)\|_{L^1(P)}$. -/
theorem abs_integral_iteratedDeriv_mul_le_sup_mul_lpNorm (r : ℕ) {M : ℝ} {g g_tilde : ℝ → ℝ}
    (hg_tilde : ∀ x, deriv g_tilde x = g x) (hM : ∀ x, |g_tilde x| ≤ M) {Z ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, ‖D ξ ω‖ ≠ 0)
    (hchain : ∀ m < r,
      D (fun ω ↦ iteratedDeriv m g (ξ ω)) =ᵐ[P] fun ω ↦ deriv (iteratedDeriv m g) (ξ ω) • D ξ ω)
    (hchain_tilde : D (fun ω ↦ g_tilde (ξ ω)) =ᵐ[P] fun ω ↦ deriv g_tilde (ξ ω) • D ξ ω)
    (hduality : ∀ m < r, ∀ i, m + i = r - 1 →
      ∫ ω, iteratedDeriv m g (ξ ω) * watanabeWeight D δ Z ξ (i + 1) ω ∂P =
        ∫ ω, ⟪D (fun ω' ↦ iteratedDeriv m g (ξ ω')) ω,
          (watanabeWeight D δ Z ξ i ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hduality_tilde : ∫ ω, g_tilde (ξ ω) * watanabeWeight D δ Z ξ (r + 1) ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ g_tilde (ξ ω')) ω,
        (watanabeWeight D δ Z ξ r ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hint : Integrable (watanabeWeight D δ Z ξ (r + 1)) P) :
    |∫ ω, iteratedDeriv r g (ξ ω) * Z ω ∂P| ≤
      M * lpNorm (watanabeWeight D δ Z ξ (r + 1)) 1 P := by
  rw [watanabe_ibp (D := D) (δ := δ) r hg_tilde hξ hchain hchain_tilde hduality hduality_tilde,
    lpNorm_one_eq_integral_abs hint]
  have hle : ‖∫ ω, g_tilde (ξ ω) * watanabeWeight D δ Z ξ (r + 1) ω ∂P‖ ≤
      ∫ ω, M * |watanabeWeight D δ Z ξ (r + 1) ω| ∂P :=
    norm_integral_le_of_norm_le (hint.norm.const_mul M) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM (ξ ω)) (abs_nonneg _))
  simpa only [Real.norm_eq_abs, integral_const_mul] using hle

/-- **Morien's inductive Malliavin–Sobolev bound**: if
$\|H_1(W, \xi)\|_{k, p} \le C_1(k, p)\,\|W\|_{k+1, 4p}$ for all $k \in \mathbb{N}$ and
$p \in [1, \infty)$, then
$\|H_r(Z, \xi)\|_{k, p} \le \bigl(\prod_{j=0}^{r-1} C_1(k+j, 4^j p)\bigr) \|Z\|_{k+r, 4^r p}$. -/
theorem malliavinSobolevNorm_watanabeWeight_le_of_step
    (D : (Ω → ℝ) → Ω → H) (D_iter : ℕ → (Ω → ℝ) → Ω → H) (δ : (Ω → H) → Ω → ℝ)
    (ξ : Ω → ℝ) (P : Measure Ω)
    (C₁ : ℕ → ℝ≥0∞ → ℝ) (hC₁_nonneg : ∀ k p, 1 ≤ p → p ≠ ∞ → 0 ≤ C₁ k p)
    (hstep : ∀ (k : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (W : Ω → ℝ),
      malliavinSobolevNorm D_iter (watanabeWeight D δ W ξ 1) k p P ≤
        C₁ k p * malliavinSobolevNorm D_iter W (k + 1) (4 * p) P)
    (r k : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) (Z : Ω → ℝ) :
    malliavinSobolevNorm D_iter (watanabeWeight D δ Z ξ r) k p P ≤
      (∏ j ∈ Finset.range r, C₁ (k + j) ((4 : ℝ≥0∞) ^ j * p)) *
        malliavinSobolevNorm D_iter Z (k + r) ((4 : ℝ≥0∞) ^ r * p) P := by
  induction r generalizing k p with
  | zero =>
    simp only [watanabeWeight_zero, Finset.range_zero, Finset.prod_empty, one_mul, add_zero,
      pow_zero]; exact le_rfl
  | succ r ih =>
    have h4p1 : 1 ≤ 4 * p := hp1.trans (le_mul_of_one_le_left' (by norm_num))
    have h4p_top : 4 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp_top
    rw [watanabeWeight_succ_eq_one]
    have h2 := ih (k + 1) h4p1 h4p_top
    have hprod : C₁ k p * (∏ j ∈ Finset.range r, C₁ (k + 1 + j) ((4 : ℝ≥0∞) ^ j * (4 * p))) =
        ∏ j ∈ Finset.range (r + 1), C₁ (k + j) ((4 : ℝ≥0∞) ^ j * p) := by
      rw [Finset.prod_range_succ']; simp only [add_zero, pow_zero, one_mul]; rw [mul_comm]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show k + 1 + j = k + (j + 1) by omega,
        show (4 : ℝ≥0∞) ^ j * (4 * p) = (4 : ℝ≥0∞) ^ (j + 1) * p by rw [pow_succ]; ring]
    rw [show k + 1 + r = k + (r + 1) by omega,
      show (4 : ℝ≥0∞) ^ r * (4 * p) = (4 : ℝ≥0∞) ^ (r + 1) * p by rw [pow_succ]; ring] at h2
    calc malliavinSobolevNorm D_iter (watanabeWeight D δ (watanabeWeight D δ Z ξ r) ξ 1) k p P
        ≤ C₁ k p * malliavinSobolevNorm D_iter (watanabeWeight D δ Z ξ r) (k + 1) (4 * p) P :=
          hstep k p hp1 hp_top _
      _ ≤ C₁ k p * ((∏ j ∈ Finset.range r, C₁ (k + 1 + j) ((4 : ℝ≥0∞) ^ j * (4 * p))) *
            malliavinSobolevNorm D_iter Z (k + (r + 1)) ((4 : ℝ≥0∞) ^ (r + 1) * p) P) :=
          mul_le_mul_of_nonneg_left h2 (hC₁_nonneg k p hp1 hp_top)
      _ = _ := by rw [← mul_assoc, hprod]

/-- **Watanabe–Morien Sobolev expectation bound**:
$|\mathbb{E}[g^{(r)}(\xi) Z]| \le C M \|Z\|_{r+1, 4^{r+1}}$. -/
theorem abs_integral_iteratedDeriv_mul_le_sobolev (r : ℕ) {M C : ℝ} {g g_tilde : ℝ → ℝ}
    (hg_tilde : ∀ x, deriv g_tilde x = g x) (hM : ∀ x, |g_tilde x| ≤ M) {Z ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, ‖D ξ ω‖ ≠ 0)
    (hchain : ∀ m < r,
      D (fun ω ↦ iteratedDeriv m g (ξ ω)) =ᵐ[P] fun ω ↦ deriv (iteratedDeriv m g) (ξ ω) • D ξ ω)
    (hchain_tilde : D (fun ω ↦ g_tilde (ξ ω)) =ᵐ[P] fun ω ↦ deriv g_tilde (ξ ω) • D ξ ω)
    (hduality : ∀ m < r, ∀ i, m + i = r - 1 →
      ∫ ω, iteratedDeriv m g (ξ ω) * watanabeWeight D δ Z ξ (i + 1) ω ∂P =
        ∫ ω, ⟪D (fun ω' ↦ iteratedDeriv m g (ξ ω')) ω,
          (watanabeWeight D δ Z ξ i ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hduality_tilde : ∫ ω, g_tilde (ξ ω) * watanabeWeight D δ Z ξ (r + 1) ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ g_tilde (ξ ω')) ω,
        (watanabeWeight D δ Z ξ r ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hint : Integrable (watanabeWeight D δ Z ξ (r + 1)) P)
    (hmorien : malliavinSobolevNorm D_iter (watanabeWeight D δ Z ξ (r + 1)) 0 1 P ≤
      C * malliavinSobolevNorm D_iter Z (r + 1) ((4 : ℝ≥0∞) ^ (r + 1)) P) :
    |∫ ω, iteratedDeriv r g (ξ ω) * Z ω ∂P| ≤
      C * M * malliavinSobolevNorm D_iter Z (r + 1) ((4 : ℝ≥0∞) ^ (r + 1)) P := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [malliavinSobolevNorm_zero_order] at hmorien
  calc |∫ ω, iteratedDeriv r g (ξ ω) * Z ω ∂P|
      ≤ M * lpNorm (watanabeWeight D δ Z ξ (r + 1)) 1 P :=
        abs_integral_iteratedDeriv_mul_le_sup_mul_lpNorm (D := D) (δ := δ) r hg_tilde hM
          hξ hchain hchain_tilde hduality hduality_tilde hint
    _ ≤ M * (C * malliavinSobolevNorm D_iter Z (r + 1) ((4 : ℝ≥0∞) ^ (r + 1)) P) :=
        mul_le_mul_of_nonneg_left hmorien hM_nn
    _ = C * M * malliavinSobolevNorm D_iter Z (r + 1) ((4 : ℝ≥0∞) ^ (r + 1)) P := by ring

/-- First-derivative specialization ($r = 1$):
$|\mathbb{E}[g'(\xi) Z]| \le C M \|Z\|_{2, 4^2}$. -/
theorem abs_integral_deriv_mul_le_sobolev {M C : ℝ} {g g_tilde : ℝ → ℝ}
    (hg_tilde : ∀ x, deriv g_tilde x = g x) (hM : ∀ x, |g_tilde x| ≤ M) {Z ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, ‖D ξ ω‖ ≠ 0)
    (hchain_g : D (fun ω ↦ g (ξ ω)) =ᵐ[P] fun ω ↦ deriv g (ξ ω) • D ξ ω)
    (hchain_tilde : D (fun ω ↦ g_tilde (ξ ω)) =ᵐ[P] fun ω ↦ deriv g_tilde (ξ ω) • D ξ ω)
    (hduality_g : ∫ ω, g (ξ ω) * watanabeWeight D δ Z ξ 1 ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ g (ξ ω')) ω, (Z ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hduality_tilde : ∫ ω, g_tilde (ξ ω) * watanabeWeight D δ Z ξ 2 ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ g_tilde (ξ ω')) ω,
        (watanabeWeight D δ Z ξ 1 ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hint : Integrable (watanabeWeight D δ Z ξ 2) P)
    (hmorien : malliavinSobolevNorm D_iter (watanabeWeight D δ Z ξ 2) 0 1 P ≤
      C * malliavinSobolevNorm D_iter Z 2 ((4 : ℝ≥0∞) ^ 2) P) :
    |∫ ω, deriv g (ξ ω) * Z ω ∂P| ≤
      C * M * malliavinSobolevNorm D_iter Z 2 ((4 : ℝ≥0∞) ^ 2) P := by
  simpa only [iteratedDeriv_one] using abs_integral_iteratedDeriv_mul_le_sobolev (D := D)
    (D_iter := D_iter) (δ := δ) 1 hg_tilde hM hξ
    (fun m hm ↦ by have : m = 0 := (by omega); subst this; exact hchain_g) hchain_tilde
    (fun m hm i hmi ↦ by
      have hm0 : m = 0 := (by omega); have hi0 : i = 0 := (by omega)
      subst hm0; subst hi0; exact hduality_g) hduality_tilde hint hmorien

/-- Second-derivative specialization ($r = 2$):
$|\mathbb{E}[g''(\xi) Z]| \le C M \|Z\|_{3, 4^3}$. -/
theorem abs_integral_iteratedDeriv_two_mul_le_sobolev {M C : ℝ} {g g_tilde : ℝ → ℝ}
    (hg_tilde : ∀ x, deriv g_tilde x = g x) (hM : ∀ x, |g_tilde x| ≤ M) {Z ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, ‖D ξ ω‖ ≠ 0)
    (hchain : ∀ m < 2,
      D (fun ω ↦ iteratedDeriv m g (ξ ω)) =ᵐ[P] fun ω ↦ deriv (iteratedDeriv m g) (ξ ω) • D ξ ω)
    (hchain_tilde : D (fun ω ↦ g_tilde (ξ ω)) =ᵐ[P] fun ω ↦ deriv g_tilde (ξ ω) • D ξ ω)
    (hduality : ∀ m < 2, ∀ i, m + i = 1 →
      ∫ ω, iteratedDeriv m g (ξ ω) * watanabeWeight D δ Z ξ (i + 1) ω ∂P =
        ∫ ω, ⟪D (fun ω' ↦ iteratedDeriv m g (ξ ω')) ω,
          (watanabeWeight D δ Z ξ i ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hduality_tilde : ∫ ω, g_tilde (ξ ω) * watanabeWeight D δ Z ξ 3 ω ∂P =
      ∫ ω, ⟪D (fun ω' ↦ g_tilde (ξ ω')) ω,
        (watanabeWeight D δ Z ξ 2 ω / ‖D ξ ω‖ ^ 2) • D ξ ω⟫_ℝ ∂P)
    (hint : Integrable (watanabeWeight D δ Z ξ 3) P)
    (hmorien : malliavinSobolevNorm D_iter (watanabeWeight D δ Z ξ 3) 0 1 P ≤
      C * malliavinSobolevNorm D_iter Z 3 ((4 : ℝ≥0∞) ^ 3) P) :
    |∫ ω, iteratedDeriv 2 g (ξ ω) * Z ω ∂P| ≤
      C * M * malliavinSobolevNorm D_iter Z 3 ((4 : ℝ≥0∞) ^ 3) P :=
  abs_integral_iteratedDeriv_mul_le_sobolev (D := D) (D_iter := D_iter) (δ := δ) 2
    hg_tilde hM hξ hchain hchain_tilde hduality hduality_tilde hint hmorien

end WatanabeIBPTheorems

section OneDimGaussianCounterexample

private lemma integrable_pow_gaussianReal (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 v) :=
  ((memLp_id_gaussianReal' (μ := 0) (v := v) n (by simp)).integrable_norm_pow' :
    Integrable (fun x : ℝ ↦ ‖(id : ℝ → ℝ) x‖ ^ n) _).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by simp)

/-- Closed form of $H_1(c, \mathrm{id})(x) = c x$ on $(\mathbb{R}, \mathcal{N}(0, 1))$. -/
theorem watanabeWeight_gaussian_id_one (c x : ℝ) :
    watanabeWeight gaussianDeriv gaussianDiv (fun _ ↦ c) id 1 x = c * x := by
  have hfun : (fun y : ℝ ↦ (c / ‖gaussianDeriv id y‖ ^ 2) • gaussianDeriv id y) = fun _ ↦ c :=
    funext fun y ↦ by simp
  rw [watanabeWeight_one, hfun, gaussianDiv_apply, deriv_const]; ring

/-- Closed form of $H_2(c, \mathrm{id})(x) = c (x^2 - 1)$ on $(\mathbb{R}, \mathcal{N}(0, 1))$. -/
theorem watanabeWeight_gaussian_id_two (c x : ℝ) :
    watanabeWeight gaussianDeriv gaussianDiv (fun _ ↦ c) id 2 x = c * (x ^ 2 - 1) := by
  have hfun : (fun y : ℝ ↦ (watanabeWeight gaussianDeriv gaussianDiv (fun _ ↦ c) id 1 y /
      ‖gaussianDeriv id y‖ ^ 2) • gaussianDeriv id y) = fun y ↦ c * y :=
    funext fun y ↦ by simp [watanabeWeight_gaussian_id_one]
  rw [watanabeWeight_succ, hfun, gaussianDiv_apply, deriv_const_mul _ differentiableAt_id,
    deriv_id'']; ring

/-- At $c = 2$, $H_2(2, \mathrm{id})(x) = 2 (x^2 - 1)$. -/
theorem watanabeWeight_gaussian_id_two_const_two (x : ℝ) :
    watanabeWeight gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x = 2 * (x ^ 2 - 1) :=
  watanabeWeight_gaussian_id_two 2 x

/-- At $c = 2$, $H_2^{\mathrm{raw}}(2, \mathrm{id})(x) = 4 (x^2 - 1)$. -/
theorem watanabeWeightRaw_gaussian_id_two_const_two (x : ℝ) :
    watanabeWeightRaw gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x = 4 * (x ^ 2 - 1) := by
  have h := congrFun (watanabeWeightRaw_const_eq (D := gaussianDeriv)
    (D_iter := gaussianIteratedDeriv) (δ := gaussianDiv) (r := 2) (by omega) 2 id) x
  rw [h, watanabeWeight_gaussian_id_two]; ring

/-- Positive 1D Gaussian witness for `watanabe_ibp` at $\xi = \mathrm{id}$, $Z \equiv 2$,
$g = \mathrm{id}$, and $\tilde{g}(x) = x^2 / 2$. -/
theorem watanabeWeight_gaussian_id_two_ibp :
    ∫ x, deriv (id : ℝ → ℝ) x * (2 : ℝ) ∂(gaussianReal 0 1) =
      ∫ x, (x ^ 2 / 2) *
        watanabeWeight gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x ∂(gaussianReal 0 1) := by
  have h0 : (fun x : ℝ ↦ ((2 : ℝ) / ‖gaussianDeriv id x‖ ^ 2) • gaussianDeriv id x) =
      fun _ ↦ (2 : ℝ) := funext fun x ↦ by simp
  have h1 : (fun x : ℝ ↦ (watanabeWeight gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 1 x /
      ‖gaussianDeriv id x‖ ^ 2) • gaussianDeriv id x) = fun x ↦ 2 * x :=
    funext fun x ↦ by simp [watanabeWeight_gaussian_id_one]
  have hd_sq : ∀ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2 / 2) x = x := fun x ↦ by
    rw [((hasDerivAt_pow 2 x).div_const 2).deriv]; norm_num
  have hstep := watanabe_ibp (D := gaussianDeriv) (δ := gaussianDiv) (P := gaussianReal 0 1) 1
    (g := id) (g_tilde := fun x ↦ x ^ 2 / 2) (Z := fun _ ↦ (2 : ℝ)) (ξ := id) hd_sq
    (ae_of_all _ fun x ↦ by simp)
    (fun m hm ↦ by have : m = 0 := (by omega); subst this; exact ae_of_all _ fun x ↦ by simp)
    (ae_of_all _ fun x ↦ by simp)
    (fun m hm i hmi ↦ by
      have hm0 : m = 0 := (by omega); have hi0 : i = 0 := (by omega); subst hm0; subst hi0
      simp only [iteratedDeriv_zero, watanabeWeight_zero, id_eq, RCLike.inner_apply, conj_trivial]
      rw [watanabeWeight_one, h0]
      refine (integral_gaussianDeriv_mul_eq_integral_mul_gaussianDiv differentiable_id
        (differentiable_const 2)
        (((integrable_pow_gaussianReal 1 2).const_mul 2).congr (ae_of_all _ fun x ↦ by
          dsimp only [id_eq]; ring))
        ((integrable_const (2 : ℝ)).congr (ae_of_all _ fun x ↦ by simp))
        ((integrable_const (0 : ℝ)).congr (ae_of_all _ fun x ↦ by simp))).symm.trans
        (integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [congrFun h0 x, mul_comm]; rfl)))
    (by
      simp only [id_eq, RCLike.inner_apply, conj_trivial]; rw [watanabeWeight_succ, h1]
      refine (integral_gaussianDeriv_mul_eq_integral_mul_gaussianDiv
        ((differentiable_pow 2).div_const 2) (differentiable_id.const_mul 2)
        ((integrable_pow_gaussianReal 1 4).congr (ae_of_all _ fun x ↦ by ring))
        (((integrable_pow_gaussianReal 1 2).const_mul 2).congr (ae_of_all _ fun x ↦ by
          dsimp only; rw [hd_sq]; ring))
        ((integrable_pow_gaussianReal 1 2).congr (ae_of_all _ fun x ↦ by
          dsimp only; rw [deriv_const_mul _ differentiableAt_id, deriv_id'']; ring))).symm.trans
        (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [congrFun h1 x, mul_comm])))
  simpa only [iteratedDeriv_one, id_eq] using hstep

/-- Exact factor-of-$2$ discrepancy of `watanabeWeightRaw` on $(\mathbb{R}, \mathcal{N}(0, 1))$
at $\xi = \mathrm{id}$, $Z \equiv 2$, $g = \mathrm{id}$, $\tilde{g}(x) = x^2 / 2$. -/
theorem watanabeWeightRaw_counterexample_factor_two :
    ∫ x, (x ^ 2 / 2) *
        watanabeWeightRaw gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x ∂(gaussianReal 0 1) =
      2 * ∫ x, deriv (id : ℝ → ℝ) x * (2 : ℝ) ∂(gaussianReal 0 1) := by
  have hlhs : (fun x : ℝ ↦ (x ^ 2 / 2) *
      watanabeWeightRaw gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x) =
      fun x ↦ 2 * (x ^ 4 - x ^ 2) := funext fun x ↦ by
    rw [watanabeWeightRaw_gaussian_id_two_const_two]; ring
  have h4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa only [sub_zero, NNReal.coe_one, one_pow, mul_one] using
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have h2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa only [NNReal.coe_one, zero_pow two_ne_zero, add_zero] using
      TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [hlhs, show ∫ x, deriv (id : ℝ → ℝ) x * (2 : ℝ) ∂(gaussianReal 0 1) = 2 by
      simp only [deriv_id, one_mul, integral_const, probReal_univ, one_smul],
    integral_const_mul,
    integral_sub (integrable_pow_gaussianReal 1 4) (integrable_pow_gaussianReal 1 2), h4, h2]
  norm_num

/-- **Counterexample to the quadratic-scaling recursion**: $H_2^{\mathrm{raw}}(2, \mathrm{id})$
strictly violates Watanabe's identity on $(\mathbb{R}, \mathcal{N}(0, 1))$. -/
theorem watanabeWeightRaw_counterexample_ne :
    ∫ x, deriv (id : ℝ → ℝ) x * (2 : ℝ) ∂(gaussianReal 0 1) ≠
      ∫ x, (x ^ 2 / 2) *
        watanabeWeightRaw gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x
          ∂(gaussianReal 0 1) := by
  rw [watanabeWeightRaw_counterexample_factor_two,
    show ∫ x, deriv (id : ℝ → ℝ) x * (2 : ℝ) ∂(gaussianReal 0 1) = 2 by
      simp only [deriv_id, one_mul, integral_const, probReal_univ, one_smul]]
  norm_num

/-- **Smooth bounded counterexample to the quadratic-scaling recursion**: there exist
$g, \tilde{g} \in C^\infty(\mathbb{R})$ with $\tilde{g}' = g$ and $|\tilde{g}| \le 1$ such that
$H_2$ satisfies Watanabe's identity while $H_2^{\mathrm{raw}}$ strictly violates it. -/
theorem exists_counterexample_watanabeWeightRaw_bounded :
    ∃ (g g_tilde : ℝ → ℝ), ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ g_tilde ∧
      (∀ x, deriv g_tilde x = g x) ∧ (∀ x, |g_tilde x| ≤ 1) ∧
      (∫ x, deriv g x * (2 : ℝ) ∂(gaussianReal 0 1) =
        ∫ x, g_tilde x * watanabeWeight gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x
          ∂(gaussianReal 0 1)) ∧
      (∫ x, deriv g x * (2 : ℝ) ∂(gaussianReal 0 1) ≠
        ∫ x, g_tilde x * watanabeWeightRaw gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x
          ∂(gaussianReal 0 1)) := by
  let g_tilde : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  let g : ℝ → ℝ := fun x ↦ -x * Real.exp (-x ^ 2 / 2)
  have hgt_smooth : ContDiff ℝ ⊤ g_tilde :=
    Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)
  have hgt_hasDeriv : ∀ x, HasDerivAt g_tilde (g x) x := fun x ↦ by
    have h0 := ((hasDerivAt_pow 2 x).neg).div_const 2
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      rwa [show -((2 : ℕ) * x ^ (2 - 1)) / 2 = -x by push_cast; ring] at h0
    simpa only [g_tilde, g, mul_comm] using h1.exp
  have hg_deriv : ∀ x, deriv g x = (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2) := fun x ↦ by
    have h3 : HasDerivAt g ((-1) * g_tilde x + -x * g x) x :=
      (hasDerivAt_id x).neg.mul (hgt_hasDeriv x)
    exact (by rwa [show (-1) * g_tilde x + -x * g x = (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2) by
      simp only [g_tilde, g]; ring] at h3 : HasDerivAt g _ x).deriv
  have hval : ∫ x, (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2) ∂(gaussianReal 0 1) =
      -(2 * Real.sqrt 2)⁻¹ := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) =
        (Real.sqrt 2)⁻¹ * (gaussianPDFReal 0 (1 / 2 : ℝ≥0) x • (x ^ 2 - 1)) := fun x ↦ by
      simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, NNReal.coe_one, NNReal.coe_div,
        NNReal.coe_ofNat, mul_one]
      rw [Real.sqrt_mul (by norm_num), mul_inv,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
        show -x ^ 2 / (2 * (1 / 2 : ℝ)) = -x ^ 2 by ring,
        show Real.exp (-x ^ 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    simp_rw [hpdf]
    have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
    rw [integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv,
      integral_sub (integrable_pow_gaussianReal (1 / 2) 2) (integrable_const 1),
      TauCeti.Probability.integral_sq_gaussianReal 0 (1 / 2 : ℝ≥0),
      integral_const, probReal_univ, one_smul]
    push_cast; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; ring
  refine ⟨g, g_tilde, contDiff_id.neg.mul hgt_smooth, hgt_smooth, fun x ↦ (hgt_hasDeriv x).deriv,
    fun x ↦ by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith),
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [hg_deriv, watanabeWeight_gaussian_id_two_const_two]; dsimp only [g_tilde]
      ring), ?_⟩
  rw [show ∫ x, g_tilde x * watanabeWeightRaw gaussianDeriv gaussianDiv (fun _ ↦ (2 : ℝ)) id 2 x
        ∂(gaussianReal 0 1) = 2 * ∫ x, deriv g x * (2 : ℝ) ∂(gaussianReal 0 1) by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [hg_deriv, watanabeWeightRaw_gaussian_id_two_const_two]; dsimp only [g_tilde]
        ring),
    show ∫ x, deriv g x * (2 : ℝ) ∂(gaussianReal 0 1) = -(Real.sqrt 2)⁻¹ by
      rw [show (fun x : ℝ ↦ deriv g x * (2 : ℝ)) = fun x ↦ 2 * ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2))
            from funext fun x ↦ by rw [hg_deriv]; ring, integral_const_mul, hval]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]]
  linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]

end OneDimGaussianCounterexample

section SegmentConvexityAndTaylor

/-- Convexity of the scalar reciprocal $t \mapsto t^{-1}$ on $(0, \infty)$. -/
theorem convexOn_inv_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; have hx' : 0 < x := hx; have hy' : 0 < y := hy
  have hpos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
  have hprod : 1 ≤ (a * x + b * y) * (a * x⁻¹ + b * y⁻¹) := by
    have hdiff : (a * x + b * y) * (a * x⁻¹ + b * y⁻¹) - 1 = a * b * (x - y) ^ 2 / (x * y) := by
      have hid : (a * x + b * y) * (a * y + x * b) - (a + b) ^ 2 * (x * y) =
          a * b * (x - y) ^ 2 := by ring
      rw [hab, one_pow, one_mul] at hid; field_simp [hx'.ne', hy'.ne']; linarith
    have hnn : 0 ≤ a * b * (x - y) ^ 2 / (x * y) := by positivity
    linarith
  exact (inv_le_iff_one_le_mul₀' hpos).mpr hprod

/-- Along a convex combination of positive numbers, any $c \ge (1 - \theta) a + \theta b$ satisfies
$c^{-1} \le (1 - \theta) a^{-1} + \theta b^{-1}$. -/
theorem inv_le_convex_of_ge_convex {θ a b c : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 < a)
    (hb : 0 < b) (hc : (1 - θ) * a + θ * b ≤ c) : c⁻¹ ≤ (1 - θ) * a⁻¹ + θ * b⁻¹ := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hpos : 0 < (1 - θ) * a + θ * b := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ'
    · simp [ha]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1θ ha.le) (mul_pos hθ' hb)
  have hconv := convexOn_inv_Ioi.2 ha hb h1θ hθ.1 (by ring)
  simp only [smul_eq_mul] at hconv
  exact (inv_anti₀ hpos hc).trans hconv

/-- **Sharpness counterexample**: $x \mapsto \|x\|^{-1}$ fails midpoint convexity on
$\mathbb{R}^2 \setminus \{0\}$ (at $e_0, e_1$, $\|(e_0 + e_1)/2\|^{-1} = \sqrt{2} > 1$). -/
theorem not_convexOn_inv_norm_euclidean :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧ v ≠ 0 ∧ (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ≠ 0 ∧
      (1 / 2 : ℝ) * ‖u‖⁻¹ + (1 / 2 : ℝ) * ‖v‖⁻¹ < ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖⁻¹ := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  have hmid_sq : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, v]; norm_num
  have hmid : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ = (Real.sqrt 2)⁻¹ := by
    have hnn : 0 ≤ ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ := norm_nonneg _
    have hsq : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [hmid_sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    nlinarith [sq_nonneg (‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ - (Real.sqrt 2)⁻¹),
      inv_nonneg.mpr (Real.sqrt_nonneg (2 : ℝ))]
  refine ⟨u, v, fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu,
    fun h ↦ by rw [h, norm_zero] at hv; norm_num at hv,
    fun h ↦ by rw [h, norm_zero] at hmid_sq; norm_num at hmid_sq, ?_⟩
  rw [hu, hv, hmid, inv_inv]
  have hgt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma lpNorm_convex_comb_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {f g : Ω → E} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p P) :
    lpNorm ((1 - θ) • f + θ • g) p P ≤ (1 - θ) * lpNorm f p P + θ * lpNorm g p P := by
  refine (lpNorm_add_le (hf.const_smul (1 - θ)) hp).trans_eq ?_
  rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm,
    Real.norm_of_nonneg (sub_nonneg.mpr hθ.2), Real.norm_of_nonneg hθ.1]

private lemma lpNorm_mono_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hg : MemLp g p P) (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hfg : ∀ᵐ ω ∂P, f ω ≤ g ω) : lpNorm f p P ≤ lpNorm g p P := by
  by_cases hmeas : AEStronglyMeasurable f P
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hmeas
      ((hf_nn.and hfg).mono fun ω ⟨h0, hle⟩ ↦ ?_))
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle
  · rw [lpNorm_of_not_aestronglyMeasurable hmeas]; exact lpNorm_nonneg

section SegmentSobolevTransfer

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D_iter : ℕ → (Ω → ℝ) → Ω → H} {P : Measure Ω}

/-- Membership of $\xi_\theta = (1 - \theta)\xi_0 + \theta\xi_1$ in $\mathbb{D}^{k, p}(P)$ when
$D^r$ acts affinely along the segment. -/
theorem memMalliavinSobolev_segment {ξ₀ ξ₁ : Ω → ℝ} {θ : ℝ} {k : ℕ} {p : ℝ≥0∞}
    (hξ₀ : MemMalliavinSobolev D_iter ξ₀ k p P) (hξ₁ : MemMalliavinSobolev D_iter ξ₁ k p P)
    (haff : ∀ r ∈ Finset.Icc 1 k, D_iter r (fun ω ↦ (1 - θ) * ξ₀ ω + θ * ξ₁ ω) =ᵐ[P]
      fun ω ↦ (1 - θ) • D_iter r ξ₀ ω + θ • D_iter r ξ₁ ω) :
    MemMalliavinSobolev D_iter (fun ω ↦ (1 - θ) * ξ₀ ω + θ * ξ₁ ω) k p P :=
  ⟨(hξ₀.1.const_mul (1 - θ)).add (hξ₁.1.const_mul θ),
    fun r hr ↦ (((hξ₀.2 r hr).const_smul (1 - θ)).add ((hξ₁.2 r hr).const_smul θ)).ae_eq
      (haff r hr).symm⟩

/-- Convexity of `malliavinSobolevNorm` along $\xi_\theta = (1 - \theta)\xi_0 + \theta\xi_1$. -/
theorem malliavinSobolevNorm_segment_le {ξ₀ ξ₁ : Ω → ℝ} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hξ₀ : MemMalliavinSobolev D_iter ξ₀ k p P)
    (haff : ∀ r ∈ Finset.Icc 1 k, D_iter r (fun ω ↦ (1 - θ) * ξ₀ ω + θ * ξ₁ ω) =ᵐ[P]
      fun ω ↦ (1 - θ) • D_iter r ξ₀ ω + θ • D_iter r ξ₁ ω) :
    malliavinSobolevNorm D_iter (fun ω ↦ (1 - θ) * ξ₀ ω + θ * ξ₁ ω) k p P ≤
      (1 - θ) * malliavinSobolevNorm D_iter ξ₀ k p P +
        θ * malliavinSobolevNorm D_iter ξ₁ k p P := by
  have hr : ∀ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (fun ω ↦ (1 - θ) * ξ₀ ω + θ * ξ₁ ω)) p P ≤
      (1 - θ) * lpNorm (D_iter r ξ₀) p P + θ * lpNorm (D_iter r ξ₁) p P := fun r hr ↦ by
    have hcongr : lpNorm (D_iter r (fun ω ↦ (1 - θ) * ξ₀ ω + θ * ξ₁ ω)) p P =
        lpNorm ((1 - θ) • D_iter r ξ₀ + θ • D_iter r ξ₁) p P := by
      simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (haff r hr))
    rw [hcongr]; exact lpNorm_convex_comb_le hθ hp (hξ₀.2 r hr)
  rw [malliavinSobolevNorm_def, malliavinSobolevNorm_def, malliavinSobolevNorm_def]
  calc lpNorm ((1 - θ) • ξ₀ + θ • ξ₁) p P +
        ∑ r ∈ Finset.Icc 1 k, lpNorm (D_iter r (fun ω ↦ (1 - θ) * ξ₀ ω + θ * ξ₁ ω)) p P
      ≤ ((1 - θ) * lpNorm ξ₀ p P + θ * lpNorm ξ₁ p P) +
          ∑ r ∈ Finset.Icc 1 k, ((1 - θ) * lpNorm (D_iter r ξ₀) p P +
            θ * lpNorm (D_iter r ξ₁) p P) :=
        add_le_add (lpNorm_convex_comb_le hθ hp hξ₀.1) (Finset.sum_le_sum hr)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

end SegmentSobolevTransfer

section SegmentInverseNormTransfer

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
variable {D : (Ω → ℝ) → Ω → H} {P : Measure Ω}

/-- $L^p$ integrability transfer for inverse Malliavin gradient norms under endpoint maximum
dominance $\|D \xi_{\mathrm{mid}}\|^{-1} \le \max(\|D \xi_0\|^{-1}, \|D \xi_1\|^{-1})$. -/
theorem memLp_inv_norm_segment_of_le_max {ξ₀ ξ₁ ξ_mid : Ω → ℝ} {p : ℝ≥0∞}
    (h0 : MemLp (fun ω ↦ ‖D ξ₀ ω‖⁻¹) p P) (h1 : MemLp (fun ω ↦ ‖D ξ₁ ω‖⁻¹) p P)
    (hmeas : AEStronglyMeasurable (fun ω ↦ ‖D ξ_mid ω‖⁻¹) P)
    (hdom : ∀ᵐ ω ∂P, ‖D ξ_mid ω‖⁻¹ ≤ max ‖D ξ₀ ω‖⁻¹ ‖D ξ₁ ω‖⁻¹) :
    MemLp (fun ω ↦ ‖D ξ_mid ω‖⁻¹) p P := by
  refine (h0.add h1).mono' hmeas (hdom.mono fun ω hω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact hω.trans (max_le (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _)))
    (le_add_of_nonneg_left (inv_nonneg.mpr (norm_nonneg _))))

/-- $L^p$ norm bound for inverse Malliavin gradient norms under endpoint maximum dominance. -/
theorem lpNorm_inv_norm_segment_le_of_le_max {ξ₀ ξ₁ ξ_mid : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h0 : MemLp (fun ω ↦ ‖D ξ₀ ω‖⁻¹) p P) (h1 : MemLp (fun ω ↦ ‖D ξ₁ ω‖⁻¹) p P)
    (hdom : ∀ᵐ ω ∂P, ‖D ξ_mid ω‖⁻¹ ≤ max ‖D ξ₀ ω‖⁻¹ ‖D ξ₁ ω‖⁻¹) :
    lpNorm (fun ω ↦ ‖D ξ_mid ω‖⁻¹) p P ≤
      lpNorm (fun ω ↦ ‖D ξ₀ ω‖⁻¹) p P + lpNorm (fun ω ↦ ‖D ξ₁ ω‖⁻¹) p P :=
  (lpNorm_mono_ae_nonneg (h0.add h1) (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
    (hdom.mono fun _ hω ↦ hω.trans (max_le
      (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _)))
      (le_add_of_nonneg_left (inv_nonneg.mpr (norm_nonneg _)))))).trans (lpNorm_add_le h0 hp)

/-- Convex $L^p$ bound for inverse Malliavin gradient norms along a segment when
$(1 - \theta)\|D \xi_0\| + \theta\|D \xi_1\| \le \|D \xi_\theta\|$ a.e. -/
theorem lpNorm_inv_norm_segment_convex_le {ξ₀ ξ₁ ξ_θ : Ω → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h0 : MemLp (fun ω ↦ ‖D ξ₀ ω‖⁻¹) p P) (h1 : MemLp (fun ω ↦ ‖D ξ₁ ω‖⁻¹) p P)
    (hpos₀ : ∀ᵐ ω ∂P, 0 < ‖D ξ₀ ω‖) (hpos₁ : ∀ᵐ ω ∂P, 0 < ‖D ξ₁ ω‖)
    (hge : ∀ᵐ ω ∂P, (1 - θ) * ‖D ξ₀ ω‖ + θ * ‖D ξ₁ ω‖ ≤ ‖D ξ_θ ω‖) :
    lpNorm (fun ω ↦ ‖D ξ_θ ω‖⁻¹) p P ≤
      (1 - θ) * lpNorm (fun ω ↦ ‖D ξ₀ ω‖⁻¹) p P + θ * lpNorm (fun ω ↦ ‖D ξ₁ ω‖⁻¹) p P :=
  (lpNorm_mono_ae_nonneg ((h0.const_smul (1 - θ)).add (h1.const_smul θ))
    (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
    ((hpos₀.and (hpos₁.and hge)).mono fun _ ⟨hp0, hp1, hω⟩ ↦
      inv_le_convex_of_ge_convex hθ hp0 hp1 hω)).trans (lpNorm_convex_comb_le hθ hp h0)

end SegmentInverseNormTransfer

/-- **Second-order Taylor expansion with integral remainder**: for $g \in C^2(\mathbb{R})$,
$g(b) - g(a) = g'(a)(b - a) + \int_0^1 (1 - t)\,g''(a + t(b - a))\,(b - a)^2\,dt$. -/
theorem taylor_two_integral_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    g b - g a = deriv g a * (b - a) +
      ∫ t in (0 : ℝ)..1, (1 - t) * iteratedDeriv 2 g (a + t * (b - a)) * (b - a) ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ g (a + t * (b - a)) + (1 - t) * (b - a) * deriv g (a + t * (b - a))
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg' : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.differentiable_iteratedDeriv 1 (by norm_num)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt φ ((1 - t) * iteratedDeriv 2 g (a + t * (b - a)) * (b - a) ^ 2) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
    have h2a : HasDerivAt (fun s : ℝ ↦ (1 - s) * (b - a)) (-(b - a)) t := by
      simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (b - a))
    have h2b : HasDerivAt (fun s : ℝ ↦ deriv g (a + s * (b - a)))
        (iteratedDeriv 2 g (a + t * (b - a)) * (b - a)) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hg' _).hasDerivAt.comp t hlin
    have htot := ((hg1 _).hasDerivAt.comp t hlin).add (h2a.mul h2b)
    rwa [show deriv g (a + t * (b - a)) * (b - a) + (-(b - a) * deriv g (a + t * (b - a)) +
      (1 - t) * (b - a) * (iteratedDeriv 2 g (a + t * (b - a)) * (b - a))) =
      (1 - t) * iteratedDeriv 2 g (a + t * (b - a)) * (b - a) ^ 2 by ring] at htot
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * iteratedDeriv 2 g (a + t * (b - a)) * (b - a) ^ 2) volume 0 1 :=
    (((continuous_const.sub continuous_id).mul ((hg.continuous_iteratedDeriv 2 le_rfl).comp
      (continuous_const.add (continuous_id.mul continuous_const)))).mul
      continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [φ, one_mul, add_sub_cancel, sub_self, zero_mul, add_zero, sub_zero] at hftc
  linarith

/-- **Second-order Taylor expansion with Lagrange segment remainder**: for $g \in C^2(\mathbb{R})$,
there exists $c \in [a, b]$ (`Set.uIcc a b`) with
$g(b) - g(a) = g'(a)(b - a) + \frac{1}{2} g''(c)(b - a)^2$. -/
theorem exists_taylor_two_segment {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    ∃ c ∈ Set.uIcc a b,
      g b - g a = deriv g a * (b - a) + (1 / 2 : ℝ) * iteratedDeriv 2 g c * (b - a) ^ 2 := by
  by_cases hab : a = b
  · subst hab; exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · have hg_on : ContDiffOn ℝ ((1 : ℕ) + 1) g (Set.uIcc a b) := by
      simpa only [Nat.cast_one, one_add_one_eq_two] using hg.contDiffOn
    obtain ⟨c, hc, heq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := b) (x₀ := a) (n := 1) hab hg_on
    refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
    have hd_within : derivWithin g (Set.uIcc a b) a = deriv g a :=
      ((hg.differentiable (by norm_num) a).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_uIcc hab a Set.left_mem_uIcc)
    have htaylor1 : taylorWithinEval g 1 (Set.uIcc a b) a b = g a + deriv g a * (b - a) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, smul_eq_mul,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one, iteratedDerivWithin_one, hd_within]
      ring
    rw [htaylor1] at heq; norm_num [Nat.factorial] at heq; linarith

/-- Parameterized Lagrange segment remainder: there exists $\theta \in [0, 1]$ with
$g(b) - g(a) = g'(a)(b - a) + \frac{1}{2} g''((1 - \theta) a + \theta b)(b - a)^2$. -/
theorem exists_taylor_two_convex_comb {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      g b - g a = deriv g a * (b - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 g ((1 - θ) * a + θ * b) * (b - a) ^ 2 := by
  obtain ⟨c, hc, heq⟩ := exists_taylor_two_segment hg a b
  by_cases hab : a = b
  · subst hab; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    refine ⟨(c - a) / (b - a), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hc' : a ≤ c ∧ c ≤ b := by simpa [Set.uIcc_of_le hlt.le] using hc
        exact ⟨div_nonneg (sub_nonneg.mpr hc'.1) (sub_pos.mpr hlt).le,
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hc'.2 a)⟩
      · have hc' : b ≤ c ∧ c ≤ a := by simpa [Set.uIcc_of_ge hgt.le] using hc
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hc'.2) (sub_neg.mpr hgt).le,
          (div_le_one_of_neg (sub_neg.mpr hgt)).mpr (sub_le_sub_right hc'.1 a)⟩
    · rwa [show (1 - (c - a) / (b - a)) * a + (c - a) / (b - a) * b = c by field_simp [hne]; ring]

end SegmentConvexityAndTaylor

section SmoothMollifierDensityCriterion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Watanabe smooth mollifier pointwise comparison**: if $\mathbb{E}[g_n(u_1)] \to p_1$,
$\mathbb{E}[g_n(u_2)] \to p_2$, and $|\mathbb{E}[g_n(u_1)] - \mathbb{E}[g_n(u_2)]| \le B$
eventually in $n$, then $|p_1 - p_2| \le B$. -/
theorem abs_sub_le_of_tendsto_integral_mollifier {u₁ u₂ : Ω → ℝ} {g : ℕ → ℝ → ℝ} {p₁ p₂ B : ℝ}
    (hp₁ : Tendsto (fun n ↦ ∫ ω, g n (u₁ ω) ∂P) atTop (nhds p₁))
    (hp₂ : Tendsto (fun n ↦ ∫ ω, g n (u₂ ω) ∂P) atTop (nhds p₂))
    (hbound : ∀ᶠ n in atTop, |∫ ω, g n (u₁ ω) ∂P - ∫ ω, g n (u₂ ω) ∂P| ≤ B) :
    |p₁ - p₂| ≤ B := le_of_tendsto ((hp₁.sub hp₂).abs) hbound

/-- **Watanabe smooth mollifier comparison from difference expectations**. -/
theorem abs_sub_le_of_tendsto_integral_sub_mollifier {u₁ u₂ : Ω → ℝ} {g : ℕ → ℝ → ℝ} {p₁ p₂ B : ℝ}
    (hp₁ : Tendsto (fun n ↦ ∫ ω, g n (u₁ ω) ∂P) atTop (nhds p₁))
    (hp₂ : Tendsto (fun n ↦ ∫ ω, g n (u₂ ω) ∂P) atTop (nhds p₂))
    (hint₁ : ∀ n, Integrable (fun ω ↦ g n (u₁ ω)) P)
    (hint₂ : ∀ n, Integrable (fun ω ↦ g n (u₂ ω)) P)
    (hbound : ∀ n, |∫ ω, (g n (u₁ ω) - g n (u₂ ω)) ∂P| ≤ B) : |p₁ - p₂| ≤ B :=
  abs_sub_le_of_tendsto_integral_mollifier hp₁ hp₂
    (Eventually.of_forall fun n ↦ by rw [← integral_sub (hint₁ n) (hint₂ n)]; exact hbound n)

/-- **Uniform-in-$y$ joint Hölder density criterion** on $I \times D$, uniformly in $y \in K$. -/
theorem uniform_holder_density_of_mollifier {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {D : Set E} {K : Set ℝ} {u : ℝ → E → Ω → ℝ} {p : ℝ → E → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {C β₁ β₂ : ℝ}
    (hlim : ∀ t ∈ I, ∀ x ∈ D, ∀ y ∈ K,
      Tendsto (fun n ↦ ∫ ω, g n y (u t x ω) ∂P) atTop (nhds (p t x y)))
    (hint : ∀ n, ∀ t ∈ I, ∀ x ∈ D, ∀ y ∈ K, Integrable (fun ω ↦ g n y (u t x ω)) P)
    (hbound : ∀ n, ∀ t ∈ I, ∀ t' ∈ I, ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ K,
      |∫ ω, (g n y (u t x ω) - g n y (u t' x' ω)) ∂P| ≤ C * (|t - t'| ^ β₁ + ‖x - x'‖ ^ β₂)) :
    ∀ t ∈ I, ∀ t' ∈ I, ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ K,
      |p t x y - p t' x' y| ≤ C * (|t - t'| ^ β₁ + ‖x - x'‖ ^ β₂) :=
  fun t ht t' ht' x hx x' hx' y hy ↦
    abs_sub_le_of_tendsto_integral_sub_mollifier (hlim t ht x hx y hy) (hlim t' ht' x' hx' y hy)
      (fun n ↦ hint n t ht x hx y hy) (fun n ↦ hint n t' ht' x' hx' y hy)
      (fun n ↦ hbound n t ht t' ht' x hx x' hx' y hy)

/-- **Joint Hölder density criterion from separate time and space mollifier bounds** on
$I \times D$, uniformly in $y \in K$. -/
theorem uniform_joint_holder_density_of_time_space_mollifier {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {D : Set E} {K : Set ℝ} {u : ℝ → E → Ω → ℝ} {p : ℝ → E → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {C₁ C₂ α : ℝ}
    (hlim : ∀ t ∈ I, ∀ x ∈ D, ∀ y ∈ K,
      Tendsto (fun n ↦ ∫ ω, g n y (u t x ω) ∂P) atTop (nhds (p t x y)))
    (hint : ∀ n, ∀ t ∈ I, ∀ x ∈ D, ∀ y ∈ K, Integrable (fun ω ↦ g n y (u t x ω)) P)
    (htime : ∀ n, ∀ t ∈ I, ∀ t' ∈ I, ∀ x ∈ D, ∀ y ∈ K,
      |∫ ω, (g n y (u t x ω) - g n y (u t' x ω)) ∂P| ≤ C₁ * |t - t'| ^ α)
    (hspace : ∀ n, ∀ t ∈ I, ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ K,
      |∫ ω, (g n y (u t x ω) - g n y (u t x' ω)) ∂P| ≤ C₂ * ‖x - x'‖ ^ α) :
    ∀ t ∈ I, ∀ t' ∈ I, ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ K,
      |p t x y - p t' x' y| ≤ C₁ * |t - t'| ^ α + C₂ * ‖x - x'‖ ^ α :=
  fun t ht t' ht' x hx x' hx' y hy ↦
    (abs_sub_le (p t x y) (p t' x y) (p t' x' y)).trans <| add_le_add
      (abs_sub_le_of_tendsto_integral_sub_mollifier (hlim t ht x hx y hy) (hlim t' ht' x hx y hy)
        (fun n ↦ hint n t ht x hx y hy) (fun n ↦ hint n t' ht' x hx y hy)
        (fun n ↦ htime n t ht t' ht' x hx y hy))
      (abs_sub_le_of_tendsto_integral_sub_mollifier (hlim t' ht' x hx y hy)
        (hlim t' ht' x' hx' y hy) (fun n ↦ hint n t' ht' x hx y hy)
        (fun n ↦ hint n t' ht' x' hx' y hy) (fun n ↦ hspace n t' ht' x hx x' hx' y hy))

end SmoothMollifierDensityCriterion

end

end ProbabilityTheory
